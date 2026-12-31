//! Small files that ask for much more than they hold: sizes larger than the file, tiles that share
//! their bytes, long chains of sub-grids. Each one stopped the process, by a refused allocation, an
//! overflow or a full stack, or took minutes to read.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use proj_rs::{Operation, Xyzt};

enum Tag {
    Shorts(u16, Vec<u16>),
    Longs(u16, Vec<u32>),
    Doubles(u16, Vec<f64>),
}

struct Image {
    size: (u32, u32),
    samples: u16,
    tile: Option<(u32, u32)>,
    compression: u16,
    step: f64,
    bytes: Vec<u8>,
    byte_count: Option<u32>,
    scale_count: Option<u32>,
    tiles: usize,
}

impl Image {
    fn small(compression: u16) -> Self {
        Self {
            size: (4, 4),
            samples: 2,
            tile: None,
            compression,
            step: 1.0,
            bytes: vec![0; 128],
            byte_count: None,
            scale_count: None,
            tiles: 1,
        }
    }

    fn file(&self) -> Vec<u8> {
        let samples = usize::from(self.samples);
        let held = u32::try_from(self.bytes.len()).expect("a small file");
        let count = self.byte_count.unwrap_or(held);
        let mut tags = vec![
            Tag::Longs(254, vec![0]),
            Tag::Longs(256, vec![self.size.0]),
            Tag::Longs(257, vec![self.size.1]),
            Tag::Shorts(258, vec![32; samples]),
            Tag::Shorts(259, vec![self.compression]),
            Tag::Shorts(262, vec![1]),
        ];
        if self.tile.is_none() {
            tags.push(Tag::Longs(273, vec![0]));
        }
        tags.push(Tag::Shorts(277, vec![self.samples]));
        if self.tile.is_none() {
            tags.push(Tag::Longs(278, vec![self.size.1]));
            tags.push(Tag::Longs(279, vec![count]));
        }
        tags.push(Tag::Shorts(284, vec![1]));
        if let Some((width, height)) = self.tile {
            tags.push(Tag::Longs(322, vec![width]));
            tags.push(Tag::Longs(323, vec![height]));
            tags.push(Tag::Longs(324, vec![0; self.tiles]));
            tags.push(Tag::Longs(325, vec![count; self.tiles]));
        }
        tags.push(Tag::Shorts(339, vec![3; samples]));
        tags.push(Tag::Doubles(33_550, vec![self.step, self.step, 0.0]));
        tags.push(Tag::Doubles(33_922, vec![0.0, 0.0, 0.0, 0.0, 10.0, 0.0]));

        let data = 8 + 2 + 12 * tags.len() + 4;
        let start = u32::try_from(data).expect("a small file");
        for tag in &mut tags {
            if let Tag::Longs(273 | 324, places) = tag {
                places.fill(start);
            }
        }
        let mut tail = self.bytes.clone();
        let mut file = b"II*\0\x08\0\0\0".to_vec();
        file.extend(u16::try_from(tags.len()).expect("few tags").to_le_bytes());
        for tag in tags {
            let (id, kind, mut count, raw) = match tag {
                Tag::Shorts(id, values) => (
                    id,
                    3_u16,
                    values.len(),
                    to_bytes(&values, |v| v.to_le_bytes().to_vec()),
                ),
                Tag::Longs(id, values) => (
                    id,
                    4,
                    values.len(),
                    to_bytes(&values, |v| v.to_le_bytes().to_vec()),
                ),
                Tag::Doubles(id, values) => (
                    id,
                    12,
                    values.len(),
                    to_bytes(&values, |v| v.to_le_bytes().to_vec()),
                ),
            };
            if let (33_550, Some(declared)) = (id, self.scale_count) {
                count = usize::try_from(declared).expect("64 bits");
            }
            let place = u32::try_from(data + tail.len()).expect("a small file");
            file.extend(id.to_le_bytes());
            file.extend(kind.to_le_bytes());
            file.extend(u32::try_from(count).expect("a count").to_le_bytes());
            if raw.len() <= 4 {
                file.extend(&raw);
                file.resize(file.len() + 4 - raw.len(), 0);
            } else {
                file.extend(place.to_le_bytes());
                tail.extend(raw);
            }
        }
        file.extend([0; 4]);
        file.extend(tail);
        file
    }
}

fn to_bytes<T>(values: &[T], bytes: impl Fn(&T) -> Vec<u8>) -> Vec<u8> {
    values.iter().flat_map(bytes).collect()
}

fn ctable2(width: i32, height: i32, nodes: usize) -> Vec<u8> {
    let mut file = vec![0; 160 + 8 * nodes];
    file[..9].copy_from_slice(b"CTABLE V2");
    file[112..120].copy_from_slice(&1e-9_f64.to_le_bytes());
    file[120..128].copy_from_slice(&1e-9_f64.to_le_bytes());
    file[128..132].copy_from_slice(&width.to_le_bytes());
    file[132..136].copy_from_slice(&height.to_le_bytes());
    file
}

fn written(name: &str, bytes: &[u8]) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, bytes).expect("written");
    path
}

fn refused(definition: &str, point: &str) -> String {
    let mut child = Command::new(env!("CARGO_BIN_EXE_cct"))
        .args(definition.split_whitespace())
        .env(
            "PROJ_DATA",
            Path::new(env!("CARGO_MANIFEST_DIR")).join("data"),
        )
        .env("PROJ_NETWORK", "OFF")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("cct runs");
    // A refused creation closes the pipe first.
    let _sent = child
        .stdin
        .take()
        .expect("a pipe")
        .write_all(point.as_bytes());
    let output = child.wait_with_output().expect("cct ends");
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.code().is_some_and(|code| code != 101),
        "{definition}: {said}"
    );
    let answer = String::from_utf8_lossy(&output.stdout);
    assert!(
        answer.is_empty() || answer.contains("TRANSFORMATION ERROR"),
        "{definition}: {answer}"
    );
    answer.into_owned()
}

fn refused_by(step: &str, name: &str, image: &Image) {
    let path = written(name, &image.file());
    refused(
        &format!("+proj={step} +grids={}", path.display()),
        "1 9.5 0 0\n",
    );
}

#[test]
fn a_tile_larger_than_memory_is_refused() {
    for (name, compression, tile) in [
        ("lzw_tile.tif", 5, (1 << 30, 1 << 30)),
        ("lzw_tile_capacity.tif", 5, (1 << 30, 1 << 29)),
        ("packbits_tile.tif", 32_773, (1 << 30, 1 << 28)),
    ] {
        let image = Image {
            tile: Some(tile),
            bytes: vec![0x80, 0x0B, 0x60, 0x50],
            ..Image::small(compression)
        };
        refused_by("hgridshift", name, &image);
    }
}

#[test]
fn a_strip_is_not_cut_in_more_strips_than_the_file_can_hold() {
    let image = Image {
        size: (2048, 2_147_483_647),
        step: 1e-8,
        byte_count: Some(u32::MAX),
        ..Image::small(1)
    };
    refused_by("hgridshift", "strips.tif", &image);
}

fn refused_by_deformation(name: &str, bytes: &[u8]) {
    let path = written(name, bytes);
    let answer = refused(
        &format!(
            "+proj=deformation +dt=1 +ellps=GRS80 +xy_grids={0} +z_grids={0}",
            path.display()
        ),
        "3000000 1000000 5000000 2020\n",
    );
    assert!(answer.is_empty(), "the grid is opened: {answer}");
}

#[test]
fn a_deformation_grid_is_as_large_as_its_file() {
    let list = Image {
        scale_count: Some(u32::MAX),
        ..Image::small(1)
    };
    refused_by_deformation("scale_list.tif", &list.file());
    let image = Image {
        size: (100_000, 100_000),
        step: 1e-4,
        ..Image::small(1)
    };
    refused_by_deformation("image.tif", &image.file());
}

/// 8 * 1824726041 * 1263665316 is 32 more than 2^64.
#[test]
fn a_ctable2_node_count_does_not_overflow() {
    refused_by_deformation("wraps.ct2", &ctable2(1_824_726_041, 1_263_665_316, 4));
    refused_by_deformation("overflows.ct2", &ctable2(i32::MAX, i32::MAX, 0));
}

#[test]
fn tiles_that_share_their_bytes_do_not_grow_past_what_the_file_can_hold() {
    let image = Image {
        size: (100_000, 64),
        samples: 3,
        tile: Some((64, 64)),
        tiles: 1563,
        step: 1e-4,
        bytes: vec![0; 64 * 64 * 3 * 4],
        ..Image::small(1)
    };
    refused_by_deformation("shared_tiles.tif", &image.file());
}

fn record(file: &mut Vec<u8>, key: &str, value: &[u8]) {
    file.extend(format!("{key:<8}").into_bytes());
    file.extend(value);
    file.resize(file.len().next_multiple_of(16), 0);
}

/// `count` grids of the same four nodes, each one the sub-grid of the one before.
fn nested_ntv2(count: u32) -> Vec<u8> {
    let mut file = Vec::new();
    record(&mut file, "NUM_OREC", &11_u32.to_le_bytes());
    record(&mut file, "NUM_SREC", &11_u32.to_le_bytes());
    record(&mut file, "NUM_FILE", &count.to_le_bytes());
    record(&mut file, "GS_TYPE", b"SECONDS ");
    for key in ["VERSION", "SYSTEM_F", "SYSTEM_T"] {
        record(&mut file, key, b"NONE    ");
    }
    for key in ["MAJOR_F", "MINOR_F", "MAJOR_T", "MINOR_T"] {
        record(&mut file, key, &6_378_137.0_f64.to_le_bytes());
    }
    for grid in 0..count {
        let parent = match grid {
            0 => "NONE".to_owned(),
            _ => format!("G{}", grid - 1),
        };
        record(
            &mut file,
            "SUB_NAME",
            format!("{:<8}", format!("G{grid}")).as_bytes(),
        );
        record(&mut file, "PARENT", format!("{parent:<8}").as_bytes());
        record(&mut file, "CREATED", b"        ");
        record(&mut file, "UPDATED", b"        ");
        for (key, seconds) in [
            ("S_LAT", 0.0_f64),
            ("N_LAT", 3600.0),
            ("E_LONG", -3600.0),
            ("W_LONG", 0.0),
            ("LAT_INC", 3600.0),
            ("LONG_INC", 3600.0),
        ] {
            record(&mut file, key, &seconds.to_le_bytes());
        }
        record(&mut file, "GS_COUNT", &4_u32.to_le_bytes());
        for value in [1.0_f32, 1.0, 0.0, 0.0].repeat(4) {
            file.extend(value.to_le_bytes());
        }
    }
    file
}

/// The search of the deepest sub-grid takes no stack, on a thread of 1 MiB here.
#[test]
fn a_chain_of_ten_thousand_sub_grids_does_not_fill_the_stack() {
    let path = written("nested.gsb", &nested_ntv2(10_000));
    let shifted = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            let operation =
                Operation::create(&format!("+proj=hgridshift +grids={}", path.display()))
                    .expect("a grid");
            operation
                .forward(Xyzt::xy(0.5_f64.to_radians(), 0.5_f64.to_radians()))
                .expect("a point")
        })
        .expect("a thread")
        .join()
        .expect("no panic");
    let second = 1.0 / 3600.0;
    assert!((shifted.x.to_degrees() - (0.5 - second)).abs() < 1e-9);
    assert!((shifted.y.to_degrees() - (0.5 + second)).abs() < 1e-9);
}

#[test]
fn a_long_text_with_accents_is_read_in_one_pass() {
    let text = format!(
        r#"{{"file_type":"triangulation_file","format_version":"1.0","name":"{}",
        "transformed_components":["horizontal"],
        "vertices_columns":["source_x","source_y","target_x","target_y"],
        "triangles_columns":["idx_vertex1","idx_vertex2","idx_vertex3"],
        "vertices":[[0,0,10,10],[0,1,10,11],[1,1,11,11]],"triangles":[[0,1,2]]}}"#,
        "é".repeat(400_000)
    );
    let path = written("accents.json", text.as_bytes());
    let start = Instant::now();
    let operation = Operation::create(&format!("+proj=tinshift +file={}", path.display()))
        .expect("a triangulation");
    assert!(start.elapsed() < Duration::from_secs(20));
    let out = operation.forward(Xyzt::xy(0.25, 0.75)).expect("a point");
    assert!((out.x - 10.25).abs() < 1e-9 && (out.y - 10.75).abs() < 1e-9);
}

/// The extent of this model is far past any longitude: a point is outside, and not turned around for
/// ever to reach it.
#[test]
fn a_model_far_from_every_longitude_answers() {
    for bbox in ["1e300,-90,1e300,90", "-1e300,-90,-1e300,90"] {
        let text = format!(
            r#"{{"file_type":"deformation_model_master_file","format_version":"1.0","name":"x",
            "version":"1","publication_date":"2018-07-01T00:00:00Z","license":"","description":"",
            "authority":{{"name":"","url":"","address":"","email":""}},"links":[],
            "source_crs":"EPSG:4959","target_crs":"EPSG:7907","definition_crs":"EPSG:4959",
            "reference_epoch":"2000-01-01T00:00:00Z",
            "uncertainty_reference_epoch":"2018-12-15T00:00:00Z",
            "horizontal_offset_unit":"metre","vertical_offset_unit":"metre",
            "horizontal_uncertainty_type":"","horizontal_uncertainty_unit":"metre",
            "vertical_uncertainty_type":"","vertical_uncertainty_unit":"metre",
            "horizontal_offset_method":"addition",
            "extent":{{"type":"bbox","parameters":{{"bbox":[{bbox}]}}}},
            "time_extent":{{"first":"1900-01-01T00:00:00Z","last":"2050-01-01T00:00:00Z"}},
            "components":[]}}"#
        );
        let path = written("far_model.json", text.as_bytes());
        let (sender, answer) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let operation = Operation::create(&format!(
                "+proj=defmodel +ellps=GRS80 +model={}",
                path.display()
            ))
            .expect("a model");
            let point = Xyzt {
                x: 0.17,
                y: 0.35,
                z: 0.0,
                t: 2020.0,
            };
            sender.send(operation.forward(point).is_err())
        });
        let outside = answer.recv_timeout(Duration::from_secs(20));
        assert_eq!(outside, Ok(true), "{bbox}");
    }
}
