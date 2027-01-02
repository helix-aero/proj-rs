//! Runs the operations of the `.gie` files of PROJ through this crate and writes what it computes, bit for bit.
//! `formal/lean/Oracle.lean` runs the same cases through the Lean model and compares (`formal/check.sh`).

use crate::engine::{Coord, Operation, TransformError};
use std::collections::BTreeSet;
use std::fmt::Write;
use std::path::Path;

/// xorshift64*: the same points on every run.
struct Random(u64);

impl Random {
    fn next(&mut self) -> f64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        let word = self.0.wrapping_mul(0x2545_F491_4F6C_DD1D);
        #[expect(
            clippy::cast_precision_loss,
            clippy::as_conversions,
            reason = "a random fraction"
        )]
        let fraction = (word >> 11) as f64 / (1_u64 << 53) as f64;
        fraction
    }

    fn within(&mut self, low: f64, high: f64) -> f64 {
        low + (high - low) * self.next()
    }
}

/// The definitions and the points of a `.gie` file, whatever it expects of them.
fn read_gie(text: &str) -> Vec<(String, Vec<[f64; 4]>)> {
    let mut out: Vec<(String, Vec<[f64; 4]>)> = Vec::new();
    let mut open = false;
    for line in text.lines() {
        let line = line.split('#').next().unwrap_or("").trim();
        let (word, rest) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        match word {
            "operation" => {
                out.push((rest.trim().to_owned(), Vec::new()));
                open = true;
            }
            "accept" => {
                open = false;
                let mut point = [0.0; 4];
                let numbers: Vec<Option<f64>> = rest
                    .split_whitespace()
                    .take(4)
                    .map(|n| n.replace('_', "").parse().ok())
                    .collect();
                if numbers.iter().all(Option::is_some) {
                    for (slot, number) in point.iter_mut().zip(numbers) {
                        *slot = number.unwrap_or(0.0);
                    }
                    if let Some(last) = out.last_mut() {
                        last.1.push(point);
                    }
                }
            }
            "expect" | "tolerance" | "roundtrip" | "direction" | "ignore" | "require_grid"
            | "echo" | "skip" => {
                open = false;
            }
            _ if open
                && !line.is_empty()
                && !line.starts_with('<')
                && !line.starts_with('-')
                && !line.starts_with('=') =>
            {
                if let Some(last) = out.last_mut() {
                    last.0.push(' ');
                    last.0.push_str(line);
                }
            }
            _ => {}
        }
    }
    out
}

fn answer(result: &Result<Coord, TransformError>) -> String {
    match result {
        Ok(c) => format!(
            "{:016x} {:016x} {:016x} {:016x}",
            c.x.to_bits(),
            c.y.to_bits(),
            c.z.to_bits(),
            c.t.to_bits()
        ),
        Err(error) => format!("{error:?}"),
    }
}

fn write_case(out: &mut String, way: &str, c: Coord, result: &Result<Coord, TransformError>) {
    writeln!(
        out,
        "{way}\t{:016x} {:016x} {:016x} {:016x}\t{}",
        c.x.to_bits(),
        c.y.to_bits(),
        c.z.to_bits(),
        c.t.to_bits(),
        answer(result)
    )
    .expect("a string");
}

#[test]
#[ignore = "writes the cases of formal/check.sh"]
fn write_the_cases() {
    let target = std::env::var("PROJ_FORMAL_CASES").expect("PROJ_FORMAL_CASES: the file to write");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/gie");
    let mut files: Vec<_> = std::fs::read_dir(root)
        .expect("the gie files")
        .map(|entry| entry.expect("an entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "gie"))
        .collect();
    files.sort();
    let mut random = Random(0x9E37_79B9_7F4A_7C15);
    let mut seen = BTreeSet::new();
    let mut out = String::new();
    for file in files {
        for (definition, points) in read_gie(&std::fs::read_to_string(&file).expect("a gie file")) {
            if definition.contains(['\t', '\n']) || !seen.insert(definition.clone()) {
                continue;
            }
            let operation = match Operation::create(&definition) {
                Ok(operation) => {
                    writeln!(out, "create\t{definition}\tok").expect("a string");
                    operation
                }
                Err(error) => {
                    writeln!(out, "create\t{definition}\t{error}").expect("a string");
                    continue;
                }
            };
            let angular = operation.angular_input(false);
            let mut coords: Vec<Coord> = points
                .iter()
                .take(12)
                .map(|p| {
                    let turn = |v: f64| if angular { v.to_radians() } else { v };
                    Coord {
                        x: turn(p[0]),
                        y: turn(p[1]),
                        z: p[2],
                        t: p[3],
                    }
                })
                .collect();
            for _ in 0..12 {
                coords.push(if angular {
                    Coord {
                        x: random.within(-3.2, 3.2),
                        y: random.within(-1.6, 1.6),
                        z: random.within(-100.0, 4000.0),
                        t: random.within(1980.0, 2030.0),
                    }
                } else {
                    Coord {
                        x: random.within(-7e6, 7e6),
                        y: random.within(-7e6, 7e6),
                        z: random.within(-7e6, 7e6),
                        t: random.within(1980.0, 2030.0),
                    }
                });
            }
            for c in coords {
                let result = operation.forward(c);
                write_case(&mut out, "forward", c, &result);
                if let Ok(there) = result {
                    write_case(&mut out, "inverse", there, &operation.inverse(there));
                }
                write_case(&mut out, "inverse", c, &operation.inverse(c));
            }
        }
    }
    std::fs::write(target, out).expect("the cases");
}

/// One line of the case file: tabs, line ends and backslashes escaped.
fn escape(text: &str) -> String {
    text.replace('\\', "\\\\")
        .replace('\n', "\\n")
        .replace('\t', "\\t")
}

/// What a `projinfo` run wrote, as one text.
fn report(args: &[&str]) -> String {
    let report = crate::projinfo::run(args);
    format!(
        "{:?}\n{}\n--\n{}\n--\n{}",
        report.status,
        report.output,
        report.warnings.join("\n"),
        report.errors.join("\n")
    )
}

/// `projinfo` reads a CRS or a pair, searches the database and writes every format: the ISO 19111 half of
/// the crate, whole.
#[test]
#[ignore = "writes the cases of formal/check.sh"]
fn write_the_projinfo_cases() {
    const FORMATS: &str = "PROJ,WKT2:2015,WKT2:2019,WKT1:GDAL,WKT1:ESRI,PROJJSON";
    const PAIRS: &[(&str, &str)] = &[
        ("EPSG:4326", "EPSG:3857"),
        ("EPSG:4326", "EPSG:32631"),
        ("EPSG:4326", "EPSG:2154"),
        ("EPSG:4171", "EPSG:2154"),
        ("EPSG:4275", "EPSG:4326"),
        ("EPSG:27572", "EPSG:2154"),
        ("EPSG:4267", "EPSG:4269"),
        ("EPSG:4230", "EPSG:4326"),
        ("EPSG:4277", "EPSG:4326"),
        ("EPSG:27700", "EPSG:4326"),
        ("EPSG:4289", "EPSG:28992"),
        ("EPSG:4258", "EPSG:3035"),
        ("EPSG:7789", "EPSG:9000"),
        ("EPSG:4326+5773", "EPSG:4979"),
        ("EPSG:4979", "EPSG:2154+5720"),
        ("EPSG:11053", "EPSG:11047"),
        ("EPSG:11163", "EPSG:11070"),
        ("EPSG:4283", "EPSG:7844"),
        ("EPSG:4978", "EPSG:4979"),
        ("EPSG:21781", "EPSG:2056"),
        ("EPSG:5514", "EPSG:4326"),
        ("EPSG:31370", "EPSG:3812"),
        ("EPSG:2193", "EPSG:27200"),
        ("ESRI:102100", "EPSG:4326"),
    ];
    const TEXTS: &[&str] = &[
        "+proj=utm +zone=31 +datum=WGS84 +type=crs",
        "+proj=lcc +lat_1=49 +lat_2=44 +lat_0=46.5 +lon_0=3 +x_0=700000 +y_0=6600000 +ellps=GRS80 +towgs84=0,0,0,0,0,0,0 +units=m +type=crs",
        "+proj=longlat +ellps=clrk80ign +pm=paris +type=crs",
        "+proj=merc +a=6378137 +b=6378137 +units=us-ft +axis=neu +type=crs",
        "GEOGCS[\"WGS 84\",DATUM[\"WGS_1984\",SPHEROID[\"WGS 84\",6378137,298.257223563]],PRIMEM[\"Greenwich\",0],UNIT[\"degree\",0.0174532925199433]]",
        "WGS 84 / UTM zone 31N",
        "NTF (Paris)",
        "urn:ogc:def:crs:EPSG::4326",
        "EPSG:0",
        "GEOGCS[\"WGS 84\",DATUM[\"x\"",
    ];
    let target =
        std::env::var("PROJ_FORMAL_PROJINFO").expect("PROJ_FORMAL_PROJINFO: the file to write");
    let mut runs: Vec<Vec<String>> = Vec::new();
    let mut add = |args: &[&str]| runs.push(args.iter().map(|word| (*word).to_owned()).collect());
    let codes: Vec<String> = crate::projdb::with_db(|connection| {
        let mut statement = connection.prepare(
            "SELECT auth_name || ':' || code FROM crs_view WHERE deprecated = 0 \
             ORDER BY auth_name, code",
        )?;
        let rows = statement.query_map([], |row| row.get(0))?;
        rows.collect()
    })
    .expect("the CRS of proj.db");
    for code in codes.iter().step_by(173) {
        add(&[code, "-o", FORMATS]);
    }
    for text in TEXTS {
        add(&[text, "-o", FORMATS]);
        add(&[text, "--identify"]);
    }
    for (source, target) in PAIRS {
        for test in ["contains", "intersects"] {
            add(&[
                "-s",
                source,
                "-t",
                target,
                "--spatial-test",
                test,
                "--summary",
            ]);
        }
        add(&["-s", source, "-t", target, "-o", "PROJ,WKT2:2019,PROJJSON"]);
    }
    let mut out = String::new();
    for run in runs {
        let args: Vec<&str> = run.iter().map(String::as_str).collect();
        writeln!(
            out,
            "projinfo\t{}\t{}",
            escape(&run.join("\u{1f}")),
            escape(&report(&args))
        )
        .expect("a string");
    }
    std::fs::write(target, out).expect("the cases");
}
