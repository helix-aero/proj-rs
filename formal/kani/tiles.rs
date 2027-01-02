use super::*;

fn any_layout() -> Layout {
    if kani::any() {
        Layout::Tiles
    } else {
        Layout::Strips
    }
}

fn any_storage() -> Storage {
    if kani::any() {
        Storage::Chunky
    } else {
        Storage::Separate
    }
}

fn up_to(most: u32) -> u32 {
    let value: u32 = kani::any();
    kani::assume(value <= most);
    value
}

#[kani::proof]
#[kani::solver(cadical)]
fn a_cut_is_refused_or_made_without_overflow_for_any_tags() {
    let geometry = Geometry::new(
        (kani::any(), kani::any()),
        (kani::any(), kani::any()),
        any_layout(),
        kani::any(),
        any_storage(),
    );
    kani::cover!(geometry.is_ok());
    if let Ok(geometry) = geometry {
        assert!(geometry.tile_w > 0 && geometry.tile_h > 0);
        assert!(geometry.across > 0 && geometry.per_plane > 0);
        let _ = geometry.chunk_count();
    }
}

#[kani::proof]
#[kani::solver(cadical)]
#[kani::unwind(3)]
fn a_small_file_never_asks_for_more_than_a_million_strips() {
    let file: u64 = kani::any();
    kani::assume(file < 1_000_000);
    let size = (2000, 1_000_001 + up_to(2_000_000_000));
    let image = ImageTiles {
        size,
        tile: (size.0, u32::MAX),
        spp: 1,
        bits: 32,
        format: 3,
        order: ByteOrder::Little,
        layout: Layout::Strips,
        storage: Storage::Chunky,
        reading: Reading::Raw,
        ifd: 0,
        places: vec![(kani::any(), kani::any())],
    };
    let image = chop_single_strip(image, Some(file));
    assert!(!image.is_ok_and(|image| image.places.len() != 1));
}
