use super::*;

#[kani::proof]
#[kani::unwind(9)]
fn a_number_is_read_inside_the_bytes_in_either_order() {
    let bytes: [u8; 9] = kani::any();
    let offset: usize = kani::any();
    kani::assume(offset <= 1 << 40);
    let little = kani::any();
    let wide = f64_at(&bytes, offset, little);
    let single = f32_at(&bytes, offset, little);
    let whole = i32_at(&bytes, offset, little);
    assert!(wide.is_some() == (offset + 8 <= 9));
    assert!(single.is_some() == (offset + 4 <= 9) && whole.is_some() == single.is_some());
    if offset == 1 && !little {
        assert!(whole == Some(i32::from_be_bytes([bytes[1], bytes[2], bytes[3], bytes[4]])));
    }
}

#[kani::proof]
#[kani::solver(cadical)]
#[kani::unwind(3)]
fn a_model_grid_value_is_read_inside_its_samples_or_not_at_all() {
    let (width, height, samples): (u32, u32, u8) = (kani::any(), kani::any(), kani::any());
    let grid = Grid {
        width: width as usize,
        height: height as usize,
        samples: usize::from(samples),
        values: kani::any::<[f32; 4]>().to_vec(),
        west: 0.0,
        south: 0.0,
        east: 0.0,
        north: 0.0,
        res_x: 1.0,
        res_y: 1.0,
        geographic: true,
        desc: Vec::new(),
        unit: Vec::new(),
        missing: Missing::Never,
    };
    kani::assume(samples <= 16);
    kani::assume(width <= i32::MAX as u32 && height <= i32::MAX as u32);
    kani::assume(width <= 100_000 && height <= 100_000 || samples <= 2);
    let (x, y, sample) = (kani::any(), kani::any(), kani::any());
    let value = grid.value(x, y, sample);
    if x >= grid.width || y >= grid.height || sample >= grid.samples {
        assert!(value.is_none());
    }
    kani::cover!(value.is_some());
}
