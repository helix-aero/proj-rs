use super::*;

#[kani::proof]
#[kani::unwind(9)]
fn a_geopackage_point_is_read_inside_its_blob_or_refused() {
    let blob: [u8; 93] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 93);
    let point = gpkg_xy(&blob[..len]);
    if let Some((x, _)) = point {
        assert!(len >= 29);
        if blob[3] & 0b1110 == 0 && blob[8] == 1 {
            let mut raw = [0_u8; 8];
            raw.copy_from_slice(&blob[13..21]);
            assert!(x.to_bits() == u64::from_le_bytes(raw));
        }
    }
    kani::cover!(point.is_some() && len == 93);
    kani::cover!(point.is_some() && len == 29);
}

#[kani::proof]
fn a_vertex_index_is_a_whole_number_below_2_to_the_24() {
    let number: f64 = kani::any();
    let index = index_of(&Value::Number(number));
    if let Some(index) = index {
        assert!(index < 1 << 24 && index as f64 == number);
    }
    kani::cover!(index == Some(16_777_215));
}
