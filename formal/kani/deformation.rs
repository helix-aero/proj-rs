use super::super::grid::Missing;
use super::*;

#[kani::proof]
fn a_cell_index_is_the_truncation_or_the_end_of_the_range() {
    let value: f64 = kani::any();
    let index = trunc_i32(value);
    if value.abs() < 2_147_483_648.0 {
        assert!((value - f64::from(index)).abs() < 1.0);
    } else if value > 0.0 {
        assert!(index == i32::MAX);
    } else if value < 0.0 {
        assert!(index == i32::MIN);
    } else {
        assert!(index == 0);
    }
}

fn any_grid() -> Grid {
    let side = |side: &usize| 1 <= *side && *side <= i32::MAX as usize;
    Grid {
        width: kani::any_where(side),
        height: kani::any_where(side),
        samples: 2,
        values: Vec::new(),
        west: kani::any(),
        south: kani::any(),
        east: kani::any(),
        north: kani::any(),
        res_x: kani::any(),
        res_y: kani::any(),
        geographic: kani::any(),
        desc: Vec::new(),
        unit: Vec::new(),
        missing: Missing::Never,
    }
}

fn any_node(
    grid: &Grid,
    x: usize,
    y: usize,
    _: (usize, usize),
    weight: f64,
) -> Result<(f64, f64), TransformError> {
    assert!(weight == 0.0 || weight.is_nan() || x < grid.width && y < grid.height);
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(TransformError::OutsideGrid)
    }
}

#[kani::proof]
#[kani::stub(node, any_node)]
fn a_velocity_is_read_at_the_nodes_of_its_grid_every_f64() {
    let answer = hgrid_interpolate(&any_grid(), kani::any(), kani::any(), 0, 1);
    kani::cover!(answer.is_ok());
}

#[kani::proof]
#[kani::unwind(6)]
fn a_height_is_read_at_the_nodes_of_its_grid_every_f64() {
    let _ = sample_vertical(&[any_grid()], kani::any(), kani::any());
}
