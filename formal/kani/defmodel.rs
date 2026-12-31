use super::*;

fn within(most: f64) -> f64 {
    let value: f64 = kani::any();
    kani::assume(value.abs() <= most);
    value
}

struct AnyGrid {
    west: f64,
    south: f64,
    res_x: f64,
    res_y: f64,
    width: usize,
    height: usize,
}

impl AnyGrid {
    fn node<T>(&self, ix: usize, iy: usize, value: T) -> Option<T> {
        assert!(ix < self.width && iy < self.height);
        Some(value)
    }
}

impl Grid for AnyGrid {
    fn min_x(&self) -> f64 {
        self.west
    }
    fn min_y(&self) -> f64 {
        self.south
    }
    fn res_x(&self) -> f64 {
        self.res_x
    }
    fn res_y(&self) -> f64 {
        self.res_y
    }
    fn width(&self) -> usize {
        self.width
    }
    fn height(&self) -> usize {
        self.height
    }
    fn long_lat_offset(&self, ix: usize, iy: usize) -> Option<(f64, f64)> {
        self.node(ix, iy, (1.0, 1.0))
    }
    fn long_lat_z_offset(&self, ix: usize, iy: usize) -> Option<(f64, f64, f64)> {
        self.node(ix, iy, (1.0, 1.0, 1.0))
    }
    fn easting_northing_offset(&self, ix: usize, iy: usize) -> Option<(f64, f64)> {
        self.node(ix, iy, (1.0, 1.0))
    }
    fn easting_northing_z_offset(&self, ix: usize, iy: usize) -> Option<(f64, f64, f64)> {
        self.node(ix, iy, (1.0, 1.0, 1.0))
    }
    fn z_offset(&self, ix: usize, iy: usize) -> Option<f64> {
        self.node(ix, iy, 1.0)
    }
}

struct AnySet(AnyGrid);

impl GridSet for AnySet {
    type Node = AnyGrid;
    fn grid_at(&self, _x: f64, _y: f64) -> Option<&AnyGrid> {
        Some(&self.0)
    }
}

struct Provider;

impl GridProvider for Provider {
    type Set = AnySet;
    fn open(&self, _filename: &str) -> Option<AnySet> {
        None
    }
    fn is_geographic_crs(&self, _definition: &str) -> bool {
        false
    }
}

fn epoch(decimal_year: f64) -> Epoch {
    Epoch {
        text: String::new(),
        decimal_year,
    }
}

fn model(extent: SpatialExtent, components: Vec<Component>) -> MasterFile {
    let text = String::new;
    MasterFile {
        file_type: text(),
        format_version: text(),
        name: text(),
        version: text(),
        license: text(),
        description: text(),
        publication_date: text(),
        authority: Authority {
            name: text(),
            url: text(),
            address: text(),
            email: text(),
        },
        links: Vec::new(),
        source_crs: text(),
        target_crs: text(),
        definition_crs: text(),
        reference_epoch: text(),
        uncertainty_reference_epoch: text(),
        horizontal_offset_unit: text(),
        vertical_offset_unit: text(),
        horizontal_uncertainty_type: text(),
        horizontal_uncertainty_unit: text(),
        vertical_uncertainty_type: text(),
        vertical_uncertainty_unit: text(),
        horizontal_offset_method: text(),
        extent,
        time_extent: TimeExtent {
            first: epoch(1900.0),
            last: epoch(2100.0),
        },
        components,
    }
}

fn box_within(most: f64) -> SpatialExtent {
    SpatialExtent {
        minx: within(most),
        miny: within(most),
        maxx: within(most),
        maxy: within(most),
    }
}

fn evaluator(model: MasterFile, slots: Vec<Slot<AnySet>>, geographic: bool) -> Evaluator<Provider> {
    Evaluator {
        model,
        slots,
        geographic,
        horizontal_degree: false,
        addition: true,
        a: 6_378_137.0,
        b: 6_356_752.0,
        es: 0.006_694,
    }
}

fn any_pass() -> Pass {
    if kani::any() {
        Pass::Forward
    } else {
        Pass::Inverse
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn a_model_whose_bounds_no_turn_reaches_is_refused_at_once() {
    let mut extent = box_within(1e300);
    let far: f64 = kani::any();
    kani::assume(far >= 1e6 && far.is_finite());
    if kani::any() {
        extent.minx = far;
    } else {
        extent.maxx = -far;
    }
    let evaluator = evaluator(model(extent, Vec::new()), Vec::new(), true);
    let answer = evaluator.forward(kani::any(), kani::any(), 0.0, 2000.0, any_pass());
    assert!(answer.is_none());
    std::mem::forget(evaluator);
}

#[kani::proof]
#[kani::solver(cadical)]
#[kani::unwind(4)]
fn a_piecewise_factor_never_divides_by_zero_whatever_the_order_of_the_rows() {
    let row = || EpochScaleFactor {
        epoch: epoch(within(1e4)),
        scale_factor: within(1e6),
    };
    let rows = [row(), row(), row()];
    let len: usize = kani::any();
    kani::assume(len <= 3);
    let bound = || match kani::any::<u8>() {
        0 => Bound::Zero,
        1 => Bound::Constant,
        _ => Bound::Linear,
    };
    let factor = piecewise(bound(), bound(), &rows[..len], within(1e4));
    assert!(!factor.is_nan());
    kani::cover!(len == 3);
    std::mem::forget(rows);
}

#[kani::proof]
fn a_point_kept_by_a_box_is_in_it() {
    let bounds = Bounds {
        minx: within(1e9),
        miny: within(1e9),
        maxx: within(1e9),
        maxy: within(1e9),
    };
    kani::assume(bounds.minx <= bounds.maxx && bounds.miny <= bounds.maxy);
    let (mut x, mut y): (f64, f64) = (kani::any(), kani::any());
    let (before_x, before_y) = (x, y);
    let pass = any_pass();
    let (eps, margin) = (1e-5, 10_000.0);
    let kept = bbox_check(&mut x, &mut y, pass, bounds, eps, margin);
    if kept {
        assert!(x >= bounds.minx - eps && x <= bounds.maxx + eps);
        assert!(y >= bounds.miny - eps && y <= bounds.maxy + eps);
    }
    if pass == Pass::Forward {
        assert!(x.to_bits() == before_x.to_bits() && y.to_bits() == before_y.to_bits());
    }
    kani::cover!(kept && x != before_x);
}

#[kani::proof]
fn a_cell_index_is_never_below_zero() {
    let value: f64 = kani::any();
    let index = trunc_nonneg(value);
    assert!(index <= i32::MAX as usize);
    if (0.0..2_147_483_647.0).contains(&value) {
        assert!(index as f64 <= value && value - (index as f64) < 1.0);
    }
}
