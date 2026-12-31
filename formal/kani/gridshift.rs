use super::*;

fn accepted_extent(domain: Domain) -> Extent {
    let (west, south, east, north) = (kani::any(), kani::any(), kani::any(), kani::any());
    let extent = Extent::try_new(domain, west, south, east, north, finite(), finite());
    kani::assume(extent.is_ok());
    extent.unwrap_or_else(|()| unreachable!())
}

fn node(width: i32, height: i32, extent: Extent, spp: usize, samples: Samples) -> Node {
    Node {
        width,
        height,
        extent,
        bottom_up: kani::any(),
        spp,
        samples,
        scale: Vec::new(),
        offset: Vec::new(),
        nodata: kani::any(),
        meta: BTreeMap::new(),
        grid_name: String::new(),
        parent_name: String::new(),
        children: Vec::new(),
        inherit: None,
        horizontal: Some(HorizSpec {
            lat: 0,
            lon: 1,
            to_radian: 1.0,
            positive_east: kani::any(),
        }),
        vertical: Some(0),
    }
}

fn finite() -> f64 {
    let value: f64 = kani::any();
    kani::assume(value.is_finite());
    value
}

fn positive() -> i32 {
    let value: i32 = kani::any();
    kani::assume(value > 0);
    value
}

fn any_domain() -> Domain {
    if kani::any() {
        Domain::Geographic
    } else {
        Domain::Projected
    }
}

#[kani::proof]
fn an_accepted_extent_is_ordered_and_a_geographic_one_is_bounded() {
    let domain = any_domain();
    let extent = accepted_extent(domain);
    assert!(extent.west < extent.east && extent.south < extent.north);
    assert!(extent.res_x > 1e-10 && extent.res_y > 1e-10);
    assert!((0.0..=1e10).contains(&extent.inv_x) && (0.0..=1e10).contains(&extent.inv_y));
    if domain == Domain::Geographic {
        for angle in [extent.west, extent.east, extent.south, extent.north] {
            assert!(angle.abs() <= 4.0 * PI);
        }
    }
    kani::cover!(extent.geographic);
    kani::cover!(!extent.geographic && extent.east == f64::INFINITY);
}

#[kani::proof]
fn floor_i32_is_the_floor_below_the_largest_index_and_zero_past_it() {
    let value: f64 = kani::any();
    let index = floor_i32(value);
    assert!(index < i32::MAX);
    if value >= f64::from(i32::MIN) && value < f64::from(i32::MAX) {
        assert!(f64::from(index) <= value && value - f64::from(index) <= 1.0);
    } else {
        assert!(index == 0);
    }
}

#[kani::proof]
fn snap_index_leaves_room_for_the_next_node() {
    let index = floor_i32(kani::any());
    let limit = positive();
    let fraction: f64 = kani::any();
    if let Some((at, part)) = snap_index(index, fraction, limit) {
        assert!((-1..limit).contains(&at));
        assert!(at + 1 < limit || limit == 1);
        assert!(at >= 0 || limit == 1);
        assert!(part == 0.0 || part == 1.0 || part.to_bits() == fraction.to_bits());
    }
    kani::cover!(index == -1 && snap_index(index, fraction, limit).is_some());
    kani::cover!(index == limit - 1 && snap_index(index, fraction, limit).is_some());
}

#[kani::proof]
fn a_node_value_is_read_inside_its_samples_or_not_at_all() {
    let (width, height) = (positive(), positive());
    let spp: usize = kani::any();
    let samples: [f32; 4] = kani::any();
    let node = node(
        width,
        height,
        extent_of_the_world(),
        spp,
        Samples::Flat(samples.to_vec()),
    );
    let (x, y, sample) = (kani::any(), kani::any(), kani::any());
    let value = node.value(sample, x, y);
    if x < 0 || y < 0 || x >= width || y >= height || sample >= spp {
        assert!(value.is_none());
    }
    if spp == 1 && width == 2 && height == 2 && (0..2).contains(&x) && (0..2).contains(&y) {
        assert!(sample > 0 || value.is_some());
    }
    kani::cover!(value.is_some());
    kani::cover!(width > 1_000_000 && height > 1_000_000 && y > 1_000_000 && value.is_none());
}

fn extent_of_the_world() -> Extent {
    Extent {
        geographic: true,
        west: -PI,
        south: -PI / 2.0,
        east: PI,
        north: PI / 2.0,
        res_x: 1.0,
        res_y: 1.0,
        inv_x: 1.0,
        inv_y: 1.0,
    }
}

fn cells() -> f64 {
    let value: f64 = kani::any();
    kani::assume(value.abs() < f64::from(i32::MAX));
    value
}

fn unit_node(spp: usize, samples: Vec<f32>) -> Node {
    node(
        positive(),
        positive(),
        extent_of_the_world(),
        spp,
        Samples::Flat(samples),
    )
}

#[kani::proof]
#[kani::solver(cadical)]
fn the_horizontal_interpolation_never_panics_wherever_the_cell_is() {
    let node = unit_node(2, [1.0; 8].to_vec());
    let answer = h_interpolate(&node, cells(), cells());
    kani::cover!(answer.is_some());
    std::mem::forget(node);
}

#[kani::proof]
#[kani::solver(cadical)]
fn the_horizontal_offsets_of_a_finite_point_are_numbers() {
    let extent = accepted_extent(Domain::Geographic);
    let (lon, lat) = (finite(), finite());
    let (east, north) = h_normalize(extent, lon, lat);
    assert!(!east.is_nan() && !north.is_nan());
}

fn between(low: f64, high: f64) -> f64 {
    let value: f64 = kani::any();
    kani::assume(low <= value && value <= high);
    value
}

fn wider_than_any_reader_gives() -> Extent {
    let extent = Extent {
        geographic: kani::any(),
        west: between(-4.0 * PI, 4.0 * PI),
        south: between(-PI - 1e-5, PI + 1e-5),
        east: between(-4.0 * PI, 4.0 * PI),
        north: between(-PI - 1e-5, PI + 1e-5),
        res_x: between(1e-10, 1e10),
        res_y: between(1e-10, 1e10),
        inv_x: between(0.0, 1e10),
        inv_y: between(0.0, 1e10),
    };
    kani::assume(extent.west < extent.east && extent.south < extent.north);
    extent
}

#[kani::proof]
#[kani::solver(cadical)]
fn a_grid_holds_the_points_of_its_box_and_none_north_or_south_of_it() {
    let extent = wider_than_any_reader_gives();
    let (x, y) = (between(-20.0, 20.0), between(-20.0, 20.0));
    let found = point_in(extent, x, y, 0.0);
    if x >= extent.west && x <= extent.east {
        assert!(found == (y >= extent.south && y <= extent.north));
    } else if found {
        assert!(extent.geographic && y >= extent.south && y <= extent.north);
    }
    kani::cover!(found && x < extent.west);
}

#[kani::proof]
fn no_grid_holds_a_point_that_is_not_a_number() {
    let extent = wider_than_any_reader_gives();
    let y: f64 = kani::any();
    kani::assume(!y.is_finite());
    assert!(!point_in(extent, between(-20.0, 20.0), y, 0.0));
}

#[kani::proof]
fn a_point_that_enters_a_grid_step_is_finite_and_a_checked_one_is_on_the_earth() {
    let coord = Coord {
        x: kani::any(),
        y: kani::any(),
        z: kani::any(),
        t: kani::any(),
    };
    kani::assume(coord.x.abs() <= 100.0 || !coord.x.is_finite());
    let prepare = if kani::any() {
        Prepare::Run
    } else {
        Prepare::Skip
    };
    let way = if kani::any() {
        Way::Forward
    } else {
        Way::Inverse
    };
    let answer = enter(prepare, way, coord);
    if let Ok(point) = &answer {
        assert!(point.x.is_finite() && point.y.is_finite() && point.z.is_finite());
        assert!(prepare == Prepare::Skip || point.x.abs() <= PI + 1e-12);
        if prepare == Prepare::Run && matches!(way, Way::Forward) {
            assert!(point.y.abs() <= PI / 2.0 + 1e-12);
        }
    }
    kani::cover!(answer.is_ok() && coord.x > 5.0);
}

#[kani::proof]
#[kani::unwind(9)]
fn a_number_of_a_header_is_read_inside_the_bytes_in_its_order() {
    let bytes: [u8; 9] = kani::any();
    let at: usize = kani::any();
    kani::assume(at <= 1 << 40);
    let wide = at + 8 <= 9;
    let short = at + 4 <= 9;
    assert!(le_f64(&bytes, at).is_ok() == wide && be_f64(&bytes, at).is_ok() == wide);
    assert!(le_f32(&bytes, at).is_ok() == short && be_f32(&bytes, at).is_ok() == short);
    assert!(le_i32(&bytes, at).is_ok() == short && be_i32(&bytes, at).is_ok() == short);
    if at == 1 {
        let raw = [bytes[1], bytes[2], bytes[3], bytes[4]];
        assert!(le_i32(&bytes, at).is_ok_and(|it| it == i32::from_le_bytes(raw)));
        assert!(be_i32(&bytes, at).is_ok_and(|it| it == i32::from_be_bytes(raw)));
    }
}
