//! PROJ 9.9.0 `test/unit/test_operation.cpp`: `TEST(operation, normalizeForVisualization)`.
//!
//! The blocks follow the C++ test in order, all six. Expected PROJ strings and the WKT2_2019 round
//! trip are copied from that test. The CRS-level cases (compound, bound) are below it.

use proj_rs::iso19111::{
    AlternativeGridNames, AuthorityFactory, BoundCRS, CompoundCRS, CoordinateMetadata,
    CoordinateOperation, CoordinateOperationContext, CoordinateOperationFactory, Crs,
    DatabaseContext, ProjLines, SpatialCriterion, WktConvention, WktFormatter, WktObject,
    WktParser,
};

/// `PROJStringFormatter::create()` of an operation, as one line.
fn proj_string(db: &DatabaseContext, operation: &CoordinateOperation) -> String {
    operation
        .export_to_proj_string_with_database(db, ProjLines::Single)
        .expect("PROJ")
}

/// `CoordinateOperationFactory::create()->createOperation(source, target)`, which must exist.
fn operation_between(source: &Crs, target: &Crs) -> CoordinateOperation {
    CoordinateOperationFactory::create()
        .create_operation(source, target)
        .expect("operation")
        .expect("an operation")
}

/// `checkThroughWKTRoundtrip`: the operation written in WKT2_2019 and read back is equivalent,
/// and has the same PROJ string.
fn check_through_wkt_round_trip(db: &DatabaseContext, operation: &CoordinateOperation) {
    let wkt = operation
        .export_to_wkt(&mut WktFormatter::create(WktConvention::Wkt2_2019))
        .expect("WKT2_2019");
    let read = match WktParser::new().create_from_wkt(&wkt).expect("WKT") {
        WktObject::Concatenated(read) => CoordinateOperation::Concatenated(read),
        WktObject::Transformation(read) => CoordinateOperation::Transformation(read),
        WktObject::Conversion(read) => CoordinateOperation::Conversion(read),
        other => panic!("expected an operation: {other:?}"),
    };
    assert!(operation.is_equivalent_to(&read));
    assert_eq!(proj_string(db, &read), proj_string(db, operation));
}

/// `TEST(operation, normalizeForVisualization)`, without its compound source block.
#[test]
fn operation_normalize_for_visualization() {
    let db = DatabaseContext::create().expect("proj.db");
    let factory = AuthorityFactory::create(&db, "EPSG");

    // Source(geographic) must be inverted
    {
        let src = factory
            .create_coordinate_reference_system("4326")
            .expect("EPSG:4326");
        let dst = factory
            .create_coordinate_reference_system("32631")
            .expect("EPSG:32631");
        let op = operation_between(&src, &dst);
        let normalized = op.normalize_for_visualization().expect("normalized");
        assert!(!normalized.is_equivalent_to(&op));
        assert_eq!(
            proj_string(&db, &normalized),
            "+proj=pipeline +step +proj=unitconvert +xy_in=deg +xy_out=rad \
             +step +proj=utm +zone=31 +ellps=WGS84"
        );
        check_through_wkt_round_trip(&db, &normalized);
    }

    // Target(geographic) must be inverted
    {
        let src = factory
            .create_coordinate_reference_system("32631")
            .expect("EPSG:32631");
        let dst = factory
            .create_coordinate_reference_system("4326")
            .expect("EPSG:4326");
        let op = operation_between(&src, &dst);
        let normalized = op.normalize_for_visualization().expect("normalized");
        assert!(!normalized.is_equivalent_to(&op));
        assert_eq!(
            proj_string(&db, &normalized),
            "+proj=pipeline +step +inv +proj=utm +zone=31 +ellps=WGS84 \
             +step +proj=unitconvert +xy_in=rad +xy_out=deg"
        );
        check_through_wkt_round_trip(&db, &normalized);
    }

    // Source(geographic) and target(projected) must be inverted
    {
        let src = factory
            .create_coordinate_reference_system("4326")
            .expect("EPSG:4326");
        let dst = factory
            .create_coordinate_reference_system("3040")
            .expect("EPSG:3040");
        let op = operation_between(&src, &dst);
        let normalized = op.normalize_for_visualization().expect("normalized");
        assert!(!normalized.is_equivalent_to(&op));
        assert_eq!(
            proj_string(&db, &normalized),
            "+proj=pipeline +step +proj=unitconvert +xy_in=deg +xy_out=rad \
             +step +proj=utm +zone=28 +ellps=GRS80"
        );
        check_through_wkt_round_trip(&db, &normalized);
    }

    // No inversion
    {
        let src = factory
            .create_coordinate_reference_system("32631")
            .expect("EPSG:32631");
        let dst = factory
            .create_coordinate_reference_system("32632")
            .expect("EPSG:32632");
        let op = operation_between(&src, &dst);
        let normalized = op.normalize_for_visualization().expect("normalized");
        assert!(normalized.is_equivalent_to(&op));
    }

    // Test normalizeForVisualization on a concatenated operation with
    // non-overlapping sub-operation extents (EPSG:8047 = ED50 -> ED87 -> WGS84)
    {
        let op = factory
            .create_coordinate_operation("8047", AlternativeGridNames::Official)
            .expect("EPSG:8047");
        assert!(matches!(op, CoordinateOperation::Concatenated(_)));
        let normalized = op.normalize_for_visualization().expect("normalized");
        assert!(!normalized.is_equivalent_to(&op));
        assert!(!proj_string(&db, &normalized).is_empty());
        assert_eq!(normalized.accuracy(), op.accuracy());
        assert_eq!(normalized.remarks(), op.remarks());
        assert_eq!(
            normalized.name(),
            format!(
                "{} (with axis order normalized for visualization)",
                op.name()
            )
        );
        assert_eq!(normalized.domains().len(), 1);
    }

    // Source(compoundCRS) and target(geographic 3D) must be inverted: EPSG:4326 with the EGM2008
    // height EPSG:3855, the first of the operations to WGS 84 3D (`list[1]`).
    {
        let mut context = CoordinateOperationContext::create(&db, "EPSG");
        context.set_alternative_grid_names(AlternativeGridNames::Official);
        let src = Crs::Compound(
            CompoundCRS::create(
                "",
                vec![
                    factory
                        .create_coordinate_reference_system("4326")
                        .expect("EPSG:4326"),
                    // EGM2008 height
                    factory
                        .create_coordinate_reference_system("3855")
                        .expect("EPSG:3855"),
                ],
            )
            .expect("compound"),
        );
        let dst = factory
            .create_coordinate_reference_system("4979")
            .expect("EPSG:4979");
        let list = CoordinateOperationFactory::create()
            .create_operations(&src, &dst, &context)
            .expect("operations");
        assert!(list.len() >= 3);
        let op = &list[1];
        let normalized = op.normalize_for_visualization().expect("normalized");
        assert!(!normalized.is_equivalent_to(op));
        assert_eq!(
            proj_string(&db, &normalized),
            "+proj=pipeline \
             +step +proj=unitconvert +xy_in=deg +xy_out=rad \
             +step +proj=vgridshift +grids=us_nga_egm08_25.tif +multiplier=1 \
             +step +proj=unitconvert +xy_in=rad +xy_out=deg"
        );
    }

    // Source(boundCRS) and target(geographic) must be inverted: NAD83 bound to WGS 84 with a
    // position vector transformation (`createFromTOWGS84`).
    {
        let base = factory
            .create_coordinate_reference_system("4269")
            .expect("EPSG:4269");
        let src = Crs::Bound(
            BoundCRS::from_towgs84(base, &[1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0]).expect("bound"),
        );
        let dst = factory
            .create_coordinate_reference_system("4326")
            .expect("EPSG:4326");
        let op = operation_between(&src, &dst);
        let normalized = op.normalize_for_visualization().expect("normalized");
        assert!(!normalized.is_equivalent_to(&op));
        assert_eq!(
            proj_string(&db, &normalized),
            "+proj=pipeline \
             +step +proj=unitconvert +xy_in=deg +xy_out=rad \
             +step +proj=push +v_3 \
             +step +proj=cart +ellps=GRS80 \
             +step +proj=helmert +x=1 +y=2 +z=3 +rx=4 +ry=5 +rz=6 +s=7 \
             +convention=position_vector \
             +step +inv +proj=cart +ellps=WGS84 \
             +step +proj=pop +v_3 \
             +step +proj=unitconvert +xy_in=rad +xy_out=deg"
        );
    }
}

/// `CRS::normalizeForVisualization` on a compound CRS reverses its first component and keeps the
/// others (crs.cpp 1129-1140, 1015-1125). `projinfo "EPSG:4326+3855" --normalize-axis-order
/// -o WKT2:2019` (PROJ 9.9.0) names the result `WGS 84 (with axis order normalized for
/// visualization) + EGM2008 height`.
#[test]
fn crs_normalize_for_visualization_compound() {
    let db = DatabaseContext::create().expect("proj.db");
    let factory = AuthorityFactory::create(&db, "EPSG");
    let compound = |first: &str| {
        Crs::Compound(
            CompoundCRS::create(
                "",
                vec![
                    factory
                        .create_coordinate_reference_system(first)
                        .expect("first"),
                    factory
                        .create_coordinate_reference_system("3855")
                        .expect("EPSG:3855"),
                ],
            )
            .expect("compound"),
        )
    };

    let normalized = compound("4326").normalize_for_visualization();
    assert_eq!(
        normalized.name(),
        "WGS 84 (with axis order normalized for visualization) + EGM2008 height"
    );
    let Crs::Compound(normalized) = normalized else {
        panic!("a compound CRS stays compound");
    };
    let components = normalized.components();
    assert_eq!(
        components[0].name(),
        "WGS 84 (with axis order normalized for visualization)"
    );
    assert_eq!(components[1].name(), "EGM2008 height");

    let projected = compound("32631");
    assert_eq!(
        projected.normalize_for_visualization().name(),
        projected.name()
    );
}

/// `CRS::normalizeForVisualization` on a bound CRS normalizes its base and keeps the hub and the
/// transformation (crs.cpp 1162-1168). `projinfo` on the same bound CRS, with
/// `--normalize-axis-order -o WKT2:2019`, names the base `NAD83 (with axis order normalized for
/// visualization)` (PROJ 9.9.0).
#[test]
fn crs_normalize_for_visualization_bound() {
    let db = DatabaseContext::create().expect("proj.db");
    let factory = AuthorityFactory::create(&db, "EPSG");
    let base = factory
        .create_coordinate_reference_system("4269")
        .expect("EPSG:4269");
    let bound = Crs::Bound(
        BoundCRS::from_towgs84(base, &[1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0]).expect("bound"),
    );
    let normalized = bound.normalize_for_visualization();
    let Crs::Bound(normalized) = normalized else {
        panic!("a bound CRS stays bound");
    };
    assert_eq!(
        normalized.source_crs().name(),
        "NAD83 (with axis order normalized for visualization)"
    );
}

fn first_operation(
    source: &Crs,
    target: &Crs,
    context: &CoordinateOperationContext,
) -> CoordinateOperation {
    CoordinateOperationFactory::create()
        .create_operations(source, target, context)
        .expect("operations")
        .swap_remove(0)
}

/// `TEST(operation, normalizeForVisualization)` of PROJ 9.9.1, geographic 3D to vertical and back:
/// a vertical CRS has no horizontal axes, so its horizontal coordinates follow the other CRS.
#[test]
fn a_vertical_end_follows_the_axes_of_the_other_end() {
    let db = DatabaseContext::create().expect("proj.db");
    let factory = AuthorityFactory::create(&db, "EPSG");
    let crs = |code: &str| {
        factory
            .create_coordinate_reference_system(code)
            .expect(code)
    };
    let context = CoordinateOperationContext::create(&db, "EPSG");
    let swap = "+proj=axisswap +order=2,1";
    // ETRS89 (geographic 3D) and NN54 height.
    for (source, target) in [("4937", "5776"), ("5776", "4937")] {
        let operation = first_operation(&crs(source), &crs(target), &context);
        assert!(proj_string(&db, &operation).contains(swap));
        let normalized = operation.normalize_for_visualization().expect("normalized");
        assert!(!normalized.is_equivalent_to(&operation));
        let text = proj_string(&db, &normalized);
        assert!(!text.contains(swap), "{text}");
        assert!(text.contains("+proj=vgridshift"), "{text}");
    }
}

/// `TEST(operation, createOperation_coordinate_metadata_normalizeForVisualization)` of PROJ 9.9.1:
/// the normalized operation keeps the source epoch, ITRF2014 at 2025 to GDA2020.
#[test]
fn normalization_keeps_the_coordinate_epoch() {
    let db = DatabaseContext::create().expect("proj.db");
    let factory = AuthorityFactory::create(&db, "EPSG");
    let crs = |code: &str| {
        factory
            .create_coordinate_reference_system(code)
            .expect(code)
    };
    let source = CoordinateMetadata::create(&crs("9000"), 2025.0, &db).expect("ITRF2014@2025");
    let mut context = CoordinateOperationContext::create(&db, "");
    context.set_spatial_criterion(SpatialCriterion::PartialIntersection);
    let list = CoordinateOperationFactory::create()
        .create_operations_from_metadata(&source, &crs("7844"), &context)
        .expect("operations");
    let normalized = list[0].normalize_for_visualization().expect("normalized");
    assert_eq!(
        proj_string(&db, &normalized),
        "+proj=pipeline \
         +step +proj=set +v_4=2025 \
         +step +proj=unitconvert +xy_in=deg +xy_out=rad \
         +step +proj=cart +ellps=GRS80 \
         +step +proj=helmert +x=0 +y=0 +z=0 +rx=0 +ry=0 +rz=0 +s=0 \
         +dx=0 +dy=0 +dz=0 +drx=0.00150379 +dry=0.00118346 \
         +drz=0.00120716 +ds=0 +t_epoch=2020 +convention=coordinate_frame \
         +step +inv +proj=cart +ellps=GRS80 \
         +step +proj=unitconvert +xy_in=rad +xy_out=deg \
         +step +proj=set +v_4=2025"
    );
}
