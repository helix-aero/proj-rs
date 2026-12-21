//! PROJ 9.9.1 engineering CRS: `test/unit/test_operationfactory.cpp`
//! (`engineeringCRS_to_other_CRS_through_intermediate_context`) and `test/unit/test_c_api.cpp`
//! (`proj_normalize_for_visualization_engineering_crs`). The expected values are copied from the
//! C++ files; the PROJ strings of the grid offsets are those `projinfo` 9.9.1 writes.

use proj_rs::iso19111::{
    AuthorityFactory, CoordinateOperation, CoordinateOperationContext, CoordinateOperationFactory,
    Crs, CrsExtentUse, DatabaseContext, IntermediateCrsUse, ProjLines, SpatialCriterion,
    WktConvention, WktFormatter, WktObject, WktParser,
};
use proj_rs::Proj;

const HEATHROW_TO_OSGB36: &str = "Inverse of OSGB36 / British National Grid to Heathrow Airport Grid (1) + Inverse of British National Grid";
const HEATHROW_TO_OSGB36_PROJ: &str = "+proj=pipeline \
    +step +inv +proj=affine +xoff=-504786.4675 +s11=0.999912071814854 +s12=0.0263656990790156 \
    +yoff=-156728.1037 +s21=-0.0263656990790156 +s22=0.999912071814854 \
    +step +inv +proj=tmerc +lat_0=49 +lon_0=-2 +k=0.9996012717 +x_0=400000 +y_0=-100000 \
    +ellps=airy +step +proj=unitconvert +xy_in=rad +xy_out=deg +step +proj=axisswap +order=2,1";
const CHRISTMAS_TO_GDA94: &str =
    "CIG85 to GDA94 / MGA zone 48 + Inverse of Map Grid of Australia zone 48";
const TOMBAK_TO_NAKHL_E_GHANEM: &str =
    "Tombak LNG Plant Grid to Nakhl-e Ghanem / UTM zone 39N (1) + Inverse of UTM zone 39N";
const ASTRA_MINAS_TO_CAMPO_INCHAUSPE: &str =
    "Astra Minas to Campo Inchauspe / Argentina 2 (1) + Inverse of Argentina zone 2";

fn context(db: &DatabaseContext) -> CoordinateOperationContext {
    let mut context = CoordinateOperationContext::create(db, "EPSG");
    context.set_spatial_criterion(SpatialCriterion::PartialIntersection);
    context
}

fn crs(db: &DatabaseContext, code: &str) -> Crs {
    AuthorityFactory::create(db, "EPSG")
        .create_coordinate_reference_system(code)
        .expect(code)
}

fn operations(
    db: &DatabaseContext,
    context: &CoordinateOperationContext,
    source: &str,
    target: &str,
) -> Vec<CoordinateOperation> {
    CoordinateOperationFactory::create()
        .create_operations(&crs(db, source), &crs(db, target), context)
        .expect("operations")
}

fn best_name(
    db: &DatabaseContext,
    context: &CoordinateOperationContext,
    source: &str,
    target: &str,
) -> String {
    operations(db, context, source, target)
        .first()
        .map(|operation| operation.name().to_owned())
        .unwrap_or_default()
}

fn single(
    db: &DatabaseContext,
    context: &CoordinateOperationContext,
    source: &str,
    target: &str,
) -> CoordinateOperation {
    let mut found = operations(db, context, source, target);
    assert_eq!(found.len(), 1, "{source} to {target}");
    found.remove(0)
}

fn proj_string(operation: &CoordinateOperation) -> String {
    match operation {
        CoordinateOperation::Conversion(conversion) => conversion.export_to_proj_string(),
        CoordinateOperation::Transformation(transformation) => {
            transformation.export_to_proj_string(ProjLines::Single)
        }
        CoordinateOperation::Concatenated(concatenated) => {
            concatenated.export_to_proj_string(ProjLines::Single)
        }
    }
    .expect("PROJ string")
}

#[test]
fn heathrow_grid_goes_through_british_national_grid() {
    let db = DatabaseContext::create().expect("database");
    let context = context(&db);
    let forward = single(&db, &context, "11378", "4277");
    assert_eq!(forward.name(), HEATHROW_TO_OSGB36);
    assert!(!forward.has_ballpark_transformation());
    assert_eq!(proj_string(&forward), HEATHROW_TO_OSGB36_PROJ);

    let backward = single(&db, &context, "4277", "11378");
    assert_eq!(
        backward.name(),
        "British National Grid + OSGB36 / British National Grid to Heathrow Airport Grid (1)"
    );
    assert_eq!(proj_string(&backward.inverse()), HEATHROW_TO_OSGB36_PROJ);

    for (target, rest) in [
        ("4326", ""),
        ("4979", ""),
        (
            "4978",
            " + Conversion from WGS 84 (geog2D) to WGS 84 (geocentric)",
        ),
        ("32630", " + UTM zone 30N"),
    ] {
        assert_eq!(
            best_name(&db, &context, "11378", target),
            format!("{HEATHROW_TO_OSGB36} + OSGB36 to WGS 84 (6){rest}")
        );
    }
}

#[test]
fn other_site_grids_go_through_their_registered_crs() {
    let db = DatabaseContext::create().expect("database");
    let context = context(&db);
    for (source, target, first, rest) in [
        (
            "6715",
            "4939",
            CHRISTMAS_TO_GDA94,
            "Null geographic offset from GDA94 (geog2D) to GDA94 (geog3D)",
        ),
        (
            "6715",
            "32748",
            CHRISTMAS_TO_GDA94,
            "GDA94 to WGS 84 (1) + UTM zone 48S",
        ),
        (
            "6715",
            "7848",
            CHRISTMAS_TO_GDA94,
            "GDA94 to GDA2020 (1) + Map Grid of Australia zone 48",
        ),
        (
            "5817",
            "32639",
            TOMBAK_TO_NAKHL_E_GHANEM,
            "Nakhl-e Ghanem to WGS 84 (6) + UTM zone 39N",
        ),
    ] {
        assert_eq!(
            best_name(&db, &context, source, target),
            format!("{first} + {rest}")
        );
    }
    let tombak = single(&db, &context, "5817", "4693");
    assert_eq!(tombak.name(), TOMBAK_TO_NAKHL_E_GHANEM);
    assert_eq!(
        proj_string(&tombak),
        "+proj=pipeline +step +proj=affine +xoff=611267.2865 +s11=0.706946150001807 \
         +s12=-0.706946150001807 +yoff=3046565.8255 +s21=0.706946150001807 \
         +s22=0.706946150001807 +step +inv +proj=utm +zone=39 +ellps=WGS84 \
         +step +proj=unitconvert +xy_in=rad +xy_out=deg +step +proj=axisswap +order=2,1"
    );
    let astra = single(&db, &context, "5800", "4221");
    assert_eq!(astra.name(), ASTRA_MINAS_TO_CAMPO_INCHAUSPE);
    assert_eq!(
        proj_string(&astra),
        "+proj=pipeline +step +proj=affine +xoff=2610200.48 +s11=0.0190520248964033 \
         +s12=-0.999818493701405 +yoff=4905282.73 +s21=0.999818493701405 \
         +s22=0.0190520248964033 +step +proj=axisswap +order=2,1 \
         +step +inv +proj=tmerc +lat_0=-90 +lon_0=-69 +k=1 +x_0=2500000 +y_0=0 +ellps=intl \
         +step +proj=unitconvert +xy_in=rad +xy_out=deg +step +proj=axisswap +order=2,1"
    );
    assert_eq!(
        single(&db, &context, "5800", "22192").name(),
        "Astra Minas to Campo Inchauspe / Argentina 2 (1)"
    );
}

#[test]
fn a_target_away_from_the_grid_needs_the_crs_extents_ignored() {
    let db = DatabaseContext::create().expect("database");
    let mut context = context(&db);
    let heathrow = format!("{HEATHROW_TO_OSGB36} + OSGB36 to WGS 84 (6) + UTM zone 31N");
    let christmas = format!("{CHRISTMAS_TO_GDA94} + Map Grid of Australia zone 49");
    let geocentric = format!("{CHRISTMAS_TO_GDA94} + Conversion from GDA94 to GDA94 (geocentric)");
    let tombak =
        format!("{TOMBAK_TO_NAKHL_E_GHANEM} + Nakhl-e Ghanem to WGS 84 (6) + UTM zone 40N");
    let astra = format!("{ASTRA_MINAS_TO_CAMPO_INCHAUSPE} + Argentina zone 3");
    let pairs = [
        ("11378", "32631", heathrow),
        ("6715", "28349", christmas),
        ("6715", "4348", geocentric),
        ("5817", "32640", tombak),
        ("5800", "22193", astra),
    ];
    for (source, target, _) in &pairs {
        assert!(
            operations(&db, &context, source, target).is_empty(),
            "{source} to {target}"
        );
    }
    context.set_crs_extent_use(CrsExtentUse::Ignore);
    for (source, target, name) in &pairs {
        assert_eq!(&best_name(&db, &context, source, target), name);
    }
    assert_eq!(
        proj_string(&single(&db, &context, "6715", "28349")),
        "+proj=pipeline +step +proj=affine +xoff=550015 +yoff=8780001 \
         +step +inv +proj=utm +zone=48 +south +ellps=GRS80 \
         +step +proj=utm +zone=49 +south +ellps=GRS80"
    );
}

#[test]
fn no_operation_without_a_registered_one_or_without_intermediate() {
    let db = DatabaseContext::create().expect("database");
    let mut context = context(&db);
    assert!(operations(&db, &context, "5801", "4326").is_empty());
    context.set_intermediate_crs_use(IntermediateCrsUse::Never);
    assert!(operations(&db, &context, "11378", "4277").is_empty());
}

fn grid_offsets(db: &DatabaseContext, source: &str, target: &str) -> CoordinateOperation {
    let wkt = |code: &str| {
        crs(db, code)
            .export_to_wkt(&mut WktFormatter::create(WktConvention::Wkt2_2019))
            .expect("WKT")
    };
    let text = format!(
        r#"COORDINATEOPERATION["test",SOURCECRS[{}],TARGETCRS[{}],
        METHOD["Cartesian Grid Offsets",ID["EPSG",9656]],
        PARAMETER["Easting offset",478000,LENGTHUNIT["metre",1],ID["EPSG",8728]],
        PARAMETER["Northing offset",1078000,LENGTHUNIT["metre",1],ID["EPSG",8729]]]"#,
        wkt(source),
        wkt(target)
    );
    match WktParser::new().create_from_wkt(&text).expect("operation") {
        WktObject::Transformation(operation) => CoordinateOperation::Transformation(operation),
        _ => panic!("not an operation"),
    }
}

#[test]
fn grid_offsets_follow_the_axis_order_of_the_engineering_crs() {
    let db = DatabaseContext::create().expect("database");
    let shift = "+step +proj=affine +xoff=478000 +yoff=1078000";
    for (source, order) in [("5803", "2,1"), ("5800", "-2,1")] {
        assert_eq!(
            proj_string(&grid_offsets(&db, source, "24820")),
            format!("+proj=pipeline +step +proj=axisswap +order={order} {shift}")
        );
    }
    let normalized = grid_offsets(&db, "5803", "24820")
        .normalize_for_visualization()
        .expect("normalized");
    assert_eq!(
        proj_string(&normalized),
        "+proj=affine +xoff=478000 +yoff=1078000"
    );
}

#[test]
fn a_north_east_engineering_crs_is_normalized() {
    let db = DatabaseContext::create().expect("database");
    for (code, normalized) in [("5803", ["east", "north"]), ("5800", ["north", "west"])] {
        let Crs::Engineering(crs) = crs(&db, code).normalize_for_visualization() else {
            panic!("not an engineering CRS");
        };
        let axes = crs.coordinate_system().axes();
        assert_eq!(
            axes.iter().map(|axis| axis.direction()).collect::<Vec<_>>(),
            normalized
        );
    }
}

/// The values are those of `cs2cs` 9.9.1.
#[test]
fn a_pair_with_a_site_grid_transforms_as_cs2cs() {
    let pair = Proj::new_known_crs("EPSG:11378", "EPSG:4326", None).expect("pair");
    let (longitude, latitude): (f64, f64) = pair.convert((1000.0, 2000.0)).expect("forward");
    assert!((longitude - -0.544_048_668_3).abs() < 1e-10, "{longitude}");
    assert!((latitude - 51.437_592_945_7).abs() < 1e-10, "{latitude}");
    let back = Proj::new_known_crs("EPSG:4326", "EPSG:11378", None).expect("reversed pair");
    let site: (f64, f64) = back
        .convert((-0.544_048_668_3, 51.437_592_945_7))
        .expect("back");
    let off = (site.0 - 1_000.000_850_319).hypot(site.1 - 1_999.999_477_315);
    assert!(off < 1e-6, "{site:?}");
}
