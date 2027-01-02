//! Named CRS used by [`crate::Proj::new_known_crs`].
//!
//! EPSG codes are read from the embedded PROJ 9.9.1 `proj.db`. Axis order on
//! the public boundary is longitude, latitude and easting, northing. A
//! conversion or datum step is built only when every operation is one this
//! crate already accepts. A grid is applied when its file is on the search
//! path. A missing grid, a deformation model, or any other method returns
//! [`ProjCreateError`] and no coordinate. [`epsg_pipeline`] is the EPSG-axis
//! form of that rule.

use rusqlite::{params, Connection, OptionalExtension, Row};

use crate::engine::{CreateError, Operation};
use crate::iso19111::{select_alternatives, BestOperation, BestPolicy, CandidateFilter, Selection};
use crate::proj::ProjCreateError;
use crate::projdb::{with_db, DbFail};

/// Checks that `text` names one CRS the facade builds: an `EPSG:` code, or a PROJ string that
/// describes one CRS. `Proj::new` of a single CRS keeps the text, not a CRS object: a single CRS
/// has no operation for a definition to report, and a pair is built from its names.
///
/// # Errors
///
/// [`ProjCreateError`] when the code is absent, needs a method this crate does not build, or the
/// PROJ string does not build.
pub(crate) fn check_crs(text: &str) -> Result<(), ProjCreateError> {
    let text = text.trim();
    if let Some(code) = authority_code(text) {
        return check_epsg(code);
    }
    if text.contains("proj=") {
        return check_proj(text);
    }
    Err(ProjCreateError::ProjError(format!("unknown CRS `{text}`")))
}

/// Checks a geographic or projected CRS described by WKT or PROJJSON.
///
/// # Errors
///
/// [`ProjCreateError`] when the text is not one of those CRS kinds, or the conversion method is
/// not built.
pub(crate) fn check_well_known(text: &str) -> Result<(), ProjCreateError> {
    if crate::crs_text::is_derived_projected(text) {
        return check_derived_projected(text);
    }
    let definition = crate::crs_text::to_proj(text).map_err(ProjCreateError::ProjError)?;
    check_proj(&definition)
}

/// Accepts a CRS text that the full reader of ISO 19111 reads, though the PROJ-string translation
/// of [`check_well_known`] does not cover it (a compound CRS with a bound vertical CRS, an Equal
/// Earth or spherical method, say), as PROJ's `proj_create` does. Such a CRS is only used to pick
/// operations, which read the text again.
pub(crate) fn check_readable(text: &str) -> Result<(), ProjCreateError> {
    user_crs(text).map(|_| ())
}

/// Checks a derived projected CRS given as WKT: its pipeline must build, see
/// [`derived_projected_pipeline`].
fn check_derived_projected(text: &str) -> Result<(), ProjCreateError> {
    let crs = user_crs(text)?;
    let crate::iso19111::Crs::DerivedProjected(derived) = &crs else {
        return Err(ProjCreateError::ProjError(format!(
            "{text} is not a derived projected CRS"
        )));
    };
    let (definition, _) = derived_projected_pipeline(derived)?;
    Operation::create_projection(&definition).map_err(create_error)?;
    Ok(())
}

/// The CRS that `text` reads as, from the embedded database.
fn user_crs(text: &str) -> Result<crate::iso19111::Crs, ProjCreateError> {
    let db = crate::DatabaseContext::create()
        .map_err(|error| ProjCreateError::ProjError(error.to_string()))?;
    crate::create_from_user_input(text, &db)
        .map_err(|error| ProjCreateError::ProjError(error.to_string()))
}

/// The PROJ pipeline that `proj_factors` builds for a derived projected CRS (`factors.cpp`,
/// the derived branch): the base projection, then the deriving affine. The base ellipsoid
/// goes in the pipeline header, as `a` and `e²` of the pipeline are read from it. The output
/// is in the axis unit of the derived CRS, whose metres per unit are returned with it.
pub(crate) fn derived_projected_pipeline(
    derived: &crate::iso19111::DerivedProjectedCRS,
) -> Result<(String, f64), ProjCreateError> {
    let base = crate::iso19111::Crs::Projected(derived.base_crs().clone())
        .export_to_proj_string()
        .map_err(|error| ProjCreateError::ProjError(error.to_string()))?;
    let base: Vec<&str> = base
        .split_whitespace()
        .filter(|token| !matches!(*token, "+no_defs" | "+type=crs"))
        .collect();
    let ellipsoid: Vec<&str> = base
        .iter()
        .copied()
        .filter(|token| is_ellipsoid_key(token.trim_start_matches('+')))
        .collect();
    let affine = derived
        .deriving_conversion()
        .export_to_proj_string()
        .map_err(|error| ProjCreateError::ProjError(error.to_string()))?;
    let unit = derived
        .coordinate_system()
        .axes()
        .first()
        .ok_or_else(|| ProjCreateError::ProjError("a derived CRS has no axis".to_owned()))?
        .unit()
        .conversion_to_si();
    let definition = format!(
        "+proj=pipeline {} +step {} +step {affine}",
        ellipsoid.join(" "),
        base.join(" ")
    );
    Ok((definition, unit))
}

fn authority_code(text: &str) -> Option<u32> {
    let (authority, code) = text.split_once(':')?;
    if !authority.eq_ignore_ascii_case("EPSG") {
        return None;
    }
    code.parse().ok()
}

fn check_epsg(code: u32) -> Result<(), ProjCreateError> {
    let loaded = match with_db(|connection| load_crs(connection, code)) {
        Ok(loaded) => loaded,
        Err(error) => {
            return if has_horizontal_component(code) {
                Ok(())
            } else {
                Err(db_fail(error))
            };
        }
    };
    let op = Operation::create(&loaded.definition).map_err(create_error)?;
    match loaded.kind {
        LoadedKind::Geographic | LoadedKind::Geocentric => Ok(()),
        LoadedKind::Projected if op.angular_input(false) && !op.angular_output(false) => Ok(()),
        LoadedKind::Projected => Err(ProjCreateError::ProjError(format!(
            "EPSG:{code} is not a projected CRS"
        ))),
    }
}

/// A compound CRS, such as `EPSG:5972`, is accepted when its first component, the horizontal
/// CRS that `proj_factors` reads, is a geographic or projected CRS.
fn has_horizontal_component(code: u32) -> bool {
    let Ok(db) = crate::DatabaseContext::create() else {
        return false;
    };
    matches!(
        crate::create_from_user_input(&format!("EPSG:{code}"), &db),
        Ok(crate::iso19111::Crs::Compound(compound))
            if matches!(
                compound.components().first(),
                Some(crate::iso19111::Crs::Projected(_) | crate::iso19111::Crs::Geographic(_))
            )
    )
}

fn check_proj(definition: &str) -> Result<(), ProjCreateError> {
    if definition.contains("proj=pipeline") {
        return Err(ProjCreateError::ProjError(
            "a pipeline is not a CRS".to_owned(),
        ));
    }
    if is_topocentric_crs(definition) {
        return check_topocentric(definition);
    }
    let op = Operation::create(definition).map_err(create_error)?;
    let is_crs = definition.contains("proj=cart")
        || definition.contains("proj=geocent")
        || definition.contains("proj=longlat")
        || definition.contains("proj=latlong")
        || definition.contains("proj=latlon")
        || definition.contains("proj=lonlat")
        || (op.angular_input(false) && !op.angular_output(false));
    if is_crs {
        Ok(())
    } else {
        Err(ProjCreateError::ProjError(format!(
            "`{definition}` is not a geographic, projected, or geocentric CRS"
        )))
    }
}

fn is_topocentric_crs(definition: &str) -> bool {
    let tokens: Vec<&str> = definition
        .split_whitespace()
        .map(|token| token.trim_start_matches('+'))
        .collect();
    tokens.contains(&"proj=topocentric") && tokens.contains(&"type=crs")
}

/// A topocentric CRS is three-dimensional. Its operation runs the geocentric
/// step first and the topocentric step second, so the forward direction goes
/// from geodetic to east, north, up, as PROJ's `buildProjectedCRS` does with a
/// geocentric base. The ellipsoid is set on the pipeline header, which every
/// step inherits; the origin stays on the topocentric step alone.
fn check_topocentric(definition: &str) -> Result<(), ProjCreateError> {
    let (ellipsoid, origin): (Vec<&str>, Vec<&str>) = definition
        .split_whitespace()
        .filter(|token| {
            let bare = token.trim_start_matches('+');
            !bare.starts_with("proj=") && bare != "type=crs"
        })
        .partition(|token| is_ellipsoid_key(token.trim_start_matches('+')));
    let pipeline = format!(
        "+proj=pipeline {} +step +proj=cart +step +proj=topocentric {}",
        ellipsoid.join(" "),
        origin.join(" ")
    );
    Operation::create(&pipeline).map_err(create_error)?;
    Ok(())
}

fn is_ellipsoid_key(bare: &str) -> bool {
    let key = bare.split('=').next().unwrap_or_default();
    matches!(
        key,
        "ellps" | "datum" | "a" | "b" | "rf" | "f" | "es" | "e" | "R"
    )
}

fn create_error(error: CreateError) -> ProjCreateError {
    ProjCreateError::ProjError(error.to_string())
}

fn db_fail(error: DbFail) -> ProjCreateError {
    let message = match error {
        DbFail::Open(message) => message,
        DbFail::Sql(error) => error.to_string(),
    };
    ProjCreateError::ProjError(message)
}

struct Loaded {
    kind: LoadedKind,
    definition: String,
}

enum LoadedKind {
    Geographic,
    Geocentric,
    Projected,
}

struct Earth {
    a: f64,
    rf: Option<f64>,
    b: Option<f64>,
}

fn load_crs(connection: &Connection, code: u32) -> Result<Loaded, rusqlite::Error> {
    let kind_name: Option<(String, String)> = connection
        .query_row(
            "SELECT table_name, type FROM crs_view WHERE auth_name = 'EPSG' AND code = ?1",
            params![i64::from(code)],
            |row| Ok((column_text(row, 0)?, column_text(row, 1)?)),
        )
        .optional()?;
    let Some((table, crs_type)) = kind_name else {
        return Err(missing(code));
    };
    match table.as_str() {
        "geodetic_crs" => load_geodetic(connection, code, &crs_type),
        "projected_crs" => load_projected(connection, code),
        _ => Err(unsupported(format!(
            "EPSG:{code} ({crs_type}) is not built"
        ))),
    }
}

fn missing(code: u32) -> rusqlite::Error {
    rusqlite::Error::ToSqlConversionFailure(Box::new(std::io::Error::new(
        std::io::ErrorKind::NotFound,
        format!("EPSG:{code} is not a CRS in proj.db"),
    )))
}

fn unsupported(message: String) -> rusqlite::Error {
    rusqlite::Error::ToSqlConversionFailure(Box::new(std::io::Error::other(message)))
}

fn load_geodetic(
    connection: &Connection,
    code: u32,
    crs_type: &str,
) -> Result<Loaded, rusqlite::Error> {
    let proj = match crs_type {
        "geographic 2D" | "geographic 3D" => "longlat",
        "geocentric" => "cart",
        _ => {
            return Err(unsupported(format!(
                "EPSG:{code} ({crs_type}) is not built"
            )))
        }
    };
    let kind = if proj == "cart" {
        LoadedKind::Geocentric
    } else {
        LoadedKind::Geographic
    };
    let earth = earth_of(connection, code)?;
    Ok(Loaded {
        definition: format!("+proj={proj} {} +no_defs", ellipsoid_clause(&earth)),
        kind,
    })
}

fn load_projected(connection: &Connection, code: u32) -> Result<Loaded, rusqlite::Error> {
    let row = connection
        .query_row(
            "SELECT geodetic_crs_code, conversion_code, text_definition
             FROM projected_crs WHERE auth_name = 'EPSG' AND code = ?1",
            params![i64::from(code)],
            |row| {
                Ok((
                    column_text(row, 0)?,
                    column_text_opt(row, 1)?,
                    column_text_opt(row, 2)?,
                ))
            },
        )
        .optional()?;
    let Some((base_code, conversion, text)) = row else {
        return Err(missing(code));
    };
    if let Some(text) = text.filter(|item| !item.is_empty()) {
        if !text.contains("proj=") {
            return Err(unsupported(format!(
                "EPSG:{code} text definition is not a PROJ string"
            )));
        }
        let base = base_code.parse::<i64>().ok();
        let Some(base) = base else {
            return Err(unsupported(format!("EPSG:{code} has no base geodetic CRS")));
        };
        earth_of(connection, u32_code(base)?)?;
        return Ok(Loaded {
            kind: LoadedKind::Projected,
            definition: with_linear_unit(connection, code, text)?,
        });
    }
    let Some(conversion) = conversion else {
        return Err(unsupported(format!("EPSG:{code} has no conversion")));
    };
    let base = base_code
        .parse::<i64>()
        .map_err(|_| unsupported(format!("EPSG:{code} base CRS `{base_code}` is not numeric")))?;
    let earth = earth_of(connection, u32_code(base)?)?;
    let definition = conversion_proj(connection, &conversion, &earth, code)?;
    let definition = with_linear_unit(connection, code, definition)?;
    Ok(Loaded {
        kind: LoadedKind::Projected,
        definition,
    })
}

/// `definition` with the linear unit of the projected CRS's easting axis.
///
/// The conversion parameters are read in metres, so a CRS in feet (`EPSG:2230`)
/// needs `+to_meter` in place of `+units=m`, or its coordinates would come out
/// in metres. A definition that names another unit is left alone.
fn with_linear_unit(
    connection: &Connection,
    code: u32,
    definition: String,
) -> Result<String, rusqlite::Error> {
    let without_metres = definition.replace(" +units=m", "");
    if without_metres.contains("units=") || without_metres.contains("to_meter=") {
        return Ok(definition);
    }
    let factor: Option<f64> = connection
        .query_row(
            "SELECT u.conv_factor
             FROM projected_crs p
             JOIN axis a
               ON a.coordinate_system_auth_name = p.coordinate_system_auth_name
              AND a.coordinate_system_code = p.coordinate_system_code
             JOIN unit_of_measure u
               ON u.auth_name = a.uom_auth_name AND u.code = a.uom_code
             WHERE p.auth_name = 'EPSG' AND p.code = ?1
             ORDER BY a.coordinate_system_order LIMIT 1",
            params![i64::from(code)],
            |row| column_f64_opt(row, 0),
        )
        .optional()?
        .flatten();
    match factor {
        Some(factor) if (factor - 1.0).abs() > f64::EPSILON => {
            Ok(format!("{without_metres} +to_meter={}", format_f64(factor)))
        }
        _ => Ok(definition),
    }
}

fn u32_code(code: i64) -> Result<u32, rusqlite::Error> {
    u32::try_from(code).map_err(|_| unsupported(format!("CRS code {code} does not fit u32")))
}

fn earth_of(connection: &Connection, code: u32) -> Result<Earth, rusqlite::Error> {
    connection.query_row(
        "SELECT e.semi_major_axis, e.inv_flattening, e.semi_minor_axis, u.conv_factor
         FROM geodetic_crs g
         JOIN geodetic_datum d
           ON d.auth_name = g.datum_auth_name AND d.code = g.datum_code
         JOIN ellipsoid e
           ON e.auth_name = d.ellipsoid_auth_name AND e.code = d.ellipsoid_code
         JOIN unit_of_measure u
           ON u.auth_name = e.uom_auth_name AND u.code = e.uom_code
         WHERE g.auth_name = 'EPSG' AND g.code = ?1",
        params![i64::from(code)],
        |row| {
            let factor = column_f64_opt(row, 3)?.unwrap_or(1.0);
            let a = column_f64(row, 0)? * factor;
            let rf = column_f64_opt(row, 1)?;
            let b = column_f64_opt(row, 2)?.map(|axis| axis * factor);
            Ok(Earth { a, rf, b })
        },
    )
}

struct RawParam {
    code: i64,
    value: f64,
    unit_type: String,
    conv: Option<f64>,
    unit_name: String,
}

fn conversion_proj(
    connection: &Connection,
    conversion: &str,
    earth: &Earth,
    crs: u32,
) -> Result<String, rusqlite::Error> {
    let (method, params) = conversion_row(connection, conversion)?;
    let Some(spec) = method_spec(method) else {
        return Err(unsupported(format!(
            "EPSG:{crs} method {method} is not built"
        )));
    };
    let mut parts = Vec::new();
    parts.push(format!("+proj={}", spec.proj));
    for flag in spec.flags {
        parts.push(format!("+{flag}"));
    }
    for param in params {
        match param_use(method, param.code) {
            ParamUse::Skip => {}
            ParamUse::Reject => {
                return Err(unsupported(format!(
                    "EPSG:{crs} parameter {} is not built",
                    param.code
                )));
            }
            ParamUse::Key(key) => {
                let number = param_number(&param, key).map_err(unsupported)?;
                if method == 9801 && param.code == 8801 {
                    parts.push(format!("+lat_0={}", format_f64(number)));
                    parts.push(format!("+lat_1={}", format_f64(number)));
                } else if method == 9804 && param.code == 8801 {
                    if number != 0.0 {
                        return Err(unsupported(format!(
                            "EPSG:{crs} Mercator latitude of origin {number} is not built"
                        )));
                    }
                } else {
                    parts.push(format!("+{key}={}", format_f64(number)));
                }
            }
        }
    }
    if spec.sphere_radius {
        parts.push(format!("+a={}", format_f64(earth.a)));
        parts.push(format!("+b={}", format_f64(earth.a)));
    } else {
        parts.push(ellipsoid_clause(earth));
    }
    parts.push("+units=m".to_owned());
    parts.push("+no_defs".to_owned());
    Ok(parts.join(" "))
}

fn conversion_row(
    connection: &Connection,
    code: &str,
) -> Result<(i64, Vec<RawParam>), rusqlite::Error> {
    let (method, slots) = connection.query_row(
        "SELECT method_code,
                param1_code, param1_value, param1_uom_auth_name, param1_uom_code,
                param2_code, param2_value, param2_uom_auth_name, param2_uom_code,
                param3_code, param3_value, param3_uom_auth_name, param3_uom_code,
                param4_code, param4_value, param4_uom_auth_name, param4_uom_code,
                param5_code, param5_value, param5_uom_auth_name, param5_uom_code,
                param6_code, param6_value, param6_uom_auth_name, param6_uom_code,
                param7_code, param7_value, param7_uom_auth_name, param7_uom_code
         FROM conversion WHERE auth_name = 'EPSG' AND code = ?1",
        params![code],
        |row| {
            let method = column_i64(row, 0)?;
            // verus-mirror:start crs_conversion_slots
            let mut slots = Vec::new();
            for slot in 0..7 {
                let base = 1 + slot * 4;
                let Some(param_code) = column_i64_opt(row, base)? else {
                    continue;
                };
                let Some(value) = column_f64_opt(row, base + 1)? else {
                    continue;
                };
                slots.push((
                    param_code,
                    value,
                    column_text_opt(row, base + 2)?,
                    column_text_opt(row, base + 3)?,
                ));
            }
            // verus-mirror:end crs_conversion_slots
            Ok((method, slots))
        },
    )?;
    let mut params = Vec::new();
    for (code, value, uom_auth, uom_code) in slots {
        let (unit_type, conv, unit_name) = match (uom_auth, uom_code) {
            (Some(auth), Some(unit)) => unit_of(connection, &auth, &unit)?,
            _ => (String::new(), None, String::new()),
        };
        params.push(RawParam {
            code,
            value,
            unit_type,
            conv,
            unit_name,
        });
    }
    Ok((method, params))
}

fn unit_of(
    connection: &Connection,
    auth: &str,
    code: &str,
) -> Result<(String, Option<f64>, String), rusqlite::Error> {
    connection.query_row(
        "SELECT type, conv_factor, name FROM unit_of_measure WHERE auth_name = ?1 AND code = ?2",
        params![auth, code],
        |row| {
            Ok((
                column_text(row, 0)?,
                column_f64_opt(row, 1)?,
                column_text(row, 2)?,
            ))
        },
    )
}

struct MethodSpec {
    proj: &'static str,
    flags: &'static [&'static str],
    /// Popular Visualisation Pseudo Mercator uses a sphere of radius `a`.
    sphere_radius: bool,
}

fn method_spec(method: i64) -> Option<MethodSpec> {
    let spec = |proj, flags: &'static [&'static str], sphere_radius| MethodSpec {
        proj,
        flags,
        sphere_radius,
    };
    Some(match method {
        9807 | 1111 => spec("tmerc", &[], false),
        9824 => spec("tmerczoned", &[], false),
        9822 => spec("aea", &[], false),
        9801 | 1102 | 9802 | 9803 | 1051 => spec("lcc", &[], false),
        1125 | 9832 => spec("aeqd", &[], false),
        9831 => spec("aeqd", &["guam"], false),
        9827 => spec("bonne", &[], false),
        9835 => spec("cea", &[], false),
        9834 => spec("cea", &["R_A"], false),
        9806 => spec("cass", &[], false),
        9833 => spec("cass", &["hyperbolic"], false),
        1119 => spec("eqdc", &[], false),
        1028 | 1029 => spec("eqc", &[], false),
        9812 => spec("omerc", &["no_uoff"], false),
        9815 => spec("omerc", &[], false),
        1041 => spec("krovak", &[], false),
        1043 => spec("mod_krovak", &[], false),
        9820 => spec("laea", &[], false),
        1027 => spec("laea", &["R_A"], false),
        9804 | 9805 => spec("merc", &[], false),
        1024 => spec("merc", &[], true),
        1026 => spec("merc", &["R_C"], false),
        9811 => spec("nzmg", &[], false),
        9809 => spec("sterea", &[], false),
        9840 | 1130 => spec("ortho", &[], false),
        9818 => spec("poly", &[], false),
        9810 | 9829 => spec("stere", &[], false),
        9813 => spec("labrd", &[], false),
        9838 => spec("nsper", &["ellipsoidal"], false),
        1052 => spec("col_urban", &[], false),
        9836 => spec("topocentric", &[], false),
        _ => return None,
    })
}

enum ParamUse {
    Key(&'static str),
    Skip,
    Reject,
}

fn param_use(method: i64, param: i64) -> ParamUse {
    if matches!(method, 1041 | 1043) && matches!(param, 1036 | 8818 | 8819) {
        return ParamUse::Skip;
    }
    if method == 9838 && param == 8836 {
        return ParamUse::Key("h_0");
    }
    if method == 9827 && param == 8801 {
        return ParamUse::Key("lat_1");
    }
    if matches!(method, 9834 | 9835 | 1028 | 1029 | 9805) && param == 8823 {
        return ParamUse::Key("lat_ts");
    }
    if matches!(method, 9812 | 9815) && param == 8812 {
        return ParamUse::Key("lonc");
    }
    if method == 9813 && param == 8813 {
        return ParamUse::Key("azi");
    }
    if method == 1051 && param == 1038 {
        return ParamUse::Key("k_0");
    }
    if method == 9824 && param == 8830 {
        return ParamUse::Key("lon_0");
    }
    if method == 9824 && param == 8831 {
        return ParamUse::Key("width");
    }
    match param {
        8801 | 8821 | 8811 | 8834 => ParamUse::Key("lat_0"),
        8802 | 8822 | 8812 | 8833 | 8835 => ParamUse::Key("lon_0"),
        8805 | 8815 => ParamUse::Key("k_0"),
        8806 | 8826 | 8816 => ParamUse::Key("x_0"),
        8807 | 8827 | 8817 => ParamUse::Key("y_0"),
        8823 => ParamUse::Key("lat_1"),
        8824 => ParamUse::Key("lat_2"),
        8813 => ParamUse::Key("alpha"),
        8814 => ParamUse::Key("gamma"),
        8832 => ParamUse::Key("lat_ts"),
        8840 => ParamUse::Key("h"),
        1039 => ParamUse::Key("h_0"),
        8837 => ParamUse::Key("X_0"),
        8838 => ParamUse::Key("Y_0"),
        8839 => ParamUse::Key("Z_0"),
        _ => ParamUse::Reject,
    }
}

fn param_number(param: &RawParam, _key: &str) -> Result<f64, String> {
    match param.unit_type.as_str() {
        "angle" => to_degrees(param.value, param.conv, &param.unit_name),
        "length" => to_metres(param.value, param.conv),
        "scale" => to_scale(param.value, param.conv),
        "" => Ok(param.value),
        other => Err(format!("parameter unit type `{other}` is not built")),
    }
}

fn to_degrees(value: f64, conv: Option<f64>, name: &str) -> Result<f64, String> {
    if conv.is_none() || name.to_ascii_lowercase().contains("sexagesimal") {
        return sexagesimal_to_degrees(value);
    }
    let conv = conv.unwrap_or(1.0);
    // A degree unit's factor is π/180, but not bit-identical to `f64::to_radians`.
    // Multiplying and converting back turns -180 into -179.99999999999983, which
    // pushes the antimeridian into the wrong transverse-mercator zone.
    if (conv - std::f64::consts::PI / 180.0).abs() < 1e-12 {
        return Ok(value);
    }
    Ok((value * conv).to_degrees())
}

fn sexagesimal_to_degrees(value: f64) -> Result<f64, String> {
    // EPSG:9110 stores degrees, minutes and seconds in one real: DDD.MMSSsss.
    // `46.3` is 46°30'. The fractional part is not exact in binary, so the
    // minute field is floored with a small bias.
    let sign = if value.is_sign_negative() { -1.0 } else { 1.0 };
    let value = value.abs();
    let degrees = value.floor();
    let minute_scaled = (value - degrees) * 100.0;
    let minutes = (minute_scaled + 1e-8).floor();
    let mut seconds = (minute_scaled - minutes) * 100.0;
    if seconds < 0.0 {
        seconds = 0.0;
    }
    if minutes >= 60.0 || seconds >= 60.0 + 1e-4 {
        return Err(format!("sexagesimal value {value} is not a DMS angle"));
    }
    Ok(sign * (degrees + minutes / 60.0 + seconds / 3600.0))
}

fn to_metres(value: f64, conv: Option<f64>) -> Result<f64, String> {
    let factor = conv.ok_or_else(|| "length unit has no conversion factor".to_owned())?;
    Ok(value * factor)
}

fn to_scale(value: f64, conv: Option<f64>) -> Result<f64, String> {
    let factor = conv.unwrap_or(1.0);
    if (factor - 1.0).abs() < 1e-12 {
        Ok(value)
    } else {
        Ok(value * factor)
    }
}

fn ellipsoid_clause(earth: &Earth) -> String {
    if let Some(rf) = earth.rf.filter(|rf| *rf > 0.0) {
        format!("+a={} +rf={}", format_f64(earth.a), format_f64(rf))
    } else if let Some(b) = earth.b {
        format!("+a={} +b={}", format_f64(earth.a), format_f64(b))
    } else {
        format!("+a={} +b={}", format_f64(earth.a), format_f64(earth.a))
    }
}

// verus-mirror:start crs_format_f64
fn format_f64(value: f64) -> String {
    let mut text = format!("{value:.15}");
    if let Some(dot) = text.find('.') {
        while text.ends_with('0') && text.len() > dot + 2 {
            text.pop();
        }
    }
    text
}
// verus-mirror:end crs_format_f64

fn column_text(row: &Row<'_>, index: usize) -> Result<String, rusqlite::Error> {
    column_text_opt(row, index)?.ok_or_else(|| {
        rusqlite::Error::InvalidColumnType(index, "null".to_owned(), rusqlite::types::Type::Null)
    })
}

fn column_text_opt(row: &Row<'_>, index: usize) -> Result<Option<String>, rusqlite::Error> {
    match row.get_ref(index)? {
        rusqlite::types::ValueRef::Null => Ok(None),
        rusqlite::types::ValueRef::Integer(value) => Ok(Some(value.to_string())),
        rusqlite::types::ValueRef::Real(value) => Ok(Some(format_f64(value))),
        rusqlite::types::ValueRef::Text(bytes) => {
            Ok(Some(String::from_utf8_lossy(bytes).into_owned()))
        }
        rusqlite::types::ValueRef::Blob(_) => Ok(None),
    }
}

fn column_i64(row: &Row<'_>, index: usize) -> Result<i64, rusqlite::Error> {
    column_i64_opt(row, index)?.ok_or_else(|| {
        rusqlite::Error::InvalidColumnType(index, "null".to_owned(), rusqlite::types::Type::Null)
    })
}

fn column_i64_opt(row: &Row<'_>, index: usize) -> Result<Option<i64>, rusqlite::Error> {
    match row.get_ref(index)? {
        rusqlite::types::ValueRef::Null => Ok(None),
        rusqlite::types::ValueRef::Integer(value) => Ok(Some(value)),
        rusqlite::types::ValueRef::Text(bytes) => {
            let text = String::from_utf8_lossy(bytes);
            text.parse::<i64>()
                .map(Some)
                .map_err(|error| rusqlite::Error::ToSqlConversionFailure(Box::new(error)))
        }
        rusqlite::types::ValueRef::Real(value) => {
            if value.fract() != 0.0 {
                return Err(rusqlite::Error::InvalidColumnType(
                    index,
                    "real".to_owned(),
                    rusqlite::types::Type::Real,
                ));
            }
            Ok(Some(real_to_i64(value)))
        }
        rusqlite::types::ValueRef::Blob(_) => Ok(None),
    }
}

fn column_f64(row: &Row<'_>, index: usize) -> Result<f64, rusqlite::Error> {
    column_f64_opt(row, index)?.ok_or_else(|| {
        rusqlite::Error::InvalidColumnType(index, "null".to_owned(), rusqlite::types::Type::Null)
    })
}

fn column_f64_opt(row: &Row<'_>, index: usize) -> Result<Option<f64>, rusqlite::Error> {
    match row.get_ref(index)? {
        rusqlite::types::ValueRef::Null => Ok(None),
        rusqlite::types::ValueRef::Real(value) => Ok(Some(value)),
        rusqlite::types::ValueRef::Integer(value) => Ok(Some(i64_to_f64(value))),
        rusqlite::types::ValueRef::Text(bytes) => {
            let text = String::from_utf8_lossy(bytes);
            text.parse::<f64>()
                .map(Some)
                .map_err(|error| rusqlite::Error::ToSqlConversionFailure(Box::new(error)))
        }
        rusqlite::types::ValueRef::Blob(_) => Ok(None),
    }
}

#[expect(
    clippy::cast_precision_loss,
    clippy::as_conversions,
    reason = "EPSG parameter integers are well inside the exact f64 mantissa"
)]
fn i64_to_f64(value: i64) -> f64 {
    value as f64
}

#[expect(
    clippy::cast_possible_truncation,
    clippy::as_conversions,
    reason = "the real was checked to be an integral CRS or parameter code"
)]
fn real_to_i64(value: f64) -> i64 {
    value as i64
}

/// Expand `+init=epsg:CODE` or the one NAD27 state-plane section the gie suite uses.
///
/// # Errors
///
/// [`CreateError::IllegalValue`] when the section is not a CRS this crate builds.
/// Replace each `+init=FILE:SECTION` dictionary step by the text of its `<SECTION>` line
/// (`pj_init_ctx` with a file, `src/init.cpp`). `None` when the definition has no such step.
/// `epsg:`, `IGNF:` and `nad27:` steps are not dictionaries and are left to `init_definition`.
pub(crate) fn expand_dictionary_init(definition: &str) -> Result<Option<String>, CreateError> {
    let words: Vec<&str> = definition.split_whitespace().collect();
    if !words.iter().any(|word| dictionary_spec(word).is_some()) {
        return Ok(None);
    }
    // verus-mirror:start crs_first_group
    let groups = split_steps(&words);
    let in_pipeline = groups[0].iter().any(|word| bare(word) == "proj=pipeline");
    let header: Vec<&str> = groups[0]
        .iter()
        .copied()
        .filter(|word| !matches!(bare(word), "proj=pipeline" | "inv"))
        .collect();
    // verus-mirror:end crs_first_group
    let mut out: Vec<String> = Vec::new();
    for (index, group) in groups.iter().enumerate() {
        let Some(spec) = group.iter().find_map(|word| dictionary_spec(word)) else {
            if index > 0 {
                out.push("+step".to_owned());
            }
            out.extend(group.iter().map(|word| (*word).to_owned()));
            continue;
        };
        let section = dictionary_section(spec)?;
        let own: Vec<&str> = group
            .iter()
            .copied()
            .filter(|word| dictionary_spec(word).is_none())
            .collect();
        if section.iter().any(|word| bare(word) == "proj=pipeline") {
            if index > 0 && in_pipeline {
                out.extend(inlined_steps(&section, &own, &header));
                continue;
            }
            if own.iter().any(|word| bare(word) == "inv") {
                out.push("+proj=pipeline".to_owned());
                out.extend(inlined_steps(&section, &own, &[]));
                continue;
            }
        }
        if index > 0 {
            out.push("+step".to_owned());
        }
        out.extend(section);
        out.extend(own.into_iter().map(str::to_owned));
    }
    Ok(Some(out.join(" ")))
}

/// The words before the first `+step`, then those of each step.
// verus-mirror:start crs_split_steps
fn split_steps<'a>(words: &[&'a str]) -> Vec<Vec<&'a str>> {
    let mut groups: Vec<Vec<&str>> = Vec::new();
    let mut group: Vec<&str> = Vec::new();
    for word in words {
        if bare(word) == "step" {
            groups.push(group);
            group = Vec::new();
        } else {
            group.push(word);
        }
    }
    groups.push(group);
    groups
}
// verus-mirror:end crs_split_steps

fn bare(word: &str) -> &str {
    word.strip_prefix('+').unwrap_or(word)
}

fn dictionary_spec(word: &str) -> Option<&str> {
    bare(word)
        .strip_prefix("init=")
        .filter(|spec| is_dictionary_spec(spec))
}

/// The steps of `section`, a pipeline that a dictionary line gives to one step of another one. The
/// words of that step and of both headers go to every step, and `+inv` runs them backwards.
fn inlined_steps(section: &[String], own: &[&str], header: &[&str]) -> Vec<String> {
    let words: Vec<&str> = section.iter().map(String::as_str).collect();
    // verus-mirror:start crs_shared_words
    let groups = split_steps(&words);
    let backwards = is_inverted(own) != is_inverted(&groups[0]);
    let shared: Vec<&str> = own
        .iter()
        .chain(&groups[0])
        .chain(header)
        .copied()
        .filter(|word| !matches!(bare(word), "inv" | "proj=pipeline"))
        .collect();
    // verus-mirror:end crs_shared_words
    let mut steps: Vec<&Vec<&str>> = groups.iter().skip(1).collect();
    if backwards {
        steps.reverse();
    }
    let mut out: Vec<String> = Vec::new();
    for words in steps {
        out.push("+step".to_owned());
        if is_inverted(words) != backwards {
            out.push("+inv".to_owned());
        }
        for word in words.iter().filter(|word| bare(word) != "inv") {
            out.push((*word).to_owned());
        }
        out.extend(shared.iter().map(|word| (*word).to_owned()));
    }
    out
}

fn is_inverted(words: &[&str]) -> bool {
    words.iter().filter(|word| bare(word) == "inv").count() % 2 == 1
}

fn is_dictionary_spec(spec: &str) -> bool {
    let lower = spec.to_ascii_lowercase();
    spec.contains(':')
        && !lower.starts_with("epsg:")
        && !lower.starts_with("ignf:")
        && !lower.starts_with("nad27:")
}

/// The words of the section. A dictionary line that names another one is not followed, as in PROJ.
fn dictionary_section(spec: &str) -> Result<Vec<String>, CreateError> {
    let (file, section) = spec
        .split_once(':')
        .ok_or(CreateError::IllegalValue("init"))?;
    let path = crate::network::find_file(file).ok_or(CreateError::IllegalValue("init"))?;
    let text = crate::network::read_file(&path).map_err(|_| CreateError::IllegalValue("init"))?;
    let section = init_section_from_text(&String::from_utf8_lossy(&text), section)?;
    Ok(section
        .split_whitespace()
        .filter(|word| !bare(word).starts_with("init="))
        .map(str::to_owned)
        .collect())
}

pub(crate) fn init_definition(spec: &str) -> Result<String, CreateError> {
    let spec = spec.trim();
    if let Some((file, section)) = spec.split_once(':') {
        // PROJ expands `+init=IGNF:CODE` from proj.db, as it does `epsg:`, when no
        // `IGNF` file is on the data path (`pj_get_init_items`, `src/init.cpp`).
        if file == "IGNF" {
            return ignf_definition(section);
        }
        if !file.eq_ignore_ascii_case("epsg") {
            return init_file_section(file, section);
        }
    }
    let code = spec
        .strip_prefix("epsg:")
        .or_else(|| spec.strip_prefix("EPSG:"))
        .ok_or(CreateError::IllegalValue("init"))?;
    let code: u32 = code
        .parse()
        .map_err(|_| CreateError::IllegalValue("init"))?;
    // PROJ expands `+init=epsg:` from the CRS export, which carries the `+towgs84` of its
    // datum (a BoundCRS). The raw table definition does not, so it is only the fallback.
    if let Ok(db) = crate::DatabaseContext::create() {
        if let Ok(crs @ crate::iso19111::Crs::Projected(_)) =
            crate::iso19111::create_from_user_input(&format!("EPSG:{code}"), &db)
        {
            // Only a projected CRS needs its datum shift: a geographic CRS keeps the
            // ellipsoid definition that `pj_info` gives (see `facade_info`).
            let bound = crs.create_bound_crs_to_wgs84_if_possible(&db);
            if let Ok(definition) = bound.export_to_proj_string() {
                return Ok(definition);
            }
        }
    }
    match with_db(|connection| load_crs(connection, code)) {
        Ok(loaded) => Ok(loaded.definition),
        Err(DbFail::Open(_)) => Err(CreateError::Unsupported("proj.db")),
        Err(DbFail::Sql(_)) => Err(CreateError::IllegalValue("init")),
    }
}

/// The PROJ string of the `IGNF` CRS `code`, from proj.db, with its datum shift to WGS 84
/// (`create_bound_crs_to_wgs84_if_possible`), as `+init=epsg:` does for a projected CRS.
fn ignf_definition(code: &str) -> Result<String, CreateError> {
    let db = crate::DatabaseContext::create().map_err(|_| CreateError::Unsupported("proj.db"))?;
    let crs = crate::iso19111::create_from_user_input(&format!("IGNF:{code}"), &db)
        .map_err(|_| CreateError::IllegalValue("init"))?;
    crs.create_bound_crs_to_wgs84_if_possible(&db)
        .export_to_proj_string()
        .map_err(|_| CreateError::IllegalValue("init"))
}

/// The `<section>` of PROJ's `+init=file:section` init file, as the text PROJ
/// adds to the definition: the lines between `<section>` and the `<>` that
/// ends it, joined by spaces. `#` lines are comments.
///
/// The file is searched on the PROJ data path, as `pj_init` does. Without it,
/// `nad27:3901` keeps its built-in definition, which the gie suite relies on.
fn init_file_section(file: &str, section: &str) -> Result<String, CreateError> {
    let Some(path) = crate::gridpath::resolve(file) else {
        if file == "nad27" && section == "3901" {
            return Ok(
                "proj=lcc datum=NAD27 lon_0=-81 lat_1=34d58 lat_2=33d46 lat_0=33 x_0=609601.2192024384 y_0=0"
                    .to_owned(),
            );
        }
        return Err(CreateError::Unsupported("init file"));
    };
    let text =
        crate::network::read_file(&path).map_err(|_| CreateError::Unsupported("init file"))?;
    init_section_from_text(&String::from_utf8_lossy(&text), section)
}

/// The section `<section>` of an init file, as PROJ's `get_init_string` (`src/init.cpp`) reads it:
/// from its header line to the first `<` after the header, which starts the next section (`<>`
/// included), or to the end of the file. Each line loses its `#` comment (`pj_chomp`).
fn init_section_from_text(text: &str, section: &str) -> Result<String, CreateError> {
    let header = format!("<{section}>");
    let mut lines = text.lines().map(chomp_init_line);
    let first = lines
        .find_map(|line| line.strip_prefix(header.as_str()))
        .ok_or(CreateError::IllegalValue("init"))?;
    let mut body = first.to_owned();
    for line in lines {
        if body.contains('<') {
            break;
        }
        body.push(' ');
        body.push_str(line);
    }
    let body = body.split('<').next().unwrap_or_default();
    Ok(body.split_whitespace().collect::<Vec<_>>().join(" "))
}

/// `pj_chomp`: the line without its `#` comment and its surrounding blanks and `;`.
fn chomp_init_line(line: &str) -> &str {
    let line = line.split('#').next().unwrap_or_default();
    line.trim_matches(|ch: char| ch.is_whitespace() || ch == ';')
}

/// PROJ pipeline of the only operation from `source` to `target`, both `EPSG:` codes, and whether the
/// destination's first axis is latitude or northing. A missing grid, a ballpark operation, a method this
/// crate does not build, or a pair with several operations, where the point chooses, is
/// [`CreateError::Unsupported`] and not a coordinate.
pub(crate) fn epsg_pipeline(source: &str, target: &str) -> Result<(String, bool), CreateError> {
    match epsg_selection(source, target)? {
        Selection::Single(BestOperation::Pipeline {
            definition,
            lat_or_northing_first,
            ballpark: false,
            ..
        }) => Ok((definition, lat_or_northing_first)),
        Selection::Single(BestOperation::Pipeline { .. }) => Err(CreateError::Unsupported("crs")),
        Selection::Single(BestOperation::MissingGrid { .. } | BestOperation::Refused { .. }) => {
            Err(CreateError::Unsupported("grid"))
        }
        Selection::Several(_) => Err(CreateError::Unsupported("area of use")),
    }
}

/// What `proj_create_crs_to_crs` gives for two `EPSG:` codes.
pub(crate) fn epsg_selection(source: &str, target: &str) -> Result<Selection, CreateError> {
    let code = |text: &str| {
        authority_code(text.trim())
            .map(|code| format!("EPSG:{code}"))
            .ok_or(CreateError::Unsupported("authority string"))
    };
    select_alternatives(
        &code(source)?,
        &code(target)?,
        BestPolicy::Warn,
        CandidateFilter::NONE,
    )
    .map_err(|_| CreateError::Unsupported("crs"))
}

#[cfg(test)]
mod epsg_pipeline_tests {
    use super::{epsg_pipeline, epsg_selection, Selection};
    use crate::engine::{Coord, Operation};

    fn forward(source: &str, target: &str, coord: Coord) -> (String, Coord) {
        let (definition, _) = epsg_pipeline(source, target).unwrap_or_else(|error| {
            panic!("{source} -> {target}: {error}");
        });
        let operation = Operation::create(&definition).unwrap_or_else(|error| {
            panic!("{definition}: {error}");
        });
        let got = operation.forward(coord).unwrap_or_else(|error| {
            panic!("{definition}: {error}");
        });
        (definition, got)
    }

    fn near(got: f64, want: f64, tol: f64, label: &str) {
        assert!(
            (got - want).abs() <= tol,
            "{label}: {got} vs {want} (tol {tol})"
        );
    }

    #[test]
    fn no_grid_points_match_gie() {
        let (_, utm) = forward("EPSG:4258", "EPSG:25832", Coord::xy(55.0, 12.0));
        near(utm.x, 691_875.632_1, 1e-4, "utm east");
        near(utm.y, 6_098_907.825_0, 1e-4, "utm north");

        let (_, geocentric) = forward(
            "EPSG:4979",
            "EPSG:4978",
            Coord {
                x: 55.0,
                y: 12.0,
                z: 10.0,
                t: 0.0,
            },
        );
        near(geocentric.x, 3_586_475.267_2, 1e-4, "cart x");
        near(geocentric.y, 762_328.851_3, 1e-4, "cart y");
        near(geocentric.z, 5_201_391.714_7, 1e-4, "cart z");

        let (_, epoch) = forward(
            "EPSG:7843",
            "EPSG:7912",
            Coord {
                x: -33.8623,
                y: 151.2077,
                z: 0.0,
                t: 2020.0,
            },
        );
        near(epoch.x, -33.8623, 1e-9, "gda 2020 lat");
        near(epoch.y, 151.2077, 1e-9, "gda 2020 lon");
        near(epoch.z, 0.0, 1e-4, "gda 2020 h");

        let (_, later) = forward(
            "EPSG:7843",
            "EPSG:7912",
            Coord {
                x: -33.8623,
                y: 151.2077,
                z: 0.0,
                t: 2026.0,
            },
        );
        near(later.x, -33.862_297_056, 9e-10, "gda 2026 lat");
        near(later.y, 151.207_701_181, 9e-10, "gda 2026 lon");
        near(later.z, -0.001_01, 1e-4, "gda 2026 h");

        let (_, finland) = forward("EPSG:4123", "EPSG:2393", Coord::xy(60.1699, 24.9384));
        near(finland.x, 6_674_944.774_2, 1e-4, "ykj north");
        near(finland.y, 3_385_559.815_1, 1e-4, "ykj east");
    }

    /// `proj_create_crs_to_crs` of PROJ 9.9.0 with the network on attempts no network open for
    /// this pair (`PROJ_GRID_AVAILABILITY_KNOWN_AVAILABLE`, `crs_to_crs.cpp:572-576`; 0 opens
    /// counted by `capi/tests/network_listing.c` with the reference libproj): the grid of
    /// `us_noaa_conus.tif` is opened when a point needs it, not when the pipeline is chosen.
    #[test]
    fn the_pipeline_of_a_pair_opens_no_grid_with_the_network_on() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::Arc;

        use crate::{NetworkCallbacks, NetworkError, NetworkHandle, OpenReply};

        struct Counting(AtomicUsize);
        impl NetworkCallbacks for Counting {
            fn open(&self, _: &str, _: u64, _: usize) -> Result<OpenReply, NetworkError> {
                self.0.fetch_add(1, Ordering::Relaxed);
                Err(NetworkError::Open(
                    "Network functionality not available".to_owned(),
                ))
            }
            fn read_range(
                &self,
                _: NetworkHandle,
                _: u64,
                _: usize,
            ) -> Result<Vec<u8>, NetworkError> {
                Err(NetworkError::ReadRange("unused".to_owned()))
            }
            fn close(&self, _: NetworkHandle) {}
        }

        let counting = Arc::new(Counting(AtomicUsize::new(0)));
        let mut context = crate::network::GridContext::load();
        let empty =
            std::env::temp_dir().join(format!("proj-rs-crs-no-grid-{}", std::process::id()));
        std::fs::create_dir_all(&empty).expect("empty search path");
        context.replace_search_paths(vec![empty]);
        context.enabled = true;
        let imp: Arc<dyn NetworkCallbacks> = Arc::<Counting>::clone(&counting);
        context.set_callbacks(crate::network::Callbacks::new(imp));
        crate::network::with_context(&context, || epsg_selection("EPSG:4267", "EPSG:4326"))
            .expect("the pair is registered");
        assert_eq!(counting.0.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn nad_grid_step_reads_its_grid() {
        // Other tests of this binary put the fixtures, which hold `conus`, on PROJ_DATA in any
        // order: the test puts them there itself, or its result depends on the order.
        crate::gridpath::use_fixture_search_path();
        let Selection::Several(candidates) =
            epsg_selection("EPSG:4267", "EPSG:4269").expect("the pair is registered")
        else {
            panic!("NAD27 to NAD83 has one operation by area");
        };
        candidates
            .forward(Coord::xy(40.0, -100.0))
            .expect("a point of Kansas");
        let chosen = candidates
            .current_item()
            .and_then(|item| item.definition.clone())
            .expect("the operation of the point");
        assert!(
            chosen.contains("+proj=hgridshift +grids=us_noaa_conus.tif"),
            "{chosen}"
        );
    }
}
