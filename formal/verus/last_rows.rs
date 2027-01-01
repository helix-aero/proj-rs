use vstd::prelude::*;
use vstd::slice::*;

verus! {

global size_of usize == 8;

pub assume_specification[ <f64>::is_infinite ](value: f64) -> bool;

struct Cell {
    code: u32,
}

impl Cell {
    #[verifier::external_body]
    fn text(&self) -> String {
        unimplemented!()
    }

    #[verifier::external_body]
    fn empty(&self) -> bool {
        unimplemented!()
    }
}

enum FactoryError {
    Invalid(String),
    Format(String),
}

#[verifier::external_body]
fn refused() -> FactoryError {
    unimplemented!()
}

#[verifier::external_body]
fn reads(text: &str, wanted: &str) -> bool {
    text == wanted
}

spec fn wide(rows: Seq<Vec<Cell>>, columns: nat) -> bool {
    forall|at: int| 0 <= at < rows.len() ==> (#[trigger] rows[at])@.len() == columns
}

mod rows {
use super::*;

#[verifier::external_body]
fn any_row<F: Fn(&Vec<Cell>) -> bool>(rows: &Vec<Vec<Cell>>, test: F) -> bool
    requires
        forall|at: int| 0 <= at < rows@.len() ==> #[trigger] call_requires(test, (&rows@[at],)),
{
    rows.iter().any(|row| test(row))
}

fn identify_body_from_semi_major_axis(rows: Vec<Vec<Cell>>) -> Result<String, FactoryError>
    requires
        wide(rows@, 2),
{
        // verus-mirror:start factory_body_of_axis
        if rows.is_empty() {
            // prod: return Err(FactoryError::Invalid(
            // prod: "no celestial body matches".to_owned(),
            // prod: ));
            return Err(refused()); // verus
        }
        if rows.len() > 1 {
            let first = rows[0][1].text();
            let second = rows[1][1].text();
            // prod: if !(first == "0" && second != "0")
            if !(reads(first.as_str(), "0") && !reads(second.as_str(), "0")) // verus
                // prod: && rows.iter().any(|row| row[0].text() != rows[0][0].text())
                && any_row(&rows, |row: &Vec<Cell>| -> bool requires row@.len() == 2, rows@.len() > 1, wide(rows@, 2), { !reads(row[0].text().as_str(), rows[0][0].text().as_str()) }) // verus
            {
                // prod: return Err(FactoryError::Invalid(
                // prod: "more than one celestial body matches".to_owned(),
                // prod: ));
                return Err(refused()); // verus
            }
        }
        Ok(rows[0][0].text())
        // verus-mirror:end factory_body_of_axis
}

fn create_object(rows: Vec<Vec<Cell>>) -> Result<(String, String), FactoryError>
    requires
        wide(rows@, 2),
{
        // verus-mirror:start factory_object_row
        if rows.is_empty() {
            // prod: return Err(FactoryError::missing("object", &self.authority, code));
            return Err(refused()); // verus
        }
        if rows.len() != 1 {
            // prod: return Err(FactoryError::wrap(
            // prod: "object",
            // prod: &self.authority,
            // prod: code,
            // prod: "more than one object matches this code",
            // prod: ));
            return Err(refused()); // verus
        }
        let table = rows[0][0].text();
        let kind = rows[0][1].text();
        // verus-mirror:end factory_object_row
        Ok((table, kind))
}

#[verifier::external_body]
fn same_name(found: &String, name: &str) -> bool {
    unimplemented!()
}

fn one_datum(rows: Vec<Vec<Cell>>) -> Option<bool>
    requires
        wide(rows@, 1),
{
        // verus-mirror:start factory_one_datum
        if !rows.is_empty() {
            // prod: return rows.len() == 1 && rows[0][0].text() == "EPSG";
            return Some(rows.len() == 1 && reads(rows[0][0].text().as_str(), "EPSG")); // verus
        }
        // verus-mirror:end factory_one_datum
        None
}

fn one_alias(rows: Vec<Vec<Cell>>, name: &str) -> bool
    requires
        wide(rows@, 2),
{
        // verus-mirror:start factory_one_alias
        // prod: match rows.as_slice() {
        // prod: [row] if row[0].text() == "EPSG" => {
        // verus-begin
        let row = if rows.len() == 1 { Some(&rows[0]) } else { None };
        match row {
            Some(row) if reads(row[0].text().as_str(), "EPSG") => {
        // verus-end
                let found = row[1].text();
                // prod: let datum_name = super::model::ensemble_name_as_datum(&found).unwrap_or(&found);
                // prod: super::equiv::equivalent_name_bigger_differences(name, datum_name)
                same_name(&found, name) // verus
            }
            _ => false,
        }
        // verus-mirror:end factory_one_alias
}

fn esri_vertical_code_for_geodetic(rows: Vec<Vec<Cell>>) -> Option<String>
    requires
        wide(rows@, 1),
{
        // verus-mirror:start factory_esri_vertical
        if rows.len() == 1 {
            Some(rows[0][0].text())
        } else {
            None
        }
        // verus-mirror:end factory_esri_vertical
}

struct UnitOfMeasure {
    code: u32,
}

struct Axis {
    code: u32,
}

#[verifier::external_body]
fn no_unit() -> UnitOfMeasure {
    unimplemented!()
}

#[verifier::external_body]
fn unit_named(authority: &String, code: &String) -> Result<UnitOfMeasure, FactoryError> {
    unimplemented!()
}

#[verifier::external_body]
fn axis_of(name: String, abbreviation: String, orientation: &String, unit: UnitOfMeasure) -> Result<Axis, FactoryError> {
    unimplemented!()
}

fn axes_of(rows: Vec<Vec<Cell>>) -> Result<(String, Vec<Axis>), FactoryError>
    requires
        wide(rows@, 6),
{
        // verus-mirror:start factory_axes
        if rows.is_empty() {
            // prod: return Err(FactoryError::missing(
            // prod: "coordinate system",
            // prod: &self.authority,
            // prod: code,
            // prod: ));
            return Err(refused()); // verus
        }
        let cs_type = rows[0][5].text();
        let mut axes = Vec::new();
        // prod: for row in &rows {
        // verus-begin
        for at in 0..rows.len()
            invariant
                wide(rows@, 6),
        {
            let row = &rows[at];
        // verus-end
            // prod: if row[3].empty() && cs_type != "ordinal" {
            if row[3].empty() && !reads(cs_type.as_str(), "ordinal") { // verus
                // prod: return Err(FactoryError::wrap(
                // prod: "coordinate system",
                // prod: &self.authority,
                // prod: code,
                // prod: "an axis has no unit",
                // prod: ));
                return Err(refused()); // verus
            }
            let unit = if row[3].empty() {
                // prod: UnitOfMeasure {
                // prod: name: String::new(),
                // prod: factor: 0.0,
                // prod: kind: UnitKind::None,
                // prod: code_space: String::new(),
                // prod: code: String::new(),
                // prod: }
                no_unit() // verus
            } else {
                // prod: self.child(&row[3].text())
                // prod: .create_unit_of_measure(&row[4].text())?
                unit_named(&row[3].text(), &row[4].text())? // verus
            };
            // prod: let (direction, meridian) = axis_direction(&row[2].text()).map_err(|error| {
            // prod: FactoryError::wrap("coordinate system", &self.authority, code, error)
            // prod: })?;
            // prod: let mut axis = Axis::new(row[0].text(), row[1].text(), direction, unit);
            // prod: if let Some(value) = meridian {
            // prod: axis.meridian = Some(Meridian {
            // prod: longitude: Measure {
            // prod: value,
            // prod: unit: UnitOfMeasure::degree(),
            // prod: },
            // prod: });
            // prod: }
            let axis = axis_of(row[0].text(), row[1].text(), &row[2].text(), unit)?; // verus
            axes.push(axis);
        }
        // verus-mirror:end factory_axes
        Ok((cs_type, axes))
}

struct Parameter {
    code: u32,
}

#[verifier::external_body]
fn parameter_block(row: &Vec<Cell>, start: usize, count: usize) -> Result<Vec<Parameter>, FactoryError>
    requires
        start + 6 * count <= row@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn properties(name: &String, deprecated: &Cell, description: &String) -> Result<u32, FactoryError> {
    unimplemented!()
}

fn conversion_columns(row: Vec<Cell>) -> Result<(u32, Vec<Parameter>), FactoryError>
    requires
        row@.len() == 48,
{
        // verus-mirror:start factory_conversion_row
        // prod: let parameters = self.parameter_block(&row, 5, 7)?;
        let parameters = parameter_block(&row, 5, 7)?; // verus
        let deprecated = &row[5 + 7 * 6];
        // prod: let mut identified = self.properties(
        // prod: code,
        // prod: &row[0].text(),
        // prod: deprecated,
        // prod: &row[1].text(),
        // prod: "conversion",
        // prod: )?;
        let mut identified = properties(&row[0].text(), deprecated, &row[1].text())?; // verus
        // verus-mirror:end factory_conversion_row
        Ok((identified, parameters))
}
}

mod crs {
use super::*;

#[derive(Clone, Copy)]
pub struct UnitOfMeasure {
    code: u32,
}

pub struct Axis {
    unit: UnitOfMeasure,
}

impl Axis {
    fn unit(&self) -> &UnitOfMeasure {
        &self.unit
    }

    #[verifier::external_body]
    fn clone(&self) -> Axis {
        unimplemented!()
    }
}

pub struct CoordinateSystem {
    pub axes: Vec<Axis>,
}

impl CoordinateSystem {
    fn axes(&self) -> (axes: &[Axis])
        ensures
            axes@ == self.axes@,
    {
        self.axes.as_slice()
    }

    #[verifier::external_body]
    fn clone(&self) -> (same: CoordinateSystem)
        ensures
            same.axes@.len() == self.axes@.len(),
    {
        unimplemented!()
    }
}

pub struct Identifier {
    code: u32,
}

pub struct Crs {
    pub coordinate_system: CoordinateSystem,
    pub identifiers: Vec<Identifier>,
}

impl Crs {
    fn coordinate_system(&self) -> (cs: &CoordinateSystem)
        ensures
            cs == self.coordinate_system,
    {
        &self.coordinate_system
    }

    fn identifiers(&self) -> (list: &[Identifier])
        ensures
            list@ == self.identifiers@,
    {
        self.identifiers.as_slice()
    }

    #[verifier::external_body]
    fn clone(&self) -> (same: Crs)
        ensures
            same.coordinate_system.axes@.len() == self.coordinate_system.axes@.len(),
    {
        unimplemented!()
    }
}

#[verifier::external_body]
fn convert_units(source: &UnitOfMeasure, target: &UnitOfMeasure) {
}

fn axis_order_reversal(source: &Crs, target: &Crs)
    requires
        source.coordinate_system.axes@.len() > 0,
        target.coordinate_system.axes@.len() > 0,
{
    // verus-mirror:start transform_first_units
    let source_unit = source.coordinate_system().axes()[0].unit();
    let target_unit = target.coordinate_system().axes()[0].unit();
    // verus-mirror:end transform_first_units
    convert_units(source_unit, target_unit);
}

fn add_projected_candidate(source: &Crs, candidate: &Crs)
    requires
        source.coordinate_system.axes@.len() > 0,
        candidate.coordinate_system.axes@.len() > 0,
{
    // verus-mirror:start identify_first_units
    let source_unit = source.coordinate_system.axes()[0].unit();
    let candidate_unit = candidate.coordinate_system.axes()[0].unit();
    // verus-mirror:end identify_first_units
    convert_units(source_unit, candidate_unit);
}

#[verifier::external_body]
fn easting_pattern(pattern: &mut String, easting: &Measure, unit: &UnitOfMeasure) {
}

struct Measure {
    value: f64,
}

fn units_of_existing(crs: &Crs, base: &Crs, false_easting: Option<Measure>, mut pattern: String) -> (UnitOfMeasure, String)
    requires
        crs.coordinate_system.axes@.len() > 0,
        base.coordinate_system.axes@.len() > 0,
{
        // verus-mirror:start factory_base_axis_unit
        // prod: let base_axis_unit = base.coordinate_system().axes()[0].unit().clone();
        let base_axis_unit = *base.coordinate_system().axes()[0].unit(); // verus
        // verus-mirror:end factory_base_axis_unit
            // verus-mirror:start factory_false_easting
            if let Some(false_easting) = false_easting {
                // prod: pattern.push_str(&format!(
                // prod: "PARAMETER[\"False\\_Easting\",{}%",
                // prod: format_g(
                // prod: false_easting.convert_to(crs.coordinate_system().axes()[0].unit()),
                // prod: 10
                // prod: )
                // prod: ));
                easting_pattern(&mut pattern, &false_easting, crs.coordinate_system().axes()[0].unit()); // verus
            }
            // verus-mirror:end factory_false_easting
    (base_axis_unit, pattern)
}

#[verifier::external_body]
fn height_in(unit: UnitOfMeasure) -> Axis {
    unimplemented!()
}

#[verifier::external_body]
fn promoted(source: &Crs, coordinate_system: CoordinateSystem) -> (result: Crs)
    ensures
        result.coordinate_system == coordinate_system,
{
    unimplemented!()
}

impl Crs {
    // verus-mirror:start identify_promote_with_base
    // prod: fn promote_with_base(&self, base: GeodeticCRS) -> Self {
    // verus-begin
    fn promote_with_base(&self, base: u32) -> (result: Self)
        ensures
            self.coordinate_system.axes@.len() == 2 ==> result.coordinate_system.axes@.len() == 3,
    {
    // verus-end
        if self.coordinate_system.axes.len() != 2 {
            return self.clone();
        }
        // prod: let unit = self.coordinate_system.axes[0].unit().clone();
        let unit = *self.coordinate_system.axes[0].unit(); // verus
        let mut coordinate_system = self.coordinate_system.clone();
        coordinate_system
            .axes
            // prod: .push(Axis::new("Ellipsoidal height", "h", "up", unit));
            .push(height_in(unit)); // verus
        // prod: Self {
        // prod: identified: promoted_properties(&self.identified),
        // prod: base,
        // prod: conversion: self.conversion.clone(),
        // prod: coordinate_system,
        // prod: implicit_cs: self.implicit_cs,
        // prod: }
        promoted(self, coordinate_system) // verus
    }
    // verus-mirror:end identify_promote_with_base
}

// verus-mirror:start identify_promote_projected
    // prod: pub fn promote_to_3d(&self, db: Option<&DatabaseContext>) -> Self {
    // prod: let base = match &self.base {
    // prod: GeodeticCRS::Geographic(crs) => GeodeticCRS::Geographic(crs.promote_to_3d_with_db(db)),
    // prod: other => other.clone(),
    // prod: };
    // prod: self.promote_with_base(base)
    // verus-begin
    fn promote_projected(crs: &Crs, base: u32) -> (result: Crs)
        ensures
            crs.coordinate_system.axes@.len() == 2 ==> result.coordinate_system.axes@.len() == 3,
    {
        crs.promote_with_base(base)
    // verus-end
    }
// verus-mirror:end identify_promote_projected

fn projected_with_height(crs: &Crs, axis: &Axis) -> Crs
{
            // verus-mirror:start crs_projected_with_height
            // prod: Self::Projected(crs) if crs.coordinate_system().axes().len() == 2 => {
            if crs.coordinate_system().axes().len() == 2 { // verus
                // prod: let mut projected = crs.promote_to_3d(db);
                let mut projected = promote_projected(crs, 0); // verus
                // prod: projected.coordinate_system.axes[2] = axis.clone();
                projected.coordinate_system.axes.set(2, axis.clone()); // verus
                // prod: Self::Projected(projected)
                return projected; // verus
            }
            // verus-mirror:end crs_projected_with_height
    crs.clone()
}

#[verifier::external_body]
fn geographic_found(identifier: &Identifier, name: &str) -> Option<Crs> {
    unimplemented!()
}

impl Crs {
    fn promote_to_3d_with_db(&self, name: &str) -> Option<Crs> {
            // verus-mirror:start identify_id_to_promote
            if self.identifiers().len() == 1 {
                let identifier = &self.identifiers()[0];
                // prod: if let Ok(Some(found)) = AuthorityFactory::create(db, identifier.code_space())
                // prod: .create_geographic_3d_crs_from_name(self.name())
                // prod: {
                return geographic_found(identifier, name); // verus
            // verus-mirror:end identify_id_to_promote
            }
        None
    }

    fn promote_to_3d_with_axis(&self, name: &str) -> Option<Crs> {
            // verus-mirror:start identify_id_to_promote_as
            if self.identifiers().len() == 1 {
                let identifier = &self.identifiers()[0];
                // prod: if let Ok(Some(found)) = AuthorityFactory::create(db, identifier.code_space())
                // prod: .create_geographic_3d_crs_from_name(self.name())
                // prod: {
                return geographic_found(identifier, name); // verus
            // verus-mirror:end identify_id_to_promote_as
            }
        None
    }

    fn demote_to_2d(&self, name: &str) -> Option<Crs> {
            // verus-mirror:start identify_id_to_demote
            if self.identifiers().len() == 1 {
                let identifier = &self.identifiers()[0];
                // prod: if let Ok(Some(found)) = AuthorityFactory::create(db, identifier.code_space())
                // prod: .create_geographic_2d_crs_from_name(self.name())
                return geographic_found(identifier, name); // verus
            // verus-mirror:end identify_id_to_demote
            }
        None
    }
}

enum Equivalence {
    ExceptAxisOrder,
    Equivalent,
}

#[verifier::external_body]
fn has_implicit_cs(crs: &Crs) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn base_has_implicit_cs(crs: &Crs) -> bool {
    unimplemented!()
}

fn compound_criterion(components: &[Crs]) -> Equivalence
    requires
        components@.len() >= 2,
{
        // verus-mirror:start identify_compound_criterion
        let criterion = if has_implicit_cs(&components[0])
            // prod: || matches!(&components[0], Crs::Projected(projected)
            // prod: if has_implicit_cs(&Crs::Geodetic(projected.base_crs().clone())))
            || base_has_implicit_cs(&components[0]) // verus
        {
            Equivalence::ExceptAxisOrder
        } else {
            Equivalence::Equivalent
        };
        // verus-mirror:end identify_compound_criterion
    criterion
}
}

mod nodes {
use super::*;

pub struct WktNode {
    pub value: String,
    pub children: Vec<WktNode>,
}

#[derive(Clone, Copy)]
pub enum NameInNode {
    Present,
    Absent,
}

pub struct Props {
    name: String,
}

pub struct WktParser {
    esri: bool,
}

#[verifier::external_body]
fn strip_quotes(node: &WktNode) -> String {
    unimplemented!()
}

#[verifier::external_body]
fn split_axis(designation: &String) -> (String, String) {
    unimplemented!()
}

#[verifier::external_body]
fn canonical_direction(token: &str) -> Option<String> {
    unimplemented!()
}

#[verifier::external_body]
fn number_of(text: &str) -> Result<usize, FactoryError> {
    unimplemented!()
}

impl WktNode {
    #[verifier::external_body]
    fn child(&self, names: &[&str]) -> Option<&WktNode> {
        unimplemented!()
    }
}

fn is_present(name: NameInNode) -> (present: bool)
    ensures
        present == (name is Present),
{
    match name {
        NameInNode::Present => true,
        NameInNode::Absent => false,
    }
}

fn name_of_node(node: &WktNode, name_in_node: NameInNode, mut name: String) -> (result: Result<String, FactoryError>)
    ensures
        result is Ok && name_in_node is Present ==> node.children@.len() > 0,
{
        // verus-mirror:start wkt_name_of_node
        // prod: if name_in_node == NameInNode::Present {
        if is_present(name_in_node) { // verus
            if node.children.is_empty() {
                // prod: return Err(invalid(format!(
                // prod: "not enough children in {} node",
                // prod: node.value
                // prod: )));
                return Err(refused()); // verus
            }
            name = strip_quotes(&node.children[0]);
        // verus-mirror:end wkt_name_of_node
        }
    Ok(name)
}

impl WktParser {
    #[verifier::external_body]
    fn properties(&mut self, node: &WktNode, name_in_node: NameInNode) -> (result: Result<Props, FactoryError>)
        ensures
            result is Ok && name_in_node is Present ==> node.children@.len() > 0,
    {
        unimplemented!()
    }

    // verus-mirror:start wkt_build_properties
    // prod: fn build_properties(&mut self, node: &WktNode) -> Result<Props, FactoryError> {
    // verus-begin
    fn build_properties(&mut self, node: &WktNode) -> (result: Result<Props, FactoryError>)
        ensures
            result is Ok ==> node.children@.len() > 0,
    {
    // verus-end
        self.properties(node, NameInNode::Present)
    }
    // verus-mirror:end wkt_build_properties

    fn build_geodetic_datum(&mut self, node: &WktNode) -> Result<(Props, String), FactoryError> {
        // verus-mirror:start wkt_datum_name
        let mut props = self.build_properties(node)?;
        let raw_name = strip_quotes(&node.children[0]);
        // verus-mirror:end wkt_datum_name
        Ok((props, raw_name))
    }

    #[verifier::external_body]
    fn alias(&self, name: &String, table: &str) -> Option<String> {
        unimplemented!()
    }

    fn build_geodetic_crs(&mut self, node: &WktNode) -> Result<Props, FactoryError> {
        let mut props = self.build_properties(node)?;
        // verus-mirror:start wkt_geodetic_crs_name
        if self.esri {
            // prod: if let Some((official, _, _)) =
            // prod: self.alias(&strip_quotes(&node.children[0]), "geodetic_crs")
            if let Some(official) = self.alias(&strip_quotes(&node.children[0]), "geodetic_crs") // verus
            {
                props.name = official;
            }
        }
        // verus-mirror:end wkt_geodetic_crs_name
        Ok(props)
    }
}

fn axis_words(node: &WktNode, order: usize) -> Result<(String, String, Option<String>), FactoryError> {
        // verus-mirror:start wkt_axis_words
        if node.children.len() < 2 {
            // prod: return Err(invalid("not enough children in AXIS node"));
            return Err(refused()); // verus
        }
        // prod: if let Some(order_node) = node.child(&["ORDER"]) {
        if let Some(order_node) = node.child(["ORDER"].as_slice()) { // verus
            if order_node.children.len() != 1 {
                // prod: return Err(invalid("not enough children in ORDER node"));
                return Err(refused()); // verus
            }
            // prod: let parsed: usize = order_node.children[0].value.parse().map_err(|_| {
            // prod: invalid(format!(
            // prod: "buildAxis: invalid ORDER value: {}",
            // prod: order_node.children[0].value
            // prod: ))
            // prod: })?;
            let parsed: usize = number_of(order_node.children[0].value.as_str())?; // verus
            if parsed != order {
                // prod: return Err(invalid(format!(
                // prod: "buildAxis: did not get expected ORDER value: {parsed}"
                // prod: )));
                return Err(refused()); // verus
            }
        }
        let designation = strip_quotes(&node.children[0]);
        let (mut axis_name, mut abbreviation) = split_axis(&designation);
        let dir_token = node.children[1].value.as_str();
        let mut direction = canonical_direction(dir_token);
        // verus-mirror:end wkt_axis_words
        Ok((axis_name, abbreviation, direction))
}

#[verifier::external_body]
fn angle_unit_in(parser: &mut WktParser, node: &WktNode) -> Result<u32, FactoryError> {
    unimplemented!()
}

#[verifier::external_body]
fn as_f64(node: &WktNode) -> Result<f64, FactoryError> {
    unimplemented!()
}

fn axis_meridian(parser: &mut WktParser, node: &WktNode) -> Result<Option<f64>, FactoryError> {
        // verus-mirror:start wkt_axis_meridian
        // prod: let meridian = if let Some(meridian) = node.child(&["MERIDIAN"]) {
        let meridian = if let Some(meridian) = node.child(["MERIDIAN"].as_slice()) { // verus
            if meridian.children.is_empty() {
                // prod: return Err(invalid("not enough children in MERIDIAN node"));
                return Err(refused()); // verus
            }
            // prod: let angle_unit = self
            // prod: .unit_in(meridian, UnitKind::Angular)?
            // prod: .unwrap_or_else(UnitOfMeasure::degree);
            let angle_unit = angle_unit_in(parser, meridian)?; // verus
            // prod: Some(Meridian {
            // prod: longitude: Measure {
                    // prod: value: as_f64(&meridian.children[0])?,
                    Some(as_f64(&meridian.children[0])?) // verus
                    // verus-mirror:end wkt_axis_meridian
        } else {
            None
        };
        Ok(meridian)
}
}

mod urn {
use super::*;

#[verifier::external_body]
fn cut_at<'a>(text: &'a str, letter: char) -> (parts: Vec<&'a str>)
    ensures
        parts@.len() > 0,
{
    text.split(letter).collect()
}

#[verifier::external_body]
fn starts_with(text: &str, prefix: &str) -> bool {
    text.starts_with(prefix)
}

#[verifier::external_body]
fn from_urn_derived(parts: &Vec<&str>) -> Result<u32, FactoryError>
    requires
        parts@.len() == 4,
{
    unimplemented!()
}

#[verifier::external_body]
fn crs_of(authority: &str, code: &str) -> Result<u32, FactoryError> {
    unimplemented!()
}

fn crs_from_urn_combination(text: &str) -> Result<u32, FactoryError> {
    // verus-mirror:start json_urn_parts
    // prod: let parts: Vec<&str> = text.split(',').collect();
    let parts: Vec<&str> = cut_at(text, ','); // verus
    if parts.len() == 4
        // prod: && parts[1].starts_with("crs:")
        // prod: && parts[2].starts_with("cs:")
        // prod: && parts[3].starts_with("coordinateOperation:")
        && starts_with(parts[1], "crs:") && starts_with(parts[2], "cs:") && starts_with(parts[3], "coordinateOperation:") // verus
    {
        // prod: return crs_from_urn_derived(&parts, db);
        return from_urn_derived(&parts); // verus
    }
    let mut components = Vec::new();
    // prod: let mut name = String::new();
    // prod: for part in &parts[1..] {
    // verus-begin
    let named = &parts.as_slice()[1..];
    for at in 0..named.len() {
        let part = &named[at];
    // verus-end
        // prod: let tokens: Vec<&str> = part.split(':').collect();
        let tokens: Vec<&str> = cut_at(*part, ':'); // verus
        if tokens.len() != 4 {
            // prod: return Err(FactoryError::Format(format!(
            // prod: "invalid crs component: {part}"
            // prod: )));
            return Err(refused()); // verus
        }
        // prod: if tokens[0] != "crs" {
        if !reads(tokens[0], "crs") { // verus
            // prod: return Err(FactoryError::Format(format!(
            // prod: "unexpected object type: {}",
            // prod: tokens[0]
            // prod: )));
            return Err(refused()); // verus
        }
        // prod: let crs = AuthorityFactory::create(db, tokens[1])
        // prod: .create_coordinate_reference_system(tokens[3])?;
        // prod: if !name.is_empty() {
        // prod: name.push_str(" + ");
        // prod: }
        // prod: name.push_str(crs.name());
        let crs = crs_of(tokens[1], tokens[3])?; // verus
        components.push(crs);
    }
    // verus-mirror:end json_urn_parts
    Ok(0)
}
}

mod engine {
use super::*;

pub struct Item {
    used: bool,
}

impl Item {
    #[verifier::external_body]
    fn new(key: &str, value: Option<String>, text: &str, visible: bool) -> Item {
        unimplemented!()
    }

    fn mark_used(&mut self) {
        self.used = true;
    }
}

pub struct Params {
    pub items: Vec<Item>,
}

#[verifier::external_body]
fn key_and_value(text: &str) -> (&str, Option<String>) {
    unimplemented!()
}

#[verifier::external_body]
fn is_inhibited(params: &Params) -> bool {
    unimplemented!()
}

impl Params {
    #[verifier::external_body]
    fn contains(&self, key: &str) -> bool {
        unimplemented!()
    }

    // verus-mirror:start engine_params_append
    // prod: fn append(&mut self, text: &str, visible: bool) -> usize {
    // verus-begin
    fn append(&mut self, text: &str, visible: bool) -> (at: usize)
        ensures
            at < final(self).items@.len(),
    {
    // verus-end
        // prod: let (key, value) = match text.split_once('=') {
        // prod: Some((key, value)) => (key, Some(value.to_owned())),
        // prod: None => (text, None),
        // prod: };
        let (key, value) = key_and_value(text); // verus
        self.items.push(Item::new(key, value, text, visible));
        self.items.len() - 1
    }
    // verus-mirror:end engine_params_append
}

// verus-mirror:start engine_default_ellipsoid
fn append_default_ellipsoid(params: &mut Params) {
    // prod: if DEFAULTS_INHIBITED.iter().any(|key| params.flag(key)) {
    if is_inhibited(params) { // verus
        return;
    }
    let index = params.append("ellps=GRS80", false);
    if !params.contains("R") {
        params.items[index].mark_used();
    }
}
// verus-mirror:end engine_default_ellipsoid
}

mod cct {
use super::*;

pub struct Options {
    pub columns: [usize; 4],
    pub z: Option<f64>,
    pub t: Option<f64>,
}

pub struct Xyzt {
    x: f64,
    y: f64,
    z: f64,
    t: f64,
}

#[verifier::external_body]
fn leading_number(line: &str, column: usize) -> Option<f64> {
    unimplemented!()
}

#[verifier::external_body]
fn infinity() -> f64 {
    f64::INFINITY
}

fn parse_coord(line: &str, options: &Options) -> Option<Xyzt> {
    // verus-mirror:start cct_columns_read
    // prod: let read = |index: usize| -> Option<f64> {
    // prod: match leading_number(column(line, options.columns[index])) {
    // verus-begin
    let read = |index: usize| -> Option<f64>
        requires index < 4,
    {
        match leading_number(line, options.columns[index]) {
    // verus-end
            Some(value) if value.is_infinite() => None,
            Some(value) => Some(value),
            // prod: None => Some(f64::INFINITY),
            None => Some(infinity()), // verus
        }
    };
    let coord = Xyzt {
        x: read(0)?,
        y: read(1)?,
        // prod: z: options.z.map_or_else(|| read(2), Some)?,
        // prod: t: options.t.map_or_else(|| read(3), Some)?,
        z: match options.z { Some(z) => Some(z), None => read(2) }?, // verus
        t: match options.t { Some(t) => Some(t), None => read(3) }?, // verus
    };
    // verus-mirror:end cct_columns_read
    Some(coord)
}
}

} // verus!

fn main() {}
