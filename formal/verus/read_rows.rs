use vstd::prelude::*;

verus! {

global size_of usize == 8;

enum FactoryError {
    Invalid(String),
}

struct ObjectDomain {
    code: u32,
}

struct SqlValue {
    code: u32,
}

enum Order {
    Less,
    Equal,
    Greater,
}

struct DatabaseContext {
    code: u32,
}

impl DatabaseContext {
    #[verifier::external_body]
    fn six_columns(&self) -> (rows: Result<Vec<Vec<SqlValue>>, FactoryError>)
        ensures
            rows matches Ok(rows) ==> forall|at: int| 0 <= at < rows@.len() ==> (#[trigger] rows@[at])@.len() == 6,
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn nine_columns(&self, table: &str, authority: &String, code: &str) -> (rows: Result<Vec<Vec<SqlValue>>, FactoryError>)
        ensures
            rows matches Ok(rows) ==> forall|at: int| 0 <= at < rows@.len() ==> (#[trigger] rows@[at])@.len() == 9,
    {
        unimplemented!()
    }
}

#[verifier::external_body]
fn is_wgs84(table: &str, code: &str, authority: &String) -> bool {
    table == "geodetic_crs" && code == "4326" && authority == "EPSG"
}

#[verifier::external_body]
fn order_of(left: [&SqlValue; 3], right: [&SqlValue; 3]) -> Order {
    unimplemented!()
}

#[verifier::external_body]
fn sort_rows<F: Fn(&Vec<SqlValue>, &Vec<SqlValue>) -> Order>(rows: &mut Vec<Vec<SqlValue>>, order: F)
    requires
        forall|left: &Vec<SqlValue>, right: &Vec<SqlValue>|
            left@.len() == 9 && right@.len() == 9 ==> #[trigger] call_requires(order, (left, right)),
        forall|at: int| 0 <= at < old(rows)@.len() ==> (#[trigger] old(rows)@[at])@.len() == 9,
    ensures
        final(rows)@.len() == old(rows)@.len(),
        forall|at: int| 0 <= at < final(rows)@.len() ==> (#[trigger] final(rows)@[at])@.len() == 9,
{
    unimplemented!()
}

#[verifier::external_body]
fn domain_from_extent(
    description: &SqlValue,
    south: &SqlValue,
    north: &SqlValue,
    west: &SqlValue,
    east: &SqlValue,
    scope: &SqlValue,
) -> Result<ObjectDomain, FactoryError> {
    unimplemented!()
}

struct AuthorityFactory {
    db: DatabaseContext,
    authority: String,
}

impl AuthorityFactory {
    // verus-mirror:start factory_usages
    // prod: fn usages(&self, table: &str, code: &str) -> Result<Vec<ObjectDomain>, FactoryError> {
    // verus-begin
    fn usages(&self, table: &str, code: &str) -> (result: Result<Vec<ObjectDomain>, FactoryError>)
    {
    // verus-end
        // prod: let rows = if table == "geodetic_crs" && code == "4326" && self.authority == "EPSG" {
        let rows = if is_wgs84(table, code, &self.authority) { // verus
            // prod: self.db.query(
            // prod: "SELECT extent.description, extent.south_lat, extent.north_lat, extent.west_lon, \
            // prod: extent.east_lon, scope.scope FROM extent, scope \
            // prod: WHERE extent.code = '1262' AND scope.code = '1183'",
            // prod: &[],
            // prod: )?
            self.db.six_columns()? // verus
        } else {
            // prod: let mut rows = self.db.query(
            // prod: "SELECT extent.description, extent.south_lat, extent.north_lat, extent.west_lon, \
            // prod: extent.east_lon, scope.scope, \
            // prod: (CASE WHEN scope.scope LIKE '%large scale%' THEN 0 ELSE 1 END), \
            // prod: usage.auth_name, usage.code \
            // prod: FROM usage \
            // prod: JOIN extent ON usage.extent_auth_name = extent.auth_name AND usage.extent_code = extent.code \
            // prod: JOIN scope ON usage.scope_auth_name = scope.auth_name AND usage.scope_code = scope.code \
            // prod: WHERE object_table_name = ? AND object_auth_name = ? AND object_code = ? \
            // prod: AND NOT (usage.extent_auth_name = 'PROJ' AND usage.extent_code = 'EXTENT_UNKNOWN') \
            // prod: AND NOT (usage.scope_auth_name = 'PROJ' AND usage.scope_code = 'SCOPE_UNKNOWN')",
            // prod: &[table.to_owned(), self.authority.clone(), code.to_owned()],
            // prod: )?;
            let mut rows = self.db.nine_columns(table, &self.authority, code)?; // verus
            // prod: rows.sort_by(|left, right| {
            // prod: let score_left = left[6].text();
            // prod: let score_right = right[6].text();
            // prod: score_left
            // prod: .cmp(&score_right)
            // prod: .then_with(|| left[7].text().cmp(&right[7].text()))
            // prod: .then_with(|| left[8].text().cmp(&right[8].text()))
            // prod: });
            // verus-begin
            sort_rows(
                &mut rows,
                |left: &Vec<SqlValue>, right: &Vec<SqlValue>| -> Order
                    requires left@.len() == 9, right@.len() == 9,
                    { order_of([&left[6], &left[7], &left[8]], [&right[6], &right[7], &right[8]]) },
            );
            // verus-end
            rows
        };
        let mut domains = Vec::new();
        // prod: for row in rows {
        // verus-begin
        for at in 0..rows.len()
            invariant
                forall|at: int| 0 <= at < rows@.len() ==> (#[trigger] rows@[at])@.len() >= 6,
        {
            let row = &rows[at];
        // verus-end
            // prod: if let Ok(domain) = domain_from_extent(
            // prod: &row[0].text(),
            // prod: &row[1],
            // prod: &row[2],
            // prod: &row[3],
            // prod: &row[4],
            // prod: Some(&row[5].text()),
            // prod: ) {
            if let Ok(domain) = domain_from_extent(&row[0], &row[1], &row[2], &row[3], &row[4], &row[5]) { // verus
                domains.push(domain);
            }
        }
        Ok(domains)
    }
    // verus-mirror:end factory_usages
}

enum CreateError {
    Syntax(String),
    Rejected(u32),
}

#[verifier::external_body]
fn refused() -> CreateError {
    unimplemented!()
}

#[verifier::external_body]
fn starts_a_pipeline(part: &String, definition: &str) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn header_words(part: &String) -> Vec<String> {
    unimplemented!()
}

fn pipeline_header(parts: &Vec<String>, definition: &str) -> (header: Result<Vec<String>, CreateError>)
    requires
        parts@.len() > 0,
    ensures
        header is Ok ==> parts@.len() >= 2,
{
    // verus-mirror:start engine_pipeline_header
    // prod: if !parts[0].contains("proj=pipeline") || step_precedes_pipeline(definition) {
    if !starts_a_pipeline(&parts[0], definition) { // verus
        // prod: return Err(CreateError::Syntax(
        // prod: "+step found outside pipeline".to_owned(),
        // prod: ));
        return Err(refused()); // verus
    }
    if parts.len() < 2 {
        // prod: return Err(CreateError::rejected(
        // prod: crate::errno::PROJ_ERR_INVALID_OP_WRONG_SYNTAX,
        // prod: "",
        // prod: ));
        return Err(refused()); // verus
    }
    // `pipeline.cpp:439-452`: the header may not name an operation.
    // prod: let header = proj_words::words(&parts[0]);
    let header = header_words(&parts[0]); // verus
    // verus-mirror:end engine_pipeline_header
    Ok(header)
}

} // verus!

fn main() {}
