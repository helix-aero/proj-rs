use vstd::prelude::*;
use vstd::slice::*;
use vstd::string::*;
use vstd::utf8::*;

macro_rules! format {
    ($($part:tt)*) => {
        message()
    };
}

verus! {

global size_of usize == 8;

pub assume_specification[ <f64>::abs ](value: f64) -> f64;

pub assume_specification[ <f64>::floor ](value: f64) -> f64;

pub assume_specification[ <f64>::copysign ](a: f64, b: f64) -> f64;

pub assume_specification[ <f64>::atan2 ](a: f64, b: f64) -> f64;

pub assume_specification[ <f64>::is_sign_negative ](value: f64) -> bool;

pub assume_specification<T, U, F: FnOnce(T) -> U>[ Option::<T>::map_or ](option: Option<T>, other: U, change: F) -> (result: U)
    requires
        option matches Some(value) ==> call_requires(change, (value,)),
;

pub assume_specification<T, F: FnOnce(&T) -> bool>[ Option::<T>::filter ](option: Option<T>, test: F) -> (result: Option<T>)
    requires
        option matches Some(value) ==> call_requires(test, (&value,)),
    ensures
        result is Some ==> result == option,
;

pub assume_specification[ str::trim_start ](text: &str) -> &str;

pub assume_specification[ String::len ](text: &String) -> (bytes: usize)
    ensures
        bytes == encode_utf8(text@).len(),
;

pub assume_specification<I: std::slice::SliceIndex<str>>[ <str as std::ops::Index<I>>::index ](
    text: &str,
    range: I,
) -> (part: &<I as std::slice::SliceIndex<str>>::Output)
    ensures
        range.index_postcondition(text, part),
;

mod places {
    use super::*;

    pub proof fn first_scalar_ends_on_a_char(bytes: Seq<u8>)
        requires
            valid_utf8(bytes),
            bytes.len() > 0,
        ensures
            is_char_boundary(bytes, length_of_first_scalar(bytes)),
            0 < length_of_first_scalar(bytes) <= bytes.len(),
    {
        reveal_with_fuel(is_char_boundary, 2);
    }

    pub proof fn next_char(bytes: Seq<u8>, at: int)
        requires
            valid_utf8(bytes),
            is_char_boundary(bytes, at),
            0 <= at < bytes.len(),
        ensures
            bytes[at] < 0x80 ==> is_char_boundary(bytes, at + 1),
            bytes[at] == 0xC2 ==> at + 2 <= bytes.len() && is_char_boundary(bytes, at + 2),
            !is_continuation_byte(bytes[at]),
        decreases at,
    {
        is_char_boundary_iff_not_is_continuation_byte(bytes, at);
        if at == 0 {
            first_scalar_ends_on_a_char(bytes);
            reveal_with_fuel(valid_utf8, 2);
        } else {
            let first = length_of_first_scalar(bytes);
            let rest = pop_first_scalar(bytes);
            first_scalar_ends_on_a_char(bytes);
            reveal_with_fuel(is_char_boundary, 2);
            assert(at >= first) by {
                if at < first {
                    assert(!is_char_boundary(rest, at - first));
                }
            }
            assert(rest.len() == bytes.len() - first);
            assert(rest[at - first] == bytes[at]);
            next_char(rest, at - first);
        }
    }

    #[verifier::external_body]
    pub proof fn a_text_fits(text: &str)
        ensures
            text.spec_bytes().len() <= isize::MAX,
    {
    }

    pub broadcast proof fn a_text_is_whole_characters(text: &str)
        ensures
            #![trigger text.spec_bytes()]
            valid_utf8(text.spec_bytes()),
            is_char_boundary(text.spec_bytes(), 0),
            is_char_boundary(text.spec_bytes(), text.spec_bytes().len() as int),
            text.spec_bytes().len() <= isize::MAX,
    {
        a_text_fits(text);
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }

    pub proof fn a_cut_of_a_part(bytes: Seq<u8>, from: int, to: int, at: int)
        requires
            valid_utf8(bytes),
            0 <= from <= to <= bytes.len(),
            is_char_boundary(bytes, from),
            is_char_boundary(bytes, to),
            0 <= at <= to - from,
            is_char_boundary(bytes[from..to], at),
        ensures
            is_char_boundary(bytes, from + at),
    {
        lemma_valid_utf8_subrange(bytes, from, to);
        if at < to - from {
            is_char_boundary_iff_not_is_continuation_byte(bytes[from..to], at);
            assert(bytes[from..to][at] == bytes[from + at]);
            is_char_boundary_iff_not_is_continuation_byte(bytes, from + at);
        }
    }
}

use places::*;

broadcast use places::a_text_is_whole_characters;

#[verifier::external_body]
fn message() -> String {
    unimplemented!()
}

#[verifier::external_body]
fn minus(value: f64) -> f64 {
    -value
}

enum TransformError {
    OutsideDomain,
}

mod geodesic {
    use super::*;

    const QD: f64 = 90.0;

    const HD: f64 = 180.0;

    const TD: f64 = 360.0;

    const DEGREE: f64 = 0.017453292519943295;

    const GEOD_LATITUDE: u32 = 1 << 7;

    const GEOD_LONGITUDE: u32 = (1 << 8) | (1 << 3);

    const GEOD_DISTANCE: u32 = (1 << 10) | 1;

    const GEOD_AREA: u32 = (1 << 14) | (1 << 4);

    const GEOD_LONG_UNROLL: u32 = 1 << 15;

    #[verifier::external_body]
    fn remains(x: f64, y: f64) -> f64 {
        x % y
    }

    #[verifier::external_body]
    fn remainder_by(x: f64, y: f64) -> f64 {
        unimplemented!()
    }

    #[verifier::external_body]
    fn ang_diff(x: f64, y: f64) -> (f64, f64) {
        unimplemented!()
    }

    #[verifier::external_body]
    fn ang_normalize(x: f64) -> f64 {
        unimplemented!()
    }

    #[verifier::external_body]
    fn acc_add(sum: &mut [f64; 2], value: f64) {
    }

    #[verifier::external_body]
    fn not_a_number() -> f64 {
        f64::NAN
    }

    fn one_if(given: bool) -> (one: i32)
        ensures
            0 <= one <= 1,
    {
        if given {
            1
        } else {
            0
        }
    }

    #[derive(Clone, Copy)]
    pub enum Orientation {
        Clockwise,
        CounterClockwise,
    }

    #[derive(Clone, Copy)]
    pub enum AreaRange {
        Signed,
        Unsigned,
    }

    #[verifier::external_body]
    fn area_reduce(area: f64, area0: f64, crossings: i32, orientation: Orientation, range: AreaRange) -> f64 {
        unimplemented!()
    }

    #[verifier::external_body]
    fn acc_sum(sum: &[f64; 2], value: f64) -> f64 {
        unimplemented!()
    }

    #[verifier::external_body]
    fn area_reduce_acc(
        area: &mut [f64; 2],
        area0: f64,
        crossings: i32,
        orientation: Orientation,
        range: AreaRange,
    ) -> f64 {
        unimplemented!()
    }

    pub struct Edge {
        s12: f64,
        big_s12: f64,
        lat2: f64,
        lon2: f64,
    }

    pub struct Geodesic;

    impl Geodesic {
        #[verifier::external_body]
        fn gen_inverse(&self, lat1: f64, lon1: f64, lat2: f64, lon2: f64, want: u32) -> Edge {
            unimplemented!()
        }

        #[verifier::external_body]
        fn gen_direct(&self, lat1: f64, lon1: f64, azi1: f64, flags: u32, s12: f64, want: u32) -> Edge {
            unimplemented!()
        }

        #[verifier::external_body]
        fn ellipsoid_area(&self) -> f64 {
            unimplemented!()
        }
    }

    pub struct PolygonTotals {
        num: u32,
        area: Option<f64>,
        perimeter: f64,
    }

    pub struct Polygon {
        pub polyline: bool,
        pub lat0: f64,
        pub lon0: f64,
        pub lat: f64,
        pub lon: f64,
        pub perimeter: [f64; 2],
        pub area: [f64; 2],
        pub num: u32,
        pub crossings: i32,
    }

    // verus-mirror:start geodesic_remquo_quarter
    // prod: fn remquo_quarter(x: f64) -> (f64, u32) {
    // verus-begin
    fn remquo_quarter(x: f64) -> (result: (f64, u32))
        ensures
            result.1 < 4,
    {
    // verus-end
        // prod: let r2 = x % TD;
        let r2 = remains(x, TD); // verus
        let a = r2.abs();
        // The boundary between n = k and n = k + 1 is 45 + 90 k; on it the even one of the two.
        let mut n2 = 0_u32;
        for k in 0..4_u32
            // verus-begin
            invariant
                n2 <= 4,
            // verus-end
        {
            let boundary = QD / 2.0 + QD * f64::from(k);
            if a > boundary || (a == boundary && k % 2 == 1) {
                n2 = k + 1;
            }
        }
        let r = r2 - (QD * f64::from(n2)).copysign(r2);
        let r = if r == 0.0 { 0.0_f64.copysign(x) } else { r };
        // `n = 4 m + sign n2`: the low two bits come from the signed `n2`.
        let low = if r2.is_sign_negative() {
            (4 - n2 % 4) % 4
        } else {
            n2 % 4
        };
        (r, low)
    }
    // verus-mirror:end geodesic_remquo_quarter

    // verus-mirror:start geodesic_atan2dx
    fn atan2dx(y: f64, x: f64) -> f64 {
        let (mut x, mut y) = (x, y);
        let mut q = 0;
        if y.abs() > x.abs() {
            std::mem::swap(&mut x, &mut y);
            q = 2;
        }
        if x.is_sign_negative() {
            // prod: x = -x;
            x = minus(x); // verus
            q += 1;
        }
        let mut ang = y.atan2(x) / DEGREE;
        match q {
            1 => ang = HD.copysign(y) - ang,
            2 => ang = QD - ang,
            // prod: 3 => ang = -QD + ang,
            3 => ang = minus(QD) + ang, // verus
            _ => {}
        }
        ang
    }
    // verus-mirror:end geodesic_atan2dx

    // verus-mirror:start geodesic_transit
    // prod: fn transit(lon1: f64, lon2: f64) -> i32 {
    // verus-begin
    fn transit(lon1: f64, lon2: f64) -> (crossing: i32)
        ensures
            -1 <= crossing <= 1,
    {
    // verus-end
        // The longitude difference the way the inverse problem computes it.
        let lon12 = ang_diff(lon1, lon2).0;
        let lon1 = ang_normalize(lon1);
        let lon2 = ang_normalize(lon2);
        if lon12 > 0.0 && ((lon1 < 0.0 && lon2 >= 0.0) || (lon1 > 0.0 && lon2 == 0.0)) {
            1
        } else if lon12 < 0.0 && lon1 >= 0.0 && lon2 < 0.0 {
            -1
        } else {
            0
        }
    }
    // verus-mirror:end geodesic_transit

    // verus-mirror:start geodesic_transit_direct
    // prod: fn transit_direct(lon1: f64, lon2: f64) -> i32 {
    // verus-begin
    fn transit_direct(lon1: f64, lon2: f64) -> (crossing: i32)
        ensures
            -1 <= crossing <= 1,
    {
    // verus-end
        let lon1 = remainder_by(lon1, 2.0 * TD);
        let lon2 = remainder_by(lon2, 2.0 * TD);
        // prod: i32::from(!(lon2 >= 0.0 && lon2 < TD)) - i32::from(!(lon1 >= 0.0 && lon1 < TD))
        one_if(!(lon2 >= 0.0 && lon2 < TD)) - one_if(!(lon1 >= 0.0 && lon1 < TD)) // verus
    }
    // verus-mirror:end geodesic_transit_direct

    impl Polygon {
        pub open spec fn counted(&self) -> bool {
            self.num < i32::MAX - 2 && -self.num <= self.crossings <= self.num
        }

        // verus-mirror:start geodesic_polygon_add_point
        // prod: pub fn add_point(&mut self, g: &Geodesic, lat: f64, lon: f64) {
        // verus-begin
        pub fn add_point(&mut self, g: &Geodesic, lat: f64, lon: f64)
            requires
                old(self).counted(),
            ensures
                final(self).num <= old(self).num + 1,
                -final(self).num <= final(self).crossings <= final(self).num,
        {
        // verus-end
            if self.num == 0 {
                self.lat0 = lat;
                self.lat = lat;
                self.lon0 = lon;
                self.lon = lon;
            } else {
                let want = GEOD_DISTANCE | if self.polyline { 0 } else { GEOD_AREA };
                let edge = g.gen_inverse(self.lat, self.lon, lat, lon, want);
                acc_add(&mut self.perimeter, edge.s12);
                if !self.polyline {
                    acc_add(&mut self.area, edge.big_s12);
                    self.crossings += transit(self.lon, lon);
                }
                self.lat = lat;
                self.lon = lon;
            }
            self.num += 1;
        }
        // verus-mirror:end geodesic_polygon_add_point

        // verus-mirror:start geodesic_polygon_add_edge
        // prod: pub fn add_edge(&mut self, g: &Geodesic, azi: f64, s: f64) {
        // verus-begin
        pub fn add_edge(&mut self, g: &Geodesic, azi: f64, s: f64)
            requires
                old(self).counted(),
            ensures
                final(self).num <= old(self).num + 1,
                -final(self).num <= final(self).crossings <= final(self).num,
        {
        // verus-end
            if self.num == 0 {
                return;
            }
            let want = GEOD_LATITUDE | GEOD_LONGITUDE | if self.polyline { 0 } else { GEOD_AREA };
            let end = g.gen_direct(self.lat, self.lon, azi, GEOD_LONG_UNROLL, s, want);
            acc_add(&mut self.perimeter, s);
            if !self.polyline {
                acc_add(&mut self.area, end.big_s12);
                self.crossings += transit_direct(self.lon, end.lon2);
            }
            self.lat = end.lat2;
            self.lon = end.lon2;
            self.num += 1;
        }
        // verus-mirror:end geodesic_polygon_add_edge

        // verus-mirror:start geodesic_polygon_test_point
        pub fn test_point(
            &self,
            g: &Geodesic,
            lat: f64,
            lon: f64,
            orientation: Orientation,
            range: AreaRange,
        // prod: ) -> PolygonTotals {
        // verus-begin
        ) -> PolygonTotals
            requires
                self.counted(),
        {
        // verus-end
            let num = self.num + 1;
            if num == 1 {
                return PolygonTotals {
                    num,
                    area: (!self.polyline).then_some(0.0),
                    perimeter: 0.0,
                };
            }
            let mut perimeter = self.perimeter[0];
            let mut tempsum = if self.polyline { 0.0 } else { self.area[0] };
            let mut crossings = self.crossings;
            for i in 0..(if self.polyline { 1 } else { 2 })
                // verus-begin
                invariant
                    self.counted(),
                    -self.num - i <= crossings <= self.num + i,
                // verus-end
            {
                let (from_lat, from_lon) = if i == 0 {
                    (self.lat, self.lon)
                } else {
                    (lat, lon)
                };
                let (to_lat, to_lon) = if i != 0 {
                    (self.lat0, self.lon0)
                } else {
                    (lat, lon)
                };
                let want = GEOD_DISTANCE | if self.polyline { 0 } else { GEOD_AREA };
                let edge = g.gen_inverse(from_lat, from_lon, to_lat, to_lon, want);
                perimeter += edge.s12;
                if !self.polyline {
                    tempsum += edge.big_s12;
                    crossings += transit(from_lon, to_lon);
                }
            }
            if self.polyline {
                return PolygonTotals {
                    num,
                    area: None,
                    perimeter,
                };
            }
            PolygonTotals {
                num,
                area: Some(area_reduce(
                    tempsum,
                    g.ellipsoid_area(),
                    crossings,
                    orientation,
                    range,
                )),
                perimeter,
            }
        }
        // verus-mirror:end geodesic_polygon_test_point

        // verus-mirror:start geodesic_polygon_test_edge
        pub fn test_edge(
            &self,
            g: &Geodesic,
            azi: f64,
            s: f64,
            orientation: Orientation,
            range: AreaRange,
        // prod: ) -> PolygonTotals {
        // verus-begin
        ) -> PolygonTotals
            requires
                self.counted(),
        {
        // verus-end
            let num = self.num + 1;
            if num == 1 {
                return PolygonTotals {
                    num: 0,
                    // prod: area: (!self.polyline).then_some(f64::NAN),
                    area: (!self.polyline).then_some(not_a_number()), // verus
                    // prod: perimeter: f64::NAN,
                    perimeter: not_a_number(), // verus
                };
            }
            let mut perimeter = self.perimeter[0] + s;
            if self.polyline {
                return PolygonTotals {
                    num,
                    area: None,
                    perimeter,
                };
            }
            let mut tempsum = self.area[0];
            let mut crossings = self.crossings;
            let end = g.gen_direct(
                self.lat,
                self.lon,
                azi,
                GEOD_LONG_UNROLL,
                s,
                GEOD_LATITUDE | GEOD_LONGITUDE | GEOD_AREA,
            );
            tempsum += end.big_s12;
            crossings += transit_direct(self.lon, end.lon2);
            let closing = g.gen_inverse(
                end.lat2,
                end.lon2,
                self.lat0,
                self.lon0,
                GEOD_DISTANCE | GEOD_AREA,
            );
            perimeter += closing.s12;
            tempsum += closing.big_s12;
            crossings += transit(end.lon2, self.lon0);
            PolygonTotals {
                num,
                area: Some(area_reduce(
                    tempsum,
                    g.ellipsoid_area(),
                    crossings,
                    orientation,
                    range,
                )),
                perimeter,
            }
        }
        // verus-mirror:end geodesic_polygon_test_edge

        // verus-mirror:start geodesic_polygon_compute
        pub fn compute(
            &self,
            g: &Geodesic,
            orientation: Orientation,
            range: AreaRange,
        // prod: ) -> PolygonTotals {
        // verus-begin
        ) -> PolygonTotals
            requires
                self.counted(),
        {
        // verus-end
            if self.num < 2 {
                return PolygonTotals {
                    num: self.num,
                    area: (!self.polyline).then_some(0.0),
                    perimeter: 0.0,
                };
            }
            if self.polyline {
                return PolygonTotals {
                    num: self.num,
                    area: None,
                    perimeter: self.perimeter[0],
                };
            }
            let closing = g.gen_inverse(
                self.lat,
                self.lon,
                self.lat0,
                self.lon0,
                GEOD_DISTANCE | GEOD_AREA,
            );
            let perimeter = acc_sum(&self.perimeter, closing.s12);
            let mut total = self.area;
            acc_add(&mut total, closing.big_s12);
            let area = area_reduce_acc(
                &mut total,
                g.ellipsoid_area(),
                self.crossings + transit(self.lon, self.lon0),
                orientation,
                range,
            );
            PolygonTotals {
                num: self.num,
                area: Some(area),
                perimeter,
            }
        }
        // verus-mirror:end geodesic_polygon_compute
    }
}

mod tmerczoned {
    use super::*;

    const TAU: f64 = 6.283185307179586;

    struct Plane {
        east: f64,
        north: f64,
    }

    struct Zoned {
        zone_width: f64,
        offset: f64,
        ra: f64,
        overlap: bool,
    }

    #[verifier::external_body]
    fn whole_zone(value: f64) -> (zone: Result<i32, TransformError>)
        ensures
            zone matches Ok(zone) ==> i32::MIN < zone < i32::MAX,
    {
        unimplemented!()
    }

    impl Zoned {
        #[verifier::external_body]
        fn projected(&self, lam: f64, phi: f64) -> Result<Plane, TransformError> {
            unimplemented!()
        }

        #[verifier::external_body]
        fn inverse_in(&self, zone: i32, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
            unimplemented!()
        }

        #[verifier::external_body]
        fn longitude(&self, zone: i32, offset: f64) -> f64 {
            unimplemented!()
        }

        #[verifier::external_body]
        fn holds(&self, offset: f64) -> bool {
            unimplemented!()
        }

        // verus-mirror:start tmerczoned_forward
        fn forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
            let mut lam = lam;
            if lam < 0.0 {
                lam += TAU;
            }
            // Bias the lower bound inclusive and the upper bound exclusive.
            const EPS: f64 = 1e-12;
            let zone = whole_zone(lam / self.zone_width + EPS)? + 1;
            let center = (f64::from(zone) - 0.5) * self.zone_width;
            // prod: let xy = self
                // prod: .tmerc
                // prod: .forward_rad(lam - center, phi)
                // prod: .map_err(step_err)?;
            let xy = self.projected(lam - center, phi)?; // verus
            Ok((
                xy.east * self.ra + f64::from(zone) * self.offset,
                xy.north * self.ra,
            ))
        }
        // verus-mirror:end tmerczoned_forward

        // verus-mirror:start tmerczoned_inverse
        fn inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
            let zone = whole_zone(x / self.offset + 0.5)?;
            let (offset, lat) = self.inverse_in(zone, x, y)?;
            if self.overlap {
                // The easting may also be one of the next zone. Only a point that belongs to a single
                // zone has an answer.
                let local = x - f64::from(zone) * self.offset;
                let next = if local < 0.0 { zone - 1 } else { zone + 1 };
                if next >= 1 {
                    if let Ok((other, other_lat)) = self.inverse_in(next, x, y) {
                        if self.holds(other) {
                            if self.holds(offset) {
                                return Err(TransformError::OutsideDomain);
                            }
                            return Ok((self.longitude(next, other), other_lat));
                        }
                    }
                }
            }
            Ok((self.longitude(zone, offset), lat))
        }
        // verus-mirror:end tmerczoned_inverse
    }
}

mod grid_tiff {
    use super::*;

    struct Entry {
        tag: u16,
        kind: u16,
        n: u32,
        raw: u32,
    }

    #[verifier::external_body]
    fn ends_inside(end: u64, bytes: &[u8]) -> bool {
        usize::try_from(end).is_ok_and(|end| end <= bytes.len())
    }

    #[verifier::external_body]
    fn is_optional(tag: u16) -> bool {
        unimplemented!()
    }

    // verus-mirror:start grid_tiff_cut_off
    fn cut_off(entry: &Entry, bytes: &[u8]) -> bool {
        let item: u64 = match entry.kind {
            2 => 1,
            3 => 2,
            4 => 4,
            12 => 8,
            _ => return false,
        };
        // prod: let size = item * u64::from(entry.n);
        let size = item * entry.n as u64; // verus
        size > 4
            // prod: && OPTIONAL_TAGS.contains(&entry.tag)
            && is_optional(entry.tag) // verus
            // prod: && !usize::try_from(u64::from(entry.raw) + size).is_ok_and(|end| end <= bytes.len())
            && !ends_inside(entry.raw as u64 + size, bytes) // verus
    }
    // verus-mirror:end grid_tiff_cut_off
}

#[verifier::external_body]
fn after(text: &str, sign: char) -> Option<&str> {
    text.strip_prefix(sign)
}

#[verifier::external_body]
fn after_or(text: &str, sign: char) -> &str {
    text.strip_prefix(sign).unwrap_or(text)
}

#[verifier::external_body]
fn whole_of_digits(digits: &str) -> (value: Option<i64>)
    ensures
        value matches Some(value) ==> value >= 0,
{
    digits.parse::<i64>().ok()
}

mod insert {
    use super::*;

    #[verifier::external_body]
    fn first_digits(text: &str) -> (value: i64)
        ensures
            value >= 0,
    {
        unimplemented!()
    }

    // verus-mirror:start insert_atoi
    fn atoi(text: &str) -> i64 {
        let text = text.trim_start();
        // prod: let (negative, digits) = match text.strip_prefix('-') {
        let (negative, digits) = match after(text, '-') { // verus
            Some(rest) => (true, rest),
            // prod: None => (false, text.strip_prefix('+').unwrap_or(text)),
            None => (false, after_or(text, '+')), // verus
        };
        // prod: let value: i64 = digits
            // prod: .bytes()
            // prod: .take_while(u8::is_ascii_digit)
            // prod: .fold(0, |value, digit| {
                // prod: value
                    // prod: .saturating_mul(10)
                    // prod: .saturating_add(i64::from(digit - b'0'))
            // prod: });
        let value: i64 = first_digits(digits); // verus
        if negative {
            -value
        } else {
            value
        }
    }
    // verus-mirror:end insert_atoi
}

mod projsync {
    use super::*;

    #[verifier::external_body]
    fn digits_of(text: &str) -> String {
        text.chars().take_while(char::is_ascii_digit).collect()
    }

    // verus-mirror:start projsync_atoi
    fn atoi(text: &str) -> i64 {
        let trimmed = text.trim_start();
        // prod: let (sign, digits) = match trimmed.strip_prefix('-') {
        let (sign, digits) = match after(trimmed, '-') { // verus
            Some(rest) => (-1, rest),
            // prod: None => (1, trimmed.strip_prefix('+').unwrap_or(trimmed)),
            None => (1, after_or(trimmed, '+')), // verus
        };
        // prod: let number: String = digits.chars().take_while(char::is_ascii_digit).collect();
        let number: String = digits_of(digits); // verus
        // prod: number.parse::<i64>().map_or(0, |value| sign * value)
        whole_of_digits(&number).map_or(0, |value: i64| -> (signed: i64) requires -1 <= sign <= 1, value >= 0, { sign * value }) // verus
    }
    // verus-mirror:end projsync_atoi
}

mod proj_cli {
    use super::*;

    broadcast use super::places::a_text_is_whole_characters;

    #[verifier::external_body]
    fn end_of_digits(text: &str) -> (end: usize)
        ensures
            end <= text.spec_bytes().len(),
            is_char_boundary(text.spec_bytes(), end as int),
    {
        text.find(|ch: char| !ch.is_ascii_digit()).unwrap_or(text.len())
    }

    // verus-mirror:start proj_atoi
    fn atoi(text: &str) -> i64 {
        let trimmed = text.trim_start();
        // prod: let (sign, digits) = match trimmed.strip_prefix('-') {
        let (sign, digits) = match after(trimmed, '-') { // verus
            Some(rest) => (-1, rest),
            // prod: None => (1, trimmed.strip_prefix('+').unwrap_or(trimmed)),
            None => (1, after_or(trimmed, '+')), // verus
        };
        // prod: let end = digits
            // prod: .find(|ch: char| !ch.is_ascii_digit())
            // prod: .unwrap_or(digits.len());
        let end = end_of_digits(digits); // verus
        // prod: digits[..end].parse::<i64>().map_or(0, |value| sign * value)
        whole_of_digits(&digits[..end]).map_or(0, |value: i64| -> (signed: i64) requires -1 <= sign <= 1, value >= 0, { sign * value }) // verus
    }
    // verus-mirror:end proj_atoi

    struct ParamUse {
        text: String,
    }

    // verus-mirror:start monitor_push_list
    // prod: fn push_list<'a>(out: &mut String, items: impl Iterator<Item = &'a ParamUse>) {
    // verus-begin
    fn push_list(out: &mut String, items: &Vec<ParamUse>)
        requires
            forall|i: int| 0 <= i < items@.len() ==> encode_utf8(#[trigger] items@[i].text@).len() < 0x4000_0000_0000_0000,
    {
    // verus-end
        const LINE_LEN: usize = 72;
        out.push('#');
        let mut n = 1;
        // prod: for item in items
        for item in iter: items // verus
            // verus-begin
            invariant
                0 < n <= 0x4000_0000_0000_0002,
                iter.seq() == items@.as_ref(),
                forall|i: int| 0 <= i < items@.len() ==> encode_utf8(#[trigger] items@[i].text@).len() < 0x4000_0000_0000_0000,
            // verus-end
        {
            let l = item.text.len() + 1;
            if n + l > LINE_LEN {
                out.push_str("\n#");
                n = 2;
            }
            out.push_str(" +");
            out.push_str(&item.text);
            n += l;
        }
        if n > 1 {
            out.push('\n');
        }
    }
    // verus-mirror:end monitor_push_list

    struct Binary {
        input: bool,
        output: bool,
    }

    struct Options {
        binary: Binary,
        tag: u8,
    }

    impl Options {
        fn tag(&self) -> u8 {
            self.tag
        }
    }

    struct Job;

    #[verifier::external_body]
    fn next_line(input: &[u8], pos: &mut usize) -> (line: Option<Vec<u8>>)
        ensures
            line is Some ==> *old(pos) < *final(pos) <= input@.len(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn record(line: &[u8], options: &Options, job: &Job, error_seen: &mut bool) -> Vec<u8> {
        unimplemented!()
    }

    fn run(input: Vec<u8>, options: Options, job: Job, mut output: Vec<u8>, mut error_seen: bool) -> Vec<u8> {
        // verus-mirror:start proj_run_text
        let mut pos = 0;
        while let Some(line) = next_line(&input, &mut pos)
            // verus-begin
            decreases input@.len() - pos,
            // verus-end
        {
            if line.first() == Some(&options.tag()) {
                if !options.binary.output {
                    output.extend_from_slice(&line);
                }
                continue;
            }
            // prod: output.extend_from_slice(&record(&line, &options, &job, &mut error_seen));
            output.extend_from_slice(record(&line, &options, &job, &mut error_seen).as_slice()); // verus
        }
        // verus-mirror:end proj_run_text
        output
    }
}

mod dms {
    use super::*;

    #[verifier::external_body]
    fn non_finite(value: f64) -> Option<String> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn scientific_text(value: f64, digits: usize) -> String {
        unimplemented!()
    }

    #[verifier::external_body]
    fn exponent_of(text: &str) -> i64 {
        unimplemented!()
    }

    #[verifier::external_body]
    fn signed(precision: usize) -> (value: i64)
        ensures
            value == precision,
    {
        i64::try_from(precision).unwrap_or(1)
    }

    #[verifier::external_body]
    fn halves(text: &String) -> (&str, &str) {
        text.split_once('e').unwrap_or((text, "0"))
    }

    #[verifier::external_body]
    fn whole_or_zero(text: &str) -> i64 {
        text.parse().unwrap_or(0)
    }

    #[verifier::external_body]
    fn trim_fraction(text: &str) -> String {
        unimplemented!()
    }

    // verus-mirror:start dms_c_general
    // prod: fn c_general(value: f64, precision: usize) -> String {
    // verus-begin
    fn c_general(value: f64, precision: usize) -> String
        requires
            precision <= 1000,
    {
    // verus-end
        if let Some(text) = non_finite(value) {
            return text;
        }
        let p = precision.max(1);
        // prod: let scientific = format!("{value:.p$e}", p = p - 1);
        let scientific = scientific_text(value, p - 1); // verus
        // prod: let exponent: i64 = scientific
            // prod: .split_once('e')
            // prod: .and_then(|(_, e)| e.parse().ok())
            // prod: .unwrap_or(0);
        let exponent: i64 = exponent_of(&scientific); // verus
        // prod: let p = i64::try_from(p).unwrap_or(1);
        let p = signed(p); // verus
        if exponent < -4 || exponent >= p {
            // prod: let (mantissa, exponent) = scientific.split_once('e').unwrap_or((&scientific, "0"));
            let (mantissa, exponent) = halves(&scientific); // verus
            let mantissa = trim_fraction(mantissa);
            // prod: let exponent: i64 = exponent.parse().unwrap_or(0);
            let exponent: i64 = whole_or_zero(exponent); // verus
            let sign = if exponent < 0 { '-' } else { '+' };
            // prod: format!("{mantissa}e{sign}{:02}", exponent.unsigned_abs())
            format!("{mantissa}e{sign}{:02}", exponent) // verus
        } else {
            let fixed = usize::try_from(p - 1 - exponent).unwrap_or(0);
            trim_fraction(&format!("{value:.fixed$}"))
        }
    }
    // verus-mirror:end dms_c_general

    #[derive(Clone, Copy)]
    pub enum DmsSign {
        Hemisphere { positive: char, negative: char },
        Minus,
    }

    #[derive(Clone, Copy)]
    pub struct DmsFormat;

    #[verifier::external_body]
    fn letter_of(letter: char) -> Option<char> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn degrees_text(value: f64, letter: Option<char>, format: DmsFormat, room: usize) -> Vec<u8> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn text_of(bytes: &Vec<u8>) -> String {
        String::from_utf8_lossy(bytes).into_owned()
    }

    // verus-mirror:start dms_rtodms
    pub fn rtodms(angle: f64, sign: DmsSign, format: DmsFormat, max_len: usize) -> String {
        if max_len == 0 {
            return String::new();
        }
        let mut prefix = String::new();
        let mut room = max_len;
        let mut value = angle;
        let letter = match sign {
            DmsSign::Hemisphere { positive, negative } => {
                if angle < 0.0 {
                    // prod: value = -value;
                    value = minus(value); // verus
                    letter_of(negative)
                } else {
                    letter_of(positive)
                }
            }
            DmsSign::Minus => {
                if angle < 0.0 {
                    // prod: value = -value;
                    value = minus(value); // verus
                    prefix.push('-');
                    room -= 1;
                }
                None
            }
        };
        let body = degrees_text(value, letter, format, room);
        // prod: prefix.push_str(&String::from_utf8_lossy(&body));
        prefix.push_str(&text_of(&body)); // verus
        prefix
    }
    // verus-mirror:end dms_rtodms
}

mod gpu {
    use super::*;

    const PARAMS_BYTES: usize = 4096;

    const PROGRAM_BYTES: usize = 1024;

    struct Encoded {
        constants: Vec<f64>,
        instructions: Vec<[u32; 4]>,
    }

    struct Room {
        points: usize,
        params: usize,
        program: usize,
    }

    impl Room {
        // verus-mirror:start gpu_room_of
        // prod: fn of(program: &Encoded, points: usize) -> Self {
        // verus-begin
        fn of(program: &Encoded, points: usize) -> Self
            requires
                program.constants@.len() <= isize::MAX / 8,
                program.instructions@.len() <= isize::MAX / 16,
        {
        // verus-end
            // A constant is 8 bytes in either precision: an `f64`, or two `f32`.
            Self {
                points,
                params: (program.constants.len() * 8).max(PARAMS_BYTES),
                program: (program.instructions.len() * 16).max(PROGRAM_BYTES),
            }
        }
        // verus-mirror:end gpu_room_of
    }
}

mod utm {
    use super::*;

    struct GeographicCRS;

    impl GeographicCRS {
        #[verifier::external_body]
        fn epsg_4326() -> GeographicCRS {
            unimplemented!()
        }

        #[verifier::external_body]
        fn epsg_4267() -> GeographicCRS {
            unimplemented!()
        }

        #[verifier::external_body]
        fn epsg_4269() -> GeographicCRS {
            unimplemented!()
        }
    }

    #[verifier::external_body]
    fn equivalent(other: GeographicCRS) -> bool {
        unimplemented!()
    }

    fn identify_utm_zone(zone: i32, north: bool) -> (named: Option<(&'static str, GeographicCRS, i32)>)
        requires
            1 <= zone <= 60,
    {
    // verus-mirror:start identify_utm_zone_codes
    let (prefix, base_epsg, code) = if equivalent(GeographicCRS::epsg_4326()) {
        let base_code = if north { 32_600 } else { 32_700 };
        let code = base_code + zone;
        ("WGS 84 / UTM zone ", GeographicCRS::epsg_4326(), code)
    } else if ((1..=22).contains(&zone) || zone == 59 || zone == 60)
        && north
        && equivalent(GeographicCRS::epsg_4267())
    {
        let code = if zone >= 59 {
            3370 + zone - 59
        } else {
            26_700 + zone
        };
        ("NAD27 / UTM zone ", GeographicCRS::epsg_4267(), code)
    } else if ((1..=23).contains(&zone) || zone == 59 || zone == 60)
        && north
        && equivalent(GeographicCRS::epsg_4269())
    {
        let code = if zone >= 59 {
            3372 + zone - 59
        } else {
            26_900 + zone
        };
        ("NAD83 / UTM zone ", GeographicCRS::epsg_4269(), code)
    } else {
        return None;
    };
    // verus-mirror:end identify_utm_zone_codes
        Some((prefix, base_epsg, code))
    }

    enum UtmHemisphere {
        North,
        South,
    }

    enum FactoryError {
        Invalid(String),
    }

    struct OpProps {
        name: Option<String>,
        code_space: Option<String>,
        code: Option<String>,
    }

    impl OpProps {
        #[verifier::external_body]
        fn clone(&self) -> OpProps {
            unimplemented!()
        }
    }

    #[verifier::external_body]
    fn digits_text(value: i32) -> String {
        value.to_string()
    }

    fn create_utm_hemisphere(props: &OpProps, zone: i32, hemisphere: UtmHemisphere) -> Result<OpProps, FactoryError> {
        // verus-mirror:start buildop_create_utm_hemisphere
        // prod: if !(1..=60).contains(&zone) {
        if !(1 <= zone && zone <= 60) { // verus
            return Err(FactoryError::Invalid("Invalid zone number".to_owned()));
        }
        let mut props = props.clone();
        if props.name.is_none() {
            let letter = match hemisphere {
                UtmHemisphere::North => 'N',
                UtmHemisphere::South => 'S',
            };
            let base = match hemisphere {
                UtmHemisphere::North => 16_000,
                UtmHemisphere::South => 16_100,
            };
            props.name = Some(format!("UTM zone {zone}{letter}"));
            props.code_space = Some("EPSG".to_owned());
            // prod: props.code = Some((base + zone).to_string());
            props.code = Some(digits_text(base + zone)); // verus
        }
        // verus-mirror:end buildop_create_utm_hemisphere
        Ok(props)
    }
}

mod wkt {
    use super::*;

    #[verifier::external_body]
    fn c_exponent(text: &str) -> String {
        unimplemented!()
    }

    #[verifier::external_body]
    fn fitting(precision: usize, other: i32) -> (value: i32)
        ensures
            precision <= i32::MAX ==> value == precision,
            precision > i32::MAX ==> value == other,
    {
        i32::try_from(precision).unwrap_or(other)
    }

    fn not_under_zero(value: i32) -> (result: i32)
        ensures
            result >= 0,
    {
        if value > 0 {
            value
        } else {
            0
        }
    }

    #[verifier::external_body]
    fn scientific_text(value: f64, digits: usize) -> String {
        unimplemented!()
    }

    #[verifier::external_body]
    fn exponent_of(text: &str) -> i32 {
        unimplemented!()
    }

    fn format_g(value: f64, precision: usize) -> String
        requires
            precision <= 1000,
    {
    // verus-mirror:start wkt_format_g_digits
    let precision = precision.max(1);
    let negative = value.is_sign_negative();
    let abs = value.abs();
    let exp_digits = precision - 1;
    // prod: let scientific = format!("{abs:.exp_digits$e}");
    let scientific = scientific_text(abs, exp_digits); // verus
    // prod: let exponent = scientific
        // prod: .split('e')
        // prod: .nth(1)
        // prod: .and_then(|text| text.parse::<i32>().ok())
        // prod: .unwrap_or(0);
    let exponent = exponent_of(&scientific); // verus
    // prod: let mut body = if exponent < -4 || exponent >= i32::try_from(precision).unwrap_or(i32::MAX) {
    let mut body = if exponent < -4 || exponent >= fitting(precision, i32::MAX) { // verus
        c_exponent(&scientific)
    } else {
        // prod: let fraction = (i32::try_from(precision).unwrap_or(15) - 1 - exponent).max(0);
        let fraction = not_under_zero(fitting(precision, 15) - 1 - exponent); // verus
        let fraction = usize::try_from(fraction).unwrap_or(0);
        format!("{abs:.fraction$}")
    };
    // verus-mirror:end wkt_format_g_digits
        body
    }
}

mod projdb_pages {
    use super::*;

    const HEADER: usize = 32;

    const PAGE: usize = 4096;

    const DICTIONARY: usize = 8192;

    const STREAM: usize = 5120;

    struct DecompressorOxide;

    impl DecompressorOxide {
        fn new() -> DecompressorOxide {
            DecompressorOxide
        }
    }

    #[verifier::external_body]
    fn inflate(decoder: &mut DecompressorOxide, stream: &[u8], out: &mut Vec<u8>, from: usize) -> (written: Option<usize>)
        ensures
            final(out)@.len() == old(out)@.len(),
            written matches Some(written) ==> written <= old(out)@.len(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn inflate_whole(stream: &[u8], out: &mut Vec<u8>) -> Option<()> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn text_from(bytes: Vec<u8>) -> Option<String> {
        String::from_utf8(bytes).ok()
    }

    struct Pages {
        bytes: Vec<u8>,
        count: usize,
        groups: usize,
        triggers: usize,
    }

    impl Pages {
        spec fn wf(self) -> bool {
            HEADER + 4 * (self.count + 2 * self.groups + 2) + 0x100_0000 <= usize::MAX
        }

        #[verifier::external_body]
        fn part(&self, from: usize, to: usize) -> Option<&[u8]> {
            self.bytes.get(from..to)
        }

        #[verifier::external_body]
        fn stream<'a>(&self, from: usize, to: usize, scratch: &'a mut [u8; 5120]) -> Option<&'a [u8]> {
            unimplemented!()
        }

        #[verifier::external_body]
        fn entry(&self, index: usize) -> Option<(usize, usize, usize)>
            requires
                self.wf(),
                index <= self.count + 2 * self.groups,
        {
            unimplemented!()
        }

        fn group(&self, id: usize) -> Option<usize>
            requires
                self.wf(),
        {
            // verus-mirror:start pages_group
            if id >= self.groups {
                return None;
            }
            let mut scratch = [0; STREAM];
            let (_, from, to) = self.entry(self.count + 2 * id + 1)?;
            let mut window = vec![0; DICTIONARY + PAGE];
            let dictionary = inflate(
                &mut DecompressorOxide::new(),
                self.stream(from, to, &mut scratch)?,
                &mut window,
                0,
            )?;
            window.truncate(dictionary + PAGE);

            let (_, from, to) = self.entry(self.count + 2 * id)?;
            // prod: let mut decoder = Box::<DecompressorOxide>::default();
            let _ = (); // verus
            let header = self.stream(from, to, &mut scratch)?;
            // verus-mirror:end pages_group
            Some(header.len())
        }

        // verus-mirror:start pages_triggers
        // prod: pub(crate) fn triggers(&self) -> Option<String> {
        // verus-begin
        fn triggers(&self) -> Option<String>
            requires
                self.wf(),
        {
        // verus-end
            let (_, from, to) = self.entry(self.count + 2 * self.groups)?;
            let mut text = vec![0; self.triggers];
            // prod: inflate_whole(self.bytes.get(from..to)?, &mut text)?;
            inflate_whole(self.part(from, to)?, &mut text)?; // verus
            // prod: String::from_utf8(text).ok()
            text_from(text) // verus
        }
        // verus-mirror:end pages_triggers
    }
}

mod cs2cs {
    use super::*;

    broadcast use super::places::a_text_is_whole_characters;

    struct NumFmt {
        width: Option<usize>,
        zero_pad: bool,
    }

    #[verifier::external_body]
    fn after_sign(text: &str) -> (rest: Option<&str>)
        ensures
            rest matches Some(rest) ==> text.spec_bytes().len() == rest.spec_bytes().len() + 1 && text.spec_bytes()[0] < 0x80,
    {
        text.strip_prefix(['-', '+'])
    }

    // verus-mirror:start cs2cs_pad_number
    fn pad_number(body: &str, fmt: &NumFmt) -> String {
        // prod: let Some(width) = fmt.width.filter(|width| *width > 0) else {
        let Some(width) = fmt.width.filter(|width: &usize| *width > 0) else { // verus
            return body.to_owned();
        };
        if body.len() >= width {
            return body.to_owned();
        }
        if !fmt.zero_pad {
            return format!("{body:>width$}");
        }
        let pad = width - body.len();
        // prod: if let Some(rest) = body.strip_prefix(['-', '+']) {
        if let Some(rest) = after_sign(body) { // verus
            proof { next_char(body.spec_bytes(), 0); } // verus
            let sign = &body[..body.len() - rest.len()];
            format!("{sign}{:0>pad$}{rest}", "")
        } else {
            format!("{body:0>width$}")
        }
    }
    // verus-mirror:end cs2cs_pad_number
}

mod engine {
    use super::*;

    const PI: f64 = 3.141592653589793;

    pub struct Coord {
        pub x: f64,
        pub y: f64,
        pub z: f64,
        pub t: f64,
    }

    struct Frame {
        lam0: f64,
    }

    #[verifier::external_body]
    fn tokens(text: &str) -> Vec<&str> {
        text.split_whitespace().collect()
    }

    #[verifier::external_body]
    fn infinity() -> f64 {
        f64::INFINITY
    }

    #[verifier::external_body]
    fn not_a_number() -> f64 {
        f64::NAN
    }

    #[verifier::external_body]
    fn is_nan_word(token: &str) -> bool {
        token.eq_ignore_ascii_case("nan")
    }

    #[verifier::external_body]
    fn looks_like_an_angle(token: &str) -> bool {
        token.contains(['d', 'D', '\'', '"'])
    }

    #[verifier::external_body]
    fn assemble_dms(token: &str) -> Option<f64> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn proj_number(token: &str) -> Option<f64> {
        unimplemented!()
    }

    // verus-mirror:start engine_parse_gie_coord
    pub fn parse_gie_coord(text: &str) -> Option<(Coord, usize)> {
        let mut coord = Coord {
            x: 0.0,
            y: 0.0,
            z: 0.0,
            t: 0.0,
        };
        let mut count = 0;
        // prod: for token in text.split_whitespace()
        for token in tokens(text) // verus
            // verus-begin
            invariant
                0 <= count <= 4,
            // verus-end
        {
            if count == 4 {
                break;
            }
            let value = if token == "HUGE_VAL" {
                // prod: f64::INFINITY
                infinity() // verus
            // prod: } else if token.eq_ignore_ascii_case("nan") {
            } else if is_nan_word(token) { // verus
                // prod: f64::NAN
                not_a_number() // verus
            // prod: } else if token.contains('d')
                // prod: || token.contains('D')
                // prod: || token.contains('\'')
                // prod: || token.contains('"')
            // prod: {
            } else if looks_like_an_angle(token) { // verus
                let Some(parsed) = assemble_dms(token) else {
                    break;
                };
                parsed
            } else {
                let Some(parsed) = proj_number(token) else {
                    break;
                };
                parsed
            };
            match count {
                0 => coord.x = value,
                1 => coord.y = value,
                2 => coord.z = value,
                _ => coord.t = value,
            }
            count += 1;
        }
        if count < 2 {
            None
        } else {
            Some((coord, count))
        }
    }
    // verus-mirror:end engine_parse_gie_coord

    #[verifier::external_body]
    fn adjlon(lon: f64) -> f64 {
        unimplemented!()
    }

    #[verifier::external_body]
    fn last_zone_from(index: f64) -> (zone: i32)
        ensures
            0 <= zone < 60,
    {
        (0..60_i32).rev().find(|&zone| f64::from(zone) <= index).unwrap_or(0)
    }

    fn build_utm(frame: &Frame) -> (zone: i32)
        ensures
            1 <= zone <= 60,
    {
            // verus-mirror:start engine_build_utm_zone
            let index = ((adjlon(frame.lam0) + PI) * 30.0 / PI).floor();
            // prod: (0..60_i32)
                // prod: .rev()
                // prod: .find(|&zone| f64::from(zone) <= index)
                // prod: .unwrap_or(0)
            last_zone_from(index) // verus
                + 1
            // verus-mirror:end engine_build_utm_zone
    }

    fn set_grid_cache_max_size_mb(megabytes: Option<u32>) -> Option<u64> {
        match megabytes {
            None => None,
            // verus-mirror:start proj_grid_cache_size
            // prod: Some(mb) => Some(u64::from(mb) * 1024 * 1024),
            Some(mb) => Some(mb as u64 * 1024 * 1024), // verus
            // verus-mirror:end proj_grid_cache_size
        }
    }

    fn one_if(given: bool) -> (one: usize)
        ensures
            one <= 1,
    {
        if given {
            1
        } else {
            0
        }
    }

    fn degrees_text(fract: usize) -> usize
        requires
            fract < 9,
    {
        // verus-mirror:start dms_degrees_text_width
        // prod: let width = fract + 2 + usize::from(fract > 0);
        let width = fract + 2 + one_if(fract > 0); // verus
        // verus-mirror:end dms_degrees_text_width
        width
    }
}

mod bound {
    use super::*;

    struct Crs;

    struct CoordinateOperation;

    struct Transformation;

    impl Transformation {
        #[verifier::external_body]
        fn towgs84_lenient(&self) -> Option<[f64; 7]> {
            unimplemented!()
        }
    }

    #[verifier::external_body]
    fn helmert_for_towgs84(crs: &Crs, operation: CoordinateOperation) -> Option<Transformation> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn is_ballpark(transformation: &Transformation) -> bool {
        unimplemented!()
    }

    // verus-mirror:start bound_single_towgs84_candidate
    fn single_towgs84_candidate(
        crs: &Crs,
        operations: Vec<CoordinateOperation>,
    ) -> Option<Transformation> {
        let _count = operations.len(); // verus
        let mut count = 0_usize;
        let mut candidate = None;
        // prod: for operation in operations
        for operation in iter: operations // verus
            // verus-begin
            invariant
                count <= iter.index() <= iter.seq().len() <= usize::MAX,
            // verus-end
        {
            let Some(transformation) = helmert_for_towgs84(crs, operation) else {
                continue;
            };
            // prod: if transformation.name().starts_with("Ballpark geo") {
            if is_ballpark(&transformation) { // verus
                continue;
            }
            if transformation.towgs84_lenient().is_none() {
                continue;
            }
            if candidate.is_none() {
                count = 0;
                candidate = Some(transformation);
            }
            count += 1;
        }
        match candidate {
            Some(transformation) if count == 1 => Some(transformation),
            _ => None,
        }
    }
    // verus-mirror:end bound_single_towgs84_candidate
}

mod grid_info {
    use super::*;

    const MAX_SIZE: usize = 128;

    const ELASTICITY: usize = 10;

    struct Lookup;

    #[verifier::external_body]
    fn forget_first(entries: &mut Vec<Lookup>, count: usize)
        requires
            count <= old(entries)@.len(),
        ensures
            final(entries)@.len() == old(entries)@.len() - count,
    {
        entries.drain(..count);
    }

    fn insert(entries: &mut Vec<Lookup>)
        ensures
            final(entries)@.len() <= MAX_SIZE + ELASTICITY,
    {
        // verus-mirror:start grid_info_insert_bound
        if entries.len() > MAX_SIZE + ELASTICITY {
            let excess = entries.len() - MAX_SIZE;
            // prod: entries.drain(..excess);
            forget_first(entries, excess); // verus
        }
        // verus-mirror:end grid_info_insert_bound
    }
}

fn main() {
}

} // verus!
