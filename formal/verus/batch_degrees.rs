use vstd::prelude::*;
use vstd::slice::*;

verus! {

const BATCH_CHUNK: usize = 256;

#[verifier::external_body]
fn zero() -> f64 {
    0.0
}

#[verifier::external_body]
fn to_degrees_chunk(radians: &[f64], degrees: &mut [f64; BATCH_CHUNK]) {
    unimplemented!()
}

struct Lcc {
    scale: f64,
}

impl Lcc {
    #[verifier::external_body]
    fn forward_batch(&self, lon_deg: &[f64], lat_deg: &[f64], east: &mut [f64], north: &mut [f64])
        requires
            lon_deg@.len() == lat_deg@.len() == old(east)@.len() == old(north)@.len(),
    {
        unimplemented!()
    }
}

struct LccBatch(Lcc);

impl LccBatch {
    fn forward(&self, lon_rad: &[f64], lat_rad: &[f64], east: &mut [f64], north: &mut [f64])
        requires
            lon_rad@.len() <= BATCH_CHUNK,
            lat_rad@.len() == old(east)@.len() == old(north)@.len() == lon_rad@.len(),
    {
        // verus-mirror:start lcc_batch_forward
        // prod: let (mut lon_deg, mut lat_deg) = ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
        let (mut lon_deg, mut lat_deg) = ([zero(); BATCH_CHUNK], [zero(); BATCH_CHUNK]); // verus
        to_degrees_chunk(lon_rad, &mut lon_deg);
        to_degrees_chunk(lat_rad, &mut lat_deg);
        let count = lon_rad.len();
        // prod: self.0
        // prod: .forward_batch(&lon_deg[..count], &lat_deg[..count], east, north);
        self.0.forward_batch(slice_subrange(&lon_deg, 0, count), slice_subrange(&lat_deg, 0, count), east, north); // verus
        // verus-mirror:end lcc_batch_forward
    }
}

struct Mercator {
    scale: f64,
}

impl Mercator {
    #[verifier::external_body]
    fn forward_batch(&self, lon_deg: &[f64], lat_deg: &[f64], east: &mut [f64], north: &mut [f64])
        requires
            lon_deg@.len() == lat_deg@.len() == old(east)@.len() == old(north)@.len(),
    {
        unimplemented!()
    }
}

struct MercBatch(Mercator);

impl MercBatch {
    fn forward(&self, lon_rad: &[f64], lat_rad: &[f64], east: &mut [f64], north: &mut [f64])
        requires
            lon_rad@.len() <= BATCH_CHUNK,
            lat_rad@.len() == old(east)@.len() == old(north)@.len() == lon_rad@.len(),
    {
        // verus-mirror:start merc_batch_forward
        // prod: let (mut lon_deg, mut lat_deg) = ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
        let (mut lon_deg, mut lat_deg) = ([zero(); BATCH_CHUNK], [zero(); BATCH_CHUNK]); // verus
        to_degrees_chunk(lon_rad, &mut lon_deg);
        to_degrees_chunk(lat_rad, &mut lat_deg);
        let count = lon_rad.len();
        // prod: self.0
        // prod: .forward_batch(&lon_deg[..count], &lat_deg[..count], east, north);
        self.0.forward_batch(slice_subrange(&lon_deg, 0, count), slice_subrange(&lat_deg, 0, count), east, north); // verus
        // verus-mirror:end merc_batch_forward
    }
}

} // verus!

fn main() {}
