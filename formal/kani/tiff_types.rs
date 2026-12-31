use super::super::raw_samples;
use super::*;
use crate::projections::gridshift::tiles::Coded;
use crate::projections::tiff_codec::predictor::Predictor;

fn any_order() -> ByteOrder {
    if kani::any() {
        ByteOrder::Little
    } else {
        ByteOrder::Big
    }
}

#[kani::proof]
#[kani::solver(cadical)]
#[kani::unwind(3)]
fn each_sample_type_accepted_is_one_that_is_read() {
    let bytes: [u8; 8] = kani::any();
    let (format, bits): (u32, u32) = (kani::any(), kani::any());
    let accepted = supported_sample(format, bits);
    kani::assume(accepted || bits <= 64);
    let len = bits as usize / 8;
    kani::assume(len > 0);
    let read = raw_samples(&bytes[..len], format, bits, any_order());
    assert!(read.is_ok_and(|samples| samples.len() == 1) == accepted);
    kani::cover!(accepted && bits == 64);
}

#[kani::proof]
fn the_predictor_chosen_fits_the_samples() {
    let (compression, predictor): (u32, u32) = (kani::any(), kani::any());
    let (format, bits): (u32, u32) = (kani::any(), kani::any());
    kani::assume(supported_sample(format, bits));
    let coded = coded_of(compression, predictor, bits, format);
    match coded {
        Some(Coded::Lzw(Predictor::Horizontal)) => assert!(format < 3 && bits <= 32),
        Some(Coded::Lzw(Predictor::Float)) => assert!(format == 3),
        Some(Coded::Lzw(Predictor::Plain)) => assert!(predictor == 1),
        Some(Coded::PackBits) => assert!(compression == 32_773),
        None => {}
    }
    assert!(coded.is_none() || !is_undecoded(compression));
    kani::cover!(matches!(coded, Some(Coded::Lzw(Predictor::Float))));
}
