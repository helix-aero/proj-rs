use vstd::prelude::*;

verus! {

global size_of usize == 8;

enum CreateError {
    Illegal(String),
}

struct Params {
    code: u32,
}

impl Params {
    #[verifier::external_body]
    fn flag(&self, key: &str) -> bool {
        unimplemented!()
    }
}

struct AxisSwap {
    axis: [usize; 4],
    sign: [f64; 4],
    count: usize,
    plain_swap: bool,
}

impl AxisSwap {
    spec fn wf(self) -> bool {
        &&& 2 <= self.count <= 4
        &&& forall|slot: int| 0 <= slot < self.count ==> (#[trigger] self.axis@[slot]) < 4
        &&& forall|slot: int| self.count <= slot < 4 ==> (#[trigger] self.axis@[slot]) == slot + 4
    }
}

#[verifier::external_body]
fn refused() -> CreateError {
    unimplemented!()
}

#[verifier::external_body]
fn named(name: &str, expected: &str) -> bool {
    name == expected
}

#[verifier::external_body]
fn pieces_of<'a>(params: &'a Params) -> Result<Vec<&'a str>, CreateError> {
    unimplemented!()
}

#[verifier::external_body]
fn letters_of(params: &Params) -> Vec<char> {
    unimplemented!()
}

#[verifier::external_body]
fn minus_one() -> f64 {
    -1.0
}

#[verifier::external_body]
fn number_of(piece: &str) -> (f64, u32) {
    unimplemented!()
}

#[verifier::external_body]
fn is_one(value: f64) -> bool {
    value == 1.0
}

// verus-mirror:start axisswap_build
// prod: pub(crate) fn build(
// prod: name: &str,
// prod: params: &Params,
// prod: _frame: &Frame,
// prod: ) -> Result<Option<Box<dyn Step>>, CreateError> {
// verus-begin
fn build(
    name: &str,
    params: &Params,
) -> (result: Result<Option<AxisSwap>, CreateError>)
    ensures
        result matches Ok(Some(step)) ==> step.wf(),
{
// verus-end
    // prod: if name != "axisswap" {
    if !named(name, "axisswap") { // verus
        return Ok(None);
    }
    // `PJ_CONVERSION(axisswap)` (axisswap.cpp) and the `axis` check of `pj_init` (init.cpp:628-643):
    // PROJ's texts and codes.
    let has_order = params.flag("order");
    let has_axis = params.flag("axis");
    if has_order == has_axis {
        // prod: return Err(CreateError::rejected(
        // prod: crate::errno::PROJ_ERR_INVALID_OP_MUTUALLY_EXCLUSIVE_ARGS,
        // prod: "must provide EITHER 'order' OR 'axis' parameter.",
        // prod: ));
        return Err(refused()); // verus
    }
    // prod: let bad_order = || CreateError::illegal("axisswap: bad axis order");
    let bad_order = || refused(); // verus
    let mut axis = [4, 5, 6, 7];
    let mut sign = [1.0, 1.0, 1.0, 1.0];
    let count = if has_order {
        // prod: let order = params.text("order").unwrap_or("");
        // prod: if let Some(byte) = order.bytes().find(|byte| !b"1234-,".contains(byte)) {
        // prod: return Err(CreateError::illegal(format!(
        // prod: "unknown axis '{}'",
        // prod: char::from(byte)
        // prod: )));
        // prod: }
        // `while (*s != '\0' && n < 4)`: a fifth axis is not read, and a trailing comma ends the
        // list.
        // prod: let mut pieces: Vec<&str> = order.split(',').collect();
        // prod: if order.is_empty() || order.ends_with(',') {
        // prod: pieces.pop();
        // prod: }
        let pieces = pieces_of(params)?; // verus
        let mut count = 0usize;
        // prod: for piece in pieces {
        // verus-begin
        for at in 0..pieces.len()
            invariant
                count <= 4,
                forall|slot: int| 0 <= slot < count ==> (#[trigger] axis@[slot]) < 4,
                forall|slot: int| count <= slot < 4 ==> (#[trigger] axis@[slot]) == slot + 4,
        {
            let piece = pieces[at];
        // verus-end
            if count == 4 {
                break;
            }
            // `atoi`: it stops at a sign after the first place, and a piece that is not a number reads as 0, axis -1.
            // prod: let (side, digits) = match piece.strip_prefix('-') {
            // prod: Some(rest) => (-1.0, rest),
            // prod: None => (1.0, piece),
            // prod: };
            // prod: let digits = digits.split('-').next().unwrap_or("");
            // prod: let number: i32 = digits.parse().unwrap_or(0);
            let (side, number) = number_of(piece); // verus
            // prod: let index = match number.unsigned_abs() {
            let index = match number { // verus
                1 => 0,
                2 => 1,
                3 => 2,
                4 => 3,
                // prod: other => {
                // prod: return Err(CreateError::illegal(format!(
                // prod: "invalid axis '{}'",
                // prod: i64::from(other) - 1
                // prod: )))
                // prod: }
                _ => return Err(refused()), // verus
            };
            axis[count] = index;
            sign[count] = side;
            count += 1;
        }
        count
    } else {
        // prod: let letters = params.text("axis").unwrap_or("");
        // prod: let chars: Vec<char> = letters.chars().collect();
        let chars: Vec<char> = letters_of(params); // verus
        if chars.len() != 3 {
            // prod: return Err(CreateError::illegal("Invalid value for axis"));
            return Err(refused()); // verus
        }
        // prod: for (slot, letter) in chars.iter().enumerate() {
        // verus-begin
        for slot in 0..chars.len()
            invariant
                chars@.len() == 3,
                forall|place: int| 0 <= place < slot ==> (#[trigger] axis@[place]) < 4,
                forall|place: int| slot <= place < 4 ==> (#[trigger] axis@[place]) == place + 4,
        {
            let letter = &chars[slot];
        // verus-end
            let (index, flipped) = match letter {
                'e' => (0, false),
                'w' => (0, true),
                'n' => (1, false),
                's' => (1, true),
                'u' => (2, false),
                'd' => (2, true),
                // prod: _ => return Err(CreateError::illegal("Invalid value for axis")),
                _ => return Err(refused()), // verus
            };
            axis[slot] = index;
            // prod: sign[slot] = if flipped { -1.0 } else { 1.0 };
            sign[slot] = if flipped { minus_one() } else { 1.0 }; // verus
        }
        3
    };
    for left in 0..4 {
        for right in 0..4
            // verus-begin
            invariant
                left < 4,
            // verus-end
        {
            if left != right && axis[left] == axis[right] {
                // prod: return Err(CreateError::illegal("axisswap: duplicate axes specified"));
                return Err(refused()); // verus
            }
        }
    }
    let legal = match count {
        4 => true,
        // prod: 3 => axis[..3].iter().all(|index| *index < 3),
        3 => axis[0] < 3 && axis[1] < 3 && axis[2] < 3, // verus
        2 => axis[0] < 2 && axis[1] < 2,
        _ => false,
    };
    if !legal {
        return Err(bad_order());
    }
    // prod: let plain_swap = count == 2 && axis[0] == 1 && axis[1] == 0 && sign[0] == 1.0 && sign[1] == 1.0;
    let plain_swap = count == 2 && axis[0] == 1 && axis[1] == 0 && is_one(sign[0]) && is_one(sign[1]); // verus
    // prod: Ok(Some(Box::new(AxisSwap {
    Ok(Some(AxisSwap { // verus
        axis,
        sign,
        count,
        plain_swap,
    // prod: })))
    })) // verus
}
// verus-mirror:end axisswap_build

} // verus!

fn main() {}
