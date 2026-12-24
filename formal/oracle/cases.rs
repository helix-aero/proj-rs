//! Runs the operations of the `.gie` files of PROJ through this crate and writes what it computes, bit for bit.
//! `formal/lean/Oracle.lean` runs the same cases through the Lean model and compares (`formal/check.sh`).

use crate::engine::{Coord, Operation, TransformError};
use std::collections::BTreeSet;
use std::fmt::Write;
use std::path::Path;

/// xorshift64*: the same points on every run.
struct Random(u64);

impl Random {
    fn next(&mut self) -> f64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        let word = self.0.wrapping_mul(0x2545_F491_4F6C_DD1D);
        #[expect(clippy::cast_precision_loss, clippy::as_conversions, reason = "a random fraction")]
        let fraction = (word >> 11) as f64 / (1_u64 << 53) as f64;
        fraction
    }

    fn within(&mut self, low: f64, high: f64) -> f64 {
        low + (high - low) * self.next()
    }
}

/// The definitions and the points of a `.gie` file, whatever it expects of them.
fn read_gie(text: &str) -> Vec<(String, Vec<[f64; 4]>)> {
    let mut out: Vec<(String, Vec<[f64; 4]>)> = Vec::new();
    let mut open = false;
    for line in text.lines() {
        let line = line.split('#').next().unwrap_or("").trim();
        let (word, rest) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        match word {
            "operation" => {
                out.push((rest.trim().to_owned(), Vec::new()));
                open = true;
            }
            "accept" => {
                open = false;
                let mut point = [0.0; 4];
                let numbers: Vec<Option<f64>> =
                    rest.split_whitespace().take(4).map(|n| n.replace('_', "").parse().ok()).collect();
                if numbers.iter().all(Option::is_some) {
                    for (slot, number) in point.iter_mut().zip(numbers) {
                        *slot = number.unwrap_or(0.0);
                    }
                    if let Some(last) = out.last_mut() {
                        last.1.push(point);
                    }
                }
            }
            "expect" | "tolerance" | "roundtrip" | "direction" | "ignore" | "require_grid" | "echo" | "skip" => {
                open = false;
            }
            _ if open && !line.is_empty() && !line.starts_with('<') && !line.starts_with('-') && !line.starts_with('=') => {
                if let Some(last) = out.last_mut() {
                    last.0.push(' ');
                    last.0.push_str(line);
                }
            }
            _ => {}
        }
    }
    out
}

fn answer(result: &Result<Coord, TransformError>) -> String {
    match result {
        Ok(c) => format!(
            "{:016x} {:016x} {:016x} {:016x}",
            c.x.to_bits(),
            c.y.to_bits(),
            c.z.to_bits(),
            c.t.to_bits()
        ),
        Err(error) => format!("{error:?}"),
    }
}

fn write_case(out: &mut String, way: &str, c: Coord, result: &Result<Coord, TransformError>) {
    writeln!(
        out,
        "{way}\t{:016x} {:016x} {:016x} {:016x}\t{}",
        c.x.to_bits(),
        c.y.to_bits(),
        c.z.to_bits(),
        c.t.to_bits(),
        answer(result)
    )
    .expect("a string");
}

#[test]
#[ignore = "writes the cases of formal/check.sh"]
fn write_the_cases() {
    let target = std::env::var("PROJ_FORMAL_CASES").expect("PROJ_FORMAL_CASES: the file to write");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/gie");
    let mut files: Vec<_> = std::fs::read_dir(root)
        .expect("the gie files")
        .map(|entry| entry.expect("an entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "gie"))
        .collect();
    files.sort();
    let mut random = Random(0x9E37_79B9_7F4A_7C15);
    let mut seen = BTreeSet::new();
    let mut out = String::new();
    for file in files {
        for (definition, points) in read_gie(&std::fs::read_to_string(&file).expect("a gie file")) {
            if definition.contains(['\t', '\n']) || !seen.insert(definition.clone()) {
                continue;
            }
            let operation = match Operation::create(&definition) {
                Ok(operation) => {
                    writeln!(out, "create\t{definition}\tok").expect("a string");
                    operation
                }
                Err(error) => {
                    writeln!(out, "create\t{definition}\t{error}").expect("a string");
                    continue;
                }
            };
            let angular = operation.angular_input(false);
            let mut coords: Vec<Coord> = points
                .iter()
                .take(12)
                .map(|p| {
                    let turn = |v: f64| if angular { v.to_radians() } else { v };
                    Coord { x: turn(p[0]), y: turn(p[1]), z: p[2], t: p[3] }
                })
                .collect();
            for _ in 0..12 {
                coords.push(if angular {
                    Coord {
                        x: random.within(-3.2, 3.2),
                        y: random.within(-1.6, 1.6),
                        z: random.within(-100.0, 4000.0),
                        t: random.within(1980.0, 2030.0),
                    }
                } else {
                    Coord {
                        x: random.within(-7e6, 7e6),
                        y: random.within(-7e6, 7e6),
                        z: random.within(-7e6, 7e6),
                        t: random.within(1980.0, 2030.0),
                    }
                });
            }
            for c in coords {
                let result = operation.forward(c);
                write_case(&mut out, "forward", c, &result);
                if let Ok(there) = result {
                    write_case(&mut out, "inverse", there, &operation.inverse(there));
                }
                write_case(&mut out, "inverse", c, &operation.inverse(c));
            }
        }
    }
    std::fs::write(target, out).expect("the cases");
}
