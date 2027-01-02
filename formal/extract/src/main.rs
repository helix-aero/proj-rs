//! Translates the numeric Rust code of proj-rs to Lean 4.
//!
//! `cargo run --release -- <repository> [--check]` rewrites `formal/lean/ProjModel/Gen/**` and the ledger
//! `formal/coverage.tsv`: one line per function, with the reason when it is not translated. `--check`
//! writes nothing and fails when the files differ from the source.

mod console;
mod emit;
mod expr;
mod macros;
mod methods;
mod table;
mod ty;
mod world;

use std::collections::BTreeMap;
use std::path::PathBuf;

fn main() {
    // A long expression recurses deep.
    std::thread::Builder::new().stack_size(256 << 20).spawn(run).unwrap().join().unwrap();
}

fn run() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let check = args.iter().any(|a| a == "--check");
    let root = PathBuf::from(args.iter().find(|a| !a.starts_with("--")).cloned().unwrap_or(".".into()));
    let mut krate = table::Crate::load(&root.join("src"), &root);
    console::thread(&mut krate);
    let world = world::World::new(&krate);
    let files: BTreeMap<PathBuf, String> = emit::emit(&world);
    if std::env::var_os("PROJ_FORMAL_ONLY").is_some() {
        return;
    }
    let mut stale = Vec::new();
    let gen = root.join("formal/lean/ProjModel/Gen");
    if !check {
        let _ = std::fs::remove_dir_all(&gen);
    }
    for (path, text) in &files {
        let full = root.join("formal").join(path);
        if check {
            if std::fs::read_to_string(&full).ok().as_deref() != Some(text) {
                stale.push(path.display().to_string());
            }
            continue;
        }
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(&full, text).unwrap();
    }
    if !stale.is_empty() {
        eprintln!("formal: the model is not the one of the source, run `formal/check.sh --write`:");
        for s in stale {
            eprintln!("  {s}");
        }
        std::process::exit(1);
    }
}
