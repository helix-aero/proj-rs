//! Scratch timing of small GPU calls.
use proj_rs::gpu::{GpuContext, GpuOptions};
use proj_rs::Proj;
use std::time::Instant;
fn main() {
    let t = Instant::now();
    let gpu = GpuContext::with_options(GpuOptions::default().with_min_points(0)).expect("gpu");
    println!("context {:?}", t.elapsed());
    let t = Instant::now();
    let proj = Proj::new_known_crs("EPSG:4326", "EPSG:32631", None).expect("proj");
    println!("proj {:?}", t.elapsed());
    for n in [1_000usize, 10_000, 100_000, 1_000_000, 16_000_000] {
        let pts: Vec<(f64, f64)> = (0..n).map(|i| (48.0 + (i % 1000) as f64 * 1e-3, 3.0 + (i % 777) as f64 * 1e-3)).collect();
        let mut best = f64::MAX; let mut first = 0.0;
        for k in 0..8 {
            let mut p = pts.clone();
            let t = Instant::now();
            let (_, r) = proj.convert_array_gpu(&mut p, &gpu).expect("ok");
            let s = t.elapsed().as_secs_f64();
            assert_eq!(r.cpu_points, 0, "{r:?}");
            if k == 0 { first = s; }
            best = best.min(s);
        }
        let mut p = pts.clone();
        let t = Instant::now();
        proj.convert_array(&mut p).expect("ok");
        let cpu = t.elapsed().as_secs_f64();
        println!("{n:>9} pts: first {:.3} ms, best {:.3} ms ({:.2} ns/pt), cpu 1 core {:.3} ms, held {} Mio", first*1e3, best*1e3, best*1e9/n as f64, cpu*1e3, gpu.held_bytes()>>20);
    }
}
