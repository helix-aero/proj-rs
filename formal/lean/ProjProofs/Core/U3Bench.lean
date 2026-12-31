import ProjProofs.LemmasC
import ProjModel.Gen.bin.bench_main.s20
import ProjModel.Gen.bin.bench_main.billion.s21
import ProjModel.Gen.bin.gpu_bench_main

/-! # The benches: the pseudo random points, the median, the options -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.U3Bench

open LotC

variable {α : Type} [Num α]

/-- The state after `state` in `unit`. -/
def u3_next (state : Int) : Int := (state * 6364136223846793005 + 1) % 2 ^ 64

/-- The state after `state` in `lcg`. -/
def u3_next_gpu (state : Int) : Int := (state * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

theorem u3_wrap_twice (a b : Int) : Rs.wrapU 64 (Rs.wrapU 64 a + b) = (a + b) % 2 ^ 64 := by
  unfold Rs.wrapU
  exact Int.emod_add_emod a (2 ^ 64) b

/-- The state goes to the next one of the congruence generator of 64 bits, and the number is the 53 high bits of it over 2^53. -/
theorem u3_unit (state : Int) :
    Gen.bin.bench_main.unit (α := α) state = ((Num.ofInt (u3_next state / 2 ^ 11) : α) / 9007199254740992.0, u3_next state) := by
  have h : Gen.bin.bench_main.unit (α := α) state = ((Num.ofInt (Rs.wrapU 64 (Rs.wrapU 64 (state * 6364136223846793005) + 1) / 2 ^ 11) : α) / 9007199254740992.0,
      Rs.wrapU 64 (Rs.wrapU 64 (state * 6364136223846793005) + 1)) := rfl
  rw [h, u3_wrap_twice]
  rfl

/-- The number of `unit` is in [0, 1), a multiple of 2^-53, and the new state fits in 64 bits. -/
theorem u3_unit_range (state : Int) :
    0 ≤ (Gen.bin.bench_main.unit (α := ℝ) state).1 ∧ (Gen.bin.bench_main.unit (α := ℝ) state).1 < 1 ∧
    0 ≤ (Gen.bin.bench_main.unit (α := ℝ) state).2 ∧ (Gen.bin.bench_main.unit (α := ℝ) state).2 < 2 ^ 64 := by
  rw [u3_unit]
  have h0 : 0 ≤ u3_next state := Int.emod_nonneg _ (by norm_num)
  have h1 : u3_next state < 2 ^ 64 := Int.emod_lt_of_pos _ (by norm_num)
  have q0 : 0 ≤ u3_next state / 2 ^ 11 := by omega
  have q1 : u3_next state / 2 ^ 11 < 2 ^ 53 := by omega
  have r0 : (0 : ℝ) ≤ ((u3_next state / 2 ^ 11 : ℤ) : ℝ) := by exact_mod_cast q0
  have r1 : ((u3_next state / 2 ^ 11 : ℤ) : ℝ) < 2 ^ 53 := by exact_mod_cast q1
  refine ⟨?_, ?_, h0, h1⟩
  · show 0 ≤ ((u3_next state / 2 ^ 11 : ℤ) : ℝ) / (9007199254740992.0 : ℝ)
    positivity
  · show ((u3_next state / 2 ^ 11 : ℤ) : ℝ) / (9007199254740992.0 : ℝ) < 1
    rw [div_lt_one (by norm_num)]
    norm_num at r1 ⊢
    exact r1

/-- `lcg` never panics: the number is the 32 high bits of the next state over 2^32, in every case. -/
theorem u3_lcg (state : Int) :
    Gen.bin.gpu_bench_main.lcg (α := α) state = ((Num.ofInt (u3_next_gpu state / 2 ^ 32) : α) / 4294967296.0, u3_next_gpu state) := by
  have h : Gen.bin.gpu_bench_main.lcg (α := α) state = (let s := Rs.wrapU 64 (Rs.wrapU 64 (state * 6364136223846793005) + 1442695040888963407)
      ((Num.ofInt ((if 0 ≤ s / 2 ^ 32 ∧ s / 2 ^ 32 ≤ (2 ^ 32 - 1) then Except.ok (s / 2 ^ 32) else Except.error ()).toOption.getD default) : α) / 4294967296.0, s)) := rfl
  rw [h, u3_wrap_twice]
  dsimp only
  have h0 : 0 ≤ u3_next_gpu state := Int.emod_nonneg _ (by norm_num)
  have h1 : u3_next_gpu state < 2 ^ 64 := Int.emod_lt_of_pos _ (by norm_num)
  have e : (state * 6364136223846793005 + 1442695040888963407) % 2 ^ 64 = u3_next_gpu state := rfl
  rw [e, ite_eq_left (by omega)]
  rfl

/-- The number of `lcg` is in [0, 1) and the new state fits in 64 bits. -/
theorem u3_lcg_range (state : Int) :
    0 ≤ (Gen.bin.gpu_bench_main.lcg (α := ℝ) state).1 ∧ (Gen.bin.gpu_bench_main.lcg (α := ℝ) state).1 < 1 ∧
    0 ≤ (Gen.bin.gpu_bench_main.lcg (α := ℝ) state).2 ∧ (Gen.bin.gpu_bench_main.lcg (α := ℝ) state).2 < 2 ^ 64 := by
  rw [u3_lcg]
  have h0 : 0 ≤ u3_next_gpu state := Int.emod_nonneg _ (by norm_num)
  have h1 : u3_next_gpu state < 2 ^ 64 := Int.emod_lt_of_pos _ (by norm_num)
  have q0 : 0 ≤ u3_next_gpu state / 2 ^ 32 := by omega
  have q1 : u3_next_gpu state / 2 ^ 32 < 2 ^ 32 := by omega
  have r0 : (0 : ℝ) ≤ ((u3_next_gpu state / 2 ^ 32 : ℤ) : ℝ) := by exact_mod_cast q0
  have r1 : ((u3_next_gpu state / 2 ^ 32 : ℤ) : ℝ) < 2 ^ 32 := by exact_mod_cast q1
  refine ⟨?_, ?_, h0, h1⟩
  · show 0 ≤ ((u3_next_gpu state / 2 ^ 32 : ℤ) : ℝ) / (4294967296.0 : ℝ)
    positivity
  · show ((u3_next_gpu state / 2 ^ 32 : ℤ) : ℝ) / (4294967296.0 : ℝ) < 1
    rw [div_lt_one (by norm_num)]
    norm_num at r1 ⊢
    exact r1

theorem u3_walk {σ β : Type} (step : σ → σ) (out : σ → β) (n : Nat) (s0 : σ) (f : Int → σ × Array β → Id (ForInStep (σ × Array β)))
    (hf : ∀ i s, f i s = .yield (step s.1, s.2.push (out s.1))) :
    Id.run (forIn (Rs.rangeI 0 n) (s0, #[]) f) = (step^[n] s0, (Array.range n).map fun k => out (step^[k] s0)) := by
  refine range_inv 0 n (by omega) _ _ (fun i s => s = (step^[i.toNat] s0, (Array.range i.toNat).map fun k => out (step^[k] s0)))
    (fun s => s = (step^[n] s0, (Array.range n).map fun k => out (step^[k] s0))) (by simp) (by simp) ?_
  rintro i s i0 i1 rfl
  refine Or.inr ⟨_, hf _ _, ?_⟩
  have e : (i + 1).toNat = i.toNat + 1 := by omega
  rw [e, Function.iterate_succ_apply', Array.range_succ]
  simp

theorem u3_walk_two {σ β γ : Type} (step : σ → σ) (out : σ → β) (out' : σ → γ) (n : Nat) (s0 : σ)
    (f : Int → σ × Array β × Array γ → Id (ForInStep (σ × Array β × Array γ)))
    (hf : ∀ i s, f i s = .yield (step s.1, s.2.1.push (out s.1), s.2.2.push (out' s.1))) :
    Id.run (forIn (Rs.rangeI 0 n) (s0, #[], #[]) f) =
      (step^[n] s0, (Array.range n).map (fun k => out (step^[k] s0)), (Array.range n).map fun k => out' (step^[k] s0)) := by
  refine range_inv 0 n (by omega) _ _ (fun i s => s = (step^[i.toNat] s0, (Array.range i.toNat).map (fun k => out (step^[k] s0)), (Array.range i.toNat).map fun k => out' (step^[k] s0)))
    (fun s => s = (step^[n] s0, (Array.range n).map (fun k => out (step^[k] s0)), (Array.range n).map fun k => out' (step^[k] s0))) (by simp) (by simp) ?_
  rintro i s i0 i1 rfl
  refine Or.inr ⟨_, hf _ _, ?_⟩
  have e : (i + 1).toNat = i.toNat + 1 := by omega
  rw [e, Function.iterate_succ_apply', Array.range_succ]
  simp

/-- The longitude number `k` of `grid`. -/
def u3_lon (seed : Int) (lon : α × α) (k : Nat) : α := lon.1 + (Gen.bin.bench_main.unit (α := α) (u3_next^[2 * k] seed)).1 * (lon.2 - lon.1)

/-- The latitude number `k` of `grid`. -/
def u3_lat (seed : Int) (lat : α × α) (k : Nat) : α := lat.1 + (Gen.bin.bench_main.unit (α := α) (u3_next^[2 * k + 1] seed)).1 * (lat.2 - lat.1)

theorem u3_twice {σ : Type} (g : σ → σ) (k : Nat) (s : σ) : (fun s => g (g s))^[k] s = g^[2 * k] s := by
  rw [Function.iterate_mul]; rfl

/-- `grid` gives a million longitudes and a million latitudes: the point number k takes the numbers 2k and 2k + 1 of the generator, the first across the longitudes, the second across the latitudes. -/
theorem u3_grid (seed : Int) (lon lat : α × α) :
    Gen.bin.bench_main.grid seed lon lat = ((Array.range 1000000).map (u3_lon seed lon), (Array.range 1000000).map (u3_lat seed lat)) := by
  have g : ∀ n : Nat, n = 1000000 → Gen.bin.bench_main.grid seed lon lat = ((Array.range n).map (u3_lon seed lon), (Array.range n).map (u3_lat seed lat)) := by
    intro n hn
    unfold Gen.bin.bench_main.grid Gen.bin.bench_main.N
    dsimp only [id_pure, id_run]
    have hz : (1000000 : Int) = (n : Int) := by omega
    rw [hz, id_bind, u3_walk_two (fun s => u3_next (u3_next s)) (fun s => lon.1 + (Gen.bin.bench_main.unit (α := α) s).1 * (lon.2 - lon.1))
      (fun s => lat.1 + (Gen.bin.bench_main.unit (α := α) (u3_next s)).1 * (lat.2 - lat.1))]
    · dsimp only
      congr 1
      · congr 1; funext k; unfold u3_lon; rw [u3_twice]
      · congr 1; funext k; unfold u3_lat; rw [u3_twice, Function.iterate_succ_apply']
    · intro i s
      have a1 : ∀ s, (Gen.bin.bench_main.unit (α := α) s).2 = u3_next s := by intro s; rw [u3_unit]
      simp only [a1]
  exact g _ rfl

theorem u3_in {a b u : ℝ} (h : a ≤ b) (h0 : 0 ≤ u) (h1 : u < 1) : a ≤ a + u * (b - a) ∧ a + u * (b - a) ≤ b := by
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h)]

/-- Over the reals every point of `grid` is in the box asked. -/
theorem u3_grid_box (seed : Int) (lon lat : ℝ × ℝ) (hx : lon.1 ≤ lon.2) (hy : lat.1 ≤ lat.2) :
    (∀ x ∈ (Gen.bin.bench_main.grid seed lon lat).1, lon.1 ≤ x ∧ x ≤ lon.2) ∧ ∀ y ∈ (Gen.bin.bench_main.grid seed lon lat).2, lat.1 ≤ y ∧ y ≤ lat.2 := by
  rw [u3_grid]
  constructor
  · intro x h
    obtain ⟨k, -, rfl⟩ := Array.mem_map.mp h
    exact u3_in hx (u3_unit_range _).1 (u3_unit_range _).2.1
  · intro x h
    obtain ⟨k, -, rfl⟩ := Array.mem_map.mp h
    exact u3_in hy (u3_unit_range _).1 (u3_unit_range _).2.1

/-- `scatter` gives `count` points, none for a count under 1: the point number k takes the numbers 2k and 2k + 1 of the generator started at 24301. -/
theorem u3_scatter (count : Int) (area : α × α × α × α) :
    Gen.bin.gpu_bench_main.scatter count area = (Array.range count.toNat).map fun k =>
      (area.1 + (area.2.1 - area.1) * (Gen.bin.gpu_bench_main.lcg (α := α) (u3_next_gpu^[2 * k] 24301)).1,
       area.2.2.1 + (area.2.2.2 - area.2.2.1) * (Gen.bin.gpu_bench_main.lcg (α := α) (u3_next_gpu^[2 * k + 1] 24301)).1) := by
  unfold Gen.bin.gpu_bench_main.scatter
  dsimp only [id_pure, id_run]
  have hz : Rs.rangeI 0 count = Rs.rangeI 0 (count.toNat : Int) := by unfold Rs.rangeI; congr 2; omega
  rw [hz, id_bind, u3_walk (fun s => u3_next_gpu (u3_next_gpu s)) (fun s => (area.1 + (area.2.1 - area.1) * (Gen.bin.gpu_bench_main.lcg (α := α) s).1,
       area.2.2.1 + (area.2.2.2 - area.2.2.1) * (Gen.bin.gpu_bench_main.lcg (α := α) (u3_next_gpu s)).1))]
  · dsimp only
    congr 1; funext k; rw [u3_twice, Function.iterate_succ_apply']
  · intro i s
    have a1 : ∀ s, (Gen.bin.gpu_bench_main.lcg (α := α) s).2 = u3_next_gpu s := by intro s; rw [u3_lcg]
    simp only [a1]

/-- Over the reals every point of `scatter` is in the area asked. -/
theorem u3_scatter_box (count : Int) (area : ℝ × ℝ × ℝ × ℝ) (hx : area.1 ≤ area.2.1) (hy : area.2.2.1 ≤ area.2.2.2) :
    ∀ p ∈ Gen.bin.gpu_bench_main.scatter count area, area.1 ≤ p.1 ∧ p.1 ≤ area.2.1 ∧ area.2.2.1 ≤ p.2 ∧ p.2 ≤ area.2.2.2 := by
  rw [u3_scatter]
  intro p h
  obtain ⟨k, -, rfl⟩ := Array.mem_map.mp h
  have a := u3_in hx (u3_lcg_range (u3_next_gpu^[2 * k] 24301)).1 (u3_lcg_range (u3_next_gpu^[2 * k] 24301)).2.1
  have b := u3_in hy (u3_lcg_range (u3_next_gpu^[2 * k + 1] 24301)).1 (u3_lcg_range (u3_next_gpu^[2 * k + 1] 24301)).2.1
  rw [mul_comm] at a b
  exact ⟨a.1, a.2, b.1, b.2⟩

/-- The two hundred thousand first points of the grid of seed 6 across France, longitude then latitude, and beside each one what the transform 4326 to 2154 gives for it. -/
theorem u3_facade_inputs :
    Gen.bin.bench_main.facade_inputs (α := α) =
      (let points := (Array.range 200000).map fun k => (u3_lon (α := α) 6 (-4.5, 8.0) k, u3_lat (α := α) 6 (41.5, 51.0) k)
       let to_lambert := (Gen.proj.Proj.new_known_crs (α := α) "EPSG:4326" "EPSG:2154" none).toOption.getD default
       (points, points.map fun p => (Gen.proj.Proj.convert (α := α) to_lambert p).toOption.getD default)) := by
  have g : ∀ n m : Nat, n ≤ m → Rs.slice (((Array.range m).map (u3_lon (α := α) 6 (-4.5, 8.0))).zip ((Array.range m).map (u3_lat (α := α) 6 (41.5, 51.0)))) 0 (n : Int)
      = (Array.range n).map fun k => (u3_lon (α := α) 6 (-4.5, 8.0) k, u3_lat (α := α) 6 (41.5, 51.0) k) := by
    intro n m h
    unfold Rs.slice
    apply Array.ext
    · simp; omega
    · intro i h1 h2
      simp
  unfold Gen.bin.bench_main.facade_inputs
  rw [u3_grid]
  dsimp only
  have := g 200000 1000000 (by norm_num)
  rw [show Gen.bin.bench_main.FACADE_N (α := α) = ((200000 : Nat) : Int) from rfl, this]

/-- The million source points are the points of `facade_inputs` taken in order, five times over. -/
theorem u3_source :
    Gen.bin.bench_main.billion.source (α := α) =
      (Array.range 1000000).map fun k => (u3_lon (α := α) 6 (-4.5, 8.0) (k % 200000), u3_lat (α := α) 6 (41.5, 51.0) (k % 200000)) := by
  have g : ∀ n m : Nat, 0 < m → ∀ h : Nat → α × α, (Rs.rangeI 0 (n : Int)).map (fun i => Rs.idx ((Array.range m).map h) (Int.tmod i (Int.ofNat ((Array.range m).map h).size)))
      = (Array.range n).map fun k => h (k % m) := by
    intro n m hm h
    apply Array.ext
    · simp
    · intro i h1 h2
      have e : (Int.tmod (0 + (i : Int)) (Int.ofNat ((Array.range m).map h).size)).toNat = i % m := by
        simp only [Array.size_map, Array.size_range, zero_add]
        show (Int.tmod (i : Int) (m : Int)).toNat = _
        rw [Int.tmod_eq_emod_of_nonneg (by omega)]
        omega
      have b : i % m < m := Nat.mod_lt _ hm
      simp only [Array.getElem_map, rangeI_get, Array.getElem_range]
      rw [idx_eq _ _ (by rw [e]; simpa using b)]
      simp only [e, Array.getElem_map, Array.getElem_range]
  unfold Gen.bin.bench_main.billion.source
  rw [u3_facade_inputs]
  exact g 1000000 200000 (by norm_num) _

/-- `refill` keeps the size of the buffer; its slot k gets the source point k moved east by pass times 1e-6, the latitude as it is, and the slots after the end of the source stay. -/
theorem u3_refill (buffer source : Array (α × α)) (pass : Int) :
    (Gen.bin.bench_main.billion.refill buffer source pass).size = buffer.size ∧ ∀ k (h : k < buffer.size),
      (Gen.bin.bench_main.billion.refill buffer source pass)[k]? =
        some (if hs : k < source.size then (source[k].1 + Num.ofInt pass * 1.0e-6, source[k].2) else buffer[k]) := by
  unfold Gen.bin.bench_main.billion.refill
  dsimp only [id_pure, id_run]
  rw [id_bind]
  refine range_inv 0 _ (by unfold Rs.imin; simp) _ _
    (fun i (s : Array (α × α)) => s.size = buffer.size ∧ ∀ k (h : k < buffer.size), s[k]? = some (if hs : (k : Int) < i ∧ k < source.size then (source[k].1 + Num.ofInt pass * 1.0e-6, source[k].2) else buffer[k]))
    (fun (s : Array (α × α)) => s.size = buffer.size ∧ ∀ k (h : k < buffer.size), s[k]? = some (if hs : k < source.size then (source[k].1 + Num.ofInt pass * 1.0e-6, source[k].2) else buffer[k])) ?_ ?_ ?_
  · refine ⟨rfl, fun k h => ?_⟩
    rw [dite_eq_right (by omega)]
    simp [h]
  · rintro s ⟨h1, h2⟩
    refine ⟨h1, fun k h => ?_⟩
    rw [h2 k h]
    congr 1
    unfold Rs.imin
    by_cases q : k < source.size
    · rw [dite_eq_left q, dite_eq_left ⟨by simp only [Int.ofNat_eq_natCast]; omega, q⟩]
    · rw [dite_eq_right q, dite_eq_right (fun r => q r.2)]
  · rintro i s i0 i1 ⟨h1, h2⟩
    unfold Rs.imin at i1
    simp only [Int.ofNat_eq_natCast] at i1
    refine Or.inr ⟨_, rfl, by simp [Rs.setIdx, h1], fun k h => ?_⟩
    unfold Rs.setIdx
    rw [Array.getElem?_setIfInBounds]
    by_cases q : i.toNat = k
    · subst q
      rw [ite_eq_left rfl, ite_eq_left (by omega), dite_eq_left ⟨by omega, by omega⟩, idx_eq _ _ (by omega)]
    · rw [ite_eq_right q, h2 k h]
      congr 1
      by_cases r : (k : Int) < i ∧ k < source.size
      · rw [dite_eq_left r, dite_eq_left ⟨by omega, r.2⟩]
      · rw [dite_eq_right r, dite_eq_right (fun t => r ⟨by omega, t.2⟩)]

/-- The two medians are one function: the values come back sorted, none lost, and the answer is the one at half the size. By definition. -/
theorem u3_median (values : Array α) :
    Gen.bin.bench_main.median values = Gen.bin.gpu_bench_main.median values ∧
    (Gen.bin.bench_main.median values).2.toList.Perm values.toList ∧
    (Gen.bin.bench_main.median values).1 = Rs.idx (Gen.bin.bench_main.median values).2 (values.size / 2) := by
  have e : Gen.bin.bench_main.median values = (Rs.idx (Rs.sortBy (fun x y => Rs.totalCmpF x y) values) (Int.tdiv (Int.ofNat (Rs.sortBy (fun x y => Rs.totalCmpF x y) values).size) 2),
    Rs.sortBy (fun x y => Rs.totalCmpF x y) values) := rfl
  have p : (Rs.sortBy (fun x y => Rs.totalCmpF x y) values).toList.Perm values.toList := by unfold Rs.sortBy; exact List.mergeSort_perm _ _
  refine ⟨rfl, by rw [e]; exact p, ?_⟩
  rw [e]
  dsimp only
  have : (Rs.sortBy (fun x y => Rs.totalCmpF x y) values).size = values.size := p.length_eq
  rw [this]
  exact congrArg _ (Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg values.size))

theorem u3_total_real (x y : ℝ) : (Rs.totalCmpF x y != .gt) = true ↔ x ≤ y := by
  unfold Rs.totalCmpF Rs.cmpF
  by_cases h : x < y
  · have : (if @LT.lt ℝ Num.toLT x y then some Ordering.lt else if Num.eq x y then some .eq else if @GT.gt ℝ Num.toLT x y then some .gt else none) = some .lt := ite_eq_left h
    rw [this]; simp [h.le]
  · by_cases g : x = y
    · have : (if @LT.lt ℝ Num.toLT x y then some Ordering.lt else if Num.eq x y then some .eq else if @GT.gt ℝ Num.toLT x y then some .gt else none) = some .eq := by
        rw [ite_eq_right h]; exact ite_eq_left g
      rw [this]; simp [g]
    · have l : y < x := lt_of_le_of_ne (not_lt.mp h) (Ne.symm g)
      have : (if @LT.lt ℝ Num.toLT x y then some Ordering.lt else if Num.eq x y then some .eq else if @GT.gt ℝ Num.toLT x y then some .gt else none) = some .gt := by
        rw [ite_eq_right h]; exact (ite_eq_right g).trans (ite_eq_left l)
      rw [this]; simp [l]

/-- Over the reals the values come back in increasing order. -/
theorem u3_median_sorted (values : Array ℝ) : (Gen.bin.bench_main.median values).2.toList.Pairwise (· ≤ ·) := by
  have e : (Gen.bin.bench_main.median values).2 = Rs.sortBy (fun x y => Rs.totalCmpF x y) values := rfl
  rw [e]
  unfold Rs.sortBy
  have := List.pairwise_mergeSort (le := fun x y : ℝ => Rs.totalCmpF x y != .gt)
    (fun a b c h1 h2 => (u3_total_real a c).mpr (le_trans ((u3_total_real a b).mp h1) ((u3_total_real b c).mp h2)))
    (fun a b => by
      rcases le_total a b with h | h
      · simp [(u3_total_real a b).mpr h]
      · simp [(u3_total_real b a).mpr h]) values.toList
  exact this.imp fun h => (u3_total_real _ _).mp h

/-- By definition: the seconds in nanoseconds, over the number of points. -/
theorem u3_ns_per_point (seconds : α) (points : Int) :
    Gen.bin.gpu_bench_main.ns_per_point seconds points = seconds * 1.0e9 / Num.ofInt points := rfl

/-- What the words of the command ask, one after the other; nothing where the program panics: a word it does not know, `--sizes` with no list, a size that is no count. -/
def u3_asked : Gen.bin.gpu_bench_main.Options → List String → Option Gen.bin.gpu_bench_main.Options
  | o, [] => some o
  | o, "--sizes" :: list :: rest =>
    match ((Rs.split list (Rs.pChar ',')).toList.map fun size => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim size)).toOption).mapM id with
    | some sizes => u3_asked { o with sizes := sizes.toArray } rest
    | none => none
  | o, word :: rest =>
    if word = "--quick" then u3_asked { sizes := #[100000, 1000000], cpu_points := 200000 } rest
    else if word = "--big" then u3_asked { o with sizes := #[1000000, 4000000, 16000000] } rest
    else none

theorem u3_mapM_get (l : List String) (r : List Int) (h : (l.map fun size => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim size)).toOption).mapM id = some r) :
    r = l.map fun size => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim size)).toOption.getD default := by
  induction l generalizing r with
  | nil => simp at h; subst h; rfl
  | cons a l ih =>
    rw [List.map_cons, List.mapM_cons] at h
    cases q : (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim a)).toOption with
    | none => rw [q] at h; cases h
    | some v =>
      rw [q] at h
      cases p : (l.map fun size => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim size)).toOption).mapM id with
      | none => rw [p] at h; cases h
      | some t =>
        rw [p] at h
        have h := Option.some.inj h
        subst h
        rw [List.map_cons, q, ih t p]
        rfl

theorem u3_loop {σ τ : Type} {x : Id σ} {k : σ → Id τ} {Q : σ → Prop} {r : τ} (h : Q (Id.run x)) (hk : ∀ s, Q s → k s = r) : (x >>= k) = r := hk _ h

theorem u3_head {β : Type} (l : List β) : Rs.getO l.toArray 0 = l.head? := by cases l <;> simp [Rs.getO]
theorem u3_tail {β : Type} (l : List β) : Rs.slice l.toArray 1 (Int.ofNat l.toArray.size) = l.tail.toArray := by
  unfold Rs.slice
  cases l <;> simp

/-- The options are what the words ask, one after the other, from three sizes and a million points of the processor; where `u3_asked` gives nothing the program panics and the model says nothing. The words come from the outside, under a million of them. -/
theorem u3_parse_args (o : Gen.bin.gpu_bench_main.Options) (few : (Gen.outside.arguments (α := α)).size < Rs.loopFuel)
    (h : u3_asked { sizes := #[100000, 1000000, 4000000], cpu_points := 1000000 } (Gen.outside.arguments (α := α)).toList.tail = some o) :
    Gen.bin.gpu_bench_main.parse_args (α := α) = o := by
  unfold Gen.bin.gpu_bench_main.parse_args
  dsimp only [id_pure, id_run]
  obtain ⟨words, hw⟩ : ∃ l : List String, Gen.outside.arguments (α := α) = l.toArray := ⟨_, Array.toArray_toList.symm⟩
  rw [hw] at h few ⊢
  rw [u3_tail]
  have hl : words.tail.length < Rs.loopFuel := by simp at few ⊢; omega
  simp only [List.toList_toArray] at h
  revert h hl
  generalize words.tail = l
  generalize ({ sizes := #[100000, 1000000, 4000000], cpu_points := 1000000 } : Gen.bin.gpu_bench_main.Options) = o0
  intro h hl
  refine u3_loop (Q := fun s => s.1 = none ∧ s.2.1 = o) (while_inv Rs.loopFuel (none, o0, l.toArray) _ (fun s => ∃ l o1, s = (none, o1, l.toArray) ∧ u3_asked o1 l = some o)
    (fun s => s.1 = none ∧ s.2.1 = o) (fun s => s.2.2.size) ⟨l, o0, rfl, h⟩ (by simpa using hl) ?_) (by rintro ⟨s1, s2, s3⟩ ⟨h1, h2⟩; dsimp only at h1 h2 ⊢; subst h1 h2; rfl)
  rintro i s ⟨l, o1, rfl, h⟩
  dsimp only
  rw [u3_head, u3_tail]
  cases l with
  | nil => exact Or.inl ⟨_, rfl, rfl, Option.some.inj h⟩
  | cons word rest =>
    dsimp only [List.head?_cons, List.tail_cons]
    refine Or.inr ?_
    by_cases c1 : word = "--quick"
    · subst c1
      refine ⟨_, rfl, ⟨rest, _, rfl, ?_⟩, by simp⟩
      rw [u3_asked, ite_eq_left rfl] at h
      · exact h
      · intro a b; simp
    · by_cases c2 : word = "--big"
      · subst c2
        refine ⟨_, rfl, ⟨rest, _, rfl, ?_⟩, by simp⟩
        rw [u3_asked, ite_eq_right (by decide), ite_eq_left rfl] at h
        · exact h
        · intro a b; simp
      · by_cases c3 : word = "--sizes"
        · subst c3
          cases rest with
          | nil =>
            rw [u3_asked, ite_eq_right (by decide), ite_eq_right (by decide)] at h
            · cases h
            · intro a b; simp
          | cons list rest =>
            rw [u3_asked] at h
            rw [u3_head, u3_tail]
            dsimp only [List.head?_cons, List.tail_cons, Option.getD_some]
            cases q : ((Rs.split list (Rs.pChar ',')).toList.map fun size => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim size)).toOption).mapM id with
            | none => rw [q] at h; cases h
            | some sizes =>
              rw [q] at h
              refine ⟨_, rfl, ⟨rest, _, rfl, ?_⟩, by simp⟩
              rw [u3_mapM_get _ _ q] at h
              rw [← Array.toList_map] at h
              exact h
        · rw [u3_asked, ite_eq_right c1, ite_eq_right c2] at h
          · cases h
          · intro a b e; exact absurd e c3

end ProjModel.U3Bench
