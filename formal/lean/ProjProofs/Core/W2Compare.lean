import ProjProofs.Core.W2Timer
import ProjModel.Gen.bin.bench_main.billion.s21

/-! # The two sides of the bench: they are timed on the same work, or the program stops -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.W2Compare

open LotC W2Wire W2Timer Gen.bin.bench_main Gen.bin.bench_main.libproj_timer

variable {α : Type} [Num α]

/-- What this library makes of the points; the points themselves where it refuses them, a case where Rust panics. -/
def w2_ours (name frm dst : String) (points : Array (α × α)) : Array (α × α) :=
  match ((Gen.proj.Proj.new_known_crs (α := α) frm dst none).toOption.getD default).convert_array (α := α) points with
  | .ok (_, images) => images
  | .error _ => points

/-- The larger of the two, and the second when it is not a number. -/
def w2_wider (x y : α) : α := if Num.isNan y = true ∨ y > x then y else x

/-- The differences of the coordinates between two lists of points, slot by slot. -/
def w2_gaps (ours theirs : Array (α × α)) : Array α :=
  (ours.zip theirs).flatMap fun p => #[Num.abs (p.1.1 - p.2.1), Num.abs (p.1.2 - p.2.2)]

/-- The largest difference of a coordinate between two lists of points, slot by slot. -/
def w2_worst (ours theirs : Array (α × α)) : α := (w2_gaps ours theirs).foldl w2_wider (0.0 : α)

/-- With numbers where nothing is greater than what is not a number, as in floating point: one difference that is not a number makes the largest one not a
number either. No other difference hides it. -/
theorem w2_worst_nan (ieee : ∀ x y : α, Num.isNan y = true → ¬ x > y) (ours theirs : Array (α × α)) (g : α) (hg : g ∈ w2_gaps ours theirs)
    (h : Num.isNan g = true) : Num.isNan (w2_worst ours theirs) = true := by
  have keep : ∀ (l : List α) (x : α), Num.isNan x = true → Num.isNan (l.foldl w2_wider x) = true := by
    intro l
    induction l with
    | nil => intro x hx; exact hx
    | cons a l ih =>
      intro x hx
      refine ih _ ?_
      unfold w2_wider
      split_ifs with c
      · exact c.resolve_right (ieee a x hx)
      · exact hx
  have go : ∀ (l : List α) (x : α), g ∈ l → Num.isNan (l.foldl w2_wider x) = true := by
    intro l
    induction l with
    | nil => intro x hx; cases hx
    | cons a l ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact keep l _ (by unfold w2_wider; rw [if_pos (Or.inl h)]; exact h)
      · exact ih _ hx
  unfold w2_worst
  rw [← Array.foldl_toList]
  exact go _ _ (Array.mem_toList_iff.2 hg)

/-- A millionth of a degree or a centimetre. -/
def w2_near (α : Type) [Num α] (dst : String) : α := if dst = "EPSG:4326" ∨ dst = "EPSG:4267" then 1.0e-6 else 1.0e-2

/-- The line that says how far the two sides are from each other. -/
def w2_said (name : String) (worst : α) : String := name ++ ": largest coordinate difference with libproj " ++ Num.expo 3 worst ++ "\n"

/-- The answer is whether the largest difference is within the bound; it is written on the error stream either way. -/
theorem w2_check (name frm dst : String) (theirs points : Array (α × α)) (err : Gen.outside.Sink) :
    check_same_output (α := α) name theirs points (frm, dst) err =
      (decide (w2_worst (w2_ours (α := α) name frm dst points) theirs ≤ w2_near α dst),
        err.print (α := α) (w2_said name (w2_worst (w2_ours (α := α) name frm dst points) theirs))) := by
  have near : (if ((decide (dst = "EPSG:4326")) || (decide (dst = "EPSG:4267"))) = true then (1.0e-6 : α) else 1.0e-2) = w2_near α dst := by
    unfold w2_near; simp only [Bool.or_eq_true, decide_eq_true_eq]
  unfold check_same_output w2_ours
  dsimp only [id_pure, id_run]
  rw [near]
  cases ((Gen.proj.Proj.new_known_crs (α := α) frm dst none).toOption.getD default).convert_array (α := α) points with
  | ok r => rfl
  | error e => rfl

/-- Over the reals the check passes exactly when no coordinate of a point, seen by both sides, is off by more than the bound. -/
theorem w2_check_real (name frm dst : String) (theirs points : Array (ℝ × ℝ)) (err : Gen.outside.Sink) :
    (check_same_output (α := ℝ) name theirs points (frm, dst) err).1 = true ↔
      ∀ k (h : k < (w2_ours (α := ℝ) name frm dst points).size) (g : k < theirs.size),
        |(w2_ours (α := ℝ) name frm dst points)[k].1 - theirs[k].1| ≤ w2_near ℝ dst ∧ |(w2_ours (α := ℝ) name frm dst points)[k].2 - theirs[k].2| ≤ w2_near ℝ dst := by
  rw [w2_check]
  generalize w2_ours (α := ℝ) name frm dst points = ours
  have pos : (0 : ℝ) ≤ w2_near ℝ dst := by unfold w2_near; split <;> norm_num
  have fold : ∀ (l : List ℝ) (x : ℝ), l.foldl w2_wider x ≤ w2_near ℝ dst ↔ x ≤ w2_near ℝ dst ∧ ∀ y ∈ l, y ≤ w2_near ℝ dst := by
    intro l
    induction l with
    | nil => intro x; simp
    | cons a l ih =>
      intro x
      have e : w2_wider x a = max x a := by
        unfold w2_wider
        simp only [num_isNan, Bool.false_eq_true, false_or]
        split_ifs with c
        · exact (max_eq_right (le_of_lt c)).symm
        · exact (max_eq_left (not_lt.1 c)).symm
      rw [List.foldl_cons, ih, e, max_le_iff]
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]
  dsimp only
  rw [decide_eq_true_eq]
  have pairs : (∀ y ∈ (w2_gaps ours theirs).toList, y ≤ w2_near ℝ dst) ↔
      ∀ p ∈ ours.zip theirs, |p.1.1 - p.2.1| ≤ w2_near ℝ dst ∧ |p.1.2 - p.2.2| ≤ w2_near ℝ dst := by
    unfold w2_gaps
    simp only [Array.mem_toList_iff, Array.mem_flatMap]
    constructor
    · intro h p hp
      exact ⟨h _ ⟨p, hp, by simp⟩, h _ ⟨p, hp, by simp⟩⟩
    · rintro h y ⟨p, hp, hy⟩
      have := h p hp
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact this.1
      · exact this.2
  unfold w2_worst
  rw [← Array.foldl_toList, fold, pairs]
  simp only [zero_lit, pos, true_and]
  constructor
  · intro h k h1 h2
    have := h (ours[k], theirs[k]) (by
      have : (ours.zip theirs)[k]'(by simp; omega) = (ours[k], theirs[k]) := by simp
      rw [← this]; exact Array.getElem_mem _)
    exact this
  · intro h p hp
    obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hp
    have hk' := hk
    simp only [Array.size_zip, lt_min_iff] at hk'
    have := h k hk'.1 hk'.2
    simp only [Array.getElem_zip]
    exact this

/-- One second of work for the C library on each pair, one after the other: the pair, the two times and the images. -/
def w2_asked (geographic lambert : Array (α × α)) : Timer → List (String × String × String) → List ((String × String × String) × α × α × Array (α × α))
  | _, [] => []
  | t, p :: rest =>
    let told := Timer.facade (α := α) t p.2.1 p.2.2 (if p.2.1 = "EPSG:2154" then lambert else geographic)
    (p, told.1) :: w2_asked geographic lambert told.2 rest

/-- Whether the images of one pair are those of this library. -/
def w2_alike (geographic lambert : Array (α × α)) (a : (String × String × String) × α × α × Array (α × α)) : Bool :=
  decide (w2_worst (w2_ours (α := α) a.1.1 a.1.2.1 a.1.2.2 (if a.1.2.1 = "EPSG:2154" then lambert else geographic)) a.2.2.2 ≤ w2_near α a.1.2.2)

theorem w2_walk (geographic lambert : Array (α × α))
    (f : String × String × String → Option (Array (String × α) × Gen.outside.Sink) × Gen.outside.Sink × Timer × Array (String × α) →
      Id (ForInStep (Option (Array (String × α) × Gen.outside.Sink) × Gen.outside.Sink × Timer × Array (String × α))))
    (hf : ∀ p err t rows,
      let told := Timer.facade (α := α) t p.2.1 p.2.2 (if p.2.1 = "EPSG:2154" then lambert else geographic)
      (w2_alike (α := α) geographic lambert (p, told.1) = true → ∃ err', f p (none, err, t, rows) =
        .yield (none, err', told.2, rows ++ #[(p.1, told.1.1), (Rs.replace p.1 (Rs.pStr "convert") "convert_array", told.1.2.1)])) ∧
      (w2_alike (α := α) geographic lambert (p, told.1) = false → ∃ s, f p (none, err, t, rows) = .done (some default, s))) :
    ∀ (l : List (String × String × String)) (err : Gen.outside.Sink) (t : Timer) (rows : Array (String × α)),
      ((w2_asked (α := α) geographic lambert t l).all (w2_alike (α := α) geographic lambert) = true →
        ∃ err' t', Id.run (forIn l (none, err, t, rows) f) = (none, err', t', rows ++
          ((w2_asked (α := α) geographic lambert t l).flatMap fun a => [(a.1.1, a.2.1), (Rs.replace a.1.1 (Rs.pStr "convert") "convert_array", a.2.2.1)]).toArray)) ∧
      ((w2_asked (α := α) geographic lambert t l).all (w2_alike (α := α) geographic lambert) = false →
        (Id.run (forIn l (none, err, t, rows) f)).1 = some default) := by
  intro l
  induction l with
  | nil => intro err t rows; exact ⟨fun _ => ⟨err, t, by simp [w2_asked]⟩, fun h => by simp [w2_asked] at h⟩
  | cons p l ih =>
    intro err t rows
    obtain ⟨h1, h2⟩ := hf p err t rows
    rw [w2_asked]
    rw [List.all_cons, List.forIn_cons]
    cases q : w2_alike (α := α) geographic lambert (p, (Timer.facade (α := α) t p.2.1 p.2.2 (if p.2.1 = "EPSG:2154" then lambert else geographic)).1) with
    | false =>
      obtain ⟨s, e⟩ := h2 q
      rw [e]
      exact ⟨fun h => by simp at h, fun _ => rfl⟩
    | true =>
      obtain ⟨err1, e⟩ := h1 q
      rw [e]
      obtain ⟨i1, i2⟩ := ih err1 _ _
      rw [Bool.true_and]
      refine ⟨fun h => ?_, fun h => i2 h⟩
      obtain ⟨err2, t2, e2⟩ := i1 h
      refine ⟨err2, t2, e2.trans ?_⟩
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      rw [← Array.toList_inj]
      simp

theorem w2_walked (geographic lambert : Array (α × α))
    (f : String × String × String → Option (Array (String × α) × Gen.outside.Sink) × Gen.outside.Sink × Timer × Array (String × α) →
      Id (ForInStep (Option (Array (String × α) × Gen.outside.Sink) × Gen.outside.Sink × Timer × Array (String × α))))
    (l : List (String × String × String)) (err : Gen.outside.Sink) (t : Timer)
    (k : Option (Array (String × α) × Gen.outside.Sink) × Gen.outside.Sink × Timer × Array (String × α) → Id (Array (String × α) × Gen.outside.Sink))
    (k1 : ∀ s, k (none, s) = (s.2.2, s.1)) (k2 : ∀ r s, k (some r, s) = r)
    (hf : ∀ p err t rows, f p (none, err, t, rows) =
      let told := Timer.facade (α := α) t p.2.1 p.2.2 (if p.2.1 = "EPSG:2154" then lambert else geographic)
      let seen := check_same_output (α := α) p.1 told.1.2.2 (if p.2.1 = "EPSG:2154" then lambert else geographic) (p.2.1, p.2.2) err
      let more := (rows.push (p.1, told.1.1)).push (Rs.replace p.1 (Rs.pStr "convert") "convert_array", told.1.2.1)
      if ¬ (seen.1 = true) then .done (some default, seen.2, told.2, more) else .yield (none, seen.2, told.2, more)) :
    ((w2_asked (α := α) geographic lambert t l).all (w2_alike (α := α) geographic lambert) = true →
      (Id.run (forIn l.toArray (none, err, t, #[]) f >>= k)).1 =
        ((w2_asked (α := α) geographic lambert t l).flatMap fun a => [(a.1.1, a.2.1), (Rs.replace a.1.1 (Rs.pStr "convert") "convert_array", a.2.2.1)]).toArray) ∧
    ((w2_asked (α := α) geographic lambert t l).all (w2_alike (α := α) geographic lambert) = false → (forIn l.toArray (none, err, t, #[]) f >>= k) = default) := by
  obtain ⟨w1, w2⟩ := w2_walk (α := α) geographic lambert f (by
    intro p err t rows
    dsimp only
    rw [hf]
    dsimp only
    rw [w2_check]
    constructor
    · intro h
      refine ⟨_, (ite_eq_right (by rw [not_not]; exact h)).trans (congrArg ForInStep.yield (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))⟩
      rw [← Array.toList_inj]
      simp
    · intro h
      exact ⟨_, ite_eq_left (by intro g; exact Bool.false_ne_true (h.symm.trans g))⟩) l err t #[]
  rw [List.forIn_toArray]
  constructor
  · intro h
    obtain ⟨err', t', e⟩ := w1 h
    rw [w2_go e, k1]
    simp
  · intro h
    have := w2 h
    show k (Id.run (forIn l (none, err, t, #[]) f)) = _
    generalize Id.run (forIn l (none, err, t, #[]) f) = s at this ⊢
    obtain ⟨s1, s2⟩ := s
    dsimp only at this
    rw [this, k2]

theorem w2_facade_from (err : Gen.outside.Sink) (inputs : Array (α × α) × Array (α × α)) (h1 : inputs = facade_inputs (α := α))
    (pairs : Array (String × String × String)) (h2 : pairs = FACADE_PAIRS (α := α)) (start : Timer) (h3 : start = Timer.start (α := α)) :
    let asked := w2_asked (α := α) inputs.1 inputs.2 start pairs.toList
    (asked.all (w2_alike (α := α) inputs.1 inputs.2) = true →
      (libproj_facade_linked (α := α) err).1 =
        (asked.flatMap fun a => [(a.1.1, a.2.1), (Rs.replace a.1.1 (Rs.pStr "convert") "convert_array", a.2.2.1)]).toArray) ∧
    (asked.all (w2_alike (α := α) inputs.1 inputs.2) = false → libproj_facade_linked (α := α) err = default) := by
  unfold libproj_facade_linked
  rw [← h1, ← h2, ← h3]
  clear h1 h2 h3
  obtain ⟨geographic, lambert⟩ := inputs
  obtain ⟨pairs⟩ := pairs
  dsimp only [id_pure, id_run]
  exact w2_walked (α := α) geographic lambert _ pairs err start _ (fun s => rfl) (fun r s => rfl) (fun p err t rows => rfl)

/-- The rows of the C library stand beside those of `facade_cases`, two for each pair and under the same names, when all the images are alike; else the
program stops: Rust panics, and the model gives nothing. -/
theorem w2_facade_linked (err : Gen.outside.Sink) :
    let inputs := facade_inputs (α := α)
    let asked := w2_asked (α := α) inputs.1 inputs.2 (Timer.start (α := α)) (FACADE_PAIRS (α := α)).toList
    (asked.all (w2_alike (α := α) inputs.1 inputs.2) = true →
      (libproj_facade_linked (α := α) err).1 =
        (asked.flatMap fun a => [(a.1.1, a.2.1), (Rs.replace a.1.1 (Rs.pStr "convert") "convert_array", a.2.2.1)]).toArray) ∧
    (asked.all (w2_alike (α := α) inputs.1 inputs.2) = false → libproj_facade_linked (α := α) err = default) := w2_facade_from err _ rfl _ rfl _ rfl

omit [Num α] in
theorem w2_when (err : Gen.outside.Sink) (linked : Gen.outside.Sink → Array (String × α) × Gen.outside.Sink) (c : Bool) :
    (Id.run do
      let mut err_stream := err
      if c = true then
        let (rows, after) := linked err_stream
        err_stream := after
        return (rows, err_stream)
      else
        return (#[], err_stream)) = if c = true then linked err else (#[], err) := by
  cases c <;> rfl

/-- The C library is asked only when the program was built beside it; else there is no row. -/
theorem w2_facade (err : Gen.outside.Sink) :
    libproj_facade (α := α) err = if Rs.World.linkedLibproj = true then libproj_facade_linked (α := α) err else (#[], err) :=
  (libproj_facade.eq_1 err).trans (w2_when err (libproj_facade_linked (α := α)) Rs.World.linkedLibproj)

/-- The points of a grid in radians. -/
def w2_radians (p : String × String × Array α × Array α) : Array (α × α) := (p.2.2.1.zip p.2.2.2).map fun q => (Rs.toRadians q.1, Rs.toRadians q.2)

/-- The time that the C library gives for each grid, asked one after the other; the check of its UTM is for the row `utm31_forward`, and no other. -/
def w2_piped : Timer → List (String × String × Array α × Array α) → List (String × α)
  | _, [] => []
  | t, p :: rest =>
    let told := Timer.pipeline (α := α) t p.2.1 (if p.1 = "utm31_forward" then .Check else .Skip) (w2_radians p)
    (p.1, told.1) :: w2_piped told.2 rest

theorem w2_piped_names (l : List (String × String × Array α × Array α)) (t : Timer) : (w2_piped t l).map Prod.fst = l.map Prod.fst := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih => rw [w2_piped]; simp only [List.map_cons, ih]

theorem w2_piped_walk (f : (String × String × Array α × Array α) → Timer × Array (String × α) → Id (ForInStep (Timer × Array (String × α))))
    (hf : ∀ p t rows, f p (t, rows) = .yield ((Timer.pipeline (α := α) t p.2.1 (if p.1 = "utm31_forward" then .Check else .Skip) (w2_radians p)).2,
      rows.push (p.1, (Timer.pipeline (α := α) t p.2.1 (if p.1 = "utm31_forward" then .Check else .Skip) (w2_radians p)).1)))
    (l : List (String × String × Array α × Array α)) (t : Timer) (rows : Array (String × α)) :
    (Id.run (forIn l (t, rows) f)).2 = rows ++ (w2_piped t l).toArray := by
  induction l generalizing t rows with
  | nil => simp [w2_piped]
  | cons p l ih =>
    rw [List.forIn_cons, hf]
    refine (ih _ _).trans ?_
    rw [w2_piped, ← Array.toList_inj]
    simp

theorem w2_ratios_linked (grids : Array (String × String × Array α × Array α)) :
    libproj_ratios_linked (α := α) grids = (w2_piped (Timer.start (α := α)) grids.toList).toArray := by
  unfold libproj_ratios_linked
  generalize Timer.start (α := α) = start
  obtain ⟨l⟩ := grids
  dsimp only [id_pure, id_run]
  rw [List.forIn_toArray]
  refine (w2_piped_walk (α := α) _ ?_ l start #[]).trans (Array.empty_append)
  intro p t rows
  rfl

/-- One row for each grid, in order and under its name; none when the program was not built beside the C library. -/
theorem w2_ratios (grids : Array (String × String × Array α × Array α)) :
    libproj_ratios_linked (α := α) grids = (w2_piped (Timer.start (α := α)) grids.toList).toArray ∧
    libproj_ratios (α := α) grids = (if Rs.World.linkedLibproj = true then w2_piped (Timer.start (α := α)) grids.toList else []).toArray ∧
    (w2_piped (Timer.start (α := α)) grids.toList).map Prod.fst = grids.toList.map Prod.fst := by
  have two : libproj_ratios (α := α) grids = if Rs.World.linkedLibproj = true then libproj_ratios_linked (α := α) grids else #[] := rfl
  rw [two, w2_ratios_linked]
  refine ⟨rfl, ?_, w2_piped_names _ _⟩
  split <;> rfl

theorem w2_billion_from (err : Gen.outside.Sink) (points : Array (α × α)) (h : points = Gen.bin.bench_main.billion.source (α := α)) (start : Timer)
    (h1 : start = Timer.start (α := α)) (total : Int) (h2 : total = Gen.bin.bench_main.billion.TOTAL (α := α)) :
    let told := (Timer.billion (α := α) start "EPSG:4326" "EPSG:2154" total points).1
    let worst := w2_worst (w2_ours (α := α) "billion_4326_2154" "EPSG:4326" "EPSG:2154" points) told.2.2
    Gen.bin.bench_main.billion.libproj (α := α) err =
      (if worst ≤ 1.0e-2 then (some (told.1, told.2.1), err.print (α := α) (w2_said "billion_4326_2154" worst)) else default) := by
  unfold Gen.bin.bench_main.billion.libproj
  rw [← h, ← h1, ← h2]
  clear h h1 h2
  dsimp only [id_pure, id_run]
  rw [w2_check]
  have near : w2_near α "EPSG:2154" = 1.0e-2 := by unfold w2_near; rw [ite_eq_right (by decide)]
  dsimp only
  rw [near]
  simp only [decide_eq_true_eq]
  exact ite_not _ _ _

/-- The billion of the C library: the two times it gives, when the images of the first pass are those of this library; else the program stops. Without
the C library there is nothing. -/
theorem w2_billion_libproj (err : Gen.outside.Sink) :
    let points := Gen.bin.bench_main.billion.source (α := α)
    let told := (Timer.billion (α := α) (Timer.start (α := α)) "EPSG:4326" "EPSG:2154" 1000000000 points).1
    let worst := w2_worst (w2_ours (α := α) "billion_4326_2154" "EPSG:4326" "EPSG:2154" points) told.2.2
    Gen.bin.bench_main.billion.libproj (α := α) err =
      (if worst ≤ 1.0e-2 then (some (told.1, told.2.1), err.print (α := α) (w2_said "billion_4326_2154" worst)) else default) ∧
    Gen.bin.bench_main.billion.libproj_without_libproj (α := α) = none :=
  ⟨w2_billion_from err _ rfl _ rfl _ rfl, rfl⟩

end ProjModel.W2Compare
