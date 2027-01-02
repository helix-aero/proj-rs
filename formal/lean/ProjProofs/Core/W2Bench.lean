import ProjProofs.Core.W2Clock
import ProjModel.Gen.bin.bench_main.s16
import ProjModel.Gen.bin.bench_main.s20

/-! # The cases of the bench: their names, their order, and the check that the two libraries do the same work -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.W2Bench

open LotC W2Clock Gen.bin.bench_main

variable {α : Type} [Num α]

/-- A walk that adds rows and moves the clock on by `m` readings at each step. -/
theorem w2_rows {β : Type} (m : Nat) (a : Array β) (clock : Gen.outside.Clock) (g : Gen.outside.Clock → β → List (String × α))
    (f : β → Gen.outside.Clock × Array (String × α) → Id (ForInStep (Gen.outside.Clock × Array (String × α))))
    (hf : ∀ b c rows, f b (c, rows) = .yield (w2_after (α := α) c m, rows ++ (g c b).toArray)) :
    Id.run (forIn a (clock, #[]) f) =
      (w2_after (α := α) clock (m * a.size), (a.toList.mapIdx fun i b => g (w2_after (α := α) clock (m * i)) b).flatten.toArray) := by
  have go : ∀ (l : List β) (k : Nat) (rows : Array (String × α)),
      Id.run (forIn l (w2_after (α := α) clock (m * k), rows) f) =
        (w2_after (α := α) clock (m * (k + l.length)), rows ++ (l.mapIdx fun i b => g (w2_after (α := α) clock (m * (k + i))) b).flatten.toArray) := by
    intro l
    induction l with
    | nil => intro k rows; simp
    | cons b l ih =>
      intro k rows
      rw [List.forIn_cons, hf]
      show Id.run (forIn l _ f) = _
      rw [w2_after_add, show m * k + m = m * (k + 1) by ring, ih]
      refine Prod.ext (by simp only [List.length_cons]; congr 2; ring) ?_
      rw [← Array.toList_inj]
      simp only [Array.toList_append, List.mapIdx_cons, List.flatten_cons, List.append_assoc, Nat.add_zero]
      congr 3
      congr 1
      funext i b
      rw [show k + 1 + i = k + (i + 1) by ring]
  have := go a.toList 0 #[]
  rw [← Array.forIn_toList]
  simp only [Nat.mul_zero, Nat.zero_add] at this
  rw [show w2_after (α := α) clock 0 = clock from rfl] at this
  rw [this]
  exact Prod.ext (by simp) (by rw [← Array.toList_inj]; simp)

theorem w2_grid_size (n : Int) (h : 0 ≤ n ∧ n ≤ 1000000) (seed : Int) (lon lat : α × α) :
    (Rs.slice (grid (α := α) seed lon lat).1 0 n).size = n.toNat ∧ (Rs.slice (grid (α := α) seed lon lat).2 0 n).size = n.toNat := by
  have g : ∀ (m : Nat) (f : Nat → α), n ≤ (m : Int) → (Rs.slice ((Array.range m).map f) 0 n).size = n.toNat := by
    intro m f hm
    unfold Rs.slice
    simp only [Array.size_extract, Array.size_map, Array.size_range]
    omega
  have e := U3Bench.u3_grid (α := α) seed lon lat
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  dsimp only at e1 e2
  rw [e1, e2]
  exact ⟨g _ _ h.2, g _ _ h.2⟩

/-- One case for each projection that is ported, in the order of the list, under the name `op_` and its own; each is a time per point over 128
points, taken after the ones before. -/
theorem w2_catalogue (clock : Gen.outside.Clock) :
    catalogue_cases (α := α) clock =
      (((Gen.ported.PORTED (α := α)).toList.mapIdx fun i name => ("op_" ++ name, w2_time (α := α) (w2_after (α := α) clock (66 * i)) 128)).toArray,
        w2_after (α := α) clock (66 * (Gen.ported.PORTED (α := α)).size)) := by
  unfold catalogue_cases CATALOGUE_N
  have sz := w2_grid_size (α := α) 128 (by norm_num) 5 (2.0, 4.0) (43.0, 48.0)
  generalize grid (α := α) 5 (2.0, 4.0) (43.0, 48.0) = box at sz ⊢
  obtain ⟨lon, lat⟩ := box
  dsimp only [id_pure, id_run] at sz ⊢
  generalize Gen.ported.PORTED (α := α) = names
  refine (w2_run (w2_rows (α := α) 66 names clock (fun c name => [("op_" ++ name, w2_time (α := α) c 128)]) _ ?_)).trans ?_
  · intro name c rows
    simp only [w2_per_point, Array.size_map, Array.size_zip, sz.1, sz.2, min_self]
    rw [show ((Int.toNat 128 : ℕ) : ℤ) = 128 from rfl]
    simp
  · have e : ∀ (l : List String) (c : Nat → Gen.outside.Clock), (l.mapIdx fun i b => [("op_" ++ b, w2_time (α := α) (c i) 128)]).flatten =
        l.mapIdx fun i b => ("op_" ++ b, w2_time (α := α) (c i) 128) := by
      intro l
      induction l with
      | nil => intro c; rfl
      | cons b l ih => intro c; simp only [List.mapIdx_cons, List.flatten_cons, List.singleton_append]; rw [ih fun i => c (i + 1)]
    dsimp only
    rw [e _ fun i => w2_after (α := α) clock (66 * i)]

/-- Two cases for each pair of systems, in the order of the list: the points one at a time, then the whole array, under the same name with
`convert_array` for `convert`. Each is a time per point over the 200000 points of the pair, taken after the ones before. -/
theorem w2_facade (clock : Gen.outside.Clock) :
    facade_cases (α := α) clock =
      (((FACADE_PAIRS (α := α)).toList.mapIdx fun i p => [(p.1, w2_time (α := α) (w2_after (α := α) clock (132 * i)) 200000),
          (Rs.replace p.1 (Rs.pStr "convert") "convert_array", w2_time (α := α) (w2_after (α := α) clock (132 * i + 66)) 200000)]).flatten.toArray,
        w2_after (α := α) clock 660) := by
  unfold facade_cases
  have sz : (facade_inputs (α := α)).1.size = 200000 ∧ (facade_inputs (α := α)).2.size = 200000 := by
    have g : ∀ (n : Nat) (f : Nat → α × α) (h : α × α → α × α), ((Array.range n).map f).size = n ∧ (((Array.range n).map f).map h).size = n := by
      intro n f h; simp
    rw [U3Bench.u3_facade_inputs]
    exact g _ _ _
  generalize facade_inputs (α := α) = inputs at sz ⊢
  obtain ⟨geographic, lambert⟩ := inputs
  dsimp only [id_pure, id_run] at sz ⊢
  refine (w2_run (w2_rows (α := α) 132 (FACADE_PAIRS (α := α)) clock (fun c p => [(p.1, w2_time (α := α) c 200000),
          (Rs.replace p.1 (Rs.pStr "convert") "convert_array", w2_time (α := α) (w2_after (α := α) c 66) 200000)]) _ ?_)).trans ?_
  · rintro ⟨name, frm, dst⟩ c rows
    have q : (if frm = "EPSG:2154" then lambert else geographic).size = 200000 := by
      split
      · exact sz.2
      · exact sz.1
    generalize (if frm = "EPSG:2154" then lambert else geographic) = points at q ⊢
    dsimp only
    simp only [w2_per_point, w2_time_stable, Int.ofNat_eq_natCast, q, w2_after_add]
    refine congrArg ForInStep.yield (Prod.ext rfl ?_)
    rw [← Array.toList_inj]
    simp
  · have e : 132 * (FACADE_PAIRS (α := α)).size = 660 := rfl
    dsimp only
    rw [e]
    simp only [w2_after_add]

end ProjModel.W2Bench
