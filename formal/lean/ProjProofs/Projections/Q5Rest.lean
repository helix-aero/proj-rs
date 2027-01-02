import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.s01
import ProjModel.Gen.projections.models.inflate
import ProjModel.Gen.projections.gridshift.s06

/-! # Reading the grids again, the height band, the keys of the models, the fixed lengths of a compressed block -/

namespace ProjModel.Gen.projections.Q5Rest

open ProjModel ProjModel.Gen.projections

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

/-- **The words an operation with a model takes** are all different, there is at least one, and none is a general word of a step: `proj`,
`ellps`, `a`, `b`, `rf`, `R`, `inv`, `lat_0`, `lon_0`, `x_0`, `y_0`, `k_0`. -/
theorem q5_keys (name : String) (keys : Array String) (h : models.extra_keys (α := α) name = some keys) :
    keys ∈ [models.deformation.keys (α := α), models.defmodel.keys (α := α), models.tinshift.keys (α := α), models.horner.keys (α := α)] ∧
      keys.toList.Nodup ∧ keys ≠ #[] ∧
      ∀ w ∈ ["proj", "ellps", "a", "b", "rf", "R", "inv", "lat_0", "lon_0", "x_0", "y_0", "k_0"], w ∉ keys := by
  unfold models.extra_keys at h
  split at h
  all_goals first
    | cases h; done
    | (cases h
       refine ⟨by simp, ?_, ?_, ?_⟩ <;>
         simp [models.deformation.keys, models.defmodel.keys, models.tinshift.keys, models.horner.keys])

/-- **Reading the grids again** works exactly when they can be read, and its only failure is the one of a network that does not answer. -/
theorem q5_reload (self : gridshift.GridSets α) :
    (gridshift.GridSets.reload self = .ok () ↔ ∃ sets, gridshift.GridSets.load self = .ok sets) ∧
      ∀ e, gridshift.GridSets.reload self = .error e → e = engine.TransformError.NetworkUnavailable := by
  have only : ∀ e, gridshift.GridSets.load self = .error e → e = engine.TransformError.NetworkUnavailable := by
    intro e h
    have key : ∀ x : Except engine.CreateError (Array (gridshift.GridSet α)),
        Except.mapError (fun _ => engine.TransformError.NetworkUnavailable) x = .error e → e = engine.TransformError.NetworkUnavailable := by
      intro x h
      cases x <;> cases h
      rfl
    exact key _ h
  unfold gridshift.GridSets.reload
  cases h : gridshift.GridSets.load self with
  | error e => exact ⟨⟨fun k => by (cases k), fun ⟨_, k⟩ => by cases k⟩, fun e' k => by cases k; exact only e h⟩
  | ok sets => exact ⟨⟨fun _ => ⟨sets, rfl⟩, fun _ => rfl⟩, fun e' k => by cases k⟩

/-- **A height is read only in a grid in longitude and latitude**: with a projected grid there is no value, the point is outside. -/
theorem q5_v_sample (node : gridshift.Node α) (lon lat v : α) (h : gridshift.v_sample node lon lat = .ok v) : node.extent.geographic = true := by
  unfold gridshift.v_sample gridshift.bilinear_sample at h
  cases hg : node.extent.geographic with
  | true => rfl
  | false =>
    rw [if_pos (show ¬ (node.extent.geographic = true) by simp [hg])] at h
    cases h

/-- A loop that never fails gives what the same loop gives without failures. -/
theorem q5_loop_some {ι σ : Type} (l : List ι) (g : ι → σ → ForInStep σ) : ∀ init,
    (forIn l init (fun i s => some (g i s)) : Option σ) = some (Id.run (forIn l init fun i s => (pure (g i s) : Id _))) := by
  induction l with
  | nil => intro init; rfl
  | cons i l ih =>
    intro init
    rw [List.forIn_cons, List.forIn_cons]
    show (match g i init with | .done b => some b | .yield b => forIn l b fun i s => some (g i s)) = _
    cases h : g i init with
    | done b => simp [h, Id.run, bind, pure]
    | yield b => simp only [ih b]; simp [h, Id.run, bind, pure]

/-- An array filled place by place. -/
theorem q5_fill (n : ℕ) (g : Int → Int) (a b : Array Int) (size : a.size = n) (h : ∀ k (hk : k < n) (hb : k < b.size), b[k] = g k)
    (hb : b.size = n) : Id.run (forIn (Rs.rangeI 0 n) a fun i s => (pure (ForInStep.yield (Rs.setIdx s i (g i))) : Id _)) = b := by
  refine LotC.range_inv 0 n (by omega) a _ (fun i s => s.size = n ∧ ∀ k (hk : k < s.size), (k : Int) < i → s[k] = g k) (fun s => s = b) ⟨size, fun k _ hk => by omega⟩ ?_ ?_
  · rintro s ⟨h1, h2⟩
    refine Array.ext (by omega) fun k hk hk' => ?_
    rw [h2 k hk (by omega), h k (by omega) hk']
  · rintro i s lo hi ⟨h1, h2⟩
    refine .inr ⟨_, rfl, by rw [LotC.setIdx_size]; exact h1, fun k hk hki => ?_⟩
    have small : k < s.size := by rw [LotC.setIdx_size] at hk; exact hk
    have : (Rs.setIdx s i (g i))[k] = if i.toNat = k then g i else s[k] := by
      simp only [Rs.setIdx]
      exact Array.getElem_setIfInBounds small
    rw [this]
    split
    · rename_i e; congr 1; omega
    · exact h2 k small (by omega)

theorem q5_fill_some (n : ℕ) (g : Int → Int) (a b : Array Int) (size : a.size = n) (h : ∀ k (hk : k < n) (hb : k < b.size), b[k] = g k)
    (hb : b.size = n) : (forIn (Rs.rangeI 0 n) a fun i s => pure (ForInStep.yield (Rs.setIdx s i (g i))) : Option (Array Int)) = some b := by
  rw [← Array.forIn_toList]
  refine (q5_loop_some _ (fun i s => ForInStep.yield (Rs.setIdx s i (g i))) a).trans (congrArg some ?_)
  rw [Array.forIn_toList]
  exact q5_fill n g a b size h hb

/-- The lengths of the first table, one after the other. -/
theorem q5_lengths (a b c d : ℕ) (k : ℕ) (hb : k < (Array.replicate a (8 : Int) ++ Array.replicate b 9 ++ Array.replicate c 7 ++ Array.replicate d 8).size) :
    (Array.replicate a (8 : Int) ++ Array.replicate b 9 ++ Array.replicate c 7 ++ Array.replicate d 8)[k] =
      if k < a then 8 else if k < a + b then 9 else if k < a + b + c then 7 else 8 := by
  simp only [Array.getElem_append, Array.getElem_replicate, Array.size_append, Array.size_replicate]
  split_ifs <;> first | rfl | omega

/-- **The fixed lengths of a compressed block** (RFC 1951, section 3.2.6): 8 bits for the symbols 0 to 143, 9 up to 255, 7 up to 279, 8 up to
287, and 5 bits for the 30 distances. -/
theorem q5_fixed_pair : models.inflate.fixed_pair (α := ℝ) = (do
    let lit ← models.inflate.construct (α := ℝ) (Array.replicate 144 8 ++ Array.replicate 112 9 ++ Array.replicate 24 7 ++ Array.replicate 8 8)
    let dist ← models.inflate.construct (α := ℝ) (Array.replicate 30 5)
    some (lit, dist)) := by
  unfold models.inflate.fixed_pair
  dsimp only
  rw [show Int.ofNat (Array.replicate (Int.toNat 288) (0 : Int)).size = ((288 : ℕ) : Int) by simp]
  refine (congrArg (fun x => x >>= _) (q5_fill_some 288 _ _
    (Array.replicate 144 8 ++ Array.replicate 112 9 ++ Array.replicate 24 7 ++ Array.replicate 8 8) (by simp) ?_ (by simp))).trans ?_
  · intro k hk hb
    rw [q5_lengths]
    clear hb
    split_ifs <;> first | rfl | omega
  · simp only [Option.bind_eq_bind, Option.bind_some, Int.reduceToNat]

end ProjModel.Gen.projections.Q5Rest
