import ProjProofs.Core.Pipeline

/-! # `iso19111::pipeline`: building steps, and the inversion stack of the formatter -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.PipeInv
open ProjModel ProjModel.Gen.iso19111.pipeline LotC

/-- A step run the other way: the flag flipped, `omit_fwd` and `omit_inv` exchanged. -/
noncomputable def flip (s : Step) : Step := { s with inverted := !s.inverted, params := s.params.map swapParam }

theorem blit_tail (pre tail b : Array Step) (h : b.size = tail.size) :
    Rs.blit (pre ++ tail) (pre.size : ℤ) b = pre ++ b := by
  unfold Rs.blit
  have h1 : (pre ++ tail).extract 0 pre.size = pre := by simp
  have h2 : (pre ++ tail).extract (pre.size + b.size) (pre ++ tail).size = #[] := by simp [h]
  rw [Int.toNat_natCast, h1, h2, Array.append_empty]

theorem slice_tail (pre tail : Array Step) :
    Rs.slice (pre ++ tail) (pre.size : ℤ) (Int.ofNat (pre ++ tail).size) = tail := by
  unfold Rs.slice
  have : (Int.ofNat (pre ++ tail).size).toNat = (pre ++ tail).size := rfl
  rw [this, Int.toNat_natCast]
  apply Array.toList_inj.mp
  simp

/-- **`stop_inversion`**: the steps added since the matching `start_inversion` are reversed and each is inverted; the
steps before it, the other settings and the outer inversions are untouched. -/
theorem stop_inversion_eq (self : PipelineFormatter) (pre tail : Array Step) (outer : Array Int)
    (hs : self.steps = pre ++ tail) (hi : self.inversions = outer.push (pre.size : ℤ)) :
    PipelineFormatter.stop_inversion (α := ℝ) self =
      { self with steps := pre ++ (tail.map flip).reverse, inversions := outer } := by
  unfold PipelineFormatter.stop_inversion
  obtain ⟨st, g, inv, ou, gn, gs, z, hz, tm⟩ := self
  simp only at hs hi
  subst hs hi
  simp only [Id.run, Array.back?_push, Array.pop_push, id_bind, id_pure, slice_tail]
  refine range_inv 0 (Int.ofNat tail.size) (by simp) _ _
    (fun i (r : PipelineFormatter) => ∃ t : Array Step, r = ⟨pre ++ t, g, outer, ou, gn, gs, z, hz, tm⟩ ∧ t.size = tail.size ∧
      ∀ (k : ℕ) (h : k < tail.size) (h' : k < t.size), t[k] = if (k : ℤ) < i then flip tail[k] else tail[k])
    (fun (r : PipelineFormatter) => ({ r with steps := Rs.blit r.steps (pre.size : ℤ) (Rs.slice r.steps (pre.size : ℤ) (Int.ofNat r.steps.size)).reverse } : PipelineFormatter) =
      ⟨pre ++ (tail.map flip).reverse, g, outer, ou, gn, gs, z, hz, tm⟩) ⟨tail, rfl, rfl, fun k h h' => by simp⟩ ?_ ?_
  · rintro r ⟨t, rfl, h1, h2⟩
    simp only [id_bind, id_pure, slice_tail]
    rw [blit_tail pre t t.reverse (by simp)]
    have : t = tail.map flip := by
      apply Array.ext
      · simpa using h1
      · intro k k1 k2
        have k3 : k < tail.size := h1 ▸ k1
        rw [h2 k k3 k1, if_pos (by simpa using k3), Array.getElem_map]
    rw [this]
  · rintro i r i0 i1 ⟨t, rfl, h1, h2⟩
    have i2 : i.toNat < t.size := by rw [h1]; simp at i1; omega
    have i3 : i = (i.toNat : ℤ) := by omega
    have hset (v : Step) : Rs.setIdx t i v = t.set i.toNat v i2 := by
      simp [Rs.setIdx, Array.setIfInBounds_def, i2]
    have hget : Rs.idx t i = t[i.toNat] := by simp [Rs.idx, i2]
    right
    refine ⟨_, rfl, t.set i.toNat (flip t[i.toNat]) i2, ?_, by simpa using h1, fun k k1 k2 => ?_⟩
    · simp only [id_bind, id_pure, slice_tail, hset, hget]
      rw [blit_tail pre t _ (by simp)]
      simp only [slice_tail, Rs.setIdx, Rs.idx]
      rw [blit_tail pre _ _ (by simp)]
      simp [Array.setIfInBounds_def, i2, swap_omitted_directions_eq, flip]
    · rw [Array.getElem_set]
      by_cases e : i.toNat = k
      · subst e
        have h3 := h2 i.toNat k1 i2
        rw [if_neg (by omega)] at h3
        rw [if_pos rfl, if_pos (by omega), h3]
      · rw [if_neg e, h2 k k1 (by simpa using k2)]
        by_cases c : (k : ℤ) < i
        · rw [if_pos c, if_pos (by omega)]
        · rw [if_neg c, if_neg (by omega)]

/-- Without an open inversion `stop_inversion` does nothing. -/
theorem stop_inversion_closed (self : PipelineFormatter) (h : self.inversions = #[]) :
    PipelineFormatter.stop_inversion (α := ℝ) self = self := by
  unfold PipelineFormatter.stop_inversion
  obtain ⟨st, g, inv, ou, gn, gs, z, hz, tm⟩ := self
  simp only at h
  subst h
  rfl

theorem flip_flip (s : Step) : flip (flip s) = s := by
  obtain ⟨n, i, ps⟩ := s
  have : swapParam ∘ swapParam = id := funext swapParam_swapParam
  simp [flip, this]

/-- **Two nested inversions cancel**: what was added inside both comes out as it was added. -/
theorem stop_stop (self : PipelineFormatter) (pre tail : Array Step) (outer : Array Int)
    (hs : self.steps = pre ++ tail) (hi : self.inversions = (outer.push (pre.size : ℤ)).push (pre.size : ℤ)) :
    PipelineFormatter.stop_inversion (α := ℝ) (PipelineFormatter.stop_inversion (α := ℝ) self) =
      { self with inversions := outer } := by
  rw [stop_inversion_eq self pre tail _ hs hi, stop_inversion_eq _ pre (tail.map flip).reverse outer rfl rfl]
  have : ((tail.map flip).reverse.map flip).reverse = tail := by
    rw [Array.map_reverse, Array.reverse_reverse, Array.map_map]
    have : flip ∘ flip = id := funext flip_flip
    rw [this, Array.map_id]
  rw [this]
  cases self
  simp_all

/-- `start_inversion` records where the steps end. -/
theorem start_inversion_eq (self : PipelineFormatter) :
    PipelineFormatter.start_inversion (α := ℝ) self =
      { self with inversions := self.inversions.push (self.steps.size : ℤ) } := rfl

/-! ## Adding steps and parameters -/

theorem add_step_eq (self : PipelineFormatter) (name : String) :
    PipelineFormatter.add_step (α := ℝ) self name = { self with steps := self.steps.push ⟨name, false, #[]⟩ } := rfl

/-- A parameter goes at the end of the last step's list. -/
theorem push_param_last (self : PipelineFormatter) (d : Array Step) (c : Step) (h : self.steps = d.push c)
    (k v : String) :
    PipelineFormatter.push_param (α := ℝ) self k v =
      { self with steps := d.push { c with params := c.params.push ⟨k, v⟩ } } := by
  obtain ⟨st, g, inv, ou, gn, gs, z, hz, tm⟩ := self
  simp only at h
  subst h
  unfold PipelineFormatter.push_param
  have e : Int.ofNat (d.push c).size - 1 = (d.size : ℤ) := by simp
  have c1 : 0 ≤ (d.size : ℤ) ∧ (d.size : ℤ) < Int.ofNat (d.push c).size := by simp
  have gi : Rs.idx (d.push c) (d.size : ℤ) = c := by simp [Rs.idx]
  have si (v : Step) : Rs.setIdx (d.push c) (d.size : ℤ) v = d.push v := by
    simp [Rs.setIdx, Array.setIfInBounds_def, Array.set_push]
  have em : (d.push c).isEmpty = false := by simp
  simp only [Id.run, em, Bool.false_eq_true, ↓reduceIte, e, if_pos c1, gi, si]
  rfl

/-- A parameter given before any step opens a step without a name. -/
theorem push_param_first (self : PipelineFormatter) (h : self.steps = #[]) (k v : String) :
    PipelineFormatter.push_param (α := ℝ) self k v = { self with steps := #[⟨"", false, #[⟨k, v⟩]⟩] } := by
  obtain ⟨st, g, inv, ou, gn, gs, z, hz, tm⟩ := self
  simp only at h
  subst h
  unfold PipelineFormatter.push_param
  rfl

/-- **One step written out**: `add_step`, then `add_param` for each pair, appends exactly that step, its parameters in
the order given. -/
theorem add_step_params (self : PipelineFormatter) (name : String) (kvs : List (String × String)) :
    kvs.foldl (fun f kv => PipelineFormatter.add_param (α := ℝ) f kv.1 kv.2)
        (PipelineFormatter.add_step (α := ℝ) self name) =
      { self with steps := self.steps.push ⟨name, false, (kvs.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩ } := by
  have key : ∀ (l : List (String × String)) (ps : Array Param),
      l.foldl (fun f kv => PipelineFormatter.add_param (α := ℝ) f kv.1 kv.2)
          { self with steps := self.steps.push ⟨name, false, ps⟩ } =
        { self with steps := self.steps.push ⟨name, false, ps ++ (l.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩ } := by
    intro l
    induction l with
    | nil => intro ps; simp
    | cons a l ih =>
      intro ps
      have : PipelineFormatter.add_param (α := ℝ) { self with steps := self.steps.push ⟨name, false, ps⟩ } a.1 a.2 =
          { self with steps := self.steps.push ⟨name, false, ps.push ⟨a.1, a.2⟩⟩ } :=
        push_param_last _ self.steps ⟨name, false, ps⟩ rfl a.1 a.2
      rw [List.foldl_cons, this, ih]
      simp
  rw [add_step_eq, key]
  simp

/-! ## `+approx` and ingestion -/

/-- What `setUseApproxTMerc` does to one step. -/
noncomputable def withApprox (s : Step) : Step :=
  if (s.name = "tmerc" ∨ s.name = "utm") ∧ ∀ p ∈ s.params, p.key ≠ "approx" then
    { s with params := #[⟨"approx", ""⟩] ++ s.params }
  else s

/-- **`mark_approx`** puts `+approx` first on a `tmerc` or `utm` step that has none, and leaves every other step
alone. -/
theorem mark_approx_eq (self : PipelineFormatter) (s : Step) :
    PipelineFormatter.mark_approx (α := ℝ) self s = withApprox s := by
  obtain ⟨n, i, ps⟩ := s
  have hany : (ps.any fun p => Param.keyed (α := ℝ) p "approx") = true ↔ ¬ ∀ p ∈ ps, p.key ≠ "approx" := by
    rw [Array.any_eq_true']
    simp [Param.keyed]
  have hsl : Rs.slice ps 0 0 ++ #[(⟨"approx", ""⟩ : Param)] ++ Rs.slice ps 0 (Int.ofNat ps.size) =
      #[⟨"approx", ""⟩] ++ ps := by
    have : (Int.ofNat ps.size).toNat = ps.size := rfl
    simp [Rs.slice, this]
  have htm : (match n with | "tmerc" | "utm" => true | _ => false) = true ↔ (n = "tmerc" ∨ n = "utm") := by
    split <;> simp_all
  unfold PipelineFormatter.mark_approx withApprox
  by_cases c : (n = "tmerc" ∨ n = "utm") ∧ ∀ p ∈ ps, p.key ≠ "approx"
  · have a : ¬ (ps.any fun p => Param.keyed (α := ℝ) p "approx") = true := fun h => hany.mp h c.2
    have a' : (ps.any fun p => Param.keyed (α := ℝ) p "approx") = false := Bool.eq_false_iff.mpr a
    simp only [Id.run, a', if_pos c]
    rw [if_pos ⟨htm.mpr c.1, Bool.false_ne_true⟩, hsl]
    rfl
  · simp only [Id.run, if_neg c]
    rw [if_neg]
    · rfl
    · intro h
      exact c ⟨htm.mp h.1, Classical.byContradiction fun x => h.2 (hany.mpr x)⟩

/-- Marking twice adds `+approx` once. -/
theorem withApprox_idem (s : Step) : withApprox (withApprox s) = withApprox s := by
  by_cases c : (s.name = "tmerc" ∨ s.name = "utm") ∧ ∀ p ∈ s.params, p.key ≠ "approx"
  · have e : withApprox s = { s with params := #[⟨"approx", ""⟩] ++ s.params } := if_pos c
    rw [e]
    refine if_neg fun h => h.2 ⟨"approx", ""⟩ (by simp) rfl
  · have e : withApprox s = s := if_neg c
    rw [e, e]

end ProjProofs.PipeInv
