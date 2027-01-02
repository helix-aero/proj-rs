import ProjProofs.LemmasA
import ProjProofs.Reals
import ProjModel.Gen.engine.datum_ops.s01
import ProjModel.Gen.engine.datum_ops.s02
import ProjModel.Gen.engine.datum_ops.s03

/-! Datum shifts: the keys each operation takes, how a switch and a convention are read, and the kinds of
coordinates. -/

namespace ProjModel.Gen.engine.datum_ops
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

/-- An error about a key of `helmert`, `molobadekas` or `molodensky` names that very key; only a key none of them
takes is called "parameter". -/
theorem m7_key_named (k : String) :
    (k ∈ (HELMERT_KEYS (α := α)).toList ∨ k ∈ (MOLOBADEKAS_KEYS (α := α)).toList ∨
      k ∈ (MOLODENSKY_KEYS (α := α)).toList → key_name (α := α) k = k) ∧
    (key_name (α := α) k = k ∨ key_name (α := α) k = "parameter") := by
  constructor
  · intro h
    simp only [HELMERT_KEYS, MOLOBADEKAS_KEYS, MOLODENSKY_KEYS, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    all_goals (repeat' (rcases h with rfl | h)) <;> rfl
  · unfold key_name
    split <;> simp

/-- The four datum operations of this file, and no other name, have their keys here; `webmerc` takes none of its
own. -/
theorem m7_extra_keys (name : String) :
    ((extra_keys (α := α) name).isSome = true ↔
      name = "helmert" ∨ name = "molodensky" ∨ name = "molobadekas" ∨ name = "webmerc") ∧
    extra_keys (α := α) "webmerc" = some #[] := by
  refine ⟨?_, rfl⟩
  unfold extra_keys
  split <;> simp_all

/-- A plane similarity takes and gives projected coordinates, a similarity of space geocentric ones; `molodensky`
works on angles. The kind given is always the kind taken. -/
theorem m7_kinds (e : EpochShift α) (m : Molodensky α) :
    e.output_kind = e.input_kind ∧
    (e.input_kind = IoKind.Projected ∨ e.input_kind = IoKind.Cartesian) ∧
    (e.input_kind = IoKind.Projected ↔ ∃ s ds t dt, e.law = Law.Planar s ds t dt) ∧
    m.input_kind = IoKind.Angular ∧ m.output_kind = IoKind.Angular := by
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩ <;> unfold EpochShift.input_kind <;> cases e.law <;> simp

/-- A switch that is not in the definition is neither on nor off. -/
theorem m7_switch_absent (p : Params) (key : String) (h : p.flag (α := α) key = false) :
    switch (α := α) p key = .ok none := by
  unfold switch; simp [h]

/-- A switch is read by its first letter alone: nothing, `T` or `t` turn it on, `F` or `f` turn it off, and any
other letter is refused with the name of the key. So `+exact=false` is off, and `+exact=1` is an error. -/
theorem m7_switch (p : Params) (key text : String) (hf : p.flag (α := α) key = true)
    (ht : p.text (α := α) key = some text) :
    switch (α := α) p key =
      match Rs.getO (Rs.bytes text) 0 with
      | none | some 84 | some 116 => .ok (some Switch.On)
      | some 70 | some 102 => .ok (some Switch.Off)
      | _ => .error (CreateError.IllegalValue (key_name (α := α) key)) := by
  unfold switch
  simp only [hf, ht]
  simp
  cases Rs.getO (Rs.bytes text) 0 with
  | none => rfl
  | some b =>
    by_cases h1 : b = 84 <;> by_cases h2 : b = 116 <;> by_cases h3 : b = 70 <;> by_cases h4 : b = 102 <;>
      simp_all

/-- A `+convention` that is neither of the two known ones is refused, with the message about its value. -/
theorem m7_bad_convention (p : Params) (b : Bool) (c : String) (h : p.text (α := α) "convention" = some c)
    (h1 : c ≠ "position_vector") (h2 : c ≠ "coordinate_frame") :
    convention_of (α := α) p b = .error (invalid_convention (α := α)) := by
  unfold convention_of
  simp only [h]
  split <;> simp_all

/-- The distances of these operations are measured on the ellipsoid of the definition. -/
theorem m7_distance_ellipsoid (e : EpochShift α) (m : Molodensky α) :
    e.distance_ellipsoid = (e.frame.earth.a', e.frame.earth.es') ∧
    m.distance_ellipsoid = (m.frame.earth.a', m.frame.earth.es') := ⟨rfl, rfl⟩

/-- The second of arc of the rotations: 648000 of them make a half turn. -/
theorem m7_arcsec : 648000 * ARCSEC_TO_RAD (α := ℝ) = Real.pi := by
  change (648000 : ℝ) * (Real.pi / ((180.0 : ℝ) * (3600.0 : ℝ))) = _
  norm_num; ring

end ProjModel.Gen.engine.datum_ops
