import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.ctor.s02
import ProjModel.Gen.iso19111.projfam.s05
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04

/-! # `iso19111`: UTM CRS of a PROJ string, and the codes given to the parameters of an operation -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.ctor

open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- A stored parameter with the code of a specification. -/
def coded (p : Parameter α) (s : ParameterSpec α) : Parameter α := { p with code_space := s.code_space, code := s.code }

omit [Num α] in
private theorem set_twice (a : Array (Parameter α)) (i : ℤ) (s : ParameterSpec α) (h0 : 0 ≤ i) (h : i.toNat < a.size) :
    Rs.setIdx (Rs.setIdx a i { Rs.idx a i with code_space := s.code_space }) i
      { Rs.idx (Rs.setIdx a i { Rs.idx a i with code_space := s.code_space }) i with code := s.code } = Rs.setIdx a i (coded (Rs.idx a i) s) := by
  rw [idx_setIdx _ _ _ _ h0 h0 h, ite_eq_left rfl]
  unfold Rs.setIdx
  simp [coded]

/-- **`ctor::identify`**: each stored parameter that has a specification at its place takes the authority and the code of it, and keeps
its name and value; the others do not change, none is added or lost; the method takes the given authority and code. -/
theorem n2_ctor_identify (stored : Array (Parameter α)) (m : OperationMethod α) (specs : Array (ParameterSpec α)) (s c : String) :
    (identify stored m specs s c).2 = { m with code_space := s, code := c } ∧
    (identify stored m specs s c).1.size = stored.size ∧
    ∀ i : ℤ, 0 ≤ i → i < stored.size →
      Rs.idx (identify stored m specs s c).1 i = if i < specs.size then coded (Rs.idx stored i) (Rs.idx specs i) else Rs.idx stored i := by
  let I : ℤ → Array (Parameter α) → Prop := fun k a => a.size = stored.size ∧ ∀ i : ℤ, 0 ≤ i → i < stored.size →
    Rs.idx a i = if i < k then coded (Rs.idx stored i) (Rs.idx specs i) else Rs.idx stored i
  let n : ℤ := Rs.imin (Int.ofNat stored.size) (Int.ofNat specs.size)
  have n1 : n = min (stored.size : ℤ) (specs.size : ℤ) := rfl
  have key : I n (Id.run (forIn (Rs.rangeI 0 n) stored fun t a =>
      (pure (.yield (Rs.setIdx (Rs.setIdx a t { Rs.idx a t with code_space := (Rs.idx specs t).code_space }) t
        { Rs.idx (Rs.setIdx a t { Rs.idx a t with code_space := (Rs.idx specs t).code_space }) t with code := (Rs.idx specs t).code })) : Id _))) := by
    refine range_inv 0 n (by omega) stored _ I (I n) ⟨rfl, fun i h0 _ => ?_⟩ (fun _ h => h) ?_
    · rw [ite_eq_right (by omega)]
    · rintro k a k0 k1 ⟨h1, h2⟩
      refine Or.inr ⟨_, rfl, ?_⟩
      rw [set_twice _ _ _ k0 (by omega)]
      refine ⟨by simp [h1], fun i i0 i1 => ?_⟩
      rw [idx_setIdx _ _ _ _ k0 i0 (by omega)]
      split
      · rename_i e
        have e : i = k := by omega
        subst e
        rw [ite_eq_left (by omega), h2 i i0 i1, ite_eq_right (by omega)]
      · rename_i e
        have e : i ≠ k := fun h => e (by rw [h])
        rw [h2 i i0 i1]
        by_cases h : i < k
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
  refine ⟨rfl, key.1, fun i i0 i1 => (key.2 i i0 i1).trans ?_⟩
  by_cases h : i < specs.size
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **`Conversion::create_identified`**: the conversion made from the names and values of the specifications, where each parameter that has a
specification takes its authority and code and nothing else changes in it, and where the method takes the authority and code given. -/
theorem n2_conversion_create_identified (props : buildop.OpProps) (name space code : String) (specs : Array (ParameterSpec α)) (c : Conversion α)
    (h : Conversion.create_identified props name space code specs = .ok c) :
    ∃ b : Conversion α, Conversion.create props name (parameters_of specs).1 (parameters_of specs).2 = .ok b ∧
      c = { b with parameters := c.parameters, method := { b.method with code_space := space, code := code } } ∧
      c.parameters.size = b.parameters.size ∧ ∀ i : ℤ, 0 ≤ i → i < b.parameters.size →
        Rs.idx c.parameters i = if i < specs.size then coded (Rs.idx b.parameters i) (Rs.idx specs i) else Rs.idx b.parameters i := by
  unfold Conversion.create_identified at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases h
  have k := n2_ctor_identify b.parameters b.method specs space code
  exact ⟨b, hb, by rw [← k.1], k.2.1, k.2.2⟩

/-- **`Transformation::create_identified`**: the transformation made from the names and values of the specifications, where each parameter that
has a specification takes its authority and code and nothing else changes in it, and where the method takes the authority and code given. -/
theorem n2_transformation_create_identified (props : buildop.OpProps) (s t : Crs α) (i : Option (Crs α)) (name space code : String)
    (specs : Array (ParameterSpec α)) (a : Option α) (c : Transformation α)
    (h : Transformation.create_identified props s t i name space code specs a = .ok c) :
    ∃ b : Transformation α, Transformation.create props s t i name (parameters_of specs).1 (parameters_of specs).2 a = .ok b ∧
      c = { b with parameters := c.parameters, method := { b.method with code_space := space, code := code } } ∧
      c.parameters.size = b.parameters.size ∧ ∀ i : ℤ, 0 ≤ i → i < b.parameters.size →
        Rs.idx c.parameters i = if i < specs.size then coded (Rs.idx b.parameters i) (Rs.idx specs i) else Rs.idx b.parameters i := by
  unfold Transformation.create_identified at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases h
  have k := n2_ctor_identify b.parameters b.method specs space code
  exact ⟨b, hb, by rw [← k.1], k.2.1, k.2.2⟩

/-- **An ellipsoidal coordinate system has two or three axes**: it is made then, with these axes, and only then. -/
theorem n2_ellipsoidal_create (axes : Array (Axis α)) (c : EllipsoidalCS α) :
    EllipsoidalCS.create axes = .ok c ↔ (axes.size = 2 ∨ axes.size = 3) ∧ c = ⟨Identified.default', axes⟩ := by
  unfold EllipsoidalCS.create
  by_cases h : axes.size = 2 ∨ axes.size = 3
  · have : (decide ((2 : ℤ) ≤ Int.ofNat axes.size) && decide (Int.ofNat axes.size ≤ (3 : ℤ))) = true := by
      rcases h with h | h <;> rw [h] <;> rfl
    simp only [this, not_true, ite_false, true_and, h]
    exact ⟨fun e => by cases e; rfl, fun e => by rw [e]; rfl⟩
  · have : ¬ (decide ((2 : ℤ) ≤ Int.ofNat axes.size) && decide (Int.ofNat axes.size ≤ (3 : ℤ))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast]
      omega
    simp only [this, not_false_iff, ite_true, false_and, h, iff_false]
    intro e
    cases e

end ProjModel.Gen.iso19111.ctor

namespace ProjModel.Gen.iso19111.projfam

open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- **`+proj=utm`**: every CRS read is projected; its zone is a number from 1 to 60, its conversion the one of this zone, south when the
string has `+south` and north when not; its base CRS and axes are those of the same string read as a transverse Mercator. -/
theorem n2_utm_projected (r : Unit → utm_projected.Cycle α) (l : Array (String × String)) (c : Crs α)
    (e : utm_projected.once r l = .ok c) :
    ∃ zone conv b, Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (projstring.token (α := α) l "zone") = .ok zone ∧ 1 ≤ zone ∧ zone ≤ 60 ∧
      Conversion.create_utm_hemisphere (buildop.OpProps.new (α := α)) zone
        (if l.any (fun t => decide (t.1 = "south")) then .South else .North) = .ok conv ∧
      (r ()).iso19111_projstring_projected_from_proj_string
        ((l.filter fun t => decide (t.1 ≠ "zone") && decide (t.1 ≠ "south")).map fun t => if t.1 = "proj" then (t.1, "tmerc") else (t.1, t.2)) =
          .ok (.Projected b) ∧
      c = .Projected (ProjectedCRS.create b.name b.base_crs conv b.coordinate_system') := by
  have zoned : ∀ {z h} {conv : Conversion α}, Conversion.create_utm_hemisphere (buildop.OpProps.new (α := α)) z h = .ok conv → 1 ≤ z ∧ z ≤ 60 := by
    intro z h conv e
    by_cases q : (decide ((1 : ℤ) ≤ z) && decide (z ≤ (60 : ℤ))) = true
    · simpa using q
    · unfold Conversion.create_utm_hemisphere at e
      rw [ite_eq_left q] at e
      cases e
  unfold utm_projected.once at e
  obtain ⟨zone, hz, e⟩ := bind_eq_ok e
  have hz : Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (projstring.token (α := α) l "zone") = .ok zone := by
    revert hz
    cases Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (projstring.token (α := α) l "zone") with
    | error x => intro h; cases h
    | ok v => intro h; cases h; rfl
  have last : ∀ conv : Conversion α, (do
      let t ← (r ()).iso19111_projstring_projected_from_proj_string
        ((l.filter fun t => decide (t.1 ≠ "zone") && decide (t.1 ≠ "south")).map fun t => if t.1 = "proj" then (t.1, "tmerc") else (t.1, t.2))
      match t with
      | .Projected b => pure (.Projected (ProjectedCRS.create b.name b.base_crs conv b.coordinate_system'))
      | _ => throw (FactoryError.Invalid "+proj=utm is not projected") : Except FactoryError (Crs α)) = .ok c →
      ∃ b, (r ()).iso19111_projstring_projected_from_proj_string
        ((l.filter fun t => decide (t.1 ≠ "zone") && decide (t.1 ≠ "south")).map fun t => if t.1 = "proj" then (t.1, "tmerc") else (t.1, t.2)) =
          .ok (.Projected b) ∧ c = .Projected (ProjectedCRS.create b.name b.base_crs conv b.coordinate_system') := by
    intro conv e
    obtain ⟨t, ht, e⟩ := bind_eq_ok e
    cases t <;> first
      | exact ⟨_, ht, (Except.ok.inj e).symm⟩
      | cases e
  by_cases south : (l.any fun t => decide (t.1 = "south")) = true
  · rw [ite_eq_left south]
    have e : (Conversion.create_utm_south (buildop.OpProps.new (α := α)) zone >>= _) = .ok c := (ite_eq_left south).symm.trans e
    obtain ⟨conv, h1, e⟩ := bind_eq_ok e
    obtain ⟨b, h2, h3⟩ := last conv e
    exact ⟨zone, conv, b, hz, (zoned h1).1, (zoned h1).2, h1, h2, h3⟩
  · rw [ite_eq_right south]
    have e : (Conversion.create_utm_north (buildop.OpProps.new (α := α)) zone >>= _) = .ok c := (ite_eq_right south).symm.trans e
    obtain ⟨conv, h1, e⟩ := bind_eq_ok e
    obtain ⟨b, h2, h3⟩ := last conv e
    exact ⟨zone, conv, b, hz, (zoned h1).1, (zoned h1).2, h1, h2, h3⟩

end ProjModel.Gen.iso19111.projfam
