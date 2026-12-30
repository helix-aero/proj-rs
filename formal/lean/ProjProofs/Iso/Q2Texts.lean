import ProjProofs.LemmasA
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.wkt.s16

/-! # What is written in WKT, and what two operations must share to be equivalent -/

namespace ProjModel.Q2Texts

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import LotA

variable {α : Type} [Num α]

private theorem q2_bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

private theorem q2_okOr {ε β : Type} {x : Option β} {e : ε} {b : β} (h : Rs.okOr x e = .ok b) : x = some b := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

private theorem q2_map_ok {ε β γ : Type} {x : Except ε β} {f : β → γ} {c : γ} (h : Except.map f x = .ok c) : ∃ b, x = .ok b ∧ f b = c := by
  cases x with
  | error e => cases h
  | ok b => cases h; exact ⟨b, rfl, rfl⟩

private theorem q2_ite {β : Type} {P c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x)
    (h1 : c → a = x → P) (h2 : ¬ c → b = x → P) : P := by
  by_cases k : c
  · exact h1 k ((ite_eq_left k).symm.trans h)
  · exact h2 k ((ite_eq_right k).symm.trans h)


private theorem q2_bind {β γ : Type} {G : Prop} (P : β → Prop) {x : Id β} {f : β → Id γ} {r : γ} (h : (x >>= f) = r) (hx : P x)
    (k : ∀ s, P s → f s = r → G) : G := k x hx h

/-- A number with a minus sign, a negative zero too, is written as its opposite with `-` before it; a precision under one digit is
one digit. -/
theorem q2_format_g (v w : α) (p : Int) (a : Num.abs v = Num.abs w) (hv : Num.isSignNegative v = true) (hw : Num.isSignNegative w = false) :
    wkt.format_g (α := α) v p = "-" ++ wkt.format_g (α := α) w p ∧ (p ≤ 1 → wkt.format_g (α := α) v p = wkt.format_g (α := α) v 1) := by
  constructor
  · unfold wkt.format_g
    simp only [a, hv, hw, Id.run, pure, ite_true, Bool.false_eq_true, ite_false]
  · intro h
    have e : Rs.imax p 1 = Rs.imax 1 1 := by unfold Rs.imax; omega
    unfold wkt.format_g
    rw [e]

/-- The name of a parameter in WKT 1 is missing only for a method whose table says that this parameter has none. -/
theorem q2_wkt1_parameter_name (m : Option parammap.MethodMap) (x : Parameter α) (h : wkt.wkt1_parameter_name (α := α) m x = none) :
    ∃ k, m = some k ∧ ∃ y ∈ k.params, y.wkt1_name = none := by
  unfold wkt.wkt1_parameter_name at h
  dsimp only [Id.run, pure] at h
  split at h
  swap
  · cases h
  next k =>
  split at h
  swap
  · cases h
  next y hy =>
  refine ⟨k, rfl, y, ?_, by simpa using h⟩
  split at hy
  · rw [Option.or_eq_some_iff] at hy
    rcases hy with hy | ⟨-, hy⟩ <;> exact Array.mem_of_find?_eq_some hy
  · exact Array.mem_of_find?_eq_some hy

/-- Two transformations found equivalent, by any criterion, go the same way and have equivalent interpolation CRSs. -/
theorem q2_transformation_equivalent (s o : Transformation α) (k : equiv.Equivalence)
    (h : Transformation.is_equivalent_to_with (α := α) s o k = true) :
    s.inverted = o.inverted ∧
      buildop.crs_option (α := α) (Transformation.interpolation_crs (α := α) s) (Transformation.interpolation_crs (α := α) o) = true := by
  unfold Transformation.is_equivalent_to_with at h
  dsimp only [Id.run, pure] at h
  refine q2_ite h (fun _ h => by cases h) (fun _ h => ?_)
  refine q2_ite h (fun _ h => ?_) (fun _ h => ?_)
  · refine q2_ite h (fun _ h => ?_) (fun _ h => by cases h)
    rw [Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.2, h.1⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.2, h.1.1.2⟩

/-- Two geodetic datums found equivalent with the help of the database have equivalent ellipsoids, prime meridians and epochs: a
name the database knows is never enough. -/
theorem q2_frames_with_database (l r : GeodeticReferenceFrame α) (db : factory.DatabaseContext α)
    (h : equiv.frames_equivalent_with_database (α := α) l r db = true) :
    equiv.ellipsoid_equivalent_criterion (α := α) (GeodeticReferenceFrame.ellipsoid' (α := α) l) (GeodeticReferenceFrame.ellipsoid' (α := α) r) .Equivalent = true ∧
      equiv.meridian_equivalent_criterion (α := α) (GeodeticReferenceFrame.prime_meridian' (α := α) l) (GeodeticReferenceFrame.prime_meridian' (α := α) r) .Equivalent = true ∧
      equiv.epoch_equivalent (α := α) (GeodeticReferenceFrame.frame_reference_epoch (α := α) l) (GeodeticReferenceFrame.frame_reference_epoch (α := α) r) .Equivalent = true := by
  unfold equiv.frames_equivalent_with_database at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- An operation needs a time with each coordinate only when it has no source epoch of its own. -/
theorem q2_input_time (o : CoordinateOperation α) (h : CoordinateOperation.requires_per_coordinate_input_time (α := α) o = true) :
    (CoordinateOperation.epochs (α := α) o).1 = none := by
  unfold CoordinateOperation.requires_per_coordinate_input_time at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold CoordinateOperation.requires_per_coordinate_input_time.once at h
  rw [Bool.and_eq_true] at h
  exact Option.isNone_iff_eq_none.mp h.1

/-- The text ESRI registered for a projected CRS is used only for WKT 1 in the way of ESRI, with a database: it is a
`PROJCS`, and it reads back as a projected CRS equivalent to the one written. -/
theorem q2_esri_projected_text (c : ProjectedCRS α) (f : wkt.WktFormatter α) (s : String) (h : wkt.esri_projected_text (α := α) c f = some s) :
    f.esri = true ∧ f.wkt2 = false ∧ f.db.isSome = true ∧ Rs.startsWith s (Rs.pStr "PROJCS") = true ∧
      ∃ r o q j, WktParser.create_from_wkt (α := α) r s = .ok (o, q) ∧ WktObject.crs (α := α) o = some (.Projected j) ∧
        ProjectedCRS.is_equivalent_to_with (α := α) c j .Equivalent = true := by
  unfold wkt.esri_projected_text at h
  refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
  push Not at k
  obtain ⟨db, hdb, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨k.1, by simpa using k.2, by rw [hdb]; rfl, ?_⟩
  dsimp (config := { zeta := false, zetaDelta := false }) only at h
  extract_lets d0 d2 ids p0 jA at h
  have J : ∀ code, jA () code = some s → Rs.startsWith s (Rs.pStr "PROJCS") = true ∧
      ∃ r o q j, WktParser.create_from_wkt (α := α) r s = .ok (o, q) ∧ WktObject.crs (α := α) o = some (.Projected j) ∧
        ProjectedCRS.is_equivalent_to_with (α := α) c j .Equivalent = true := by
    intro code h
    dsimp only [jA] at h
    obtain ⟨text, -, h⟩ := Option.bind_eq_some_iff.mp h
    refine q2_ite h (fun _ h => by cases h) (fun n h => ?_)
    generalize hr : WktParser.create_from_wkt (α := α) _ text = r at h
    cases r with
    | error e => cases h
    | ok r =>
      dsimp only [Except.map] at h
      split at h
      · next j hj =>
        refine q2_ite h (fun e h => ?_) (fun _ h => by cases h)
        cases h
        exact ⟨not_not.mp n, _, r.1, r.2, j, hr, hj, e⟩
      · cases h
  clear_value jA d2
  split at h
  · refine q2_ite h (fun _ h => J _ h) (fun _ h => ?_)
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact J _ h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact J _ h

/-- A conversion with no foreign parameter, of a method the tables know, has only parameters of that method, by their code or by
their name. -/
theorem q2_foreign_parameter (c : Conversion α) (n : Int) (m : parammap.MethodMap)
    (hn : Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (OperationMethod.code' (α := α) (Conversion.method' (α := α) c)) = .ok n)
    (hm : parammap.method_by_code (α := α) n = some m) (h : conversion_has_foreign_parameter (α := α) c = false) :
    ∀ x ∈ Conversion.parameters' (α := α) c, ∃ y ∈ m.params,
      (y.epsg_code ≠ 0 ∧ (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Parameter.code' (α := α) x)).toOption.getD 0 = y.epsg_code) ∨
        equiv.equivalent_name (α := α) y.wkt2_name (Parameter.name' (α := α) x) = true ∨
        ∃ w, y.wkt1_name = some w ∧ equiv.equivalent_name (α := α) w (Parameter.name' (α := α) x) = true := by
  unfold conversion_has_foreign_parameter at h
  simp only [hn, Except.toOption, Option.bind_some, hm, Id.run, pure] at h
  intro x hx
  have h := Array.any_eq_false'.mp h x hx
  simp only [Bool.not_eq_true, Bool.not_eq_false', Array.any_eq_true'] at h
  obtain ⟨y, hy, h⟩ := h
  refine ⟨y, hy, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact .inl ⟨h.1, of_decide_eq_true h.2⟩
  · exact .inr (.inl h)
  · cases k : y.wkt1_name with
    | none => rw [k] at h; cases h
    | some w => rw [k] at h; exact .inr (.inr ⟨w, rfl, h⟩)

end ProjModel.Q2Texts
