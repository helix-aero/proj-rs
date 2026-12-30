import ProjProofs.LemmasA
import ProjModel.Gen.crs.s15

/-! # The reader of WKT: CRSs of time and of a parameter, and the texts of PROJ -/

namespace ProjModel.Q2Kinds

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

private theorem q2_derived (p q : WktParser α) (n : WktNode) (b : Crs α) (c : Conversion α) (s : CoordinateSystem α) (o : WktObject α)
    (h : WktParser.derived (α := α) p n b c s = .ok (o, q)) : ∃ d, o = .Crs (.Derived d) ∧ d.base = b := by
  unfold WktParser.derived at h
  obtain ⟨⟨x, p1⟩, -, h⟩ := q2_bind_ok h
  cases h
  exact ⟨_, rfl, rfl⟩

/-- A node of a temporal CRS gives a CRS derived from a temporal one when it holds a `BASETIMECRS`, and a temporal CRS otherwise. -/
theorem q2_build_temporal (p q : WktParser α) (n : WktNode) (o : WktObject α) (h : WktParser.build_temporal_object (α := α) p n = .ok (o, q)) :
    if (WktNode.child (α := α) n #["BASETIMECRS"]).isSome = true then ∃ d b, o = .Crs (.Derived d) ∧ d.base = .Temporal b
    else ∃ c, o = .Crs (.Temporal c) := by
  unfold WktParser.build_temporal_object at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.build_temporal_object.once at h
  split at h
  · next b hb =>
    simp only [hb, Option.isSome_some, ite_true]
    obtain ⟨⟨a1, p1⟩, -, h⟩ := q2_bind_ok h
    obtain ⟨⟨a2, p2⟩, -, h⟩ := q2_bind_ok h
    obtain ⟨⟨a3, p3⟩, -, h⟩ := q2_bind_ok h
    dsimp only at h
    generalize hr : WktParser.derived (α := α) p3 n (.Temporal a1) a2 (.Temporal a3) = r at h
    cases r with
    | error e => cases h
    | ok r =>
      cases h
      obtain ⟨d, e, k⟩ := q2_derived _ _ _ _ _ _ _ hr
      exact ⟨d, _, e, k⟩
  · next hb =>
    obtain ⟨⟨a1, p1⟩, -, h⟩ := q2_bind_ok h
    cases h
    split
    · next k => cases k' : WktNode.child (α := α) n #["BASETIMECRS"] with
      | none => rw [k'] at k; cases k
      | some x => exact absurd k' (hb x)
    · exact ⟨_, rfl⟩

/-- A node of a parametric CRS gives a CRS derived from a parametric one when it holds a `BASEPARAMCRS`, and a parametric CRS
otherwise. -/
theorem q2_build_parametric (p q : WktParser α) (n : WktNode) (o : WktObject α) (h : WktParser.build_parametric_object (α := α) p n = .ok (o, q)) :
    if (WktNode.child (α := α) n #["BASEPARAMCRS"]).isSome = true then ∃ d b, o = .Crs (.Derived d) ∧ d.base = .Parametric b
    else ∃ c, o = .Crs (.Parametric c) := by
  unfold WktParser.build_parametric_object at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.build_parametric_object.once at h
  split at h
  · next b hb =>
    simp only [hb, Option.isSome_some, ite_true]
    obtain ⟨⟨a1, p1⟩, -, h⟩ := q2_bind_ok h
    obtain ⟨⟨a2, p2⟩, -, h⟩ := q2_bind_ok h
    obtain ⟨⟨a3, p3⟩, -, h⟩ := q2_bind_ok h
    dsimp only at h
    generalize hr : WktParser.derived (α := α) p3 n (.Parametric a1) a2 (.Parametric a3) = r at h
    cases r with
    | error e => cases h
    | ok r =>
      cases h
      obtain ⟨d, e, k⟩ := q2_derived _ _ _ _ _ _ _ hr
      exact ⟨d, _, e, k⟩
  · next hb =>
    obtain ⟨⟨a1, p1⟩, -, h⟩ := q2_bind_ok h
    cases h
    split
    · next k => cases k' : WktNode.child (α := α) n #["BASEPARAMCRS"] with
      | none => rw [k'] at k; cases k
      | some x => exact absurd k' (hb x)
    · exact ⟨_, rfl⟩

/-- A change of vertical unit has a PROJ text of its own for two methods only: 1068, height to depth, and 1069, change of unit. -/
theorem q2_vertical_unit (c : Conversion α) (s : String) (h : Conversion.vertical_unit_proj_string (α := α) c = some s) :
    OperationMethod.epsg_number (α := α) c.method = 1068 ∨ OperationMethod.epsg_number (α := α) c.method = 1069 := by
  unfold Conversion.vertical_unit_proj_string at h
  dsimp only at h
  split at h
  · next k => exact .inl k
  · next k => exact .inr k
  · cases h

/-- A WKT 1 Mercator is taken for the web Mercator only when its `EXTENSION["PROJ4", …]` says a sphere of the radius of WGS 84 and
no shift of datum, with no offset and no central meridian. -/
theorem q2_web_merc_proj4 (n j : WktNode) (h : has_web_merc_proj4 (α := α) n j = true) :
    ∃ e, WktNode.child (α := α) n #["EXTENSION"] = some e ∧ e.children.size = 2 ∧
      ∀ w ∈ (#["+proj=merc", "+a=6378137", "+b=6378137", "+lon_0=0", "+x_0=0", "+y_0=0", "+nadgrids=@null"] : Array String),
        Rs.contains (strip_quotes (α := α) (Rs.idx e.children 1)) (Rs.pStr w) = true := by
  unfold has_web_merc_proj4 at h
  dsimp only [Id.run, pure] at h
  split at h
  swap
  · cases h
  refine q2_ite h (fun _ h => by cases h) (fun _ h => ?_)
  split at h
  swap
  · cases h
  next e he =>
  refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
  refine q2_ite h (fun _ h => by cases h) (fun _ h => ?_)
  refine ⟨e, he, not_not.mp k, ?_⟩
  simp only [Bool.and_eq_true] at h
  exact fun w hw => Array.all_eq_true'.mp h.1.1.1 w hw

end ProjModel.Q2Kinds
