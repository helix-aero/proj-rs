import ProjProofs.LemmasA
import ProjModel.Gen.crs.s15

/-! # The reader of WKT: what a node must hold for its object to be made -/

namespace ProjModel.Q2Reader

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

/-- A child with one of these keywords is there. -/
def Has (n : WktNode) (names : Array String) : Prop := (WktNode.child (α := α) n names).isSome = true

/-- `SOURCECRS` and the like: the CRS is read only from a child of that keyword which holds itself a node with the keyword of a
CRS. -/
theorem q2_wrapped_crs (p q : WktParser α) (n : WktNode) (k : String) (c : Crs α)
    (h : WktParser.wrapped_crs (α := α) p n k = .ok (c, q)) :
    ∃ w, WktNode.child (α := α) n #[k] = some w ∧ ∃ i ∈ w.children, is_crs_keyword (α := α) i.value = true := by
  unfold WktParser.wrapped_crs at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.wrapped_crs.once at h
  obtain ⟨w, h1, h⟩ := q2_bind_ok h
  obtain ⟨i, h2, h⟩ := q2_bind_ok h
  have h2 := q2_okOr h2
  have h3 := Array.find?_some h2
  exact ⟨w, q2_okOr h1, i, Array.mem_of_find?_eq_some h2, h3⟩

private theorem q2_deriving_once (d) (p q : WktParser α) (n : WktNode) (c : Conversion α)
    (h : WktParser.deriving_conversion.once (α := α) d p n = .ok (c, q)) : Has (α := α) n #["DERIVINGCONVERSION"] := by
  unfold WktParser.deriving_conversion.once at h
  obtain ⟨w, h1, h⟩ := q2_bind_ok h
  unfold Has
  rw [q2_okOr h1]; rfl

private theorem q2_deep (n : Nat) : (Gen.crs.ignf_definition.deep (α := α) (n + 1) ()).part2.iso19111_wkt_import_WktParser_deriving_conversion =
    WktParser.deriving_conversion.once (Gen.crs.ignf_definition.deep (α := α) n) := rfl

/-- **A derived CRS is never read as its base**: when the node of an engineering, a temporal or a parametric CRS holds a base, an
object is given only if it holds the deriving conversion too. -/
theorem q2_derived_needs (p q : WktParser α) (n : WktNode) (o : WktObject α) :
    (WktParser.build_engineering_object (α := α) p n = .ok (o, q) → Has (α := α) n #["BASEENGCRS"] →
      Has (α := α) n #["DERIVINGCONVERSION"] ∧ Has (α := α) n #["CS"]) ∧
    (WktParser.build_temporal_object (α := α) p n = .ok (o, q) → Has (α := α) n #["BASETIMECRS"] → Has (α := α) n #["DERIVINGCONVERSION"]) ∧
    (WktParser.build_parametric_object (α := α) p n = .ok (o, q) → Has (α := α) n #["BASEPARAMCRS"] → Has (α := α) n #["DERIVINGCONVERSION"]) := by
  refine ⟨fun h b => ?_, fun h b => ?_, fun h b => ?_⟩
  · change WktParser.build_engineering_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) (999999 + 1)) p n = _ at h
    unfold WktParser.build_engineering_object.once at h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp b
    simp only [hw] at h
    obtain ⟨⟨a1, p1⟩, -, h⟩ := q2_bind_ok h
    dsimp only at h
    split at h
    · obtain ⟨⟨a2, p2⟩, h2, h⟩ := q2_bind_ok h
      rw [q2_deep] at h2
      obtain ⟨c, h3, h⟩ := q2_bind_ok h
      refine ⟨q2_deriving_once _ _ _ _ _ h2, ?_⟩
      unfold Has; rw [q2_okOr h3]; rfl
    · cases h
  · change WktParser.build_temporal_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) (999999 + 1)) p n = _ at h
    unfold WktParser.build_temporal_object.once at h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp b
    simp only [hw] at h
    obtain ⟨⟨a1, p1⟩, -, h⟩ := q2_bind_ok h
    obtain ⟨⟨a2, p2⟩, h2, h⟩ := q2_bind_ok h
    rw [q2_deep] at h2
    exact q2_deriving_once _ _ _ _ _ h2
  · change WktParser.build_parametric_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) (999999 + 1)) p n = _ at h
    unfold WktParser.build_parametric_object.once at h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp b
    simp only [hw] at h
    obtain ⟨⟨a1, p1⟩, -, h⟩ := q2_bind_ok h
    obtain ⟨⟨a2, p2⟩, h2, h⟩ := q2_bind_ok h
    rw [q2_deep] at h2
    exact q2_deriving_once _ _ _ _ _ h2

/-- A derived geodetic CRS is read only with its base, its deriving conversion and its own coordinate system. -/
theorem q2_derived_geodetic (p q : WktParser α) (n : WktNode) (o : WktObject α) (h : WktParser.build_derived_geodetic (α := α) p n = .ok (o, q)) :
    Has (α := α) n #["BASEGEODCRS", "BASEGEOGCRS"] ∧ Has (α := α) n #["DERIVINGCONVERSION"] ∧ Has (α := α) n #["CS"] := by
  change WktParser.build_derived_geodetic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) (999999 + 1)) p n = _ at h
  unfold WktParser.build_derived_geodetic.once at h
  obtain ⟨b, h1, h⟩ := q2_bind_ok h
  obtain ⟨⟨a2, p2⟩, h2, h⟩ := q2_bind_ok h
  rw [q2_deep] at h2
  obtain ⟨c, h3, h⟩ := q2_bind_ok h
  refine ⟨?_, q2_deriving_once _ _ _ _ _ h2, ?_⟩
  · unfold Has; rw [q2_okOr h1]; rfl
  · unfold Has; rw [q2_okOr h3]; rfl

end ProjModel.Q2Reader
