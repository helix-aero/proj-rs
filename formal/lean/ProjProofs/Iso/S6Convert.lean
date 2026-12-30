import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.factory.s02
import Mathlib.Tactic

/-! # Conversions: the two exports of a transverse Mercator, parameters, names and epochs -/

set_option linter.unusedVariables false

namespace ProjModel.S6Convert

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

private theorem s6_ok_bind {ε β γ : Type} (a : β) (f : β → Except ε γ) : ((Except.ok a : Except ε β) >>= f) = f a := rfl

private theorem s6_error_bind {ε β γ : Type} (e : ε) (f : β → Except ε γ) : ((Except.error e : Except ε β) >>= f) = .error e := rfl

set_option maxHeartbeats 1000000 in
private theorem s6_same_once (r r' : ∀ (self : Conversion α) (approx_tmerc : pipeline.TmercExport), Except FactoryError String)
    (c : Conversion α) (h : ∀ m, buildop.lookup_method (α := α) c.method = some m → m.epsg_code ≠ 9807 ∧ m.epsg_code ≠ 1111)
    (hr : r { c with inverted := false } .Exact = r' { c with inverted := false } .Approximate) :
    Conversion.export_to_proj_inner.once r c .Exact = Conversion.export_to_proj_inner.once r' c .Approximate := by
  unfold Conversion.export_to_proj_inner.once
  simp only [hr]
  cases hm : buildop.lookup_method (α := α) c.method with
  | none => rfl
  | some m =>
    obtain ⟨h1, h2⟩ := h m hm
    dsimp only [Rs.okOr]
    simp only [s6_ok_bind, h1, h2, false_or, false_and, and_false, ite_false]

/-- Exact or approximate, the PROJ string of a conversion is the same, and refused with the same error, unless its method is one of the
two transverse Mercators (9807 and 1111). -/
theorem s6_approx_only_tmerc (c : Conversion α)
    (h : ∀ m, buildop.lookup_method (α := α) c.method = some m → m.epsg_code ≠ 9807 ∧ m.epsg_code ≠ 1111) :
    c.export_to_proj_string = c.export_to_proj_string_approx_tmerc := by
  have deep : ∀ (n : Nat) (c : Conversion α),
      (∀ m, buildop.lookup_method (α := α) c.method = some m → m.epsg_code ≠ 9807 ∧ m.epsg_code ≠ 1111) →
      Conversion.export_to_proj_inner.deep n c .Exact = Conversion.export_to_proj_inner.deep n c .Approximate := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => exact fun c h => s6_same_once _ _ c h (ih _ h)
  exact s6_same_once _ _ c h (deep _ _ h)

/-- A conversion written from its method `m`: not inverted, and none of the writers for a special case takes it. -/
structure s6_ByMethod (c : Conversion α) (m : parammap.MethodMap) : Prop where
  method : buildop.lookup_method (α := α) c.method = some m
  direct : c.inverted = false
  text : c.method.proj_based_text = none
  vertical : c.vertical_unit_proj_string = none
  popular : c.is_popular_visualisation_mercator = false
  rotated : c.proj_ob_tran_string = none
  based : c.proj_based_string = none
  adams : Rs.eqIgnoreCase c.method.name' "Adams_Square_II" = false
  peirce : Rs.startsWith m.wkt2_name (Rs.pStr "Peirce Quincuncial") = false

set_option maxHeartbeats 1000000 in
private theorem s6_utm_once (r : ∀ (self : Conversion α) (approx_tmerc : pipeline.TmercExport), Except FactoryError String)
    (t : pipeline.TmercExport) (c : Conversion α) (m : parammap.MethodMap) (z : Int) (h : buildop.UtmHemisphere)
    (w : s6_ByMethod c m) (hc : m.epsg_code = 9807) (hz : c.utm_zone = some (z, h)) :
    Conversion.export_to_proj_inner.once r c t = .ok (Rs.join (#["+proj=utm"] ++ (if t = .Approximate then #["+approx"] else #[])
      ++ #["+zone=" ++ toString z] ++ (if h = .South then #["+south"] else #[])) " ") := by
  unfold Conversion.export_to_proj_inner.once
  simp only [w.text, w.direct, w.adams, w.method, w.peirce, w.vertical, w.popular, w.rotated, w.based, hz, Rs.okOr, s6_ok_bind, hc,
    Bool.false_eq_true, ite_false]
  have k : Rs.eqIgnoreCase c.method.name "Adams_Square_II" = false := w.adams
  cases t <;> cases h <;> simp [pure, Except.pure, k]

/-- A transverse Mercator that is a zone of UTM is written `+proj=utm +zone=n`, with `+south` in the south; the approximate export only
adds `+approx`. -/
theorem s6_utm_exports (c : Conversion α) (m : parammap.MethodMap) (z : Int) (h : buildop.UtmHemisphere)
    (w : s6_ByMethod c m) (hc : m.epsg_code = 9807) (hz : c.utm_zone = some (z, h)) :
    c.export_to_proj_string = .ok (Rs.join (#["+proj=utm", "+zone=" ++ toString z] ++ if h = .South then #["+south"] else #[]) " ") ∧
      c.export_to_proj_string_approx_tmerc
        = .ok (Rs.join (#["+proj=utm", "+approx", "+zone=" ++ toString z] ++ if h = .South then #["+south"] else #[]) " ") := by
  refine ⟨(s6_utm_once _ .Exact c m z h w hc hz).trans ?_,
    (s6_utm_once _ .Approximate c m z h w hc hz).trans ?_⟩ <;> cases h <;> rfl

/-! ### Fields -/

/-- The pseudo-Mercator conversion is known by its name, whatever the case of its ASCII letters. -/
theorem s6_popular (c : Conversion α) :
    c.is_popular_visualisation_mercator = true ↔ c.identified.name.toList.map Rs.lowerC = "popular visualisation mercator".toList := by
  unfold Conversion.is_popular_visualisation_mercator Rs.eqIgnoreCase Conversion.name
  rw [beq_iff_eq]
  have e : Rs.lower "Popular Visualisation Mercator" = "popular visualisation mercator" := by decide
  rw [e]
  unfold Rs.lower
  rw [String.ext_iff, String.toList_ofList]

/-- A parameter holds the four things it was made of, and nothing else makes a parameter. -/
theorem s6_parameter (n s k : String) (v : ParameterValue α) (p : Parameter α) :
    ((Conversion.parameter n s k v).name = n ∧ (Conversion.parameter n s k v).code_space = s ∧ (Conversion.parameter n s k v).code = k ∧
      (Conversion.parameter n s k v).value = v) ∧ Conversion.parameter p.name p.code_space p.code p.value = p :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The epochs put on an operation of any kind are the ones read back, and putting back those it has changes nothing. -/
theorem s6_epochs (o : CoordinateOperation α) (s t : Option α) :
    (factory.with_epochs o s t).epochs = (s, t) ∧ factory.with_epochs o o.epochs.1 o.epochs.2 = o := by
  rcases o with x | x | x <;> cases x <;> exact ⟨rfl, rfl⟩

/-- The remarks of a CRS of any kind are those of its identification. -/
theorem s6_remarks (c : Crs α) : c.remarks = c.identified.remarks := by
  cases c with
  | Geodetic g => cases g <;> rfl
  | _ => rfl

end ProjModel.S6Convert
