import ProjProofs.Reals
import ProjModel.Gen.iso19111.buildop.transformations.s03
import ProjModel.Gen.iso19111.buildop.transformations.s04
import ProjModel.Gen.iso19111.bound_import.s02
import ProjModel.Gen.iso19111.esri_parammap.s00

/-! # The parts a coordinate operation is built from: `buildop/transformations.rs`, `bound_import.rs`, `esri_parammap.rs` -/

namespace ProjModel.S4Build

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.buildop Gen.iso19111.buildop.transformations

variable {α : Type} [Num α]

/-- The code of the domain: one of the three, each in its place, so with three codes that differ the code tells the domain. -/
theorem s4_helmert_pick (c g2 g3 : Int) :
    HelmertDomain.pick (α := α) .Geocentric c g2 g3 = c ∧ HelmertDomain.pick (α := α) .Geographic2D c g2 g3 = g2 ∧
    HelmertDomain.pick (α := α) .Geographic3D c g2 g3 = g3 ∧
    (c ≠ g2 → c ≠ g3 → g2 ≠ g3 → ∀ a b : HelmertDomain, a.pick (α := α) c g2 g3 = b.pick (α := α) c g2 g3 → a = b) := by
  refine ⟨rfl, rfl, rfl, fun h1 h2 h3 a b h => ?_⟩
  cases a <;> cases b <;> simp_all [HelmertDomain.pick, eq_comm]

/-- The coordinate system in degrees of a CRS, when it has one: its axes. -/
inductive S4Angular : Crs α → Array (Axis α) → Prop
  | geographic (c : GeographicCRS α) : S4Angular (.Geographic c) c.coordinate_system.axes
  | geodetic (c : GeographicCRS α) : S4Angular (.Geodetic (.Geographic c)) c.coordinate_system.axes
  | spherical (c : SphericalGeodeticCRS α) : S4Angular (.Geodetic (.Spherical c)) c.coordinate_system.axes
  | derived (d : Gen.iso19111.niche.DerivedCRS α) (h : d.kind = .Geographic) : S4Angular (.Derived d) d.coordinate_system.axes

/-- The number of axes is given exactly for a geographic CRS, held alone or as a geodetic one, for a geodetic CRS with spherical
axes, and for a derived CRS of the geographic kind; it is the number of axes of its coordinate system. Any other CRS has none. -/
theorem s4_angular_axes (c : Crs α) (n : Int) :
    angular_axes c = some n ↔ ∃ a, S4Angular c a ∧ n = a.size := by
  constructor
  · intro h
    unfold angular_axes at h
    dsimp only at h
    split at h
    · cases h; exact ⟨_, .geographic _, rfl⟩
    · cases h; exact ⟨_, .geodetic _, rfl⟩
    · cases h; exact ⟨_, .spherical _, rfl⟩
    · split at h
      · next k => cases h; exact ⟨_, .derived _ k, rfl⟩
      · cases h
    · cases h
  · rintro ⟨a, h, rfl⟩
    cases h with
    | derived d h => simp only [angular_axes, h, ite_true]; rfl
    | _ => rfl

/-- By definition: the domain put in an operation built from numbers says nothing: no scope, no area, no box, no extent. -/
theorem s4_empty_domain : empty_domain (α := α) = ⟨none, none, none, none, none, none, none, none⟩ := rfl

/-- The name is "Transformation from A to B": with one of the two names fixed, two other names give two names. -/
theorem s4_transformation_name (a b c : String) :
    transformations.transformation_name (α := α) a b = "Transformation from " ++ a ++ " to " ++ b ∧
    (transformations.transformation_name (α := α) a b = transformations.transformation_name (α := α) a c ↔ b = c) ∧
    (transformations.transformation_name (α := α) a c = transformations.transformation_name (α := α) b c ↔ a = b) := by
  unfold transformations.transformation_name
  refine ⟨rfl, ⟨fun h => ?_, fun h => h ▸ rfl⟩, ⟨fun h => ?_, fun h => h ▸ rfl⟩⟩
  · have := congrArg String.toList h
    simp only [String.toList_append, List.append_cancel_left_eq] at this
    exact String.toList_injective this
  · have := congrArg String.toList h
    simp only [String.toList_append, List.append_cancel_left_eq, List.append_cancel_right_eq] at this
    exact String.toList_injective this

/-- By definition: the transformation the bound CRSs start from holds nothing: no name, no method, no parameter, no CRS, no
accuracy, no epoch, neither inverted nor ballpark. -/
theorem s4_plain_transformation : bound_import.plain_transformation (α := α) =
    { identified := Identified.named "", method := ⟨"", "", "", #[]⟩, parameters := #[], source := none, target := none,
      interpolation := none, accuracy := none, accuracy_text := none, version := none, point_motion := false, forward := none,
      inverted := false, source_epoch := none, target_epoch := none, ballpark := false } := rfl

/-- By definition: the three constructors of an ESRI parameter put each argument in its place, and no two of them give the same
parameter. -/
theorem s4_esri_param (e w t e' w' t' : String) (k k' : Int) :
    esri_parammap.EsriParam.value (α := α) e w k = .Value e w k ∧
    esri_parammap.EsriParam.fixed (α := α) e t = .Fixed e t ∧
    esri_parammap.EsriParam.defaulted (α := α) e w k t = .Defaulted e w k t ∧
    esri_parammap.EsriParam.value (α := α) e w k ≠ esri_parammap.EsriParam.fixed (α := α) e' t' ∧
    esri_parammap.EsriParam.value (α := α) e w k ≠ esri_parammap.EsriParam.defaulted (α := α) e' w' k' t' ∧
    esri_parammap.EsriParam.fixed (α := α) e t ≠ esri_parammap.EsriParam.defaulted (α := α) e' w' k' t' :=
  ⟨rfl, rfl, rfl, nofun, nofun, nofun⟩

/-- What a Molodensky transformation is made of. -/
structure S4Molodensky (p : OpProps) (s t : Crs α) (d : Array α) (a : Option α) (r : Transformation α) : Prop where
  values : r.parameters.toList.map Parameter.value = [ParameterValue.length (Rs.idx d 0), ParameterValue.length (Rs.idx d 1),
    ParameterValue.length (Rs.idx d 2), ParameterValue.length (Rs.idx d 3), ParameterValue.scale (Rs.idx d 4)]
  source : r.source = some s
  target : r.target = some t
  accuracy : r.accuracy = a
  domains : r.identified.domains = #[]
  remarks : r.identified.remarks = p.remarks
  name : r.identified.name = p.name.getD ("Transformation from " ++ s.name ++ " to " ++ t.name)
  forward : r.inverted = false

private theorem s4_mapped (m : parammap.MethodMap) (vs : List (ParameterValue α)) :
    (vs.length = m.params.size → ∃ q ps, mapped_method m vs.toArray = .ok (q, ps) ∧ ps.toList.map Parameter.value = vs) ∧
    (vs.length ≠ m.params.size → ∃ e, mapped_method m vs.toArray = .error e) := by
  constructor
  · intro h
    unfold mapped_method
    rw [ite_eq_right (by simp [h])]
    refine ⟨_, _, rfl, ?_⟩
    · rw [Array.toList_map, List.map_map, Array.toList_zip]
      rw [show (Parameter.value ∘ _ : parammap.ParamMap × ParameterValue α → ParameterValue α) = Prod.snd from rfl, List.map_snd_zip]
      simp [h]
  · intro h
    unfold mapped_method
    rw [ite_eq_left (by simp; omega)]
    exact ⟨_, rfl⟩

private theorem s4_identified (p : OpProps) (w : String) :
    (identified_from (α := α) p w).name = p.name.getD w ∧ (identified_from (α := α) p w).remarks = p.remarks := by
  unfold identified_from Identified.with_id
  simp only [Id.run, pure]
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- A Molodensky transformation is made exactly when the code is that of a method of five parameters; it then holds the three
shifts, the two differences of the ellipsoid in this order, both CRSs, the accuracy given, no domain, and the name given or, with
none, "Transformation from A to B". -/
theorem s4_molodensky (p : OpProps) (s t : Crs α) (k : Int) (d : Array α) (a : Option α) :
    ((∃ r, transformations.molodensky p s t k d a = .ok r) ↔
      ∃ m, parammap.method_by_code (α := α) k = some m ∧ m.params.size = 5) ∧
    ∀ r, transformations.molodensky p s t k d a = .ok r → S4Molodensky p s t d a r := by
  have cf : ∀ vs : List (ParameterValue α), vs.length = 5 →
      ((∃ r, transformations.build p s t k vs.toArray a = .ok r) ↔
        ∃ m, parammap.method_by_code (α := α) k = some m ∧ m.params.size = 5) ∧
      ∀ r, transformations.build p s t k vs.toArray a = .ok r → r.parameters.toList.map Parameter.value = vs ∧ r.source = some s ∧
        r.target = some t ∧ r.accuracy = a ∧ r.identified.domains = #[] ∧ r.identified.remarks = p.remarks ∧
        r.identified.name = p.name.getD ("Transformation from " ++ s.name ++ " to " ++ t.name) ∧ r.inverted = false := by
    intro vs hv
    unfold transformations.build Transformation.create_from_code
    rcases parammap.method_by_code (α := α) k with _ | m
    · exact ⟨⟨fun ⟨r, h⟩ => (by cases h), fun ⟨m, h, _⟩ => (by cases h)⟩, fun r h => by cases h⟩
    · simp only [Rs.okOr, bind, Except.bind]
      by_cases h5 : m.params.size = 5
      · obtain ⟨q, ps, e, v⟩ := (s4_mapped m vs).1 (hv.trans h5.symm)
        rw [e]
        have nm := s4_identified (α := α) p
        rcases hn : p.name with _ | w
        · refine ⟨⟨fun _ => ⟨m, rfl, h5⟩, fun _ => ⟨_, rfl⟩⟩, fun r h => ?_⟩
          cases h
          exact ⟨v, rfl, rfl, rfl, rfl, (nm _).2, rfl, rfl⟩
        · refine ⟨⟨fun _ => ⟨m, rfl, h5⟩, fun _ => ⟨_, rfl⟩⟩, fun r h => ?_⟩
          cases h
          exact ⟨v, rfl, rfl, rfl, rfl, (nm _).2, (nm _).1.trans (by rw [hn]; rfl), rfl⟩
      · obtain ⟨e, he⟩ := (s4_mapped m vs).2 (fun h => h5 (h.symm.trans hv))
        rw [he]
        refine ⟨⟨fun ⟨r, h⟩ => (by cases h), fun ⟨q, h, k⟩ => ?_⟩, fun r h => by cases h⟩
        cases h; exact absurd k h5
  obtain ⟨h1, h2⟩ := cf [ParameterValue.length (Rs.idx d 0), ParameterValue.length (Rs.idx d 1),
    ParameterValue.length (Rs.idx d 2), ParameterValue.length (Rs.idx d 3), ParameterValue.scale (Rs.idx d 4)] rfl
  refine ⟨h1, fun r h => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h2 r h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

/-- The two codes the crate asks for, 9604 and 9605, are those of methods of five parameters: a Molodensky or an abridged
Molodensky transformation is never refused. -/
theorem s4_molodensky_codes (p : OpProps) (s t : Crs ℝ) (d : Array ℝ) (a : Option ℝ) :
    (∃ r, transformations.molodensky p s t 9604 d a = .ok r) ∧ ∃ r, transformations.molodensky p s t 9605 d a = .ok r := by
  have e : ∀ k : Int, (parammap.method_by_code (α := ℝ) k).map (·.params.size) = some 5 →
      ∃ m, parammap.method_by_code (α := ℝ) k = some m ∧ m.params.size = 5 := by
    intro k h; simpa using h
  exact ⟨(s4_molodensky p s t 9604 d a).1.2 (e _ (by decide +kernel)), (s4_molodensky p s t 9605 d a).1.2 (e _ (by decide +kernel))⟩

end ProjModel.S4Build
