import ProjProofs.LemmasA
import ProjModel.Gen.crs.s15

/-! # Operations and WKT: the small functions a caller leans on -/

namespace ProjModel.Q2Small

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

/-- The table row used to check an operation is one of the two tables, and never the row of the method of US GTX grids. -/
theorem q2_find_for_validate (o : OperationMethod α) (m : parammap.MethodMap) (h : buildop.find_for_validate (α := α) o = some m) :
    m.epsg_code ≠ buildop.US_GTX_METHOD (α := α) ∧ (m ∈ parammap.PROJECTION_METHODS (α := α) ∨ m ∈ parammap.OTHER_METHODS (α := α)) := by
  have one : ∀ (l : Array parammap.MethodMap) (f g : parammap.MethodMap → Bool) (b : Prop) [Decidable b],
      ((if b then (l.filter fun x => decide (x.epsg_code ≠ (buildop.US_GTX_METHOD (α := α) : Int))).find? f else none).or
        ((l.filter fun x => decide (x.epsg_code ≠ (buildop.US_GTX_METHOD (α := α) : Int))).find? g)) = some m →
      m.epsg_code ≠ buildop.US_GTX_METHOD (α := α) ∧ m ∈ l := by
    intro l f g b _ h
    have mem : m ∈ l.filter fun x => decide (x.epsg_code ≠ (buildop.US_GTX_METHOD (α := α) : Int)) := by
      rw [Option.or_eq_some_iff] at h
      rcases h with h | ⟨-, h⟩
      · split at h
        · exact Array.mem_of_find?_eq_some h
        · cases h
      · exact Array.mem_of_find?_eq_some h
    obtain ⟨a, b⟩ := Array.mem_filter.mp mem
    exact ⟨of_decide_eq_true b, a⟩
  unfold buildop.find_for_validate at h
  dsimp only at h
  rw [Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨a, b⟩ := one _ _ _ _ h; exact ⟨a, .inl b⟩
  · obtain ⟨a, b⟩ := one _ _ _ _ h; exact ⟨a, .inr b⟩

/-- The domain of a Helmert transformation, or its refusal, does not depend on which CRS comes first; two geocentric CRSs give the
geocentric domain, and nothing else gives it. -/
theorem q2_helmert_domain (s t : Crs α) :
    buildop.transformations.HelmertDomain.of (α := α) s t = buildop.transformations.HelmertDomain.of (α := α) t s ∧
      (buildop.transformations.HelmertDomain.of (α := α) s t = .ok .Geocentric ↔
        buildop.transformations.is_geocentric (α := α) s = true ∧ buildop.transformations.is_geocentric (α := α) t = true) := by
  unfold buildop.transformations.HelmertDomain.of
  generalize buildop.transformations.is_geocentric (α := α) s = gs
  generalize buildop.transformations.is_geocentric (α := α) t = gt
  generalize buildop.transformations.angular_axes (α := α) s = xs
  generalize buildop.transformations.angular_axes (α := α) t = xt
  constructor
  · cases gs <;> cases gt <;> cases xs <;> cases xt <;> try rfl
    all_goals
      simp [Rs.okOr, pure, bind, Except.bind, Except.pure, and_comm]
  · constructor
    · intro h
      refine q2_ite h (fun k _ => k) (fun _ h => ?_)
      obtain ⟨a, -, h⟩ := q2_bind_ok h
      obtain ⟨b, -, h⟩ := q2_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      split at h <;> cases h
    · intro k
      rw [ite_eq_left k]; rfl

/-- The two CRSs a step goes between change places when the step is reversed. -/
theorem q2_effective (s : ConcatenatedStep α) :
    effective (α := α) { s with reverse := !s.reverse } = ((effective (α := α) s).2, (effective (α := α) s).1) := by
  obtain ⟨o, r⟩ := s
  cases r <;> rfl

/-- The parameters of a polar stereographic projection: whatever the text holds, the list is complete and in the order of EPSG, four
for the variant B and five for the variant A. -/
theorem q2_polar_parameters (l : Array (Parameter α)) :
    (polar_stereographic_parameters (α := α) l .B).map (fun x => x.code) = #["8832", "8833", "8806", "8807"] ∧
      (polar_stereographic_parameters (α := α) l .A).map (fun x => x.code) = #["8801", "8802", "8805", "8806", "8807"] ∧
      ∀ v, ∀ x ∈ polar_stereographic_parameters (α := α) l v, x.code_space = "EPSG" := by
  refine ⟨by unfold polar_stereographic_parameters; simp, by unfold polar_stereographic_parameters; simp, fun v => ?_⟩
  cases v
  all_goals
    unfold polar_stereographic_parameters
    simp

/-- A parameter whose identifier is one of EPSG has the code written in it, whatever its name. -/
theorem q2_epsg_code (x : Parameter α) (c : Int) (h : Rs.eqIgnoreCase (Parameter.code_space' (α := α) x) "EPSG" = true)
    (k : Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Parameter.code' (α := α) x) = .ok c) : Parameter.epsg_code (α := α) x = c := by
  unfold Parameter.epsg_code
  simp only [h, k, ite_true]
  rfl

/-- The PROJ text of a WKT 1 projected CRS is written only when there is a reason: a text that came with it, an approximate transverse
Mercator, a sphere that WKT 1 would lose, or a method that only PROJ names. -/
theorem q2_projected_extension (c : ProjectedCRS α) (s : String) (h : wkt.projected_proj4_extension (α := α) c = some s) :
    c.identified.extension_proj4.isSome = true ∨ c.conversion.identified.proj_method_override = some "tmerc approx" ∨
      c.conversion.identified.proj_method_override = some "utm approx" ∨ wkt.loses_authalic_sphere (α := α) c = true ∨
      Rs.startsWith c.conversion.method'.name' (Rs.pStr "PROJ ") = true := by
  by_contra n
  push Not at n
  obtain ⟨a, b1, b2, d, f⟩ := n
  unfold wkt.projected_proj4_extension at h
  have e : c.identified.extension_proj4.isNone = true := by
    cases k : c.identified.extension_proj4 with
    | none => rfl
    | some _ => rw [k] at a; exact absurd rfl a
  dsimp only at h
  split at h
  · contradiction
  · contradiction
  · simp only [e, d, f, Bool.false_and, Bool.false_eq_true, not_false_eq_true, and_self, ite_true] at h
    cases h

/-- The base of a derived CRS is given a height only when it is a geographic CRS of two axes; any other is kept as it is. -/
theorem q2_promote_base (b : Crs α) (h : niche.promote_base_to_3d (α := α) b ≠ b) :
    ∃ g, (b = .Geographic g ∨ b = .Geodetic (.Geographic g)) ∧
      (EllipsoidalCS.axes' (α := α) (GeographicCRS.coordinate_system' (α := α) g)).size = 2 := by
  unfold niche.promote_base_to_3d at h
  dsimp only at h
  split at h
  · next g =>
    split at h
    · next k => exact ⟨g, .inl rfl, by simp only [Int.ofNat_eq_natCast] at k; omega⟩
    · exact absurd rfl h
  · split at h
    · next g _ =>
      split at h
      · next k => exact ⟨g, .inr rfl, by simp only [Int.ofNat_eq_natCast] at k; omega⟩
      · exact absurd rfl h
    · exact absurd rfl h

end ProjModel.Q2Small
