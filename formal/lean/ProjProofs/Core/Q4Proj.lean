import ProjProofs.LemmasC
import ProjModel.Gen.proj.s10
import ProjModel.Gen.proj.s18
import ProjModel.Gen.proj.s19
import ProjModel.Gen.proj.s20
import ProjModel.Gen.proj.s23
import ProjModel.Gen.proj.raw.s01
import ProjModel.Gen.proj.s16
import ProjModel.Gen.transform

/-! # `proj`: what every object of the facade is, and what is refused

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Proj

open Gen.proj LotC

variable {α : Type} [Num α]

theorem q4_of_mapError {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β} (h : Except.mapError f x = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => cases h; rfl

theorem q4_refused {ε β γ : Type} {c : Prop} [Decidable c] {e : ε} {f : β → Except ε γ} {g : Except ε γ} {p : γ}
    (h : (if c then (throw e >>= f) else g) = .ok p) : ¬ c ∧ g = .ok p := by
  split at h
  · cases h
  · next q => exact ⟨q, h⟩

/-! ## Making one -/

/-- The three short ways to make an object from a text (`str::parse`, `try_into`, `ProjBuilder::proj`) keep the text, which is not blank, and never
make a pair of CRS; the same text gives the same object by the three. -/
theorem q4_from_text (b : ProjBuilder α) (d : String) (p : Proj α) (h : Proj.from_str d = .ok p ∨ Proj.try_from d = .ok p ∨ b.proj d = .ok p) :
    (Proj.from_str d = .ok p ∧ Proj.try_from d = .ok p ∧ b.proj d = .ok p) ∧ p.definition = d ∧ Rs.trim d ≠ "" ∧ (∀ i, p.body ≠ .Iso i) := by
  have h : Proj.new d = .ok p := by rcases h with h | h | h <;> exact h
  refine ⟨⟨h, h, h⟩, ?_⟩
  unfold Proj.new at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨n, h⟩ := q4_refused h
  have n' : Rs.trim d ≠ "" := by simpa using n
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases h; exact ⟨rfl, n', by simp [built]⟩
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases h; exact ⟨rfl, n', by simp [built]⟩
    · cases h; exact ⟨rfl, n', by simp [built]⟩
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases h; exact ⟨rfl, n', by simp [built]⟩

theorem q4_known (f t : String) (area : Option (Area α)) (p : Proj α) (h : Proj.new_known_crs f t area = .ok p) :
    p.definition = f ++ " -> " ++ t ∧ p.area = area ∧ ∃ i, p.body = .Iso i := by
  unfold Proj.new_known_crs at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl, _, rfl⟩
  · cases h

/-- A pair of CRS made from two texts names them in the order asked, keeps the area, and is a selection between two CRS; made from a couple of texts, it
has no area. -/
theorem q4_from_pair (b : ProjBuilder α) (f t : String) (area : Option (Area α)) (p : Proj α) :
    (b.proj_known_crs f t area = .ok p → p.definition = f ++ " -> " ++ t ∧ p.area = area ∧ ∃ i, p.body = .Iso i) ∧
      (Proj.TryFrom_try_from (f, t) = .ok p → p.definition = f ++ " -> " ++ t ∧ p.area = none ∧ ∃ i, p.body = .Iso i) :=
  ⟨fun h => q4_known f t area p h, fun h => q4_known f t none p h⟩

/-- An object is a single CRS when it was made from a CRS text, or when one of the words of its definition is `type=crs`, with or without `+`. -/
theorem q4_is_single_crs (p : Proj α) : p.is_single_crs = true ↔ p.body = .Single ∨ (∃ op, p.body = .Native op) ∧ Gen.proj.proj_export.has_crs_token (α := α) p.definition = true := by
  unfold Proj.is_single_crs Gen.proj.proj_export.has_crs_token
  cases p.body <;> simp

/-- A pair is only made between two single CRS; the builder answers as `create_crs_to_crs_from_pj` and names the two in order. -/
theorem q4_from_pj (b : ProjBuilder α) (s t : Proj α) (area : Option (Area α)) (o : Option (Array String)) (p : Proj α)
    (h : b.proj_create_crs_to_crs_from_pj s t area o = .ok p) :
    s.is_single_crs = true ∧ t.is_single_crs = true ∧ p.definition = s.definition ++ " -> " ++ t.definition ∧ p.area = area := by
  change Proj.create_crs_to_crs_from_pj s t area o = .ok p at h
  unfold Proj.create_crs_to_crs_from_pj at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨n1, h⟩ := q4_refused h
  obtain ⟨n2, h⟩ := q4_refused h
  dsimp only at h
  split at h
  · cases h; exact ⟨not_not.1 n1, not_not.1 n2, rfl, rfl⟩
  · cases h

/-- The last operation of a pair, taken alone: it is only there for a pair that has used one, and it is the operation its text builds. -/
theorem q4_last_used_as (p q : Proj α) (d : String) (h : p.last_used_as d = some q) :
    (p.last_used_iso).isSome = true ∧ q.definition = d ∧ ∃ op, q.native_operation = some op ∧ Gen.engine.Operation.create d = .ok op := by
  unfold Proj.last_used_as at h
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, h1, h⟩ := h
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨op, h2, h⟩ := h
  cases h
  refine ⟨by rw [h1]; rfl, rfl, op, rfl, ?_⟩
  change (Gen.engine.Operation.create d).toOption = some op at h2
  cases hc : Gen.engine.Operation.create (α := α) d with
  | error _ => rw [hc] at h2; cases h2
  | ok _ => rw [hc] at h2; cases h2; rfl

/-! ## Errors -/

/-- The code of a creation error: 1025 for a text with a NUL, 1029 when the message ends by saying a grid was not found, 1024 for all the rest. -/
theorem q4_create_code (e : ProjCreateError) : (e.code (α := α) = 1025 ↔ ∃ n, e = .ArgumentNulError n) ∧
    (e.code (α := α) = 1029 ↔ ∃ m, e = .ProjError m ∧ Rs.endsWith m (Rs.pStr "could not find required grid(s).") = true) ∧
      (e.code (α := α) = 1024 ∨ e.code (α := α) = 1025 ∨ e.code (α := α) = 1029) := by
  have v1 : (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) = 1025 := rfl
  have v2 : (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int) = 1029 := rfl
  have v3 : (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int) = 1024 := rfl
  have v4 : (Gen.projections.gridshift.GRID_NOT_FOUND (α := α)) = "could not find required grid(s)." := rfl
  unfold ProjCreateError.code
  cases e with
  | ArgumentNulError n => simp [v1]
  | ProjError m =>
    simp only [v2, v3, v4]
    by_cases h : Rs.endsWith m (Rs.pStr "could not find required grid(s).") = true
    · simp [h]
    · simp [h]
  | MetadataObjectCreation => simp [v3]

/-- Two failures of a point that differ are told by two different errors, and an error of either kind reads the same once wrapped. -/
theorem q4_wrapped_errors (a b : Gen.engine.TransformError) (e : ProjError) (c : ProjCreateError) (s : String) :
    (ProjError.from_TransformError (α := α) a = ProjError.from_TransformError (α := α) b → a = b) ∧
      Gen.transform.TransformError.fmt (α := α) (Gen.transform.TransformError.from_ProjError (α := α) e) s = ProjError.fmt (α := α) e s ∧
      (∀ t, ProjCreateError.fmt (α := α) c s = .ok t → Gen.transform.TransformError.fmt (α := α) (Gen.transform.TransformError.from_ProjCreateError (α := α) c) s = .ok t) := by
  refine ⟨fun h => ?_, ?_, fun t h => ?_⟩
  · have text : ∀ x : Gen.engine.TransformError, ProjError.from_TransformError (α := α) x = .Conversion (match x with
        | .OutsideDomain => "point is outside the projection domain" | .OutsideGrid => "point is outside the grid" | .MissingTime => "coordinate is missing a time"
        | .NoInverse => "inverse is not available" | .InvalidCoord => "coordinate is invalid" | .NonFinite => "coordinate is not finite"
        | .NetworkUnavailable => "a grid could not be downloaded") := by
      intro x; cases x <;> simp [ProjError.from_TransformError, Gen.engine.TransformError.fmt, Except.toOption]
    rw [text, text] at h
    have h := ProjError.Conversion.inj h
    revert h; cases a <;> cases b <;> decide
  · unfold Gen.transform.TransformError.fmt Gen.transform.TransformError.from_ProjError
    cases h : ProjError.fmt (α := α) e s <;> (simp only [h]; rfl)
  · unfold Gen.transform.TransformError.fmt Gen.transform.TransformError.from_ProjCreateError
    simp only [h]; rfl

/-! ## Export and grids -/

/-- What is not said has a value: the WKT is WKT2:2019, the axes are left to it, and the PROJJSON is on several lines. -/
theorem q4_export_defaults (p : Proj α) (o : WktOptions) (w : Option Int) (s : Option String) :
    p.as_wkt none none = p.as_wkt (some .Wkt2_2019) (some default) ∧
      p.as_wkt none (some { o with output_axis := none }) = p.as_wkt (some .Wkt2_2019) (some { o with output_axis := some .Auto }) ∧
      p.to_projjson none w s = p.to_projjson (some true) w s := by
  refine ⟨rfl, ?_, rfl⟩
  unfold Proj.as_wkt Gen.proj.proj_export.as_wkt
  rfl

/-- The one error of `grids_needed` is that the grids are not known, with the reason. -/
theorem q4_grids_needed (p : Proj α) (e : ProjError) (h : p.grids_needed = .error e) : ∃ t, e = .GridsNeeded t := by
  have me : ∀ {β : Type} {x : Except Gen.iso19111.model.FactoryError β} {f : Gen.iso19111.model.FactoryError → String} {e : ProjError},
      Except.mapError (fun x => ProjError.GridsNeeded (f x)) x = .error e → ∃ t, e = .GridsNeeded t := by
    intro β x f e h
    cases x with
    | error q => cases h; exact ⟨_, rfl⟩
    | ok _ => cases h
  have be : ∀ {β γ : Type} {x : Except ProjError β} {k : β → Except ProjError γ} {e : ProjError},
      (x >>= k) = .error e → x = .error e ∨ ∃ a, x = .ok a ∧ k a = .error e := by
    intro β γ x k e h
    cases x with
    | error q => cases h; exact .inl rfl
    | ok a => exact .inr ⟨a, rfl, h⟩
  unfold Proj.grids_needed Gen.network.with_context at h
  rcases be h with h | ⟨_, _, h⟩
  · exact me h
  rcases be h with h | ⟨_, _, h⟩
  · exact me h
  exact me h

/-- `transform_bounds_3d` answers only for 0 to 10000 points a side and for a transform: a single CRS is refused, and an operation that does nothing
gives the box back. -/
theorem q4_bounds_3d (p : Proj α) (way : Direction) (lo hi : Array α) (n : Int) (r : Array α × Array α) :
    (p.transform_bounds_3d way lo hi n = .ok r → (0 ≤ n ∧ n ≤ 10000) ∧ p.body ≠ .Single) ∧
      (0 ≤ n → n ≤ 10000 → p.body ≠ .Single → p.is_noop = true → p.transform_bounds_3d way lo hi n = .ok (lo, hi)) := by
  constructor
  · intro h
    unfold Proj.transform_bounds_3d Proj.bounds at h
    obtain ⟨h1, h⟩ := q4_refused h
    obtain ⟨h2, h⟩ := q4_refused h
    refine ⟨by simpa using h1, fun e => h2 (by rw [e])⟩
  · intro h1 h2 h3 h4
    unfold Proj.transform_bounds_3d Proj.bounds
    rw [ite_eq_right (by simp [h1, h2]), ite_eq_right (by cases hb : p.body <;> simp_all), ite_eq_left h4]; rfl

end ProjModel.Q4Proj
