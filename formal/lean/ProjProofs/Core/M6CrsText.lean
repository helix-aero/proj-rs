import ProjProofs.LemmasC
import ProjModel.Gen.crs.s00

/-! # `crs`: small functions of the search of a path between two CRS

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6CrsText

open Gen.crs LotC

variable {α : Type} [Num α]

/-- Whether two CRS share a datum: the same in both orders, carried from one to the next, and true of a CRS with itself
exactly when its datum has a code. -/
theorem m6_same_datum (a b c : Earth α) :
    same_datum a b = same_datum b a ∧ (same_datum a b = true → same_datum b c = true → same_datum a c = true) ∧
      (same_datum a a = true ↔ a.datum_code ≠ "") := by
  unfold same_datum
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨⟨h3 ▸ h1, h2.symm⟩, h3.symm⟩
    · exact ⟨⟨h3 ▸ h1, h2.symm⟩, h3.symm⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩
    exact ⟨⟨h1, h2.trans h5⟩, h3.trans h6⟩
  · simp

/-- A list of datums holds a pair exactly when the pair is one of its members. -/
theorem m6_datum_listed (l : Array (String × String)) (a c : String) : datum_listed (α := α) l a c = true ↔ (a, c) ∈ l := by
  unfold datum_listed
  rw [Array.any_eq_true']
  constructor
  · rintro ⟨⟨x, y⟩, hm, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← h.1, ← h.2]; exact hm
  · intro h; exact ⟨_, h, by simp⟩

/-- An authority is kept when the list allows any, with the rank EPSG, PROJ, ESRI, others, or when the list names it,
with its first place there; an authority that is not named is refused. -/
theorem m6_authority_kept (a : String) (l : Array String) :
    ("any" ∈ l → authority_kept (α := α) a l = some (auth_rank (α := α) a)) ∧
    ("any" ∉ l → a ∉ l → authority_kept (α := α) a l = none) ∧
    ("any" ∉ l → ∀ r, authority_kept (α := α) a l = some r → 0 ≤ r ∧ l[r.toNat]? = some a) := by
  have hany : (l.any fun item => decide (item = "any")) = true ↔ "any" ∈ l := by
    rw [Array.any_eq_true']
    exact ⟨fun ⟨x, hx, h⟩ => by simpa using (of_decide_eq_true h) ▸ hx, fun h => ⟨_, h, by simp⟩⟩
  unfold authority_kept
  refine ⟨fun h => ?_, fun h h2 => ?_, fun h r hr => ?_⟩
  · rw [ite_eq_left (hany.2 h)]
  · rw [ite_eq_right (fun c => h (hany.1 c))]
    have : l.findIdx? (fun item => decide (item = a)) = none := by
      rw [Array.findIdx?_eq_none_iff]; intro x hx; simp only [decide_eq_false_iff_not]; rintro rfl; exact h2 hx
    rw [this]; rfl
  · rw [ite_eq_right (fun c => h (hany.1 c))] at hr
    obtain ⟨i, hi, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hi
    dsimp only at hr
    split at hr
    · cases hr
      obtain ⟨hs, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hk
      refine ⟨by simp, ?_⟩
      have : l[k] = a := by simpa using hp
      simp [Array.getElem?_eq_getElem hs, this]
    · cases hr

/-- The rank of an authority is between 0 and 3, and no two of EPSG, PROJ and ESRI share theirs. -/
theorem m6_auth_rank (a : String) : (0 ≤ auth_rank (α := α) a ∧ auth_rank (α := α) a ≤ 3) ∧ (auth_rank (α := α) a = 0 ↔ a = "EPSG") ∧
    (auth_rank (α := α) a = 1 ↔ a = "PROJ") ∧ (auth_rank (α := α) a = 2 ↔ a = "ESRI") := by
  unfold auth_rank
  by_cases h1 : a = "EPSG"
  · subst h1; simp
  · by_cases h2 : a = "PROJ"
    · subst h2; simp
    · by_cases h3 : a = "ESRI"
      · subst h3; simp
      · simp [h1, h2, h3]

/-- A name put in an SQL request holds nothing but letters, digits and `_`: no quote, no space, no `;`, no byte out of
ASCII; and it is not empty. -/
theorem m6_safe_ident (s : String) (h : safe_ident (α := α) s = true) :
    s ≠ "" ∧ ∀ b ∈ Rs.bytes s, b ≠ 34 ∧ b ≠ 39 ∧ b ≠ 32 ∧ b ≠ 59 ∧ b ≠ 45 ∧ b ≠ 96 ∧ 48 ≤ b ∧ b < 128 := by
  unfold safe_ident at h
  rw [Bool.and_eq_true] at h
  refine ⟨?_, fun b hb => ?_⟩
  · rintro rfl; exact absurd h.1 (by decide)
  · have := Array.all_eq_true'.1 h.2 b hb
    simp only [Rs.isAlnum, Rs.isAlpha, Rs.isDigit, Rs.isUpper, Rs.isLower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    omega

/-- The order in which two names are tried: never both ways, never a name before itself; the shorter first. -/
theorem m6_name_first (a b : String) : name_first (α := α) a a = false ∧
    (name_first (α := α) a b = true → name_first (α := α) b a = false) ∧
    (Rs.slen a < Rs.slen b → name_first (α := α) a b = true) ∧ (a ≠ b → name_first (α := α) a b = true ∨ name_first (α := α) b a = true) := by
  unfold name_first
  refine ⟨by simp, ?_, fun h => by simp [h], ?_⟩
  · intro h
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h
    rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, decide_eq_false_iff_not]
    rcases h with h | ⟨h, h2⟩
    · exact ⟨by omega, .inl (by omega)⟩
    · exact ⟨by omega, .inr (not_lt.2 (le_of_lt h2))⟩
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy (Rs.slen a) (Rs.slen b) with c | c | c
    · exact .inl (.inl c)
    · rcases lt_or_gt_of_ne h with d | d
      · exact .inr (.inr ⟨c.symm, d⟩)
      · exact .inl (.inr ⟨c, d⟩)
    · exact .inr (.inl c)

/-! ## The steps -/

/-- Going to angles and coming back takes as many steps for the same CRS; both only add steps after those there, and a
geocentric CRS asks for none. -/
theorem m6_angular (steps : Array String) (b : Bound α) :
    (push_to_angular steps b).size = (push_from_angular steps b).size ∧
      (∃ t, push_to_angular steps b = steps ++ t) ∧ (∃ t, push_from_angular steps b = steps ++ t) ∧
      (b.horizontal = .Geocentric → push_to_angular steps b = steps ∧ push_from_angular steps b = steps) := by
  unfold push_to_angular push_from_angular
  simp only [id_run, id_pure]
  cases h : b.horizontal with
  | Geographic =>
    by_cases h1 : b.swap = true <;> by_cases h2 : (Num.abs b.pm_deg) > (1.0e-12 : α) <;>
      simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] <;>
      exact ⟨by simp, by simp only [← Array.append_singleton, Array.append_assoc]; exact ⟨_, rfl⟩,
        by simp only [← Array.append_singleton, Array.append_assoc]; exact ⟨_, rfl⟩, fun h => nomatch h⟩
  | Projected d =>
    by_cases h1 : b.swap = true <;>
      simp only [h1, ite_true, ite_false, Bool.false_eq_true] <;>
      exact ⟨by simp, by simp only [← Array.append_singleton, Array.append_assoc]; exact ⟨_, rfl⟩,
        by simp only [← Array.append_singleton, Array.append_assoc]; exact ⟨_, rfl⟩, fun h => nomatch h⟩
  | Geocentric => exact ⟨rfl, ⟨#[], by simp⟩, ⟨#[], by simp⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- The steps between two CRS are never an empty list: a pair with nothing to do is one step that does nothing. -/
theorem m6_assemble (s d : Bound α) (datum : Option DatumStep) (v : Option String) :
    assemble s d datum v ≠ #[] ∧
      (s.horizontal = .Geocentric → d.horizontal = .Geocentric → (∀ h, datum ≠ some (.Helmert h)) → assemble s d datum v = #["+proj=noop"]) := by
  constructor
  · unfold assemble
    simp only [id_run, id_pure]
    have key : ∀ s : Array String, (if s.isEmpty = true then s.push "+proj=noop" else s) ≠ #[] := by
      intro s
      split
      · intro h; simpa using congrArg Array.size h
      · next h => rintro rfl; exact h rfl
    repeat' split
    all_goals first
      | (intro h; simpa using congrArg Array.size h)
      | (next h => intro c; exact h (by rw [c]; rfl))
  · intro h1 h2 h3
    unfold assemble
    rw [h1, h2]
    rcases datum with _ | ⟨h | g⟩
    · rfl
    · exact absurd rfl (h3 h)
    · rfl

/-! ## Codes and units -/

/-- A code read from `EPSG:n` is a whole number of 32 bits, whatever the case of the authority; another authority has none. -/
theorem m6_authority_code (t a c : String) (h : Rs.splitOnce t (Rs.pChar ':') = some (a, c)) :
    authority_code (α := α) t = if Rs.eqIgnoreCase a "EPSG" = true then (Rs.parseInt 0 (2 ^ 32 - 1) c).toOption else none := by
  unfold authority_code
  rw [h]
  by_cases k : Rs.eqIgnoreCase a "EPSG" = true <;> simp [k]

/-- The convention of a rotation is only told for a method that has one; the methods without rotation have an empty one. -/
theorem m6_bridge_convention (m : Int) (c : String) (h : bridge_convention (α := α) m = some c) :
    c = "" ∨ c = "coordinate_frame" ∨ c = "position_vector" := by
  unfold bridge_convention at h
  split at h <;> first | (cases h; simp) | cases h

/-- A parameter without a unit is taken as it is; a unit of a kind that is not known is refused. -/
theorem m6_param_number (p : RawParam α) (k : String) :
    (p.unit_type = "" → param_number p k = .ok p.value) ∧
    (p.unit_type ∉ ["angle", "length", "scale", ""] → ∃ e, param_number p k = .error e) ∧
    (p.unit_type = "length" → p.conv = none → ∃ e, param_number p k = .error e) := by
  unfold param_number
  refine ⟨fun h => by simp [h], fun h => ?_, fun h h2 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  · simp only [h, h2]; exact ⟨_, rfl⟩

/-- The text of a pipeline: the ellipsoid, then each step, in order. -/
theorem m6_pipeline_string (e : Earth α) (s : Array String) (t : String) :
    pipeline_string e (s.push t) = pipeline_string e s ++ " +step " ++ t ∧
      pipeline_string e #[] = "+proj=pipeline " ++ ellipsoid_clause e := by
  refine ⟨?_, rfl⟩
  unfold pipeline_string
  simp only [id_run, id_pure, id_bind]
  have snoc : ∀ (l : List String) (i : String), Id.run (forIn (l ++ [t]) i fun step (s : String) => (ForInStep.yield (s ++ " +step " ++ step) : Id _)) =
      Id.run (forIn l i fun step (s : String) => (ForInStep.yield (s ++ " +step " ++ step) : Id _)) ++ " +step " ++ t := by
    intro l
    induction l with
    | nil => intro i; rfl
    | cons a l ih =>
      intro i
      rw [List.cons_append, List.forIn_cons, List.forIn_cons]
      exact ih (i ++ " +step " ++ a)
  rw [← Array.forIn_toList, ← Array.forIn_toList, Array.toList_push]
  exact snoc _ _

end ProjModel.M6CrsText
