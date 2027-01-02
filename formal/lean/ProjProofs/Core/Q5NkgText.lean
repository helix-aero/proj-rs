import ProjProofs.Reals
import ProjModel.Gen.engine.nkg.s08

/-! # The Nordic operations: the names, the grids and the units they need -/

namespace ProjModel.Gen.engine.nkg.Q5Text

open ProjModel ProjModel.Gen.engine.nkg

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

theorem q5_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

theorem q5_map_some {ε β : Type} {x : Except ε β} : Except.map some x ≠ .ok none := by
  cases x <;> intro h <;> cases h

/-! ## The names -/

/-- **A URN names a Nordic operation exactly when**, after `urn:ogc:def:` in any case, it has three or four parts between colons, `coordinateOperation`,
`NKG`, perhaps a version, and a code which is not empty, the last part: this code is the answer. Five parts, another authority or an
empty code are refused. -/
theorem q5_urn_code (definition code : String) : urn_code (α := α) definition = some code ↔
    ∃ rest object authority, strip_urn_prefix (α := α) (Rs.trim definition) = some rest ∧
      Rs.eqIgnoreCase object "coordinateOperation" = true ∧ Rs.eqIgnoreCase authority "NKG" = true ∧ code ≠ "" ∧
      (Rs.split rest (Rs.pChar ':') = #[object, authority, code] ∨
        ∃ version, Rs.split rest (Rs.pChar ':') = #[object, authority, version, code]) := by
  unfold urn_code
  dsimp only
  cases hs : strip_urn_prefix (α := α) (Rs.trim definition) with
  | none => exact ⟨fun h => (by cases h), fun ⟨r, _, _, h, _⟩ => (by cases h)⟩
  | some rest =>
    have out : (∃ rest' object authority, some rest = some rest' ∧ Rs.eqIgnoreCase object "coordinateOperation" = true ∧
          Rs.eqIgnoreCase authority "NKG" = true ∧ code ≠ "" ∧ (Rs.split rest' (Rs.pChar ':') = #[object, authority, code] ∨
            ∃ version, Rs.split rest' (Rs.pChar ':') = #[object, authority, version, code])) ↔
        ∃ object authority, Rs.eqIgnoreCase object "coordinateOperation" = true ∧ Rs.eqIgnoreCase authority "NKG" = true ∧ code ≠ "" ∧
          (Rs.split rest (Rs.pChar ':') = #[object, authority, code] ∨
            ∃ version, Rs.split rest (Rs.pChar ':') = #[object, authority, version, code]) := by
      constructor
      · rintro ⟨r, o, a, e, h⟩; cases e; exact ⟨o, a, h⟩
      · rintro ⟨o, a, h⟩; exact ⟨rest, o, a, rfl, h⟩
    rw [out]
    simp only [bind, Option.bind]
    generalize Rs.split rest (Rs.pChar ':') = parts
    obtain ⟨l⟩ := parts
    have get0 : ∀ (x : String) l, Rs.getO (⟨x :: l⟩ : Array String) 0 = some x := fun _ _ => rfl
    have get0' : Rs.getO (⟨[]⟩ : Array String) 0 = none := rfl
    have cut : ∀ (x : String) l, Rs.slice (⟨x :: l⟩ : Array String) 1 (Int.ofNat (⟨x :: l⟩ : Array String).size) = ⟨l⟩ := by
      intro x l; simp [Rs.slice]
    have no2 : ∀ x y z : String, ((if ¬ Rs.eqIgnoreCase x "coordinateOperation" = true then none else
        if ¬ Rs.eqIgnoreCase y "NKG" = true then none else if z.isEmpty = true then none else some z) = some code) ↔
        Rs.eqIgnoreCase x "coordinateOperation" = true ∧ Rs.eqIgnoreCase y "NKG" = true ∧ code ≠ "" ∧ z = code := by
      intro x y z
      by_cases h1 : Rs.eqIgnoreCase x "coordinateOperation" = true <;> by_cases h2 : Rs.eqIgnoreCase y "NKG" = true <;>
        simp [h1, h2]
      rintro rfl; rfl
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp only [get0, get0', cut]
    · simp
    · simp
    · simp
    · refine Iff.trans ?_ ((no2 a b c).trans ⟨?_, ?_⟩)
      · by_cases h : c.isEmpty = true <;> simp [h, Rs.slice, Rs.getO]
      · rintro ⟨h1, h2, h3, rfl⟩; exact ⟨a, b, h1, h2, h3, .inl rfl⟩
      · rintro ⟨o, t, h1, h2, h3, h | ⟨_, h⟩⟩
        · simp only [Array.mk.injEq, List.cons.injEq, and_true] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨h1, h2, h3, rfl⟩
        · simp at h
    · refine Iff.trans ?_ ((no2 a b d).trans ⟨?_, ?_⟩)
      · by_cases h : d.isEmpty = true <;> simp [h]
      · rintro ⟨h1, h2, h3, rfl⟩; exact ⟨a, b, h1, h2, h3, .inr ⟨c, rfl⟩⟩
      · rintro ⟨o, t, h1, h2, h3, h | ⟨_, h⟩⟩
        · simp at h
        · simp only [Array.mk.injEq, List.cons.injEq, and_true] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact ⟨h1, h2, h3, rfl⟩
    · by_cases h1 : Rs.eqIgnoreCase a "coordinateOperation" = true <;> by_cases h2 : Rs.eqIgnoreCase b "NKG" = true <;> simp [h1, h2]
      exact fun a b => absurd a b

/-- A loop that answers `false` at the first element which is not good. -/
theorem q5_all_good {β : Type} (good : β → Prop) (l : List β) (f : β → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)))
    (h : ∀ x s, (good x ∧ f x s = pure (.yield (none, ()))) ∨ (¬ good x ∧ f x s = pure (.done (some false, ())))) :
    ((∀ x ∈ l, good x) ∧ forIn l (none, ()) f = (pure (none, ()) : Id _)) ∨
      ((¬ ∀ x ∈ l, good x) ∧ forIn l (none, ()) f = (pure (some false, ()) : Id _)) := by
  induction l with
  | nil => exact .inl ⟨by simp, rfl⟩
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases h a (none, ()) with ⟨g, e⟩ | ⟨g, e⟩ <;> rw [e]
    · rcases ih with ⟨i1, i2⟩ | ⟨i1, i2⟩
      · exact .inl ⟨by simpa using ⟨g, i1⟩, i2⟩
      · exact .inr ⟨fun k => i1 fun x m => k x (by simp [m]), i2⟩
    · exact .inr ⟨fun k => g (k a (by simp)), rfl⟩

theorem q5_all_step {β γ : Type} (good : β → Prop) (l : List β) (f : β → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)))
    (h : ∀ x s, (good x ∧ f x s = pure (.yield (none, ()))) ∨ (¬ good x ∧ f x s = pure (.done (some false, ()))))
    (k : Option Bool × Unit → Id γ) (P : Prop) (hP : (∀ x ∈ l, good x) ↔ P) (y n : Id γ) (hy : k (none, ()) = y)
    (hn : k (some false, ()) = n) :
    (P ∧ (forIn l (none, ()) f >>= k) = y) ∨ (¬ P ∧ (forIn l (none, ()) f >>= k) = n) :=
  (q5_all_good good l f h).imp (fun ⟨a, b⟩ => ⟨hP.1 a, by rw [b]; exact hy⟩) (fun ⟨a, b⟩ => ⟨fun p => a (hP.2 p), by rw [b]; exact hn⟩)

/-- **The grids of a definition are all there** exactly when each file named by a `grids`, `xy_grids` or `z_grids` parameter, without
`@` before it, is found on the disk or can be downloaded; empty names and other parameters are not looked at. -/
theorem q5_grids_available (definition : String) : grids_available (α := α) definition = true ↔
    ∀ token ∈ Rs.words definition, ∀ key value, Rs.splitOnce (Rs.trimStartMatches token (Rs.pChar '+')) (Rs.pChar '=') = some (key, value) →
      key ∈ ["grids", "xy_grids", "z_grids"] → ∀ name ∈ Rs.split value (Rs.pChar ','),
        name = "" ∨ Rs.startsWith name (Rs.pChar '@') = true ∨ gridpath.known_available (α := α) name = true := by
  unfold grids_available
  dsimp only
  rw [← Array.forIn_toList]
  have fin : ∀ (P : Prop) (x : Id Bool), (P ∧ x = pure true) ∨ (¬ P ∧ x = pure false) → (Id.run x = true ↔ P) := by
    rintro P x (⟨a, b⟩ | ⟨a, b⟩) <;> rw [b]
    · exact ⟨fun _ => a, fun _ => rfl⟩
    · exact ⟨fun h => (by cases h), fun h => absurd h a⟩
  simp only [← Array.mem_toList_iff (xs := Rs.words definition)]
  refine fin _ _ (q5_all_step (fun token => ∀ key value, Rs.splitOnce (Rs.trimStartMatches token (Rs.pChar '+')) (Rs.pChar '=') = some (key, value) →
      key ∈ ["grids", "xy_grids", "z_grids"] → ∀ name ∈ Rs.split value (Rs.pChar ','),
        name = "" ∨ Rs.startsWith name (Rs.pChar '@') = true ∨ gridpath.known_available (α := α) name = true)
    (Rs.words definition).toList _ ?_ _ _ Iff.rfl _ _ rfl rfl)
  · intro token s
    cases hs : Rs.splitOnce (Rs.trimStartMatches token (Rs.pChar '+')) (Rs.pChar '=') with
    | none => exact .inl ⟨fun _ _ h => by simp at h, rfl⟩
    | some p =>
      obtain ⟨key, value⟩ := p
      dsimp only
      split
      case h_4 n1 n2 n3 =>
        rw [if_pos (by simp)]
        refine .inl ⟨fun key' value' h m => ?_, rfl⟩
        cases h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        exact absurd m (by simp only [not_or]; exact ⟨n1, n2, n3⟩)
      all_goals
        rw [if_neg (by simp)]
        rw [← Array.forIn_toList]
        refine (q5_all_step (fun name => name = "" ∨ Rs.startsWith name (Rs.pChar '@') = true ∨ gridpath.known_available (α := α) name = true)
          (Rs.split value (Rs.pChar ',')).toList _ ?_ _ _ ⟨?_, ?_⟩ _ _ rfl rfl)
        rotate_left
        · exact fun a _ _ h _ name m => (by cases h; exact a name (by simpa using m))
        · exact fun h name m => h _ value rfl (by simp) name (by simpa using m)
        · intro name s
          split
          · rename_i c
            exact .inr ⟨by rintro (h | h | h) <;> simp [h] at c, rfl⟩
          · rename_i c
            refine .inl ⟨?_, rfl⟩
            by_contra n
            push Not at n
            exact c ⟨⟨by simpa using n.1, n.2.1⟩, n.2.2⟩

/-! ## The units -/

/-- **A factor is made up for no unit**: the seven units the shifts are turned into are those of the base, codes 9001 (metre), 9104
(arc-second), 9202 (parts per million), and for the rates 1042, 1043, 1041, 1029; a base where one of them is missing, or has no factor,
is refused. -/
theorem q5_targets (connection : outside.Connection α) (t : Targets α) (h : targets connection = .ok t) :
    conv connection "EPSG" "9001" = .ok (some t.metre) ∧ conv connection "EPSG" "9104" = .ok (some t.arcsec) ∧
      conv connection "EPSG" "9202" = .ok (some t.ppm) ∧ conv connection "EPSG" "1042" = .ok (some t.metre_per_year) ∧
      conv connection "EPSG" "1043" = .ok (some t.arcsec_per_year) ∧ conv connection "EPSG" "1041" = .ok (some t.ppm_per_year) ∧
      conv connection "EPSG" "1029" = .ok (some t.year) := by
  have one : ∀ code v, required_conv connection code = .ok v → conv connection "EPSG" code = .ok (some v) := by
    intro code v h
    unfold required_conv at h
    obtain ⟨o, h1, h⟩ := q5_bind h
    rw [h1]
    cases o with
    | none => cases h
    | some w => cases h; rfl
  unfold targets at h
  obtain ⟨a, h1, h⟩ := q5_bind h
  obtain ⟨b, h2, h⟩ := q5_bind h
  obtain ⟨c, h3, h⟩ := q5_bind h
  obtain ⟨d, h4, h⟩ := q5_bind h
  obtain ⟨e, h5, h⟩ := q5_bind h
  obtain ⟨f, h6, h⟩ := q5_bind h
  obtain ⟨g, h7, h⟩ := q5_bind h
  cases h
  exact ⟨one _ _ h1, one _ _ h2, one _ _ h3, one _ _ h4, one _ _ h5, one _ _ h6, one _ _ h7⟩

/-- **A unit the base does not have has no factor, which is not an error**; any other trouble with the base is one, given as it is. -/
theorem q5_conv (connection : outside.Connection α) (auth code : String) :
    (conv connection auth code = .ok none ↔
      connection.query_row "SELECT conv_factor FROM unit_of_measure WHERE auth_name=?1 AND code=?2"
          #[.Text (Rs.bytes auth), .Text (Rs.bytes code)] (fun row => cell_f64 (α := α) row 0) ∈
        [.ok none, .error .QueryReturnedNoRows]) ∧
      ∀ e, conv connection auth code = .error e → e ≠ .QueryReturnedNoRows := by
  unfold conv
  generalize (connection.query_row "SELECT conv_factor FROM unit_of_measure WHERE auth_name=?1 AND code=?2"
    #[.Text (Rs.bytes auth), .Text (Rs.bytes code)] (fun row => cell_f64 (α := α) row 0)) = r
  constructor
  · rcases r with e | v
    · cases e <;> simp
    · simp
  · rintro e h rfl
    rcases r with e | v
    · cases e <;> simp at h
    · cases h

end ProjModel.Gen.engine.nkg.Q5Text
