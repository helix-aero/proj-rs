import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: the lists that the registry answers, for any answer of the database -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Q1Lists

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

private def Q1Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

private theorem q1bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → Q1Ok P (k v)) : Q1Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

private theorem q1pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Q1Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

private theorem q1ok {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Q1Ok P (Except.ok v : Except ε β) := by
  intro w hw; cases hw; exact h

private theorem q1throw {ε β : Type} {P : β → Prop} {e : ε} : Q1Ok P (throw e : Except ε β) := by
  intro w hw; cases hw

private theorem q1ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → Q1Ok P x) (h2 : ¬ c → Q1Ok P y) :
    Q1Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem q1loop {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Q1Ok (fun t => match t with | .done s => P s | .yield s => P s) (f x s)) : Q1Ok P (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) P h0 (fun _ h => h) ?_ hv
  intro i hi s t hs ht
  have := step _ (Array.getElem_mem hi) s hs t ht
  cases t <;> exact this

private theorem q1loopI {β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Id (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → (match f x s with | .done s => P s | .yield s => P s)) : P (Id.run (forIn a init f)) := by
  refine LotC.array_inv a init f (fun _ => P) P h0 (fun _ h => h) ?_
  intro i hi s hs
  have := step _ (Array.getElem_mem hi) s hs
  cases h : f a[i] s with
  | done s' => rw [h] at this; exact Or.inl ⟨s', rfl, this⟩
  | yield s' => rw [h] at this; exact Or.inr ⟨s', rfl, this⟩

private theorem q1map_error {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

private theorem q1map {ε β γ : Type} {f : β → γ} {x : Except ε β} {v : γ} (h : Except.map f x = .ok v) : ∃ b, x = .ok b ∧ v = f b := by
  cases x <;> cases h; exact ⟨_, rfl, rfl⟩

private theorem q1find {ε β γ : Type} {Q : γ → Prop} (a : Array β) (f : β → Option γ × Unit → Except ε (ForInStep (Option γ × Unit)))
    (step : ∀ x ∈ a, Q1Ok (fun t => match t with | .done s => ∀ r, s.1 = some r → Q r | .yield s => s.1 = none) (f x (none, ()))) :
    Q1Ok (fun s : Option γ × Unit => ∀ r, s.1 = some r → Q r) (forIn a (none, ()) f) := by
  intro v hv
  refine LotC.array_inv_e a _ v f (fun _ s => s.1 = none) (fun s => ∀ r, s.1 = some r → Q r) rfl (fun s h r e => by rw [h] at e; cases e) ?_ hv
  intro i hi s t hs ht
  obtain ⟨o, u⟩ := s
  cases (show o = none from hs)
  have := step _ (Array.getElem_mem hi) t ht
  cases t <;> exact this

private theorem q1if {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : β} (h1 : c → P x) (h2 : ¬ c → P y) : P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem q1weaken {ε β : Type} {P Q : β → Prop} {x : Except ε β} (h : Q1Ok P x) (imp : ∀ v, P v → Q v) : Q1Ok Q x :=
  fun v hv => imp v (h v hv)

private theorem q1bindI {β γ : Type} {Q : γ → Prop} (P : β → Prop) {x : Id β} {k : β → Id γ} (h : P (Id.run x)) (hk : ∀ s, P s → Q (Id.run (k s))) :
    Q (Id.run (x >>= k)) := hk _ h

variable {α : Type} [Num α]

private theorem q1first {β : Type} {a : Array β} {x : β} (h : Rs.getO a 0 = some x) : x ∈ a :=
  Array.mem_of_getElem? h

private theorem q1first_none {β : Type} {a : Array β} : Rs.getO a 0 = none ↔ a = #[] := by
  unfold Rs.getO
  rw [Array.getElem?_eq_none_iff]
  exact ⟨fun h => Array.eq_empty_of_size_eq_zero (by simpa using h), fun h => by simp [h]⟩

private theorem q1toOption {ε β : Type} {x : Except ε β} {v : β} (h : x.toOption = some v) : x = .ok v := by
  cases x <;> cases h; rfl

/-- The lists that the registry answers as they are have one entry for each row, in the order of the rows, made of the texts of the first
cells: none is lost, added or moved, and a query that fails is an error, never an empty list. -/
theorem q1_plain_lists (f : AuthorityFactory α) (db : DatabaseContext α) :
    (∀ l, db.authorities = .ok l → ∃ sql params rows, db.query sql params = .ok rows ∧ l = rows.map fun r => (Rs.idx r 0).text)
      ∧ (∀ code l, f.get_geoid_models code = .ok l → ∃ sql params rows, f.db.query sql params = .ok rows ∧ l = rows.map fun r => (Rs.idx r 0).text)
      ∧ (∀ l, f.get_celestial_body_list = .ok l → ∃ sql params rows, f.db.query sql params = .ok rows
          ∧ l.map (fun b => (b.authority, b.name)) = rows.map fun r => ((Rs.idx r 0).text, (Rs.idx r 1).text))
      ∧ (∀ name mode l, f.list_area_of_use_from_name name mode = .ok l → ∃ sql params rows, f.db.query sql params = .ok rows
          ∧ l = rows.map fun r => ((Rs.idx r 0).text, (Rs.idx r 1).text))
      ∧ (∀ sql params l, db.text_rows sql params = .ok l → ∃ rows, db.query sql params = .ok rows ∧ l = rows.map fun r => r.map (·.text)) := by
  refine ⟨?_, fun code => ?_, ?_, fun name mode => ?_, fun sql params => ?_⟩
  · unfold DatabaseContext.authorities
    exact q1bind fun rows hq => q1pure ⟨_, _, rows, hq, rfl⟩
  · unfold AuthorityFactory.get_geoid_models
    dsimp only
    exact q1ite (fun _ => q1bind fun rows hq => q1pure ⟨_, _, rows, hq, rfl⟩) (fun _ => q1bind fun rows hq => q1pure ⟨_, _, rows, hq, rfl⟩)
  · unfold AuthorityFactory.get_celestial_body_list
    dsimp only
    exact q1ite (fun _ => q1bind fun rows hq => q1pure ⟨_, _, rows, hq, by rw [Array.map_map]; rfl⟩)
      (fun _ => q1bind fun rows hq => q1pure ⟨_, _, rows, hq, by rw [Array.map_map]; rfl⟩)
  · unfold AuthorityFactory.list_area_of_use_from_name
    dsimp only
    exact q1ite (fun _ => q1bind fun rows hq => q1pure ⟨_, _, rows, hq, rfl⟩) (fun _ => q1bind fun rows hq => q1pure ⟨_, _, rows, hq, rfl⟩)
  · unfold DatabaseContext.text_rows
    exact q1bind fun rows hq => q1pure ⟨rows, hq, rfl⟩

/-- The official rows of a code all carry the table, the authority and the code asked for, with the name and the mark of the row; the name kept
for an alias is the one of the first row, and there is none exactly when no row answers. -/
theorem q1_official_rows (f : AuthorityFactory α) (table auth code : String) :
    (∀ l, f.official_rows table auth code = .ok l → ∃ sql rows, f.db.query sql #[auth, code] = .ok rows ∧ l.size = rows.size
        ∧ ∀ x ∈ l, x.1.table_name = table ∧ x.1.auth_name = auth ∧ x.1.code = code ∧ ∃ r ∈ rows, x.1.name = (Rs.idx r 0).text ∧ x.2 = (Rs.idx r 1).flag)
      ∧ (∀ o, f.official_for_alias_row table auth code = .ok o → ∃ l, f.official_rows table auth code = .ok l ∧ o = l[0]?.map (·.1)
        ∧ (o = none ↔ l = #[])) := by
  constructor
  · unfold AuthorityFactory.official_rows
    refine q1bind fun rows hq => q1pure ⟨_, rows, hq, by simp, ?_⟩
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Array.mem_map.mp hx
    exact ⟨rfl, rfl, rfl, r, hr, rfl, rfl⟩
  · unfold AuthorityFactory.official_for_alias_row
    refine q1bind fun l hl => q1pure ⟨l, hl, rfl, ?_⟩
    rw [Option.map_eq_none_iff]
    exact q1first_none

omit [Num α] in
private theorem q1texts (x : Except FactoryError (Array (Array (Cell α)))) (g : Array (Cell α) → String) (s : String)
    (h : s ∈ (Except.map (fun rows => rows.map g) x).toOption.getD default) : ∃ rows, x = .ok rows ∧ ∃ r ∈ rows, s = g r := by
  cases x with
  | error e => exact absurd h (by intro h; exact absurd (Array.mem_toList_iff.mpr h) (by intro k; exact List.not_mem_nil k))
  | ok rows =>
    obtain ⟨r, hr, e⟩ := Array.mem_map.mp h
    exact ⟨rows, rfl, r, hr, e.symm⟩

/-- Each versioned authority is one that a row says for this authority, and the versioned name of one version is the one of the first row. -/
theorem q1_versioned_authorities (db : DatabaseContext α) (authority version : String) :
    (∀ s ∈ db.versioned_authorities_from_name authority, ∃ sql rows, db.query sql #[authority] = .ok rows ∧ ∃ r ∈ rows, s = (Rs.idx r 0).text)
      ∧ (∀ s, db.versioned_authority authority version = some s → ∃ sql rows, db.query sql #[authority, version] = .ok rows
        ∧ ∃ r, rows[0]? = some r ∧ s = (Rs.idx r 0).text) := by
  constructor
  · intro s hs
    obtain ⟨rows, hq, h⟩ := q1texts _ _ s hs
    exact ⟨_, rows, hq, h⟩
  · intro s hs
    unfold DatabaseContext.versioned_authority at hs
    obtain ⟨rows, hq, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨_, rows, q1toOption hq, r, hr, e.symm⟩

/-- An ensemble found by its name is the first row of its table, and a datum name is known exactly when a row answers: a query that fails
finds nothing. -/
theorem q1_names_found (db : DatabaseContext α) (name table : String) :
    (∀ a c, db.ensemble_by_name name table = some (a, c) ↔ ∃ rows r, db.query
        ("SELECT auth_name, code FROM \"" ++ table ++ "\" WHERE name = ? AND ensemble_accuracy IS NOT NULL ORDER BY deprecated LIMIT 1") #[name] = .ok rows
        ∧ rows[0]? = some r ∧ a = (Rs.idx r 0).text ∧ c = (Rs.idx r 1).text)
      ∧ (db.known_geodetic_datum_name name = true ↔ ∃ rows, db.query "SELECT 1 FROM geodetic_datum WHERE name = ? LIMIT 1" #[name] = .ok rows ∧ rows ≠ #[]) := by
  constructor
  · intro a c
    unfold DatabaseContext.ensemble_by_name
    dsimp only
    cases hq : db.query ("SELECT auth_name, code FROM \"" ++ table ++ "\" WHERE name = ? AND ensemble_accuracy IS NOT NULL ORDER BY deprecated LIMIT 1") #[name] with
    | error e => exact ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => (by cases h)⟩
    | ok rows =>
      show Option.map _ (Rs.getO rows 0) = _ ↔ _
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨r, hr, e⟩
        cases e; exact ⟨rows, r, rfl, hr, rfl, rfl⟩
      · rintro ⟨rows', r, h, hr, rfl, rfl⟩
        cases h; exact ⟨r, hr, rfl⟩
  · unfold DatabaseContext.known_geodetic_datum_name
    cases hq : db.query "SELECT 1 FROM geodetic_datum WHERE name = ? LIMIT 1" #[name] with
    | error e => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
    | ok rows =>
      show (!rows.isEmpty) = true ↔ _
      constructor
      · intro h; exact ⟨rows, rfl, by simpa using h⟩
      · rintro ⟨rows', h, n⟩
        cases h; simpa using n

/-- An ESRI code is given only when one row and no other answers, and it is the code of that row: a name shared by two CRSs gives none. -/
theorem q1_single_esri_codes (db : DatabaseContext α) (name space code c : String) :
    (db.single_esri_projected_code name = some c → ∃ sql r, db.query sql #[name, name] = .ok #[r] ∧ c = (Rs.idx r 0).text)
      ∧ (db.esri_vertical_code_for_geodetic space code = some c → ∃ sql r, db.query sql #["from_geogdatum_" ++ space ++ "_" ++ code] = .ok #[r]
        ∧ c = (Rs.idx r 0).text) := by
  have one : ∀ rows : Array (Array (Cell α)), rows.size = 1 → ∃ r, rows = #[r] ∧ Rs.idx rows 0 = r := by
    intro rows h
    obtain ⟨r, rfl⟩ := Array.size_eq_one_iff.mp h
    exact ⟨r, rfl, rfl⟩
  constructor
  · intro h
    unfold DatabaseContext.single_esri_projected_code at h
    obtain ⟨rows, hq, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i k
      obtain ⟨r, rfl, e⟩ := one rows k
      cases h
      exact ⟨_, r, q1toOption hq, rfl⟩
    · cases h
  · intro h
    unfold DatabaseContext.esri_vertical_code_for_geodetic at h
    obtain ⟨rows, hq, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i k
      obtain ⟨r, rfl, e⟩ := one rows (by simpa using k)
      cases h
      exact ⟨_, r, q1toOption hq, rfl⟩
    · cases h

/-- The grid of PROJ for a grid is the one of the first row, to read backwards exactly when the row says 1; no row gives no grid. -/
theorem q1_proj_grid_alternative (db : DatabaseContext α) (original : String) (o : Option (String × Bool))
    (h : db.proj_grid_alternative original = .ok o) : ∃ sql rows, db.query sql #[original] = .ok rows
      ∧ (o = none ↔ rows = #[]) ∧ ∀ n b, o = some (n, b) → ∃ r, rows[0]? = some r ∧ n = (Rs.idx r 0).text ∧ (b = true ↔ (Rs.idx r 1).text = "1") := by
  unfold DatabaseContext.proj_grid_alternative at h
  obtain ⟨rows, hq, h⟩ := LotC.bind_eq_ok h
  cases h
  refine ⟨_, rows, hq, by rw [Option.map_eq_none_iff]; exact q1first_none, ?_⟩
  intro n b e
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp e
  cases e
  exact ⟨r, hr, rfl, by simp⟩

/-- The searches by name read one entry in each row, in order, with the table, the authority, the code and the name of the row; a row is
deprecated exactly when its cell says 1. -/
theorem q1_name_rows (f : AuthorityFactory α) (keys : Array String) (name : String) (mode : NameMatch) (limit : Int) (deprecated : DeprecatedFilter) :
    ∀ l, f.name_rows keys name mode limit deprecated = .ok l → ∃ sql params rows, f.db.query sql params = .ok rows
      ∧ List.Forall₂ (fun (r : Array (Cell α)) (n : NameRow) => n.table = (Rs.idx r 0).text ∧ n.authority = (Rs.idx r 1).text ∧ n.code = (Rs.idx r 2).text
        ∧ n.matched_name = (Rs.idx r 3).text ∧ (n.deprecated = true ↔ (Rs.idx r 4).text = "1")) rows.toList l.toList := by
  unfold AuthorityFactory.name_rows
  refine q1bind fun s _ => ?_
  have fin : ∀ (rows : Array (Array (Cell α))), List.Forall₂ (fun (r : Array (Cell α)) (n : NameRow) => n.table = (Rs.idx r 0).text ∧ n.authority = (Rs.idx r 1).text ∧ n.code = (Rs.idx r 2).text
        ∧ n.matched_name = (Rs.idx r 3).text ∧ (n.deprecated = true ↔ (Rs.idx r 4).text = "1")) rows.toList
      (rows.map (fun (row : (Array (Cell α))) => ({ table := (Rs.idx row 0).text, authority := (Rs.idx row 1).text, code := (Rs.idx row 2).text, matched_name := (Rs.idx row 3).text, deprecated := decide ((Rs.idx row 4).text = "1") } : NameRow))).toList := by
    intro rows
    rw [Array.toList_map, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun r _ => ⟨rfl, rfl, rfl, rfl, by simp⟩
  dsimp only
  exact q1ite (fun _ => q1bind fun rows hq => q1pure ⟨_, _, rows, hq, fin rows⟩) (fun _ => q1bind fun rows hq => q1pure ⟨_, _, rows, hq, fin rows⟩)

/-- Each area of use of an object is read from a row of the answer: a row whose bounds cannot be read is left out, and no area is made up. -/
theorem q1_usages (f : AuthorityFactory α) (table code : String) :
    ∀ l, f.usages table code = .ok l → ∃ sql params rows, f.db.query sql params = .ok rows ∧ l.size ≤ rows.size
      ∧ ∀ d ∈ l, ∃ r ∈ rows, domain_from_extent (Rs.idx r 0).text (Rs.idx r 1) (Rs.idx r 2) (Rs.idx r 3) (Rs.idx r 4) (some (Rs.idx r 5).text) = .ok d := by
  have loop : ∀ (rows : Array (Array (Cell α))) (l : Array (ObjectDomain α)),
      forIn rows (#[] : Array (ObjectDomain α)) (fun r s => (match domain_from_extent (Rs.idx r 0).text (Rs.idx r 1) (Rs.idx r 2) (Rs.idx r 3) (Rs.idx r 4) (some (Rs.idx r 5).text) with
        | .ok d => do pure PUnit.unit; pure (ForInStep.yield (s.push d))
        | _ => do pure PUnit.unit; pure (ForInStep.yield s) : Except FactoryError _)) = .ok l →
      l.size ≤ rows.size ∧ ∀ d ∈ l, ∃ r ∈ rows, domain_from_extent (Rs.idx r 0).text (Rs.idx r 1) (Rs.idx r 2) (Rs.idx r 3) (Rs.idx r 4) (some (Rs.idx r 5).text) = .ok d := by
    intro rows l h
    refine LotC.array_inv_e rows _ l _ (fun k (s : Array (ObjectDomain α)) => s.size ≤ k ∧ ∀ d ∈ s, ∃ r ∈ rows, domain_from_extent (Rs.idx r 0).text (Rs.idx r 1) (Rs.idx r 2) (Rs.idx r 3) (Rs.idx r 4) (some (Rs.idx r 5).text) = .ok d) _
      ⟨le_refl _, fun d hd => absurd hd (by simp)⟩ (fun s h => h) ?_ h
    intro i hi s t hs ht
    split at ht
    · rename_i d hd
      cases ht
      refine ⟨by simp; exact hs.1, fun x hx => ?_⟩
      rcases Array.mem_push.mp hx with hx | rfl
      · exact hs.2 x hx
      · exact ⟨_, Array.getElem_mem hi, hd⟩
    · cases ht
      exact ⟨by have := hs.1; omega, hs.2⟩
  unfold AuthorityFactory.usages
  refine q1ite (fun _ => q1bind fun rows hq => ?_) (fun _ => q1bind fun rows hq => ?_)
  · refine q1bind fun l hl => q1pure ⟨_, _, rows, hq, loop rows l hl⟩
  · refine q1bind fun l hl => q1pure ?_
    have := loop _ l hl
    have mem : ∀ x : Array (Cell α), ∀ c, x ∈ Rs.sortBy c rows → x ∈ rows := by
      intro x c h
      unfold Rs.sortBy at h
      simpa using h
    refine ⟨_, _, rows, hq, ?_, fun d hd => ?_⟩
    · refine le_trans this.1 (le_of_eq ?_)
      simp [Rs.sortBy]
    · obtain ⟨r, hr, e⟩ := this.2 d hd
      exact ⟨r, mem r _ hr, e⟩

end ProjModel.Q1Lists
