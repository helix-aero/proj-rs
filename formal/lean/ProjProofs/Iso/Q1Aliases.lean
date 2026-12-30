import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: codes, aliases and official names, for any answer of the database -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Q1Aliases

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

private theorem q1toOption {ε β : Type} {x : Except ε β} {v : β} (h : x.toOption = some v) : x = .ok v := by
  cases x <;> cases h; rfl

private theorem q1mem_sort {β : Type} (c : β → β → Ordering) (a : Array β) (x : β) : x ∈ Rs.sortBy c a ↔ x ∈ a := by
  unfold Rs.sortBy; simp

private theorem q1put {κ : Type} [BEq κ] [LawfulBEq κ] (c : κ → κ → Ordering) (m : Array κ) (k : κ) :
    (∀ x, x ∈ Rs.setPut (some c) m k ↔ x = k ∨ x ∈ m) ∧ (m.toList.Nodup → (Rs.setPut (some c) m k).toList.Nodup) := by
  unfold Rs.setPut
  by_cases h : m.contains k = true
  · rw [ite_eq_left h]
    have : k ∈ m := by simpa using h
    exact ⟨fun x => ⟨Or.inr, by rintro (rfl | h); exacts [this, h]⟩, id⟩
  · rw [ite_eq_right h]
    have nk : k ∉ m := by simpa using h
    have e : (Rs.insertAt (fun e => c e k == .lt) m k).toList.Perm (k :: m.toList) := by
      unfold Rs.insertAt
      generalize (fun e => c e k == Ordering.lt) = p
      obtain ⟨t, ht⟩ := List.takeWhile_prefix p (l := m.toList)
      have e : (m.extract (m.takeWhile p).size m.size).toList = t := by
        rw [Array.toList_extract, ← Array.length_toList, Array.toList_takeWhile, ← Array.length_toList]
        simp only [List.extract_eq_take_drop]
        rw [List.take_of_length_le (by rw [List.length_drop])]
        generalize List.takeWhile p m.toList = w at ht
        rw [← ht]
        simp
      rw [Array.toList_append, Array.toList_append, e, Array.toList_takeWhile]
      nth_rewrite 2 [← ht]
      rw [List.append_assoc]
      exact List.perm_middle
    constructor
    · intro x
      rw [← Array.mem_toList_iff, e.mem_iff, List.mem_cons, Array.mem_toList_iff]
    · intro n
      exact e.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simpa using nk, n⟩)

/-- The codes of an authority are those of the rows, each given once, whatever the number of rows that write it. -/
theorem q1_get_authority_codes (f : AuthorityFactory α) (kind : ObjectType) (deprecated : DeprecatedCodes) :
    ∀ l, f.get_authority_codes kind deprecated = .ok l → l.toList.Nodup ∧ ∃ sql rows, f.db.query sql #[f.authority] = .ok rows
      ∧ (∃ tail, sql = kind.sql (α := α) ++ tail) ∧ ∀ c, c ∈ l ↔ ∃ r ∈ rows, c = (Rs.idx r 0).text := by
  have fold : ∀ (rows : Array (Array (Cell α))), let l := (rows.map fun r => (Rs.idx r 0).text).foldl (fun m x => Rs.setPut (some Rs.cmpS) m x) #[]
      l.toList.Nodup ∧ ∀ c, c ∈ l ↔ ∃ r ∈ rows, c = (Rs.idx r 0).text := by
    intro rows
    have key : ∀ (t : List String) (m : Array String), m.toList.Nodup → (t.foldl (fun m x => Rs.setPut (some Rs.cmpS) m x) m).toList.Nodup
        ∧ ∀ c, c ∈ t.foldl (fun m x => Rs.setPut (some Rs.cmpS) m x) m ↔ c ∈ t ∨ c ∈ m := by
      intro t
      induction t with
      | nil => intro m n; exact ⟨n, by simp⟩
      | cons a t ih =>
        intro m n
        obtain ⟨i, j⟩ := ih _ ((q1put Rs.cmpS m a).2 n)
        refine ⟨i, fun c => ?_⟩
        rw [List.foldl_cons, j, (q1put Rs.cmpS m a).1, List.mem_cons]
        tauto
    dsimp only
    rw [← Array.foldl_toList]
    obtain ⟨n, m⟩ := key (rows.map fun r => (Rs.idx r 0).text).toList #[] (by simp)
    refine ⟨n, fun c => ?_⟩
    rw [m]
    simp [eq_comm]
  unfold AuthorityFactory.get_authority_codes
  dsimp only
  refine q1ite (fun _ => q1bind fun rows hq => q1pure ?_) (fun _ => q1bind fun rows hq => q1pure ?_)
  · exact ⟨(fold rows).1, _, rows, hq, ⟨"auth_name = ?" ++ " AND deprecated = 0", by rw [String.append_assoc]⟩, (fold rows).2⟩
  · exact ⟨(fold rows).1, _, rows, hq, ⟨"auth_name = ?", rfl⟩, (fold rows).2⟩

/-- A datum found by a name read without its case and separators is one of a row whose official name, or whose alias when it is not an old one
of EPSG, is taken for that name. -/
theorem q1_geodetic_datum_by_folded_name (db : DatabaseContext α) (name : String) (o a c : String)
    (h : db.geodetic_datum_by_folded_name name = some (o, a, c)) : ∃ sql rows, db.query sql #[] = .ok rows
      ∧ ∃ r ∈ rows, o = (Rs.idx r 0).text ∧ a = (Rs.idx r 1).text ∧ c = (Rs.idx r 2).text
        ∧ (equiv.equivalent_name (α := α) (Rs.idx r 0).text name = true ∨ (Rs.idx r 4).text ≠ "EPSG_OLD" ∧ equiv.equivalent_name (α := α) (Rs.idx r 3).text name = true) := by
  unfold DatabaseContext.geodetic_datum_by_folded_name at h
  obtain ⟨rows, hq, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp h
  have hx := (q1mem_sort _ _ _).mp (Array.mem_of_getElem? hx)
  obtain ⟨r, hr, rfl⟩ := Array.mem_map.mp hx
  obtain ⟨hr, k⟩ := Array.mem_filter.mp hr
  cases e
  exact ⟨_, rows, q1toOption hq, r, hr, rfl, rfl, rfl, by simpa using k⟩

/-- A datum given for a name is written in a row of the answer to one of the queries: its authority and its code are those of one row, and its
name is the one of the row, or that name without the word ensemble. An empty key finds nothing. -/
theorem q1_geodetic_datum_equivalent (db : DatabaseContext α) (name : String) :
    ((canonical_datum_key (α := α) name).isEmpty = true → db.geodetic_datum_equivalent name = none)
      ∧ ∀ o a c, db.geodetic_datum_equivalent name = some (o, a, c) → ∃ sql params rows, db.query sql params = .ok rows
        ∧ ∃ r ∈ rows, a = (Rs.idx r 1).text ∧ c = (Rs.idx r 2).text
          ∧ (o = (Rs.idx r 0).text ∨ Rs.stripSuffix (Rs.idx r 0).text (Rs.pStr " ensemble") = some o) := by
  have last : ∀ o a c, db.geodetic_datum_by_folded_name name = some (o, a, c) → ∃ sql params rows, db.query sql params = .ok rows
        ∧ ∃ r ∈ rows, a = (Rs.idx r 1).text ∧ c = (Rs.idx r 2).text
          ∧ (o = (Rs.idx r 0).text ∨ Rs.stripSuffix (Rs.idx r 0).text (Rs.pStr " ensemble") = some o) := by
    intro o a c h
    obtain ⟨sql, rows, hq, r, hr, e1, e2, e3, _⟩ := q1_geodetic_datum_by_folded_name db name o a c h
    exact ⟨sql, _, rows, hq, r, hr, e2, e3, Or.inl e1⟩
  constructor
  · intro h
    unfold DatabaseContext.geodetic_datum_equivalent
    simp only [h, ite_true]; rfl
  · intro o a c h
    unfold DatabaseContext.geodetic_datum_equivalent at h
    dsimp only at h
    split at h
    · cases h
    · repeat' split at h
      all_goals first
        | exact last o a c h
        | (cases h
           exact ⟨_, _, _, ‹db.query _ _ = .ok _›, _, Array.mem_of_getElem? ‹Rs.getO _ 0 = some _›, rfl, rfl, Or.inr ‹Rs.stripSuffix _ _ = some _›⟩)
        | (cases h
           exact ⟨_, _, _, ‹db.query _ _ = .ok _›, _, Array.mem_of_getElem? ‹Rs.getO _ 0 = some _›, rfl, rfl, Or.inl rfl⟩)

/-- The aliases of an object are texts of rows of the aliases asked for its real table, for the authority and the code given when neither is
empty. -/
theorem q1_get_aliases (db : DatabaseContext α) (authority code official table source : String) :
    ∀ s ∈ db.get_aliases authority code official table source, ∃ sql auth' code' tail rows,
      db.query sql (#[genuine_table (α := α) table, auth', code'] ++ tail) = .ok rows ∧ (∃ r ∈ rows, s = (Rs.idx r 0).text)
        ∧ (authority ≠ "" → code ≠ "" → auth' = authority ∧ code' = code) := by
  have texts : ∀ (x : Except FactoryError (Array (Array (Cell α)))) (s : String),
      s ∈ (Except.map (fun rows => rows.map fun r => (Rs.idx r 0).text) x).toOption.getD default → ∃ rows, x = .ok rows ∧ ∃ r ∈ rows, s = (Rs.idx r 0).text := by
    intro x s h
    cases x with
    | error e => exact absurd (Array.mem_toList_iff.mpr h) List.not_mem_nil
    | ok rows =>
      obtain ⟨r, hr, e⟩ := Array.mem_map.mp h
      exact ⟨rows, rfl, r, hr, e.symm⟩
  obtain ⟨G, eG⟩ : ∃ G : Array String → Prop, G = fun l => ∀ s ∈ l, ∃ sql auth' code' tail rows,
      db.query sql (#[genuine_table (α := α) table, auth', code'] ++ tail) = .ok rows ∧ (∃ r ∈ rows, s = (Rs.idx r 0).text)
        ∧ (authority ≠ "" → code ≠ "" → auth' = authority ∧ code' = code) := ⟨_, rfl⟩
  have nil : G #[] := eG ▸ fun s h => absurd (Array.mem_toList_iff.mpr h) List.not_mem_nil
  suffices G (db.get_aliases authority code official table source) by rw [eG] at this; exact this
  unfold DatabaseContext.get_aliases
  extract_lets -underBinder genuine start last sql0 mid
  have last_ok : ∀ u p, (authority ≠ "" → code ≠ "" → p.1 = authority ∧ p.2 = code) → G (Id.run (last u p)) := by
    intro u p hp
    obtain ⟨p1, p2⟩ := p
    dsimp only [last]
    rw [eG]
    split
    · intro s h
      obtain ⟨rows, hq, hr⟩ := texts _ _ h
      exact ⟨_, p1, p2, #[], rows, (by rw [Array.append_empty]; exact hq), hr, hp⟩
    · split
      · intro s h
        obtain ⟨rows, hq, hr⟩ := texts _ _ h
        exact ⟨_, p1, p2, #[source], rows, (by rw [← Array.push_eq_append]; exact hq), hr, hp⟩
      · intro s h
        obtain ⟨rows, hq, hr⟩ := texts _ _ h
        exact ⟨_, p1, p2, #[], rows, (by rw [Array.append_empty]; exact hq), hr, hp⟩
  clear_value last
  refine q1if (P := fun x : Id (Array String) => G (Id.run x)) (fun k => ?_) (fun _ => last_ok () _ (fun _ _ => ⟨rfl, rfl⟩))
  have hp : ∀ p : String × String, (authority ≠ "" → code ≠ "" → p.1 = authority ∧ p.2 = code) := by
    intro p a b
    rcases k with k | k
    · exact absurd (String.isEmpty_iff.mp k) a
    · exact absurd (String.isEmpty_iff.mp k) b
  have mid_ok : ∀ u sql, G (Id.run (mid u sql)) := by
    intro u sql
    dsimp -zeta only [mid]
    extract_lets -underBinder sql1
    generalize db.query sql1 #[official] = q
    cases q with
    | error e => exact nil
    | ok rows =>
      dsimp -zeta only
      extract_lets -underBinder rows1 one
      have one_ok : ∀ u rows, G (Id.run (one u rows)) := by
        intro u rows
        dsimp only [one]
        split
        · exact last_ok () _ (hp _)
        · exact nil
      refine q1if (P := fun x : Id (Array String) => G (Id.run x)) (fun _ => ?_) (fun _ => one_ok () _)
      generalize db.query (Gen.projdb.OFFICIAL_ALIAS (α := α)) #[official, genuine] = q
      cases q with
      | error e => exact nil
      | ok rows => exact q1if (P := fun x : Id (Array String) => G (Id.run x)) (fun _ => nil) (fun _ => one_ok () _)
  clear_value mid
  exact q1if (P := fun x : Id (Array String) => G (Id.run x)) (fun _ => mid_ok () _) (fun _ => q1if (P := fun x : Id (Array String) => G (Id.run x)) (fun _ => mid_ok () _) (fun _ => mid_ok () _))

end ProjModel.Q1Aliases
