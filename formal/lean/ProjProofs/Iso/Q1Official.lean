import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: from an alias to the official name and back, for any answer of the database -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Q1Official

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

variable {α : Type} [Num α]

/-- The query to the database gives one row for each row of the engine, in its order and with as many cells as it has columns, up to the cap on
the rounds of a loop: a row or a cell that cannot be read is an error, never left out. -/
theorem q1_query (db : DatabaseContext α) (sql : String) (params : Array String) (out : Array (Array (Cell α))) (h : db.query sql params = .ok out) :
    ∃ raw : Array (Gen.outside.Row α), (Gen.outside.embedded (α := α)).ask sql (params.map fun x => .Text (Rs.bytes x)) = .ok raw
      ∧ (out.size = raw.size ∨ out.size = Rs.loopFuel)
      ∧ List.Forall₂ (fun (w : Gen.outside.Row α) (row : Array (Cell α)) => row.size = w.cells.size ∧ ∀ i : ℕ, ∀ hi : i < row.size, Cell.read w i = .ok row[i])
        (raw.toList.take out.size) out.toList := by
  unfold DatabaseContext.query at h
  obtain ⟨st, h0, h⟩ := LotC.bind_eq_ok h
  obtain ⟨q, h1, h⟩ := LotC.bind_eq_ok h
  have h0 := q1map_error h0
  have h1 := q1map_error h1
  cases h0
  obtain ⟨raw, h2, h1⟩ := LotC.bind_eq_ok h1
  cases h1
  refine ⟨raw, h2, ?_⟩
  obtain ⟨s, h3, h⟩ := LotC.bind_eq_ok h
  cases h
  clear h1 h0 h2
  generalize Rs.loopFuel = n at h3 ⊢
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  refine LotC.list_inv_e _ _ s _ (fun k (s : Gen.outside.Rows α × Array (Array (Cell α))) => s.1.left.toList = raw.toList.drop k ∧ s.2.size = k
      ∧ List.Forall₂ (fun (w : Gen.outside.Row α) (row : Array (Cell α)) => row.size = w.cells.size ∧ ∀ i : ℕ, ∀ hi : i < row.size, Cell.read w i = .ok row[i]) (raw.toList.take k) s.2.toList)
    (fun s => (s.2.size = raw.size ∨ s.2.size = n) ∧ List.Forall₂ (fun (w : Gen.outside.Row α) (row : Array (Cell α)) => row.size = w.cells.size ∧ ∀ i : ℕ, ∀ hi : i < row.size, Cell.read w i = .ok row[i]) (raw.toList.take s.2.size) s.2.toList)
    ⟨rfl, rfl, List.Forall₂.nil⟩ (fun s h => ⟨Or.inr (by rw [h.2.1]; simp [Std.Legacy.Range.size]), by rw [h.2.1]; exact h.2.2⟩) ?_ h3
  intro k hk s t ⟨a, b, c⟩ ht
  dsimp only [Gen.outside.Rows.next] at ht
  obtain ⟨o, ho, ht⟩ := LotC.bind_eq_ok (show (Except.mapError _ (Except.map _ (Except.ok (Rs.getO s.1.left 0, ({ left := Rs.slice s.1.left 1 (Int.ofNat s.1.left.size) } : Gen.outside.Rows α)))) >>= _) = _ from ht)
  cases ho
  dsimp only at ht
  split at ht
  · rename_i row hrow
    have hrow : raw.toList[k]? = some row := by
      have : s.1.left.toList[0]? = some row := by simpa [Rs.getO] using hrow
      rwa [a, List.getElem?_drop] at this
    obtain ⟨hk', hrow⟩ := List.getElem?_eq_some_iff.mp hrow
    obtain ⟨cells, hc, ht⟩ := LotC.bind_eq_ok ht
    cases ht
    refine ⟨?_, by simp [b], ?_⟩
    · have : (Rs.slice s.1.left 1 (Int.ofNat s.1.left.size)).toList = s.1.left.toList.drop 1 := by
        simp [Rs.slice, List.extract_eq_take_drop]
      dsimp only
      rw [this, a, List.drop_drop]
    · dsimp only
      rw [List.take_succ_eq_append_getElem hk', Array.toList_push]
      refine List.rel_append c (List.Forall₂.cons ?_ List.Forall₂.nil)
      rw [hrow]
      refine LotC.range_inv_e 0 _ (by exact Int.natCast_nonneg _) _ cells _ (fun i (cs : Array (Cell α)) => (cs.size : Int) = i ∧ ∀ j : ℕ, ∀ hj : j < cs.size, Cell.read row j = .ok cs[j])
        (fun cs => cs.size = row.cells.size ∧ ∀ j : ℕ, ∀ hj : j < cs.size, Cell.read row j = .ok cs[j]) (show _ ∧ _ from ⟨rfl, fun j hj => absurd hj (by simp)⟩) (fun c h => ⟨by have := h.1; exact Int.ofNat.inj this, h.2⟩) ?_ hc
      intro i cs t i0 i1 ⟨sz, hs⟩ ht
      obtain ⟨x, hx, ht⟩ := LotC.bind_eq_ok ht
      cases ht
      refine ⟨by simp [sz], fun j hj => ?_⟩
      rw [Array.size_push] at hj
      rw [Array.getElem_push]
      split
      · rename_i lt; exact hs j lt
      · have : (j : Int) = i := by omega
        rw [this]; exact hx
  · rename_i no
    cases ht
    have e : s.1.left.toList = [] := by
      cases l : s.1.left.toList with
      | nil => rfl
      | cons x l' => exact absurd (show Rs.getO s.1.left 0 = some x by simp [Rs.getO, ← Array.getElem?_toList, l]) (no x)
    rw [a, List.drop_eq_nil_iff] at e
    have len := c.length_eq
    rw [List.length_take, Array.length_toList, Array.length_toList] at len
    rw [Array.length_toList] at e
    exact ⟨Or.inl (by dsimp only; omega), by dsimp only; rw [b]; exact c⟩

/-- An alias given for an official name is the first alias that the registry writes for one row of that name, or the empty text: never a name made up. -/
theorem q1_alias_from_official_name (db : DatabaseContext α) (official table source : String) :
    ∀ s, db.alias_from_official_name official table source = .ok s → s = "" ∨ ∃ sql params rows, db.query sql params = .ok rows
      ∧ ∃ r ∈ rows, ∃ l, db.aliases (Rs.idx r 0).text (Rs.idx r 1).text (genuine_table (α := α) table) source = .ok l ∧ l[0]? = some s := by
  show Q1Ok _ _
  unfold DatabaseContext.alias_from_official_name
  extract_lets -underBinder genuine sql0 last
  have last_ok : ∀ u sql, Q1Ok (fun s => s = "" ∨ ∃ sql params rows, db.query sql params = .ok rows
      ∧ ∃ r ∈ rows, ∃ l, db.aliases (Rs.idx r 0).text (Rs.idx r 1).text (genuine_table (α := α) table) source = .ok l ∧ l[0]? = some s) (last u sql) := by
    intro u sql
    dsimp -zeta only [last]
    extract_lets -underBinder sql1
    refine q1bind fun rows0 h0 => ?_
    extract_lets -underBinder rows1 loop
    have loop_ok : ∀ u rows sql params, db.query sql params = .ok rows → Q1Ok (fun s => s = "" ∨ ∃ sql params rows, db.query sql params = .ok rows
        ∧ ∃ r ∈ rows, ∃ l, db.aliases (Rs.idx r 0).text (Rs.idx r 1).text (genuine_table (α := α) table) source = .ok l ∧ l[0]? = some s) (loop u rows) := by
      intro u rows sql params hq
      dsimp only [loop]
      refine q1bind fun s hs => ?_
      have := q1find (Q := fun s => ∃ r ∈ rows, ∃ l, db.aliases (Rs.idx r 0).text (Rs.idx r 1).text (genuine_table (α := α) table) source = .ok l ∧ l[0]? = some s) rows _ ?_ s hs
      · split
        · rename_i r hr; exact q1pure (Or.inr ⟨sql, params, rows, hq, this r hr⟩)
        · exact q1pure (Or.inl rfl)
      · intro r hr
        refine q1bind fun l hl => q1ite (fun k => q1pure ?_) (fun _ => q1ite (fun k => q1pure ?_) (fun _ => q1pure rfl))
        · intro s e
          cases e
          have : 0 < l.size := by
            have : l.size = 1 := by simpa using k
            omega
          exact ⟨r, hr, l, hl, by simp [Rs.getO, this]⟩
        · intro s e
          cases e
          have : 0 < l.size := by simpa [Array.size_pos_iff] using k
          refine ⟨r, hr, l, hl, ?_⟩
          rw [LotC.idx_eq _ _ (by simpa using this)]
          simp [this]
    exact q1ite (fun _ => q1bind fun rows hq => q1ite (fun _ => q1pure (Or.inl rfl)) (fun _ => loop_ok () _ _ _ hq)) (fun _ => loop_ok () _ _ _ h0)
  exact q1ite (fun _ => last_ok () _) (fun _ => q1ite (fun _ => last_ok () _) (fun _ => last_ok () _))

/-- A datum name is said to be a single one of EPSG only when a row of the answer has the authority EPSG and is alone: a name that two
authorities share is not, and a query that fails says no. -/
theorem q1_single_epsg_geodetic_datum (db : DatabaseContext α) (name : String) (h : db.single_epsg_geodetic_datum name = true) :
    ∃ sql row, db.query sql #[name] = .ok #[row] ∧ (Rs.idx row 0).text = "EPSG" := by
  have one : ∀ rows : Array (Array (Cell α)), rows.size = 1 → ∃ r, rows = #[r] ∧ Rs.idx rows 0 = r := by
    intro rows h
    obtain ⟨r, rfl⟩ := Array.size_eq_one_iff.mp h
    exact ⟨r, rfl, rfl⟩
  unfold DatabaseContext.single_epsg_geodetic_datum at h
  split at h
  · rename_i rows hq
    split at h
    · have h : (decide ((Int.ofNat rows.size) = (1 : Int)) && decide ((Rs.idx (Rs.idx rows 0) 0).text = "EPSG")) = true := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨r, rfl, e⟩ := one rows (by simpa using h.1)
      exact ⟨_, r, hq, by rw [← e]; exact h.2⟩
    · split at h
      · rename_i rows hq
        dsimp only at h
        split at h
        · rename_i k
          obtain ⟨r, rfl, e⟩ := one rows k.1
          exact ⟨_, r, hq, k.2⟩
        · cases h
      · cases h
  · cases h

/-- An official object given for an alias is written in a row that the database answers: its name, its authority and its code are those of that row. -/
theorem q1_official_from_alias (db : DatabaseContext α) (name table source : String) (n a c : String)
    (h : db.official_from_alias name table source = some (n, a, c)) :
    ∃ sql params rows r, db.query sql params = .ok rows ∧ rows[0]? = some r ∧ n = (Rs.idx r 0).text ∧ a = (Rs.idx r 2).text ∧ c = (Rs.idx r 3).text := by
  revert h
  unfold DatabaseContext.official_from_alias
  extract_lets -underBinder sql0 params0 last
  have last_ok : ∀ u sql params, last u sql params = some (n, a, c) → 
      ∃ sql params rows r, db.query sql params = .ok rows ∧ rows[0]? = some r ∧ n = (Rs.idx r 0).text ∧ a = (Rs.idx r 2).text ∧ c = (Rs.idx r 3).text := by
    intro u sql params
    dsimp -zeta only [last]
    extract_lets -underBinder rest
    have rest_ok : ∀ u sql params, rest u sql params = some (n, a, c) → 
        ∃ sql params rows r, db.query sql params = .ok rows ∧ rows[0]? = some r ∧ n = (Rs.idx r 0).text ∧ a = (Rs.idx r 2).text ∧ c = (Rs.idx r 3).text := by
      intro u sql params
      dsimp -zeta only [rest]
      split
      · split
        · intro h; cases h
        · intro h
          obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
          dsimp only at h
          split at h
          · rename_i found hq
            obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
            cases h
            exact ⟨_, _, found, r, hq, hr, rfl, rfl, rfl⟩
          · cases h
      · intro h; cases h
    split
    · exact rest_ok () _ _
    · split <;> exact rest_ok () _ _
  split <;> exact last_ok () _ _

/-- The official name of an alias is the one of an official row for the table, the authority and the code that a row of the aliases writes; under
the loose spelling, the alias of that row is taken for the one asked for. -/
theorem q1_official_name_from_alias (f : AuthorityFactory α) (name : String) (table source : Option String) (spelling : NameSpelling) :
    ∀ o, f.official_name_from_alias name table source spelling = .ok o → ∀ n, o = some n →
    ∃ sql params rows, f.db.query sql params = .ok rows ∧ ∃ r ∈ rows, ∃ l, f.official_rows (Rs.idx r 0).text (Rs.idx r 1).text (Rs.idx r 2).text = .ok l
      ∧ (∃ x ∈ l, x.1 = n) ∧ (spelling = .Equivalent → equiv.equivalent_name (α := α) (Rs.idx r 3).text name = true) := by
  show Q1Ok _ _
  unfold AuthorityFactory.official_name_from_alias
  extract_lets -underBinder table' source'
  clear_value table' source'
  split
  · extract_lets -underBinder sql0 params0 last
    have last_ok : ∀ u sql params, Q1Ok (fun o => ∀ n, o = some n →
        ∃ sql params rows, f.db.query sql params = .ok rows ∧ ∃ r ∈ rows, ∃ l, f.official_rows (Rs.idx r 0).text (Rs.idx r 1).text (Rs.idx r 2).text = .ok l
          ∧ (∃ x ∈ l, x.1 = n) ∧ (NameSpelling.Equivalent = .Equivalent → equiv.equivalent_name (α := α) (Rs.idx r 3).text name = true)) (last u sql params) := by
      intro u sql params
      dsimp only [last]
      refine q1bind fun rows hq => q1bind fun s hs => ?_
      have := q1find (Q := fun o : Option OfficialName => ∃ r ∈ rows, f.official_for_alias_row (Rs.idx r 0).text (Rs.idx r 1).text (Rs.idx r 2).text = .ok o
        ∧ equiv.equivalent_name (α := α) (Rs.idx r 3).text name = true) rows _ ?_ s hs
      · split
        · rename_i o ho
          refine q1pure ?_
          rintro n rfl
          obtain ⟨r, hr, h, e⟩ := this _ ho
          unfold AuthorityFactory.official_for_alias_row at h
          obtain ⟨l, hl, h⟩ := LotC.bind_eq_ok h
          have h := Except.ok.inj h
          obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.mp h
          exact ⟨sql, params, rows, hq, r, hr, l, hl, ⟨x, Array.mem_of_getElem? hx, h⟩, fun _ => e⟩
        · exact q1pure (fun n h => by cases h)
      · intro r hr
        refine q1ite (fun k => q1bind fun o ho => q1pure ?_) (fun _ => q1pure rfl)
        intro o' e
        cases e
        exact ⟨r, hr, ho, k⟩
    split <;> exact last_ok () _ _
  · extract_lets -underBinder sql0 params0 last
    have last_ok : ∀ u sql params, Q1Ok (fun o => ∀ n, o = some n →
        ∃ sql params rows, f.db.query sql params = .ok rows ∧ ∃ r ∈ rows, ∃ l, f.official_rows (Rs.idx r 0).text (Rs.idx r 1).text (Rs.idx r 2).text = .ok l
          ∧ (∃ x ∈ l, x.1 = n) ∧ (NameSpelling.Exact = .Equivalent → equiv.equivalent_name (α := α) (Rs.idx r 3).text name = true)) (last u sql params) := by
      intro u sql params
      dsimp -zeta only [last]
      extract_lets -underBinder rest
      have rest_ok : ∀ u sql params, Q1Ok (fun o => ∀ n, o = some n →
          ∃ sql params rows, f.db.query sql params = .ok rows ∧ ∃ r ∈ rows, ∃ l, f.official_rows (Rs.idx r 0).text (Rs.idx r 1).text (Rs.idx r 2).text = .ok l
            ∧ (∃ x ∈ l, x.1 = n) ∧ (NameSpelling.Exact = .Equivalent → equiv.equivalent_name (α := α) (Rs.idx r 3).text name = true)) (rest u sql params) := by
        intro u sql params
        dsimp only [rest]
        refine q1bind fun rows hq => q1bind fun best hb => q1pure ?_
        have := q1loop (P := fun best : Option (Bool × OfficialName) => ∀ b n, best = some (b, n) → ∃ r ∈ rows, ∃ l, f.official_rows (Rs.idx r 0).text (Rs.idx r 1).text (Rs.idx r 2).text = .ok l
            ∧ (∃ x ∈ l, x.1 = n)) rows _ _ (fun b n h => by cases h) ?_ best hb
        · intro n h
          obtain ⟨⟨b, m⟩, hm, e⟩ := Option.map_eq_some_iff.mp h
          cases e
          obtain ⟨r, hr, l, hl, hx⟩ := this b _ hm
          exact ⟨sql, params, rows, hq, r, hr, l, hl, hx, fun h => by cases h⟩
        · intro r hr s hs
          refine q1bind fun l hl => q1bind fun s' hs' => q1pure ?_
          refine q1loop (P := fun best : Option (Bool × OfficialName) => ∀ b n, best = some (b, n) → ∃ r ∈ rows, ∃ l, f.official_rows (Rs.idx r 0).text (Rs.idx r 1).text (Rs.idx r 2).text = .ok l
            ∧ (∃ x ∈ l, x.1 = n)) l _ _ hs ?_ s' hs'
          intro x hx s hs
          have new : ∀ b n, some (x.2, x.1) = some (b, n) → ∃ r ∈ rows, ∃ l, f.official_rows (Rs.idx r 0).text (Rs.idx r 1).text (Rs.idx r 2).text = .ok l
            ∧ (∃ x ∈ l, x.1 = n) := by
            intro b n h
            cases h
            exact ⟨r, hr, l, hl, x, hx, rfl⟩
          split
          · split
            · exact q1pure hs
            · exact q1pure new
          · exact q1pure new
      split <;> exact rest_ok () _ _
    split <;> exact last_ok () _ _

end ProjModel.Q1Official
