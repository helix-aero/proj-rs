import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.search_cache.s02
import ProjModel.Gen.iso19111.shared.s02
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.json.s04

/-! # What a search keeps of the database, the sharing of a CRS, and a conversion with a positive scale -/

namespace ProjModel.U7Cache

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.search_cache

variable {α : Type} [Num α]

/-! ### Maps -/

theorem u7_get_map {κ β : Type} [BEq κ] [LawfulBEq κ] (k k' : κ) (v : β) (l : List (κ × β)) :
    ((l.map fun e => if (e.1 == k) = true then (e.1, v) else e).find? (·.1 == k')).map (·.2) =
      (l.find? (·.1 == k')).map (fun e => if (e.1 == k) = true then v else e.2) := by
  rw [List.find?_map]
  have : ((fun x : κ × β => x.1 == k') ∘ fun e => if (e.1 == k) = true then (e.1, v) else e) = fun x => x.1 == k' := by
    funext e; dsimp only [Function.comp]; split <;> rfl
  rw [this, Option.map_map]
  congr 1
  funext e; dsimp only [Function.comp]; split <;> rfl

theorem u7_get_put {κ β : Type} [BEq κ] [LawfulBEq κ] [DecidableEq κ] (m : Array (κ × β)) (k k' : κ) (v : β) :
    Rs.mapGet (Rs.mapPut none m k v) k' = if k' = k then some v else Rs.mapGet m k' := by
  obtain ⟨m⟩ := m
  unfold Rs.mapGet Rs.mapPut Rs.mapHas
  by_cases h : (List.toArray m).any (fun e => e.1 == k) = true
  · rw [ite_eq_left h]
    simp only [List.any_toArray] at h
    simp only [List.map_toArray, List.find?_toArray]
    rw [u7_get_map]
    have at_k : ∀ e, m.find? (·.1 == k') = some e → e.1 = k' := fun e he => by simpa using List.find?_some he
    by_cases b : k' = k
    · subst b
      rw [ite_eq_left rfl]
      cases e : m.find? (·.1 == k') with
      | none =>
        obtain ⟨x, hx, hk⟩ := List.any_eq_true.1 h
        exact absurd hk (List.find?_eq_none.1 e x hx)
      | some x => simp [at_k x e]
    · rw [ite_eq_right b]
      cases e : m.find? (·.1 == k') with
      | none => rfl
      | some x => simp [at_k x e, b]
  · rw [ite_eq_right h]
    simp only [List.any_toArray] at h
    simp only [List.push_toArray, List.find?_toArray, List.find?_append]
    by_cases b : k' = k
    · subst b
      have : m.find? (fun e => e.1 == k') = none := by
        rw [List.find?_eq_none]
        intro e he hk
        exact h (List.any_eq_true.2 ⟨e, he, hk⟩)
      simp [this]
    · have c : ¬ k = k' := fun h => b h.symm
      cases m.find? (fun e => e.1 == k') <;> simp [b, c]

/-! ### The cache of a search -/

/-- A CRS is kept exactly when the ticket is open and no write came since it was taken: it is then the last one of the list, the oldest one leaves a list
of 64, and nothing else of the cache changes. A list of 64 at most stays so, and a cache in use that had no CRS for the key gives this one for it. -/
theorem u7_store_crs (c : SearchCache α) (t : Ticket) (k : String × String) (x : Crs α) :
    c.store_crs_written t k x = (if t.f0 = some c.generation then
      { c with state := { c.state with crs := (if 64 ≤ c.state.crs.size then c.state.crs.eraseIdxIfInBounds 0 else c.state.crs).push (k, x) } }
      else c) ∧
    (c.state.crs.size ≤ 64 → (c.store_crs_written t k x).state.crs.size ≤ 64) ∧
    (t.f0 = some c.generation → 0 < c.searching → (∀ e ∈ c.state.crs, e.1 ≠ k) → (c.store_crs_written t k x).crs k = some x) := by
  have key : c.store_crs_written t k x = (if t.f0 = some c.generation then
      { c with state := { c.state with crs := (if 64 ≤ c.state.crs.size then c.state.crs.eraseIdxIfInBounds 0 else c.state.crs).push (k, x) } }
      else c) := by
    unfold SearchCache.store_crs_written
    simp only [Id.run, pure, SearchCache.state', Except.toOption, Option.getD, CRS_CAPACITY]
    cases h : t.f0 with
    | none => simp
    | some g =>
      by_cases e : c.generation = g
      · subst e
        by_cases s : 64 ≤ c.state.crs.size
        · have s' : Int.ofNat c.state.crs.size ≥ 64 := by simpa using s
          simp only [s, s', ↓reduceIte, not_true_eq_false, ne_eq]
          rfl
        · have s' : ¬ Int.ofNat c.state.crs.size ≥ 64 := by simpa using s
          simp only [s, s', ↓reduceIte, not_true_eq_false, ne_eq]
      · have e' : ¬ g = c.generation := fun h => e h.symm
        simp [e, e']
  refine ⟨key, ?_, ?_⟩
  · intro h
    rw [key]
    split
    · split
      · dsimp only
        rw [Array.size_push]
        unfold Array.eraseIdxIfInBounds
        split
        · rw [Array.size_eraseIdx]; omega
        · omega
      · dsimp only
        rw [Array.size_push]; omega
    · exact h
  · intro h1 h2 h3
    rw [key, ite_eq_left h1]
    have none_of : ∀ l : Array ((String × String) × Crs α), (∀ e ∈ l, e.1 ≠ k) → l.find? (fun e => decide (e.1 = k)) = none := by
      intro l hl
      rw [Array.find?_eq_none]
      intro e he
      simpa using hl e he
    have here : ∀ l : Array ((String × String) × Crs α), (∀ e ∈ l, e.1 ≠ k) →
        ((l.push (k, x)).find? (fun e => decide (e.1 = k))).map (·.2) = some x := by
      intro l hl
      rw [Array.find?_push, none_of l hl]
      simp
    have kept : ∀ e ∈ (if 64 ≤ c.state.crs.size then c.state.crs.eraseIdxIfInBounds 0 else c.state.crs), e.1 ≠ k := by
      intro e he
      split at he
      · unfold Array.eraseIdxIfInBounds at he
        split at he
        · exact h3 e (Array.mem_of_mem_eraseIdx he)
        · exact h3 e he
      · exact h3 e he
    have := here _ kept
    have on : ¬ ¬ SearchCache.active (α := α)
        { c with state := { c.state with crs := (if 64 ≤ c.state.crs.size then c.state.crs.eraseIdxIfInBounds 0 else c.state.crs).push (k, x) } } = true := by
      simp [SearchCache.active, OFF, Id.run, pure, h2]
    unfold SearchCache.crs
    simp only [Id.run, pure, ite_eq_right on]
    simp only [SearchCache.state', Except.toOption, Option.getD]
    exact (ite_self _).trans this

/-- Rows are kept exactly when the ticket is open, no write came since it was taken, there are 64 of them at most and their size with the parameters
fits in what is left of 512 KiB: they are then the rows of this text and these parameters, those of every other text or parameters stay, and the size
of the text is counted once, the first time. Otherwise nothing changes. -/
theorem u7_store_rows (c : SearchCache α) (t : Ticket) (sql : String) (params : Array String) (rows : Array (Array (factory.Cell α))) :
    let size := size_of_rows rows + Rs.sumI (params.map fun x => Rs.slen x)
    let d := c.store_rows_written t sql params rows
    (¬ (t.f0 = some c.generation ∧ rows.size ≤ 64 ∧ c.state.row_bytes + size ≤ 524288) → d = c) ∧
    (t.f0 = some c.generation ∧ rows.size ≤ 64 ∧ c.state.row_bytes + size ≤ 524288 →
      d.searching = c.searching ∧ d.generation = c.generation ∧ d.hits = c.hits ∧ d.state.crs = c.state.crs ∧
      d.state.row_bytes = c.state.row_bytes + size + (if (Rs.mapGet c.state.rows sql).isSome = true then 0 else Rs.slen sql) ∧
      ∀ s p, (Rs.mapGet d.state.rows s).bind (fun m => Rs.mapGet m p) =
        if s = sql ∧ p = params then some rows else (Rs.mapGet c.state.rows s).bind (fun m => Rs.mapGet m p)) := by
  intro size d
  have b : ROW_BUDGET (α := α) = 524288 := rfl
  constructor
  · intro h
    show c.store_rows_written t sql params rows = c
    unfold SearchCache.store_rows_written
    simp only [Id.run, pure, SearchCache.state', Except.toOption, Option.getD, MAX_ROWS, b]
    cases h1 : t.f0 with
    | none => rfl
    | some g =>
      dsimp only
      split
      · rfl
      next h2 =>
      split
      · rfl
      next h3 =>
      exfalso
      apply h
      simp only [not_or, ne_eq, not_not, not_lt, gt_iff_lt] at h2 h3
      exact ⟨by rw [h1, h3.1], by simpa using h2, h3.2⟩
  · rintro ⟨h1, h2, h3⟩
    have e : d = { c with state := { c.state with
        row_bytes := c.state.row_bytes + size + (if (Rs.mapGet c.state.rows sql).isSome = true then 0 else Rs.slen sql),
        rows := Rs.mapPut none c.state.rows sql (Rs.mapPut none ((Rs.mapGet c.state.rows sql).getD #[]) params rows) } } := by
      show c.store_rows_written t sql params rows = _
      unfold SearchCache.store_rows_written
      simp only [Id.run, pure, SearchCache.state', Except.toOption, Option.getD, MAX_ROWS, b, h1]
      have a2 : ¬ Int.ofNat rows.size > 64 := by simpa using h2
      have a3 : ¬ (c.generation ≠ c.generation ∨ c.state.row_bytes + (size_of_rows rows + Rs.sumI (params.map fun x => Rs.slen x)) > 524288) := by
        rintro (k | k)
        · exact k rfl
        · exact absurd h3 (not_le.2 k)
      rw [ite_eq_right a2, ite_eq_right a3]
      cases Rs.mapGet c.state.rows sql with
      | none => rfl
      | some m => simp [size]
    rw [e]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro s p
    dsimp only
    rw [u7_get_put]
    by_cases hs : s = sql
    · subst hs
      rw [ite_eq_left rfl, Option.bind_some, u7_get_put]
      by_cases hp : p = params
      · simp [hp]
      · simp only [hp, and_false, ↓reduceIte]
        cases Rs.mapGet c.state.rows s <;> rfl
    · simp [hs]

/-! ### A conversion with the opposite scale -/

/-- The parameter with the opposite value when it is a scale, the same one otherwise. -/
def u7_opposite (p : Parameter α) : Parameter α :=
  match p.value with
  | .Measure m => if m.unit.kind = .Scale then { p with value := .Measure { m with value := -m.value } } else p
  | _ => p

theorem u7_loop_some {β σ : Type} (l : Array β) (f : β → σ → Option (ForInStep σ)) (g : β → σ → Id (ForInStep σ))
    (h : ∀ x s, f x s = some (g x s)) (a : σ) : forIn l a f = some (Id.run (forIn l a g)) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing a with
  | nil => rfl
  | cons c l ih =>
    rw [List.forIn_cons, List.forIn_cons, h]
    show (match g c a with | .done b => some b | .yield b => forIn l b f) = some (match g c a with | .done b => b | .yield b => Id.run (forIn l b g))
    cases g c a with
    | done b => rfl
    | yield b => exact ih b

/-- A conversion with a positive scale is given exactly for a transverse Mercator (9807) that is not inverted, whose scale (8805) is given and below zero
(or not a number), with a false easting (8806) and a false northing (8807) of 0. It is the same conversion with the value of every scale made opposite, and nothing else
changed. -/
theorem u7_with_positive_scale (c d : Conversion α) : c.with_positive_scale = some d ↔
    (∃ m, c.measure_of_code 8805 = some m ∧ ¬ m.si_value ≥ (0.0 : α)) ∧ c.inverted = false ∧ c.method.epsg_number = 9807 ∧
    Num.eq (c.numeric_si 8806) (0.0 : α) ∧ Num.eq (c.numeric_si 8807) (0.0 : α) ∧
    d = { c with parameters := c.parameters.map u7_opposite } := by
  have loop : ∀ f : ℤ → Conversion α → Id (ForInStep (Conversion α)),
      (∀ i s, f i s = match (Rs.idx s.parameters i).value with
        | .Measure m => if m.unit.kind = .Scale then
            pure (ForInStep.yield { s with parameters := Rs.setIdx s.parameters i { Rs.idx s.parameters i with value := .Measure { m with value := -m.value } } })
          else pure (ForInStep.yield s)
        | _ => pure (ForInStep.yield s)) →
      Id.run (forIn (Rs.rangeI 0 (Int.ofNat c.parameters.size)) c f) = { c with parameters := c.parameters.map u7_opposite } := by
    intro f hf
    refine LotC.range_inv 0 (Int.ofNat c.parameters.size) (Int.natCast_nonneg _) c f
      (fun i s => s = { c with parameters := s.parameters } ∧ s.parameters.size = c.parameters.size ∧
        ∀ j : ℕ, s.parameters[j]? = if (j : ℤ) < i then c.parameters[j]?.map u7_opposite else c.parameters[j]?)
      (fun s => s = { c with parameters := c.parameters.map u7_opposite }) ⟨by cases c; rfl, rfl, fun j => by rw [ite_eq_right (by omega)]⟩ ?_ ?_
    · rintro s ⟨h1, h2, h3⟩
      rw [h1]
      congr 1
      apply Array.ext_getElem?
      intro j
      rw [h3, Array.getElem?_map]
      by_cases k : (j : ℤ) < Int.ofNat c.parameters.size
      · rw [ite_eq_left k]
      · rw [ite_eq_right k, Array.getElem?_eq_none (by simpa using k)]; rfl
    · rintro i s i0 i1 ⟨h1, h2, h3⟩
      right
      have lt : i.toNat < c.parameters.size := by simp only [Int.ofNat_eq_natCast] at i1; omega
      have here : c.parameters[i.toNat]? = some (Rs.idx s.parameters i) := by
        have := h3 i.toNat
        rw [ite_eq_right (by omega)] at this
        rw [← this, LotC.idx_eq _ _ (by omega)]
        exact Array.getElem?_eq_getElem (by omega)
      have keep : u7_opposite (Rs.idx s.parameters i) = Rs.idx s.parameters i →
          ∀ j : ℕ, s.parameters[j]? = if (j : ℤ) < i + 1 then c.parameters[j]?.map u7_opposite else c.parameters[j]? := by
        intro same j
        rw [h3]
        by_cases k : j = i.toNat
        · subst k
          rw [ite_eq_right (by omega), ite_eq_left (by omega), here, Option.map_some, same]
        · by_cases k' : (j : ℤ) < i
          · rw [ite_eq_left k', ite_eq_left (by omega)]
          · rw [ite_eq_right k', ite_eq_right (by omega)]
      rw [hf]
      split
      · next m hm =>
        by_cases hs : m.unit.kind = .Scale
        · rw [ite_eq_left hs]
          refine ⟨_, rfl, ?_, by simp [h2], ?_⟩
          · rw [h1]
          · intro j
            unfold Rs.setIdx
            rw [Array.getElem?_setIfInBounds]
            by_cases k : i.toNat = j
            · subst k
              rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left (by omega), here, Option.map_some]
              unfold u7_opposite
              rw [hm]
              dsimp only
              rw [ite_eq_left hs]
            · rw [ite_eq_right k, h3]
              by_cases k' : (j : ℤ) < i
              · rw [ite_eq_left k', ite_eq_left (by omega)]
              · rw [ite_eq_right k', ite_eq_right (by omega)]
        · rw [ite_eq_right hs]
          exact ⟨_, rfl, h1, h2, keep (by unfold u7_opposite; rw [hm]; exact ite_eq_right hs)⟩
      · next hm =>
        refine ⟨_, rfl, h1, h2, keep ?_⟩
        unfold u7_opposite
        split
        · next m e => exact absurd e (hm m)
        · rfl
  unfold Conversion.with_positive_scale
  cases h : c.measure_of_code 8805 with
  | none => simp
  | some m =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [u7_loop_some _ _ (fun i s => match (Rs.idx s.parameters i).value with
        | .Measure m => if m.unit.kind = .Scale then
            pure (ForInStep.yield { s with parameters := Rs.setIdx s.parameters i { Rs.idx s.parameters i with value := .Measure { m with value := -m.value } } })
          else pure (ForInStep.yield s)
        | _ => pure (ForInStep.yield s)) (by
          intro i s
          dsimp only
          cases (Rs.idx s.parameters i).value with
          | Measure m => by_cases hs : m.unit.kind = .Scale <;> simp only [hs, ↓reduceIte] <;> rfl
          | _ => rfl), loop _ (fun _ _ => rfl), Option.bind_some]
    split
    · next k =>
      refine ⟨fun h => (nomatch h), ?_⟩
      rintro ⟨⟨m', hm, h0⟩, h1, h2, h3, h4, -⟩
      cases hm
      rcases k with ((((k | k) | k) | k) | k)
      · rw [h1] at k; cases k
      · exact absurd h2 k
      · exact absurd k h0
      · exact absurd h3 k
      · exact absurd h4 k
    · next k =>
      simp only [not_or, ne_eq, not_not, Bool.not_eq_true] at k
      obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := k
      constructor
      · intro h; cases h; exact ⟨⟨m, rfl, k3⟩, k1, k2, k4, k5, rfl⟩
      · rintro ⟨-, -, -, -, -, rfl⟩; rfl

/-! ### Sharing, the connection that is flushed, names -/

/-- By definition: a CRS that is shared is the same CRS, whether it comes as a value, as a shared pointer or by reference; the scope that ends is
given back. Which pointers are the same is not in the model, nor is the list of the thread that the scope shortens. -/
theorem u7_share (c : Crs α) (s : shared.Scope) :
    shared.ArcCrs_share c = c ∧ shared.ref_ArcCrs_share c = c ∧ shared.ref_Crs_share c = c ∧ s.drop (α := α) = s := ⟨rfl, rfl, rfl, rfl⟩

/-- The compiled statements that are dropped are those of the connection the context owns, or, only when it owns none, of the shared one; with
neither, nothing is dropped. -/
theorem u7_flush_statements (db : factory.DatabaseContext α) :
    db.flush_statements_written = db.conn.own.or db.conn.shared ∧
    (db.flush_statements_written = none ↔ db.conn.own = none ∧ db.conn.shared = none) := by
  obtain ⟨⟨own, shared, search⟩, a, i⟩ := db
  cases own <;> cases shared <;> simp [factory.DatabaseContext.flush_statements_written, Except.toOption]

/-- The name of an object of a database is that of what it holds, empty for an area of use and for a unit; the reader of names takes the same one. -/
theorem u7_object_name (o : factory.AuthorityObject α) :
    o.name = (match o with
      | .Extent _ | .Unit _ => ""
      | .PrimeMeridian x => x.identified.name
      | .Ellipsoid x => x.identified.name
      | .Datum (.Geodetic x) => x.identified.name
      | .Datum (.Vertical x) => x.identified.name
      | .Datum (.Engineering x) => x.identified.name
      | .DatumEnsemble x => x.identified.name
      | .Crs x => x.name
      | .Operation x => x.name) ∧
    json.authority_object_name o = o.name := by
  rcases o with _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;> exact ⟨rfl, rfl⟩

end ProjModel.U7Cache
