import ProjModel.Gen.iso19111.insert
import Mathlib.Tactic

/-! # Writing objects into the database: which known object is reused, and what is refused -/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Q3Insert

open ProjModel Gen.iso19111 Gen.iso19111.insert

variable {α : Type} [Num α]

private def Q3Ens {ε β : Type} (x : Except ε β) (P : β → Prop) : Prop := ∀ r, x = .ok r → P r

section ens
variable {ε β γ : Type}

private theorem q3e_bind {x : Except ε β} {k : β → Except ε γ} {P : β → Prop} {Q : γ → Prop} (h : Q3Ens x P)
    (hk : ∀ a, P a → Q3Ens (k a) Q) : Q3Ens (x >>= k) Q := by
  intro r e
  cases x with
  | error _ => cases e
  | ok a => exact hk a (h a rfl) r e

private theorem q3e_any {x : Except ε β} {k : β → Except ε γ} {Q : γ → Prop} (hk : ∀ a, Q3Ens (k a) Q) :
    Q3Ens (x >>= k) Q := q3e_bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => hk a

private theorem q3e_pure {a : β} {Q : β → Prop} (h : Q a) : Q3Ens (Pure.pure a : Except ε β) Q := by
  intro r e; cases e; exact h

private theorem q3e_throw {e : ε} {Q : β → Prop} : Q3Ens (throw e : Except ε β) Q := by
  intro r e; cases e

private theorem q3e_yield {I : β → Prop} {a : β} (h : I a) :
    Q3Ens (Pure.pure (ForInStep.yield a) : Except ε (ForInStep β)) fun r => I r.value := by
  intro r e; cases e; exact h

private theorem q3e_done {I : β → Prop} {a : β} (h : I a) :
    Q3Ens (Pure.pure (ForInStep.done a) : Except ε (ForInStep β)) fun r => I r.value := by
  intro r e; cases e; exact h

private theorem q3e_throw_bind {e : ε} {k : β → Except ε γ} {Q : γ → Prop} : Q3Ens ((throw e : Except ε β) >>= k) Q := by
  intro r e; cases e

private theorem q3e_ite {c : Prop} [Decidable c] {a b : Except ε β} {Q : β → Prop} (ha : c → Q3Ens a Q) (hb : ¬c → Q3Ens b Q) :
    Q3Ens (if c then a else b) Q := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

private theorem q3e_list {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  induction l generalizing s with
  | nil => exact q3e_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine q3e_bind (step i s h0) ?_
    rintro (b | b) hb
    · exact q3e_pure hb
    · exact ih b hb

private theorem q3e_array {ι σ : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  rw [← Array.forIn_toList]
  exact q3e_list l.toList f I s h0 step

private theorem q3e_range {σ : Type} (l : Std.Legacy.Range) (f : Nat → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact q3e_list _ f I s h0 step

private theorem q3e_mem {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i ∈ l, ∀ s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  induction l generalizing s with
  | nil => exact q3e_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine q3e_bind (step i List.mem_cons_self s h0) ?_
    rintro (b | b) hb
    · exact q3e_pure hb
    · exact ih b hb fun i hi => step i (List.mem_cons_of_mem _ hi)

/-- A loop that may leave early with an answer. -/
private theorem q3e_loop {ι ρ : Type} (l : Array ι) (f : ι → Option ρ × Unit → Except ε (ForInStep (Option ρ × Unit))) (P : ρ → Prop)
    (keep : ∀ i ∈ l, ∀ s : Option ρ × Unit, Q3Ens (f i s) fun r => ∀ x, r.value.1 = some x → P x) :
    Q3Ens (forIn l (none, ()) f) fun s => ∀ x, s.1 = some x → P x := by
  rw [← Array.forIn_toList]
  exact q3e_mem _ _ _ _ (by simp) fun i hi s _ => keep i (Array.mem_toList_iff.1 hi) s

private theorem q3e_true {x : Except ε β} {Q : β → Prop} (h : ∀ r, Q r) : Q3Ens x Q := fun r _ => h r

private theorem q3e_self {x : Except ε β} : Q3Ens x fun r => x = .ok r := fun _ h => h

end ens

local notation "Obj" => factory.AuthorityObject α
local notation "Db" => factory.DatabaseContext α

/-- The code `(a, c)` is, in the database, that of an object equivalent to `o`: read under this code, or found by the name of `o` in an
authority of the list. -/
def q3Known (db : Db) (names : Array String) (o : Obj) (a c : String) : Prop :=
  (∃ k, same_kind (factory.AuthorityFactory.create db a) o c = .ok k ∧ equivalent k o = true) ∨
  (∃ k id, equivalent k o = true ∧ id ∈ identifiers_of k ∧ a = model.Identifier.code_space' (α := α) id ∧ c = model.Identifier.code' (α := α) id ∧
    ∃ n ∈ names, ∃ l, (factory.AuthorityFactory.create db n).create_objects_from_name (factory.AuthorityObject.name o) #[object_type o]
      factory.NameMatch.Exact 0 = .ok l ∧ k ∈ l)

/-- An object is taken for one of the database only when they are equivalent. -/
theorem q3_existing (w : Writer α) (parent : String) (o : Obj) (a c : String) (h : w.existing parent o = .ok (some (a, c))) :
    q3Known w.db (w.authorities parent) o a c := by
  revert h
  suffices Q3Ens (w.existing parent o) fun r => ∀ p, r = some p → q3Known w.db (w.authorities parent) o p.1 p.2 from
    fun h => this _ h (a, c) rfl
  unfold Writer.existing
  dsimp only
  refine q3e_bind (q3e_loop _ _ (fun x => ∀ p, x = some p → q3Known w.db (w.authorities parent) o p.1 p.2) ?_) ?_
  · intro id _ s
    split
    · exact q3e_pure (by simp [ForInStep.value])
    split
    · next k hk =>
      split
      · next he =>
        refine q3e_pure ?_
        rintro _ ⟨⟩ _ ⟨⟩
        exact .inl ⟨k, hk, he⟩
      · exact q3e_pure (by simp [ForInStep.value])
    · exact q3e_pure (by simp [ForInStep.value])
  intro s hs
  split
  · next r hr => exact q3e_pure (hs _ hr)
  split
  · next m =>
    refine q3e_bind (q3e_loop _ _ (fun x => ∀ p, x = some p → q3Known w.db (w.authorities parent) (.PrimeMeridian m) p.1 p.2) ?_) ?_
    · intro n hn s
      refine q3e_any fun rows => ?_
      refine q3e_bind (q3e_loop _ _ (fun x => ∀ p, x = some p → q3Known w.db (w.authorities parent) (.PrimeMeridian m) p.1 p.2) ?_) ?_
      · intro row _ s
        split
        · next code _ =>
          split
          · next he =>
            refine q3e_pure ?_
            rintro _ ⟨⟩ _ ⟨⟩
            cases k : (factory.AuthorityFactory.create w.db n).create_prime_meridian code with
            | error e => rw [k] at he; cases he
            | ok v =>
              rw [k] at he
              refine .inl ⟨.PrimeMeridian v, ?_, he⟩
              unfold same_kind
              dsimp only
              rw [k]
              rfl
          · exact q3e_pure (by simp [ForInStep.value])
        · exact q3e_pure (by simp [ForInStep.value])
      · intro s hs
        split
        · next r hr => exact q3e_pure (by rintro _ ⟨⟩; exact hs _ hr)
        · exact q3e_pure (by simp [ForInStep.value])
    · intro s hs
      split
      · next r hr => exact q3e_pure (hs _ hr)
      · exact q3e_pure (by simp)
  · refine q3e_bind (q3e_loop _ _ (fun x => ∀ p, x = some p → q3Known w.db (w.authorities parent) o p.1 p.2) ?_) ?_
    · intro n hn s
      refine q3e_bind q3e_self fun l hl => ?_
      refine q3e_bind (q3e_loop _ _ (fun x => ∀ p, x = some p → q3Known w.db (w.authorities parent) o p.1 p.2) ?_) ?_
      · intro k hk s
        split
        · next id hid =>
          split
          · next he =>
            refine q3e_pure ?_
            rintro _ ⟨⟩ _ ⟨⟩
            exact .inr ⟨k, id, he, Array.mem_of_getElem? hid, rfl, rfl, n, hn, l, hl, hk⟩
          · exact q3e_pure (by simp [ForInStep.value])
        · exact q3e_pure (by simp [ForInStep.value])
      · intro s hs
        split
        · next r hr => exact q3e_pure (by rintro _ ⟨⟩; exact hs _ hr)
        · exact q3e_pure (by simp [ForInStep.value])
    · intro s hs
      split
      · next r hr => exact q3e_pure (hs _ hr)
      · exact q3e_pure (by simp)

/-- For every answer: a height axis upwards in metres is EPSG:6499 and nothing is written; or the code is that of a coordinate system of the
database with the same type, axes and units, and nothing is written; or it is a new code of the owner. -/
theorem q3_coordinate_system (w : Writer α) (cs : model.CoordinateSystem α) (t owner code : String) (a c : String) (v : Writer α)
    (h : w.coordinate_system cs t owner code = .ok ((a, c), v)) :
    (v = w ∧ a = "EPSG" ∧ c = "6499" ∧ cs.axes.size = 1) ∨
    (v = w ∧ ∃ k, (factory.AuthorityFactory.create w.db a).create_coordinate_system c = .ok k ∧ same_system k cs = true) ∨ a = owner := by
  revert h
  let K : String × String → Prop := fun p =>
    ∃ k, (factory.AuthorityFactory.create w.db p.1).create_coordinate_system p.2 = .ok k ∧ same_system k cs = true
  suffices Q3Ens (w.coordinate_system cs t owner code) fun r =>
      (r.2 = w ∧ r.1.1 = "EPSG" ∧ r.1.2 = "6499" ∧ cs.axes.size = 1) ∨ (r.2 = w ∧ K r.1) ∨ r.1.1 = owner from
    fun h => this _ h
  unfold Writer.coordinate_system
  dsimp only
  have loop : ∀ (rows : Array (Array String)) (f), (∀ row s, f row s =
      (if ¬2 ≤ row.size then pure (ForInStep.yield (none, s.2))
      else match (factory.AuthorityFactory.create w.db (Rs.idx row 0)).create_coordinate_system (Rs.idx row 1) with
        | .ok candidate =>
          if same_system candidate cs = true then
            if Rs.idx row 0 = "EPSG" ∧ (match Rs.idx row 1 with | "4400" | "6422" | "6423" => true | _ => false) = true then
              pure (ForInStep.done (some ((some (Rs.idx row 0, Rs.idx row 1)).getD default, w), some (Rs.idx row 0, Rs.idx row 1)))
            else pure (ForInStep.yield (none, some (Rs.idx row 0, Rs.idx row 1)))
          else pure (ForInStep.yield (none, s.2))
        | _ => pure (ForInStep.yield (none, s.2)) : Except model.FactoryError _)) →
      Q3Ens (forIn rows ((none, none) : Option ((String × String) × Writer α) × Option (String × String)) f) fun s =>
        (∀ r, s.1 = some r → r.2 = w ∧ K r.1) ∧ ∀ k, s.2 = some k → K k := by
    intro rows f hf
    refine q3e_array _ _ _ _ (by simp) ?_
    rintro row ⟨s1, s2⟩ ⟨h1, h2⟩
    rw [hf]
    split
    · exact q3e_pure ⟨by simp [ForInStep.value], h2⟩
    split
    · next k hk =>
      split
      · next he =>
        have good : K (Rs.idx row 0, Rs.idx row 1) := ⟨k, hk, he⟩
        refine q3e_ite (fun _ => q3e_pure ⟨?_, ?_⟩) (fun _ => q3e_pure ⟨by simp [ForInStep.value], ?_⟩)
        · intro r hr; cases hr; exact ⟨rfl, good⟩
        · intro r hr; cases hr; exact good
        · intro r hr; cases hr; exact good
      · exact q3e_pure ⟨by simp [ForInStep.value], h2⟩
    · exact q3e_pure ⟨by simp [ForInStep.value], h2⟩
  repeat' first
    | with_reducible exact q3e_throw
    | (with_reducible refine q3e_pure ?_; exact .inl ⟨rfl, rfl, rfl, by assumption⟩)
    | (with_reducible refine q3e_pure ?_; exact .inr (.inr rfl))
    | (with_reducible refine q3e_pure ?_; exact .inr (.inl (by rename_i hs _ _ hr; exact hs.1 _ hr)))
    | (with_reducible refine q3e_pure ?_; exact .inr (.inl ⟨rfl, by rename_i hs _ _ _ _ hr; exact hs.2 _ hr⟩))
    | with_reducible refine q3e_bind (loop _ _ fun _ _ => rfl) (fun _ _ => ?_)
    | with_reducible refine q3e_any (fun _ => ?_)
    | split

/-- An ensemble that is written has a member, unless the database has it already under this code: then nothing is written. -/
theorem q3_datum_ensemble (w v : Writer α) (e : model.DatumEnsemble α) (auth code : String) (h : w.datum_ensemble e auth code = .ok v) :
    (v = w ∧ w.existing auth (.DatumEnsemble e) = .ok (some (auth, code))) ∨ 0 < e.members'.size := by
  by_cases z : e.members'.size = 0
  · left
    revert h
    suffices Q3Ens (w.datum_ensemble e auth code) fun r => r = w ∧ w.existing auth (.DatumEnsemble e) = .ok (some (auth, code)) from fun h => this _ h
    obtain z := Array.eq_empty_of_size_eq_zero z
    unfold Writer.datum_ensemble
    dsimp only
    refine q3e_bind q3e_self fun x hx => ?_
    refine q3e_ite (fun e => q3e_pure ⟨rfl, by rw [hx, e]⟩) (fun _ => ?_)
    rw [z]
    refine q3e_bind (P := fun s => s.2 = #[]) (q3e_pure rfl) ?_
    rintro ⟨s, _⟩ rfl
    exact q3e_bind (P := fun _ => False) (fun _ h => by cases h) (fun _ h => h.elim)
  · right; omega

/-- A geodetic CRS that is written has a datum or an ensemble. -/
theorem q3_geodetic (w v : Writer α) (c : model.GeodeticCRS α) (auth code : String) (h : w.geodetic c auth code = .ok v) :
    c.datum_ensemble.isSome ∨ c.datum.isSome := by
  revert h
  unfold Writer.geodetic
  dsimp only
  split
  · next h => intro _; left; simp [h]
  split
  · next h => intro _; right; simp [h]
  · intro h; cases h

/-- A vertical CRS that is written has a datum or an ensemble. -/
theorem q3_vertical_crs (w v : Writer α) (c : model.VerticalCRS α) (auth code : String) (h : w.vertical_crs c auth code = .ok v) :
    c.datum_ensemble.isSome ∨ c.datum'.isSome := by
  revert h
  unfold Writer.vertical_crs
  dsimp only
  split
  · next h => intro _; left; simp [h]
  split
  · next h => intro _; right; simp [h]
  · intro h; cases h

/-- A compound CRS that is written has exactly two components. -/
theorem q3_compound_crs (w v : Writer α) (c : model.CompoundCRS α) (auth code : String) (h : w.compound_crs c auth code = .ok v) :
    c.components'.size = 2 := by
  revert h
  suffices Q3Ens (w.compound_crs c auth code) fun _ => c.components'.size = 2 from fun h => this _ h
  unfold Writer.compound_crs Writer.compound_crs.once
  dsimp only
  exact q3e_ite (fun _ => fun _ h => by cases h) (fun h => q3e_true fun _ => not_not.1 h)

/-- A parametric, temporal, engineering or derived CRS writes nothing: it is refused, or the database has it already. -/
theorem q3_crs (w v : Writer α) (c : model.Crs α) (auth code : String) (h : w.crs c auth code = .ok v) (hv : v ≠ w) :
    (∃ x, c = .Geographic x) ∨ (∃ x, c = .Geodetic x) ∨ (∃ x, c = .Projected x) ∨ (∃ x, c = .Vertical x) ∨ (∃ x, c = .Compound x) ∨
      ∃ x, c = .Bound x := by
  revert h
  suffices Q3Ens (w.crs c auth code) fun r => r = w ∨ (∃ x, c = .Geographic x) ∨ (∃ x, c = .Geodetic x) ∨ (∃ x, c = .Projected x) ∨
      (∃ x, c = .Vertical x) ∨ (∃ x, c = .Compound x) ∨ ∃ x, c = .Bound x from fun h => (this _ h).resolve_left hv
  unfold Writer.crs Writer.crs.once
  dsimp only
  refine q3e_bind (q3e_loop _ _ (fun r => r = w) ?_) ?_
  · intro n _ s
    refine q3e_bind (q3e_loop _ _ (fun r => r = w) ?_) ?_
    · intro x _ s
      refine q3e_ite (fun _ => q3e_pure (by simp [ForInStep.value])) fun _ => ?_
      refine q3e_ite (fun _ => q3e_pure ?_) (fun _ => q3e_pure (by simp [ForInStep.value]))
      rintro _ ⟨⟩; rfl
    · intro s hs
      split
      · next r hr => exact q3e_pure (by rintro _ ⟨⟩; exact hs _ hr)
      · exact q3e_pure (by simp [ForInStep.value])
  · intro s hs
    split
    · next r hr => exact q3e_pure (.inl (hs _ hr))
    · split <;> first | exact q3e_true (fun _ => by simp) | exact q3e_throw

/-- The statements given for an object are all those of a writer that starts from none, and an operation, a unit or a CRS part that is not in
this list has none: it is refused. -/
theorem q3_insert_statements (db : Db) (o : Obj) (auth code : String) (k : ComponentCodes) (allowed l : Array String)
    (h : insert_statements db o auth code k allowed = .ok l) :
    (∃ s w, InsertSession.start db = .ok s ∧ s.statements_for o auth code k allowed = .ok l ∧
      Writer.object { db := s.db, allowed := allowed, components := k, statements := #[] } o auth code = .ok w ∧ w.statements = l) ∧
    ((∃ x, o = .Ellipsoid x) ∨ (∃ x, o = .PrimeMeridian x) ∨ (∃ x, o = .Datum (.Geodetic x)) ∨ (∃ x, o = .Datum (.Vertical x)) ∨
      (∃ x, o = .DatumEnsemble x) ∨ ∃ x, o = .Crs x) := by
  unfold insert_statements at h
  cases hs : InsertSession.start db with
  | error e => rw [hs] at h; cases h
  | ok s =>
    rw [hs] at h
    replace h : s.statements_for o auth code k allowed = .ok l := h
    have g := h
    unfold InsertSession.statements_for at g
    cases hw : Writer.object { db := s.db, allowed := allowed, components := k, statements := #[] } o auth code with
    | error e => dsimp only at g; rw [hw] at g; cases g
    | ok w =>
      dsimp only at g
      rw [hw] at g
      cases g
      refine ⟨⟨s, w, rfl, h, hw, rfl⟩, ?_⟩
      unfold Writer.object at hw
      dsimp only at hw
      split at hw <;> first | simp; done | cases hw

/-- The condition on `n` authorities has `n` places for a value. -/
theorem q3_in_list (n : Int) : (in_list (α := α) n).toList.count '?' = n.toNat := by
  have key : ∀ k : ℕ, (String.intercalate "," (List.replicate k "?")).toList.count '?' = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      cases k with
      | zero => rfl
      | succ k =>
        rw [List.replicate_succ, List.replicate_succ, String.intercalate_cons_cons]
        rw [← List.replicate_succ]
        simp only [String.toList_append, List.count_append, ih]
        rw [show ("?" : String).toList.count '?' = 1 from rfl, show ("," : String).toList.count '?' = 0 from rfl]
        omega
  unfold in_list Rs.join
  simp only [String.toList_append, List.count_append, Array.toList_replicate, key]
  rw [show ("auth_name IN (" : String).toList.count '?' = 0 from by decide, show (")" : String).toList.count '?' = 0 from rfl]
  omega

end ProjModel.Q3Insert
