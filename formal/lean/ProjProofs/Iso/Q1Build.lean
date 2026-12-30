import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: opening the database, its coordinate systems, and the ends of a chain -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1Build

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

variable {α : Type} [Num α]

/-- What the kind written in the registry says of a coordinate system with these axes. -/
def Q1Shape (kind : String) (axes : Array (Axis α)) : CoordinateSystem α → Prop
  | .Ellipsoidal c => kind = "ellipsoidal" ∧ c.axes = axes ∧ (axes.size = 2 ∨ axes.size = 3)
  | .Cartesian c => kind = "Cartesian" ∧ c.axes = axes ∧ (axes.size = 2 ∨ axes.size = 3)
  | .Spherical c => kind = "spherical" ∧ c.axes = axes ∧ (axes.size = 2 ∨ axes.size = 3)
  | .Vertical c => kind = "vertical" ∧ axes = #[c.axis]
  | .Ordinal c => kind = "ordinal" ∧ c.axes = axes
  | _ => False

/-- A coordinate system of the registry is of the kind its rows write, with as many axes as this kind allows, one for each row, in order, with
its name and its abbreviation: another kind, or another number of axes, is an error. -/
theorem q1_create_coordinate_system (f : AuthorityFactory α) (code : String) :
    ∀ s, f.create_coordinate_system code = .ok s → ∃ sql rows axes, f.db.query sql #[f.authority, code] = .ok rows ∧ rows ≠ #[]
      ∧ List.Forall₂ (fun (r : Array (Cell α)) (a : Axis α) => a.name = (Rs.idx r 0).text ∧ a.abbreviation = (Rs.idx r 1).text
          ∧ ((Rs.idx r 3).empty = true → (Rs.idx (Rs.idx rows 0) 5).text = "ordinal")) rows.toList axes.toList
      ∧ Q1Shape (Rs.idx (Rs.idx rows 0) 5).text axes s := by
  show Q1Ok _ _
  unfold AuthorityFactory.create_coordinate_system
  refine q1bind fun rows hq => ?_
  extract_lets -underBinder rows' last
  have last_ok : ∀ u, rows ≠ #[] → Q1Ok (fun s => ∃ sql rows axes, f.db.query sql #[f.authority, code] = .ok rows ∧ rows ≠ #[]
      ∧ List.Forall₂ (fun (r : Array (Cell α)) (a : Axis α) => a.name = (Rs.idx r 0).text ∧ a.abbreviation = (Rs.idx r 1).text
          ∧ ((Rs.idx r 3).empty = true → (Rs.idx (Rs.idx rows 0) 5).text = "ordinal")) rows.toList axes.toList
      ∧ Q1Shape (Rs.idx (Rs.idx rows 0) 5).text axes s) (last u) := by
    intro u ne
    dsimp -zeta only [last]
    extract_lets -underBinder kind start
    refine q1bind fun axes ha => ?_
    have made : List.Forall₂ (fun (r : Array (Cell α)) (a : Axis α) => a.name = (Rs.idx r 0).text ∧ a.abbreviation = (Rs.idx r 1).text
          ∧ ((Rs.idx r 3).empty = true → kind = "ordinal")) rows.toList axes.toList := by
      refine LotC.array_inv_e rows _ axes _ (fun k (s : Array (Axis α)) => List.Forall₂ (fun (r : Array (Cell α)) (a : Axis α) => a.name = (Rs.idx r 0).text ∧ a.abbreviation = (Rs.idx r 1).text
          ∧ ((Rs.idx r 3).empty = true → kind = "ordinal")) (rows.toList.take k) s.toList) _ List.Forall₂.nil (fun s h => by rwa [List.take_of_length_le (by simp)] at h) ?_ ha
      intro i hi s t hs ht
      rw [List.take_succ_eq_append_getElem (by simpa using hi)]
      revert ht
      revert t
      show Q1Ok _ _
      refine q1weaken (P := fun t => ∃ a : Axis α, t = .yield (s.push a) ∧ a.name = (Rs.idx rows[i] 0).text ∧ a.abbreviation = (Rs.idx rows[i] 1).text
          ∧ ((Rs.idx rows[i] 3).empty = true → kind = "ordinal")) ?_ ?_
      rotate_left
      · rintro _ ⟨a, rfl, a1, a2, a3⟩
        show List.Forall₂ _ _ (s.push a).toList
        rw [Array.toList_push]
        exact List.rel_append hs (List.Forall₂.cons (by simpa using ⟨a1, a2, a3⟩) List.Forall₂.nil)
      dsimp only
      refine q1ite (fun _ => q1bind fun _ h => by cases h) (fun k => ?_)
      have k : (Rs.idx rows[i] 3).empty = true → kind = "ordinal" := by
        intro e; by_contra n; exact k ⟨e, n⟩
      refine q1ite (fun _ => q1bind fun p _ => ?_) (fun _ => q1bind fun u _ => q1bind fun p _ => ?_)
      all_goals
        obtain ⟨direction, meridian⟩ := p
        cases meridian with
        | some v => exact q1pure ⟨_, rfl, rfl, rfl, k⟩
        | none => exact q1pure ⟨_, rfl, rfl, rfl, k⟩
    refine q1weaken (P := fun s => Q1Shape kind axes s) ?_ (fun s h => ⟨_, rows, axes, hq, ne, made, h⟩)
    clear made ha
    clear_value kind
    have two : (Int.ofNat axes.size = 2 ∨ Int.ofNat axes.size = 3) → axes.size = 2 ∨ axes.size = 3 := by
      simp only [Int.ofNat_eq_natCast]; omega
    have one : Int.ofNat axes.size = 1 → axes = #[Rs.idx axes 0] := by
      intro h
      obtain ⟨a, rfl⟩ := Array.size_eq_one_iff.mp (by simpa using h)
      rfl
    dsimp only
    repeat' split
    all_goals first
      | exact q1throw
      | exact q1pure ⟨by first | rfl | assumption, rfl, two (by assumption)⟩
      | exact q1pure ⟨by first | rfl | assumption, one (by assumption)⟩
      | exact q1pure ⟨by first | rfl | assumption, rfl⟩
  exact q1ite (fun _ => q1bind fun _ h => by cases h) (fun k => last_ok () (by simpa using k))

/-- A database is opened only when its layout is the one expected, always as the main one and without a session of insertions; the one of the
whole program is shared, never owned at the same time. -/
theorem q1_open (d : DatabaseContext α) :
    (DatabaseContext.create = .ok d → d.attachment = .Direct ∧ d.insert_session = false ∧ ∃ c l, check_main_layout c "" "proj.db" = .ok l
        ∧ (d.conn.own = some c ∧ d.conn.shared = none ∨ d.conn.own = none ∧ d.conn.shared = some c))
      ∧ ∀ path vfs, DatabaseContext.open_with_vfs path vfs = .ok d → d.attachment = .Direct ∧ d.insert_session = false
        ∧ ∃ c l, check_main_layout c "" (path.getD "proj.db") = .ok l ∧ d.conn.own = some c ∧ d.conn.shared = none := by
  constructor
  · revert d
    show Q1Ok _ _
    unfold DatabaseContext.create
    refine q1bind fun s hs => ?_
    split
    · refine q1bind fun l hl => q1pure ⟨rfl, rfl, _, l, hl, Or.inr ⟨rfl, rfl⟩⟩
    · refine q1bind fun c hc => q1bind fun l hl => q1pure ⟨rfl, rfl, _, l, hl, Or.inl ⟨rfl, rfl⟩⟩
  · intro path vfs
    revert d
    show Q1Ok _ _
    unfold DatabaseContext.open_with_vfs
    cases path with
    | some p => exact q1bind fun c hc => q1bind fun l hl => q1pure ⟨rfl, rfl, _, l, hl, rfl, rfl⟩
    | none => exact q1bind fun c hc => q1bind fun l hl => q1pure ⟨rfl, rfl, _, l, hl, rfl, rfl⟩

/-- A writer never holds the connection that the whole program shares: it holds the own one of the context, or else a new one. -/
theorem q1_lock_for_write (db : DatabaseContext α) (a : Access α) (h : db.lock_for_write = .ok a) :
    ∃ c, a = .Own (some c) ∧ a.deref = c ∧ ∀ own, db.conn.own = some own → c = own := by
  revert a
  show Q1Ok _ _
  unfold DatabaseContext.lock_for_write
  dsimp only
  refine q1ite (fun k => q1bind fun c hc => q1pure ⟨c, rfl, rfl, fun own e => ?_⟩) (fun k => q1pure ?_)
  · rw [e] at k; cases k
  · cases e : db.conn.own with
    | none => rw [e] at k; exact absurd rfl k
    | some c => exact ⟨c, rfl, rfl, fun own h => by cases h; rfl⟩

/-- The methods of a Helmert transformation are read whole, one for each row, or not at all: a row that is not a text is an error. -/
theorem q1_towgs84_methods (db : DatabaseContext α) (params : Array α) (l : Array String) (h : db.towgs84_methods params = .ok l) :
    ∃ sql rows, (Gen.outside.embedded (α := α)).ask sql (params.map .Real) = .ok rows
      ∧ List.Forall₂ (fun (r : Gen.outside.Row α) s => r.get_text 0 = .ok s) rows.toList l.toList := by
  have seq : ∀ (t : List (Except Gen.outside.SqlError String)) (acc : Array String) (l : Array String),
      t.foldl (fun (acc : Except Gen.outside.SqlError (Array String)) x => do let acc ← acc; let x ← x; return acc.push x) (.ok acc) = .ok l → ∃ l', l.toList = acc.toList ++ l' ∧ List.Forall₂ (fun x s => x = .ok s) t l' := by
    intro t
    induction t with
    | nil => intro acc l h; cases h; exact ⟨[], by simp, .nil⟩
    | cons a t ih =>
      intro acc l h
      cases a with
      | error e =>
        exfalso
        have : ∀ t : List (Except Gen.outside.SqlError String), t.foldl (fun acc x => do let acc ← acc; let x ← x; return acc.push x) (.error e : Except _ (Array String)) = .error e := by
          intro t; induction t with
          | nil => rfl
          | cons a t ih => exact ih
        have h' := (this t).symm.trans h
        cases h'
      | ok s =>
        obtain ⟨l', e, r⟩ := ih (acc.push s) l h
        exact ⟨s :: l', by rw [e]; simp, .cons rfl r⟩
  unfold DatabaseContext.towgs84_methods at h
  obtain ⟨st, h0, h⟩ := LotC.bind_eq_ok h
  cases q1map_error h0
  obtain ⟨rows, h1, h⟩ := LotC.bind_eq_ok h
  obtain ⟨raw, h2, h1⟩ := LotC.bind_eq_ok (q1map_error h1)
  cases h1
  have h := q1map_error h
  unfold Rs.sequence at h
  rw [← Array.foldl_toList] at h
  obtain ⟨l', e, r⟩ := seq _ #[] l h
  refine ⟨_, raw, h2, ?_⟩
  rw [e, List.nil_append]
  rw [Array.toList_map, List.forall₂_map_left_iff] at r
  exact r

/-- Setting the two ends of a chain changes its first and its last operation only: their number stays, and those in between are not touched. -/
theorem q1_pivot_endpoints (steps : Array (CoordinateOperation α)) (source target : Crs α) :
    (pivot_endpoints steps source target).size = steps.size
      ∧ ∀ i : ℕ, 0 < i → i + 1 < steps.size → (pivot_endpoints steps source target)[i]? = steps[i]? := by
  let G : Array (CoordinateOperation α) → Prop := fun l => l.size = steps.size ∧ ∀ i : ℕ, 0 < i → i + 1 < steps.size → l[i]? = steps[i]?
  show G _
  unfold pivot_endpoints
  extract_lets -underBinder s0 zero last
  have last_ok : ∀ u l, G l → G (Id.run (last u l)) := by
    intro u l hl
    dsimp only [last]
    split
    · rename_i k
      split
      · refine ⟨by simp [Rs.setIdx, hl.1], fun i h0 h1 => ?_⟩
        rw [← hl.2 i h0 h1]
        have : (Int.ofNat l.size - 1).toNat ≠ i := by
          have := hl.1
          simp only [Int.ofNat_eq_natCast]; omega
        show (Rs.setIdx _ (Int.ofNat l.size - 1) _)[i]? = _
        unfold Rs.setIdx
        rw [Array.getElem?_setIfInBounds, ite_eq_right this]
      · exact hl
    · exact hl
  clear_value last
  have start : G steps := ⟨rfl, fun _ _ _ => rfl⟩
  split
  · split
    · refine last_ok () _ ⟨by simp [Rs.setIdx, s0], fun i h0 h1 => ?_⟩
      show (Rs.setIdx steps 0 _)[i]? = _
      unfold Rs.setIdx
      rw [Array.getElem?_setIfInBounds, ite_eq_right (by simp; omega)]
    · exact last_ok () _ start
  · exact last_ok () _ start

end ProjModel.Q1Build
