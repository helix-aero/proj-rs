import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s07

/-! # `iso19111::factory`: what is known of a grid -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1Grids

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

/-- A grid is said to be in the registry exactly when a row answers for its name. Then the package and the two flags are those of the row, and it is
never missing with a file name: a grid that is not available has none, and the resource of its name could not be opened. Outside of the registry
it is available exactly when the resource of its name opens. -/
theorem q1_look_for_grid_uncached (r : Unit → DatabaseContext.grid_lookup.Cycle α) (db : DatabaseContext α) (name : String) (known : GridAvailabilityUse) (endpoint : String) :
    ∀ l, DatabaseContext.look_for_grid_uncached.once r db name known endpoint = .ok l → ∃ sql rows, db.query sql #[name, name] = .ok rows
      ∧ (rows[0]? = none → l.in_database = false ∧ l.info.package_name = "" ∧ (l.info.available = true ↔ ∃ p, (r ()).iso19111_factory_DatabaseContext_open_resource_file db name = some p))
      ∧ ∀ row, rows[0]? = some row → l.in_database = true ∧ l.info.package_name = (Rs.idx row 0).text ∧ l.info.open_license = license_flag (Rs.idx row 3) (Rs.idx row 4)
          ∧ l.info.direct_download = license_flag (Rs.idx row 5) (Rs.idx row 6)
          ∧ (l.info.available = false → l.info.full_name = "" ∧ (r ()).iso19111_factory_DatabaseContext_open_resource_file db name = none) := by
  show Q1Ok _ _
  unfold DatabaseContext.look_for_grid_uncached.once
  extract_lets -underBinder known'
  refine q1bind fun rows hq => ?_
  extract_lets -underBinder rows0
  cases hr : Rs.getO rows0 0 with
  | none =>
    have hr : rows[0]? = none := hr
    dsimp only
    refine q1ite (fun _ => q1pure ⟨_, rows, hq, fun _ => ⟨rfl, rfl, ?_⟩, fun row h => by rw [hr] at h; cases h⟩) (fun _ => q1pure ⟨_, rows, hq, fun _ => ⟨rfl, rfl, ?_⟩, fun row h => by rw [hr] at h; cases h⟩)
      <;> exact Option.isSome_iff_exists
  | some row =>
    have hr : rows[0]? = some row := hr
    obtain ⟨W, eW⟩ : ∃ W : GridLookup → Prop, W = fun l => ∃ sql rows, db.query sql #[name, name] = .ok rows
      ∧ (rows[0]? = none → l.in_database = false ∧ l.info.package_name = "" ∧ (l.info.available = true ↔ ∃ p, (r ()).iso19111_factory_DatabaseContext_open_resource_file db name = some p))
      ∧ ∀ row, rows[0]? = some row → l.in_database = true ∧ l.info.package_name = (Rs.idx row 0).text ∧ l.info.open_license = license_flag (Rs.idx row 3) (Rs.idx row 4)
          ∧ l.info.direct_download = license_flag (Rs.idx row 5) (Rs.idx row 6)
          ∧ (l.info.available = false → l.info.full_name = "" ∧ (r ()).iso19111_factory_DatabaseContext_open_resource_file db name = none) := ⟨_, rfl⟩
    refine q1weaken (P := W) ?_ (fun t h => by rw [eW] at h; exact h)
    dsimp -zeta only
    extract_lets -underBinder package url license direct grid old full0 available0 a
    have fin : ∀ full url available, (available = false → full = "" ∧ (r ()).iso19111_factory_DatabaseContext_open_resource_file db name = none) →
        Q1Ok W (pure { in_database := true, info := { full_name := full, package_name := package, url := url, direct_download := direct, open_license := license, available := available } } : Except FactoryError _) := by
      intro full url available h
      refine q1pure ?_
      rw [eW]
      refine ⟨_, rows, hq, (fun h => by rw [hr] at h; cases h), ?_⟩
      intro row' e
      rw [hr] at e; cases e
      exact ⟨rfl, rfl, rfl, rfl, h⟩
    clear eW
    have a_ok : ∀ u full available, (available = false → full = "") → Q1Ok W (a u full available) := by
      intro u full available h
      dsimp -zeta only [a]
      extract_lets -underBinder seen b
      have b_ok : ∀ u full available, (available = false → full = "") → Q1Ok W (b u full available) := by
        intro u full available h
        dsimp -zeta only [b]
        extract_lets -underBinder c
        have c_ok : ∀ u url, Q1Ok W (c u url) := by
          intro u url
          dsimp only [c]
          refine q1ite (fun k => ?_) (fun k => fin _ _ _ (fun e => absurd e (by simpa using k)))
          cases ho : (r ()).iso19111_factory_DatabaseContext_open_resource_file db name with
          | some p => exact fin _ _ _ (fun e => by cases e)
          | none => exact fin _ _ _ (fun e => ⟨h e, ho⟩)
        clear_value c
        split
        · exact q1ite (fun _ => c_ok () _) (fun _ => c_ok () _)
        · exact c_ok () _
      clear_value b
      refine q1ite (fun _ => ?_) (fun _ => b_ok () _ _ h)
      split
      · exact b_ok () _ _ (fun e => by cases e)
      · exact b_ok () _ _ (fun e => by cases e)
    clear_value a
    refine q1ite (fun _ => ?_) (fun _ => a_ok () _ _ (fun _ => rfl))
    split
    · exact a_ok () _ _ (fun e => by cases e)
    · exact a_ok () _ _ (fun _ => rfl)

/-- The null grid is always there, free, whatever the database and the network; the information on a grid is given only when it is in the
registry, and it is what the search found. -/
theorem q1_grid_info (db : DatabaseContext α) (name : String) (known : GridAvailabilityUse) :
    (∃ l, db.grid_lookup "null" known = .ok l ∧ l.in_database = true ∧ l.info.available = true ∧ l.info.open_license = true)
      ∧ (∀ i, db.look_for_grid_info name known = .ok (some i) ↔ ∃ l, db.grid_lookup name known = .ok l ∧ l.in_database = true ∧ l.info = i)
      ∧ (∀ i, db.grid_info name = .ok (some i) → ∃ l, db.grid_lookup name .UseForSorting = .ok l ∧ l.in_database = true ∧ l.info = i) := by
  have look : ∀ known i, db.look_for_grid_info name known = .ok (some i) ↔ ∃ l, db.grid_lookup name known = .ok l ∧ l.in_database = true ∧ l.info = i := by
    intro known i
    unfold DatabaseContext.look_for_grid_info
    cases h : db.grid_lookup name known with
    | error e =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h, _⟩; cases h
    | ok l =>
      show (Except.ok (if l.in_database = true then some l.info else none) : Except FactoryError _) = _ ↔ _
      constructor
      · intro h
        have h := Except.ok.inj h
        split at h
        · rename_i k; cases h; exact ⟨l, rfl, k, rfl⟩
        · cases h
      · rintro ⟨l', h, k, rfl⟩
        cases h; rw [ite_eq_left k]
  exact ⟨⟨_, rfl, rfl, rfl, rfl⟩, look known, fun i h => (look _ i).mp h⟩

end ProjModel.Q1Grids
