import ProjProofs.Iso.TxWktNode
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.wkt_import.s04

/-! # What an accepted WKT node gives: the area of use, the place of an axis, the seven parameters -/

set_option maxRecDepth 100000

namespace ProjModel.R3Domain

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

/-- `P` holds of the result, if there is one. -/
def Yes {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ g, x = .ok g → P g

section
variable {ε β γ : Type} {P : β → Prop}

private theorem r3_pure {x : β} (h : P x) : Yes (ε := ε) P (Pure.pure x) := by rintro _ ⟨⟩; exact h
private theorem r3_throw {e : ε} : Yes P (MonadExcept.throw e : Except ε β) := by rintro _ ⟨⟩
private theorem r3_throwBind {e : ε} {k : γ → Except ε β} : Yes P ((MonadExcept.throw e : Except ε γ) >>= k) := by rintro _ ⟨⟩
private theorem r3_bind {x : Except ε γ} {k : γ → Except ε β} (hk : ∀ r, x = .ok r → Yes P (k r)) : Yes P (x >>= k) := by
  intro g e
  cases x with
  | error e' => cases e
  | ok r => exact hk r rfl g e
private theorem r3_ite {p : Prop} [Decidable p] {x y : Except ε β} (hx : p → Yes P x) (hy : ¬p → Yes P y) :
    Yes P (if p then x else y) := by split <;> rename_i h <;> [exact hx h; exact hy h]
end

local macro "r3_go" : tactic => `(tactic| repeat' (first
  | with_reducible exact r3_throw
  | with_reducible exact r3_throwBind
  | (with_reducible apply r3_ite <;> intro _)
  | with_reducible apply r3_pure
  | (with_reducible apply r3_bind; intro _ _)
  | split))

private theorem r3_mapError {ε ε' β : Type} {x : Except ε β} {g : ε → ε'} {c : β} (h : Except.mapError g x = .ok c) : x = .ok c := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

/-- The area of use read from a node has its four bounds, the four numbers of BBOX in their order, with the south not above the north,
or no bound at all when there is no BBOX. The longitudes and the range of the latitudes are not looked at. -/
theorem r3_domain (p q : WktParser ℝ) (n : WktNode) (d : ObjectDomain ℝ) (h : p.build_domain n = .ok (some d, q)) :
    (n.child (α := ℝ) #["BBOX"] = none ∧ d.south = none ∧ d.west = none ∧ d.north = none ∧ d.east = none)
      ∨ ∃ b south west north east, n.child (α := ℝ) #["BBOX"] = some b ∧ b.children.size = 4
        ∧ as_f64 (Rs.idx b.children 0) = .ok south ∧ as_f64 (Rs.idx b.children 1) = .ok west
        ∧ as_f64 (Rs.idx b.children 2) = .ok north ∧ as_f64 (Rs.idx b.children 3) = .ok east
        ∧ d.south = some south ∧ d.west = some west ∧ d.north = some north ∧ d.east = some east ∧ south ≤ north := by
  revert h
  suffices g : Yes (fun r : Option (ObjectDomain ℝ) × WktParser ℝ => ∀ d, r.1 = some d →
    (n.child (α := ℝ) #["BBOX"] = none ∧ d.south = none ∧ d.west = none ∧ d.north = none ∧ d.east = none)
      ∨ ∃ b south west north east, n.child (α := ℝ) #["BBOX"] = some b ∧ b.children.size = 4
        ∧ as_f64 (Rs.idx b.children 0) = .ok south ∧ as_f64 (Rs.idx b.children 1) = .ok west
        ∧ as_f64 (Rs.idx b.children 2) = .ok north ∧ as_f64 (Rs.idx b.children 3) = .ok east
        ∧ d.south = some south ∧ d.west = some west ∧ d.north = some north ∧ d.east = some east ∧ south ≤ north)
      (p.build_domain n) from fun h => g _ h d rfl
  have absent : ∀ {x : Option WktNode}, (∀ a, x = some a → False) → x = none := by
    intro x h
    cases x with
    | none => rfl
    | some a => exact (h a rfl).elim
  have size : ∀ {e : WktNode}, ¬ Int.ofNat e.children.size ≠ 4 → e.children.size = 4 := by
    intro e h; rw [not_not] at h; exact Int.ofNat.inj h
  unfold WktParser.build_domain
  dsimp only
  r3_go
  all_goals (
    intro d hd
    cases hd <;> first
      | exact Or.inl ⟨absent (by with_reducible assumption), rfl, rfl, rfl, rfl⟩
      | exact Or.inr ⟨_, _, _, _, _, by with_reducible assumption, size (by with_reducible assumption), by with_reducible assumption,
          by with_reducible assumption, by with_reducible assumption, by with_reducible assumption, rfl, rfl, rfl, rfl,
          not_lt.1 (by with_reducible assumption)⟩)

/-- An axis accepted at the place `k` is written without ORDER or with ORDER[k], one number and nothing else. -/
theorem r3_axis_order (p q : WktParser ℝ) (n : WktNode) (u : Option (UnitOfMeasure ℝ)) (k : UnitKind) (f : AxisFrame) (order : ℤ)
    (a : Axis ℝ) (h : p.build_axis n u k f order = .ok (a, q)) :
    2 ≤ n.children.size ∧ ∀ o, n.child (α := ℝ) #["ORDER"] = some o →
      o.children.size = 1 ∧ Rs.parseInt 0 (2 ^ 64 - 1) (Rs.idx o.children 0).value = .ok order := by
  revert h
  suffices g : Yes (fun _ : Axis ℝ × WktParser ℝ => 2 ≤ n.children.size ∧ ∀ o, n.child (α := ℝ) #["ORDER"] = some o →
      o.children.size = 1 ∧ Rs.parseInt 0 (2 ^ 64 - 1) (Rs.idx o.children 0).value = .ok order) (p.build_axis n u k f order) from g _
  have const : ∀ {Q : Prop} {x : Except FactoryError (Axis ℝ × WktParser ℝ)}, Q → Yes (fun _ => Q) x := fun h _ _ => h
  have two : ¬ Int.ofNat n.children.size < 2 → 2 ≤ n.children.size := fun h => Int.ofNat_le.1 (not_lt.1 h)
  unfold WktParser.build_axis
  dsimp only
  with_reducible apply r3_ite <;> intro hs
  · with_reducible exact r3_throwBind
  · split
    · rename_i o ho
      with_reducible apply r3_ite <;> intro h1
      · with_reducible exact r3_throwBind
      · with_reducible apply r3_bind
        intro v hv
        with_reducible apply r3_ite <;> intro h2
        · with_reducible exact r3_throwBind
        · refine const ⟨two hs, fun o' ho' => ?_⟩
          rw [ho] at ho'
          cases ho'
          rw [not_not] at h1 h2
          exact ⟨Int.ofNat.inj h1, by rw [r3_mapError hv, h2]⟩
    · rename_i ho
      exact const ⟨two hs, fun o' ho' => absurd ho' (ho o')⟩

private theorem r3_numbers (g : FactoryError → FactoryError) (l : List WktNode) (s r : Array ℝ)
    (f : WktNode → Array ℝ → Except FactoryError (ForInStep (Array ℝ)))
    (hf : ∀ c s, f c s = (Except.mapError g (as_f64 (α := ℝ) c) >>= fun t => pure (.yield (s.push t))))
    (h : forIn l s f = .ok r) : ∃ ws : List ℝ, l.map (as_f64 (α := ℝ)) = ws.map .ok ∧ r = s ++ ws.toArray := by
  induction l generalizing s with
  | nil => cases h; exact ⟨[], rfl, by simp⟩
  | cons c l ih =>
    rw [List.forIn_cons, hf] at h
    cases e : as_f64 (α := ℝ) c with
    | error x => rw [e] at h; cases h
    | ok v =>
      rw [e] at h
      obtain ⟨ws, h1, h2⟩ := ih _ h
      exact ⟨v :: ws, by rw [List.map_cons, e, h1]; rfl, by rw [h2]; simp⟩

private theorem r3_zeros (f : ℕ → Array ℝ → Except FactoryError (ForInStep (Array ℝ)))
    (hf : ∀ i s, f i s = if ¬ Int.ofNat s.size < 7 then pure (.done s) else pure (.yield (s.push 0.0))) (m : ℕ) (s : Array ℝ)
    (hs : s.size + m = 7) (l : List ℕ) (hl : m < l.length) :
    forIn l s f = .ok (s ++ (List.replicate m (0.0 : ℝ)).toArray) := by
  induction m generalizing s l with
  | zero =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      rw [List.forIn_cons, hf, ite_eq_left (by simp; omega)]
      simp; rfl
  | succ m ih =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      rw [List.forIn_cons, hf, ite_eq_right (by simp; omega)]
      have := ih (s.push 0.0) (by simp; omega) l (by simpa using hl)
      change forIn l (s.push 0.0) f = _
      rw [this, List.replicate_succ]
      congr 1
      apply Array.toList_inj.1
      simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]

/-- Without a database, TOWGS84 accepted leaves in the reader its three or seven numbers, in their order, completed with zeros to seven. -/
theorem r3_towgs84 (p q : WktParser ℝ) (n t : WktNode) (hdb : p.db = none) (ht : n.child (α := ℝ) #["TOWGS84"] = some t)
    (h : p.read_towgs84 n = .ok q) :
    ∃ ws : List ℝ, t.children.toList.map (as_f64 (α := ℝ)) = ws.map .ok ∧ (ws.length = 3 ∨ ws.length = 7)
      ∧ q.towgs84.toList = ws ++ List.replicate (7 - ws.length) 0.0 := by
  revert h
  suffices g : Yes (fun q : WktParser ℝ => ∃ ws : List ℝ, t.children.toList.map (as_f64 (α := ℝ)) = ws.map .ok ∧ (ws.length = 3 ∨ ws.length = 7)
      ∧ q.towgs84.toList = ws ++ List.replicate (7 - ws.length) 0.0) (p.read_towgs84 n) from g _
  unfold WktParser.read_towgs84
  rw [ht]
  dsimp only
  rw [hdb]
  dsimp only
  with_reducible apply r3_ite <;> intro hs
  · with_reducible exact r3_throwBind
  · with_reducible apply r3_bind
    intro vs hv
    rw [← Array.forIn_toList] at hv
    obtain ⟨ws, h1, h2⟩ := r3_numbers _ _ _ _ _ (fun _ _ => rfl) hv
    rw [Array.empty_append] at h2
    subst h2
    have len : ws.length = 3 ∨ ws.length = 7 := by
      have := congrArg List.length h1
      simp only [List.length_map, Array.length_toList] at this
      simp at hs; omega
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    rw [r3_zeros _ (fun _ _ => rfl) (7 - ws.length) _ (by simp; omega) _ (by simp [Rs.loopFuel]; omega)]
    apply r3_bind
    intro r hr
    cases hr
    apply r3_pure
    exact ⟨ws, h1, len, by simp⟩

end ProjModel.R3Domain
