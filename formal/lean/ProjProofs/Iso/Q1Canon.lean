import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: the name a search compares, and the tables it looks in -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1Canon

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

private theorem q1fuel {σ : Type} {P Q : σ → Prop} (n : ℕ) (init : σ) (f : ℕ → σ → Id (ForInStep σ)) (h0 : P init) (hPQ : ∀ s, P s → Q s)
    (step : ∀ i s, P s → (∃ s', f i s = .done s' ∧ Q s') ∨ (∃ s', f i s = .yield s' ∧ P s')) : Q (Id.run (forIn [0:n] init f)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact LotC.list_inv _ init f (fun _ => P) Q h0 hPQ (fun i _ s hs => step _ s hs)

private theorem q1lower (c : Char) : Rs.lowerC (Rs.lowerC c) = Rs.lowerC c := by
  by_cases h : Rs.isUpper (Rs.cp c) = true
  · have e : Rs.lowerC c = Char.ofNat (c.toNat + 32) := by unfold Rs.lowerC; rw [h]; rfl
    have b : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by
      have h' : (65 : Int) ≤ c.toNat ∧ (c.toNat : Int) ≤ 90 := by simpa [Rs.isUpper, Rs.cp] using h
      omega
    rw [e]
    generalize c.toNat = n at b
    obtain ⟨b1, b2⟩ := b
    interval_cases n <;> decide
  · have e : Rs.lowerC c = c := by unfold Rs.lowerC; simp [h]
    rw [e, e]

/-- The name that a search compares has no capital letter of ASCII and none of the characters that a comparison skips (space, underscore, hyphen,
slash, parentheses, dot, ampersand, comma). -/
theorem q1_canonical_search_name (name : String) :
    ∀ c ∈ (canonical_search_name (α := α) name).toList, Rs.lowerC c = c ∧ is_ignored_search_char (α := α) c = false := by
  obtain ⟨G, eG⟩ : ∃ G : String → Prop, G = fun s => ∀ c ∈ s.toList, Rs.lowerC c = c ∧ is_ignored_search_char (α := α) c = false := ⟨_, rfl⟩
  suffices G (canonical_search_name (α := α) name) by rw [eG] at this; exact this
  have push : ∀ s c, G s → is_ignored_search_char (α := α) (Rs.lowerC c) = false → G (s.push (Rs.lowerC c)) := by
    intro s c hs hc
    rw [eG] at hs ⊢
    intro x hx
    rw [String.toList_push, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hs x hx
    · rw [List.mem_singleton.mp hx]; exact ⟨q1lower c, hc⟩
  have feet : ∀ s, G s → G (s ++ "feet") := by
    intro s hs
    rw [eG] at hs ⊢
    intro x hx
    rw [String.toList_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hs x hx
    · have : x = 'f' ∨ x = 'e' ∨ x = 't' := by simpa using hx
      rcases this with rfl | rfl | rfl <;> exact ⟨by decide, by unfold is_ignored_search_char; decide⟩
  have nil : G "" := by rw [eG]; intro c hc; simp at hc
  clear eG
  unfold canonical_search_name
  extract_lets -underBinder chars at' word out0 i0
  have first : ∀ (i : Int) (w : String) (k : Char), i < Int.ofNat chars.size → 0 ≤ i → (Rs.chars w)[0]? = some k → word i w = true → Rs.lowerC (Rs.idx chars i) = k := by
    intro i w k lt i0 hw h
    dsimp only [word] at h
    rw [Array.all_eq_true'] at h
    have m : ((0 : Int), k) ∈ (Rs.chars w).mapIdx fun k x => ((k : Int), x) := by
      obtain ⟨p, e⟩ := Array.getElem?_eq_some_iff.mp hw
      exact Array.mem_mapIdx.mpr ⟨0, p, by rw [e]; rfl⟩
    have := h _ m
    simp only [decide_eq_true_eq, add_zero] at this
    rw [← this]
    have p : i.toNat < chars.size := by simp only [Int.ofNat_eq_natCast] at lt; omega
    rw [LotC.idx_eq _ _ p]
    dsimp only [at', Rs.getO]
    rw [Array.getElem?_eq_getElem p]; rfl
  clear_value word at'
  refine q1bindI (Q := G) (fun s : String × Int => G s.1) (q1fuel (P := fun s : String × Int => G s.1 ∧ 0 ≤ s.2) (Q := fun s => G s.1) _ _ _ ⟨nil, le_refl _⟩ (fun s h => h.1) ?_) (fun s h => h)
  rintro _ ⟨out, i⟩ ⟨hs, i0⟩
  dsimp only at hs i0 ⊢
  obtain ⟨W, eW⟩ : ∃ W : Id (ForInStep (String × Int)) → Prop, W = fun x => (∃ s', x = .done s' ∧ G s'.1) ∨ (∃ s', x = .yield s' ∧ G s'.1 ∧ 0 ≤ s'.2) := ⟨_, rfl⟩
  have done : ∀ o j, G o → W (pure (.done (o, j))) := fun o j h => by rw [eW]; exact Or.inl ⟨_, rfl, h⟩
  have next : ∀ o j, G o → 0 ≤ j → W (pure (.yield (o, j))) := fun o j h k => by rw [eW]; exact Or.inr ⟨_, rfl, h, k⟩
  suffices W _ by rw [eW] at this; exact this
  clear eW
  refine q1if (P := W) (fun _ => done _ _ hs) (fun lt => ?_)
  have lt : i < Int.ofNat chars.size := not_not.mp lt
  refine q1if (P := W) (fun _ => next _ _ hs (by omega)) (fun _ => ?_)
  refine q1if (P := W) (fun _ => next _ _ hs (by omega)) (fun _ => ?_)
  refine q1if (P := W) (fun _ => next _ _ hs (by split <;> omega)) (fun _ => ?_)
  refine q1if (P := W) (fun k => next _ _ (push _ _ hs ?_) (by omega)) (fun _ => ?_)
  · rcases k.2 with k | k
    · rw [first i "north" 'n' lt i0 (by decide) k]; unfold is_ignored_search_char; decide
    · rw [first i "south" 's' lt i0 (by decide) k]; unfold is_ignored_search_char; decide
  refine q1if (P := W) (fun _ => done _ _ (feet _ hs)) (fun _ => ?_)
  exact q1if (P := W) (fun k => next _ _ (push _ _ hs (by simpa using k)) (by omega)) (fun _ => next _ _ hs (by omega))

end ProjModel.Q1Canon
