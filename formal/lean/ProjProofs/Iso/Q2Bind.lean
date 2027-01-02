import ProjProofs.LemmasA
import ProjModel.Gen.iso19111.wkt_import.s02

/-! # The parameters of WKT 1: each one gets a parameter of the method, none is used twice -/

namespace ProjModel.Q2Bind

open ProjModel Gen.iso19111 Gen.iso19111.wkt_import LotA

variable {α : Type} [Num α]

private theorem q2_bind {β γ : Type} {G : Prop} (P : β → Prop) {x : Id β} {f : β → Id γ} {r : γ} (h : (x >>= f) = r) (hx : P x)
    (k : ∀ s, P s → f s = r → G) : G := k x hx h

/-- An invariant of a loop over a list, with the element known to be in the list. -/
private theorem q2_loop {ι σ : Type} (l : Array ι) (f : ι → σ → Id (ForInStep σ)) (P : σ → Prop)
    (h : ∀ a ∈ l, ∀ s, P s → ∃ s', f a s = .yield s' ∧ P s') (s : σ) (hs : P s) : P (forIn (m := Id) l s f) := by
  rw [← Array.forIn_toList]
  replace h : ∀ a ∈ l.toList, ∀ s, P s → ∃ s', f a s = .yield s' ∧ P s' := fun a ha => h a (Array.mem_toList_iff.mp ha)
  generalize l.toList = l at h
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih =>
    rw [List.forIn_cons]
    obtain ⟨s', e, hp⟩ := h a (by simp) s hs
    rw [e]
    exact ih s' hp fun b hb => h b (by simp [hb])

/-- What binds the parameter of WKT 1 at the place `i` to the parameter `p` of the method. -/
def Match (ps : Array (model.Parameter α)) (i : Nat) (p : parammap.ParamMap) : Prop :=
  ∃ x w, ps[i]? = some x ∧ x.code.isEmpty = true ∧ p.wkt1_name = some w ∧
    (equiv.equivalent_name (α := α) w x.name = true ∨ equiv.are_equivalent_parameters (α := α) w x.name = true)

/-- The bindings made so far: a place of the method for each, no place twice, and the places taken are marked. -/
private def Bound (ps : Array (model.Parameter α)) (ms : Array parammap.ParamMap) (used : Array Bool) (chosen : Array (Option parammap.ParamMap)) : Prop :=
  used.size = ms.size ∧ chosen.size = ps.size ∧ ∃ slot : Nat → Nat,
    (∀ (i : Nat) p, chosen[i]? = some (some p) → ms[slot i]? = some p ∧ used[slot i]? = some true ∧ Match ps i p) ∧
    ∀ (i j : Nat) p q, chosen[i]? = some (some p) → chosen[j]? = some (some q) → slot i = slot j → i = j

private theorem q2_bound_set {ps : Array (model.Parameter α)} {ms : Array parammap.ParamMap} {used : Array Bool}
    {chosen : Array (Option parammap.ParamMap)} (h : Bound ps ms used chosen) (k n : Nat) (hk : k < ps.size) (hn : n < ms.size)
    (hu : Rs.idx used (Int.ofNat n) = false) (hm : Match ps k (Rs.idx ms (Int.ofNat n))) :
    Bound ps ms (Rs.setIdx used (Int.ofNat n) true) (Rs.setIdx chosen (k : Int) (some (Rs.idx ms (Int.ofNat n)))) := by
  obtain ⟨h1, h2, slot, h3, h4⟩ := h
  have hu : used[n]? = some false := by
    have hn' : n < used.size := by omega
    simp only [Rs.idx, Int.ofNat_eq_natCast, Int.toNat_natCast, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn'] at hu ⊢
    simpa using hu
  have e : ms[n]? = some (Rs.idx ms (Int.ofNat n)) := by
    simp [Rs.idx, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn]
  generalize Rs.idx ms (Int.ofNat n) = v at hm e ⊢
  have s1 : Rs.setIdx used (Int.ofNat n) true = used.setIfInBounds n true := rfl
  have s2 : Rs.setIdx chosen (k : Int) (some v) = chosen.setIfInBounds k (some v) := rfl
  rw [s1, s2]
  have g : ∀ (i : Nat) p, (chosen.setIfInBounds k (some v))[i]? = some (some p) → (i = k ∧ p = v) ∨ (i ≠ k ∧ chosen[i]? = some (some p)) := by
    intro i p hi
    rw [Array.getElem?_setIfInBounds] at hi
    by_cases c : k = i
    · rw [ite_eq_left c] at hi
      split at hi
      · cases hi; exact .inl ⟨c.symm, rfl⟩
      · cases hi
    · rw [ite_eq_right c] at hi; exact .inr ⟨fun h => c h.symm, hi⟩
  have apart : ∀ (i : Nat) p, chosen[i]? = some (some p) → slot i ≠ n := by
    intro i p hi c
    have := (h3 i p hi).2.1
    rw [c, hu] at this
    cases this
  refine ⟨by simpa using h1, by simpa using h2, fun i => if i = k then n else slot i, ?_, ?_⟩
  · intro i p hi
    rcases g i p hi with ⟨rfl, rfl⟩ | ⟨c, hi⟩
    · simp only [ite_true]
      refine ⟨e, ?_, hm⟩
      rw [Array.getElem?_setIfInBounds, ite_eq_left rfl, ite_eq_left (by omega)]
    · simp only [c, ite_false]
      obtain ⟨a, b, d⟩ := h3 i p hi
      refine ⟨a, ?_, d⟩
      rw [Array.getElem?_setIfInBounds, ite_eq_right (Ne.symm (apart i p hi))]
      exact b
  · intro i j p q hi hj hs
    dsimp only at hs
    rcases g i p hi with ⟨rfl, -⟩ | ⟨c, hi'⟩ <;> rcases g j q hj with ⟨c2, -⟩ | ⟨d, hj'⟩
    · exact c2.symm
    · simp only [d, ite_true, ite_false] at hs; exact absurd hs.symm (apart j q hj')
    · simp only [c, c2, ite_true, ite_false] at hs; exact absurd hs (apart i p hi')
    · simp only [c, d, ite_false] at hs; exact h4 i j p q hi' hj' hs

/-- **The parameters of a WKT 1 projection are bound one to one.** There is one answer for each parameter; a parameter bound is one
without a code whose name is, exactly or by a known synonym, the WKT 1 name of the parameter of the method it gets; two of them never
get the same place of the method. Without a method nothing is bound. -/
theorem q2_bind_wkt1_parameters (ms : Option (Array parammap.ParamMap)) (ps : Array (model.Parameter α)) :
    (bind_wkt1_parameters (α := α) ms ps).size = ps.size ∧
    (ms = none → ∀ x ∈ bind_wkt1_parameters (α := α) ms ps, x = none) ∧
    ∀ l, ms = some l → ∃ slot : Nat → Nat,
      (∀ (i : Nat) p, (bind_wkt1_parameters (α := α) ms ps)[i]? = some (some p) → l[slot i]? = some p ∧ Match ps i p) ∧
      ∀ (i j : Nat) p q, (bind_wkt1_parameters (α := α) ms ps)[i]? = some (some p) → (bind_wkt1_parameters (α := α) ms ps)[j]? = some (some q) →
        slot i = slot j → i = j := by
  generalize e : bind_wkt1_parameters (α := α) ms ps = r
  unfold bind_wkt1_parameters at e
  extract_lets chosen0 at e
  have sz : ∀ (m : Nat), (Int.toNat (Int.ofNat m)) = m := fun m => rfl
  cases ms with
  | none =>
    have e : chosen0 = r := e
    subst e
    refine ⟨by simp [chosen0], fun _ x hx => ?_, fun l h => by cases h⟩
    exact (Array.mem_replicate.mp hx).2
  | some l =>
    dsimp only at e
    have start : Bound ps l (Array.replicate (Int.ofNat l.size).toNat false) chosen0 := by
      have none_of : ∀ (i : Nat) p, chosen0[i]? = some (some p) → False := by
        intro i p h
        have := Array.mem_of_getElem? h
        cases (Array.mem_replicate.mp this).2
      exact ⟨by simp, by simp [chosen0], fun _ => 0, fun i p h => (none_of i p h).elim, fun i j p q h _ _ => (none_of i p h).elim⟩
    have mem : ∀ a ∈ (ps.mapIdx fun k x => ((k : Int), x)), ∃ (k : Nat) (hk : k < ps.size), a = ((k : Int), ps[k]) := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Array.mem_mapIdx.mp ha
      exact ⟨k, hk, rfl⟩
    have name : ∀ (w : Option String) (f : String → Bool), (Option.map f w).getD false = true → ∃ x, w = some x ∧ f x = true := by
      intro w f h
      cases w with
      | none => cases h
      | some x => exact ⟨x, rfl, h⟩
    have at_ : ∀ (n : Nat) (hn : n < l.size), Rs.idx l (Int.ofNat n) = l[n] := by
      intro n hn; simp [Rs.idx, hn]
    refine q2_bind (fun s : Array (Option parammap.ParamMap) × Array Bool => Bound ps l s.2 s.1) e (q2_loop _ _ (fun s : Array (Option parammap.ParamMap) × Array Bool => Bound ps l s.2 s.1) ?_ _ start) ?_
    · intro a ha s hs
      obtain ⟨k, hk, rfl⟩ := mem a ha
      dsimp only
      split
      · exact ⟨_, rfl, hs⟩
      · next c =>
        split
        · next hit he =>
          split
          · exact ⟨_, rfl, hs⟩
          · next u =>
            obtain ⟨n, he2, rfl⟩ := Option.map_eq_some_iff.mp he
            obtain ⟨hn, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp he2
            obtain ⟨w, hw, hp⟩ := name _ _ hp
            refine ⟨_, rfl, q2_bound_set hs k n hk hn (by simpa using u) ⟨ps[k], w, by simp [hk], not_not.mp c, ?_, .inl hp⟩⟩
            rw [at_ n hn]; exact hw
        · exact ⟨_, rfl, hs⟩
    rintro ⟨chosen1, used1⟩ h1 e
    dsimp only at h1 e
    refine q2_bind (fun s : Array (Option parammap.ParamMap) × Array Bool => Bound ps l s.2 s.1) e (q2_loop _ _ (fun s : Array (Option parammap.ParamMap) × Array Bool => Bound ps l s.2 s.1) ?_ _ h1) ?_
    · intro a ha s hs
      obtain ⟨k, hk, rfl⟩ := mem a ha
      dsimp only
      split
      · exact ⟨_, rfl, hs⟩
      · next c =>
        split
        · next hit he =>
          obtain ⟨n, he2, rfl⟩ := Option.map_eq_some_iff.mp he
          obtain ⟨hn, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp he2
          have hn : n < l.size := by simpa using hn
          simp only [Array.getElem_mapIdx, Bool.and_eq_true, Bool.not_eq_true'] at hp
          obtain ⟨w, hw, hq⟩ := name _ _ hp.2
          push Not at c
          refine ⟨_, rfl, q2_bound_set hs k n hk hn hp.1 ⟨ps[k], w, by simp [hk], c.2, ?_, .inr hq⟩⟩
          rw [at_ n hn]; exact hw
        · exact ⟨_, rfl, hs⟩
    rintro ⟨chosen2, used2⟩ ⟨-, g2, slot, g3, g4⟩ e
    have e : chosen2 = r := e
    subst e
    refine ⟨g2, fun h => (by cases h), ?_⟩
    rintro l' ⟨⟩
    exact ⟨slot, fun i p h => ⟨(g3 i p h).1, (g3 i p h).2.2⟩, g4⟩

end ProjModel.Q2Bind
