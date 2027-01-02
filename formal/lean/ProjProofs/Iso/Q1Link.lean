import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s09
import ProjModel.Gen.iso19111.factory.s02

/-! # `iso19111::factory`: the link between geographic and geocentric steps, and the text of a query on codes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1Link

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

/-- What a step of the linked chain can be: one of the steps given, one of them turned around, or a conversion between a geographic and a
geocentric CRS of the same name. -/
def Q1From (steps : Array (ConcatenatedStep α)) (s : ConcatenatedStep α) : Prop :=
  s ∈ steps ∨ (∃ t ∈ steps, s.operation = t.operation.inverse ∧ s.reverse = t.reverse)
    ∨ (s.reverse = false ∧ ∃ a b c, geographic_geocentric_link (α := α) a b = some c ∧ s.operation = .Conversion c)

/-- Linking a chain loses no step: there are at least as many, and each one is a step given, a step turned around, or a link between a geographic
CRS and a geocentric one. -/
theorem q1_link_geographic_geocentric (steps : Array (ConcatenatedStep α)) (source : Crs α) :
    steps.size ≤ (link_geographic_geocentric steps source).size ∧ ∀ s ∈ link_geographic_geocentric steps source, Q1From steps s := by
  obtain ⟨G, eG⟩ : ∃ G : Array (ConcatenatedStep α) → Prop, G = fun l => steps.size ≤ l.size ∧ ∀ s ∈ l, Q1From steps s := ⟨_, rfl⟩
  suffices G (link_geographic_geocentric steps source) by rw [eG] at this; exact this
  unfold link_geographic_geocentric
  let I : Array (ConcatenatedStep α) × Int → Prop := fun s => ∃ k i : ℕ, s.2 = i ∧ k ≤ i ∧ i ≤ s.1.size ∧ s.1.toList.drop i = steps.toList.drop k
      ∧ s.1.size - i = steps.size - k ∧ k ≤ steps.size ∧ ∀ x ∈ s.1.toList.take i, Q1From steps x
  have out : ∀ s, I s → G s.1 := by
    rintro s ⟨k, i, e, ki, is, d, z, ks, h⟩
    rw [eG]
    refine ⟨by omega, fun x hx => ?_⟩
    have hx := Array.mem_toList_iff.mpr hx
    rw [← List.take_append_drop i s.1.toList, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h x hx
    · rw [d] at hx
      exact Or.inl (Array.mem_toList_iff.mp (List.mem_of_mem_drop hx))
  refine q1fuel (P := I) (Q := fun s => G s.1) _ _ _ ⟨0, 0, rfl, le_refl _, Nat.zero_le _, rfl, rfl, Nat.zero_le _, by simp⟩ out ?_
  rintro _ ⟨l, idx⟩ hI
  have hI' := hI
  obtain ⟨k, i, e, ki, is, d, z, ks, h⟩ := hI
  dsimp only at e ki is d z ks h ⊢
  subst e
  split
  · exact Or.inl ⟨_, rfl, out _ hI'⟩
  · rename_i lt
    have lt : i < l.size := by simpa using lt
    have k' : k < steps.size := by omega
    have at' : l[i] = steps[k] := by
      have : (l.toList.drop i)[0]? = (steps.toList.drop k)[0]? := by rw [d]
      simpa [lt, k'] using this
    have mem : Q1From steps l[i] := Or.inl (by rw [at']; exact Array.getElem_mem k')
    have drop1 : l.toList.drop (i + 1) = steps.toList.drop (k + 1) := by
      rw [← List.drop_drop, ← List.drop_drop, d]
    have idx' : Rs.idx l i = l[i] := LotC.idx_eq _ _ (by simpa using lt)
    have next : I (l, (i : Int) + 1) := by
      refine ⟨k + 1, i + 1, rfl, by omega, by simpa using lt, drop1, by dsimp only; omega, by omega, ?_⟩
      dsimp only
      rw [List.take_succ_eq_append_getElem (by simpa using lt)]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · rw [List.mem_singleton.mp hx]; simpa using mem
    have stay : ∀ x, x = (l, (i : Int) + 1) → (∃ s', (ForInStep.yield x : ForInStep (Array (ConcatenatedStep α) × Int)) = .done s' ∧ G s'.1) ∨ ∃ s', (ForInStep.yield x : ForInStep (Array (ConcatenatedStep α) × Int)) = .yield s' ∧ I s' :=
      fun x hx => Or.inr ⟨x, rfl, by rw [hx]; exact next⟩
    refine q1if (P := fun x : Id (ForInStep (Array (ConcatenatedStep α) × Int)) => (∃ s', x = .done s' ∧ G s'.1) ∨ ∃ s', x = .yield s' ∧ I s') (fun _ => stay _ rfl) (fun _ => ?_)
    show (∃ s', _ = _ ∧ _) ∨ ∃ s', _ = _ ∧ _
    · split
      · split
        · split
          · exact stay _ rfl
          · split
            · refine Or.inr ⟨_, rfl, k + 1, i + 1, rfl, by omega, by simpa [Rs.setIdx] using lt, ?_, by simp [Rs.setIdx]; omega, by omega, ?_⟩
              · dsimp only [Rs.setIdx]
                rw [Array.toList_setIfInBounds, List.drop_set_of_lt (by simp), drop1]
              · dsimp only [Rs.setIdx]
                rw [Array.toList_setIfInBounds, List.take_set]
                intro x hx
                rw [List.take_succ_eq_append_getElem (by simpa using lt), List.set_append_right _ _ (by simp)] at hx
                rcases List.mem_append.mp hx with hx | hx
                · exact h x hx
                · have : x = { operation := (Rs.idx l i).operation.inverse, reverse := (Rs.idx l i).reverse } := by
                    simpa [min_eq_left (le_of_lt lt)] using hx
                  rw [this, idx', at']
                  exact Or.inr (Or.inl ⟨_, Array.getElem_mem k', rfl, rfl⟩)
            · split
              · rename_i c hc
                refine Or.inr ⟨_, rfl, k, i + 1, rfl, by omega, ?_, ?_, ?_, by omega, ?_⟩
                · simp [Rs.slice]; omega
                · dsimp only
                  have : (Rs.slice l 0 (i : Int) ++ #[({ operation := CoordinateOperation.Conversion c, reverse := false } : ConcatenatedStep α)] ++ Rs.slice l (i : Int) (Int.ofNat l.size)).toList
                      = (l.toList.take i ++ [({ operation := CoordinateOperation.Conversion c, reverse := false } : ConcatenatedStep α)]) ++ l.toList.drop i := by
                    simp [Rs.slice, List.extract_eq_take_drop]
                  rw [this, List.drop_left' (by simp [min_eq_left (le_of_lt lt)]), d]
                · simp [Rs.slice]; omega
                · dsimp only
                  have : (Rs.slice l 0 (i : Int) ++ #[({ operation := CoordinateOperation.Conversion c, reverse := false } : ConcatenatedStep α)] ++ Rs.slice l (i : Int) (Int.ofNat l.size)).toList
                      = (l.toList.take i ++ [({ operation := CoordinateOperation.Conversion c, reverse := false } : ConcatenatedStep α)]) ++ l.toList.drop i := by
                    simp [Rs.slice, List.extract_eq_take_drop]
                  rw [this, List.take_left' (by simp [min_eq_left (le_of_lt lt)])]
                  intro x hx
                  rcases List.mem_append.mp hx with hx | hx
                  · exact h x hx
                  · rw [List.mem_singleton.mp hx]
                    rcases Option.or_eq_some_iff.mp hc with hc | ⟨_, hc⟩
                    · exact Or.inr (Or.inr ⟨rfl, _, _, c, hc, rfl⟩)
                    · exact Or.inr (Or.inr ⟨rfl, _, _, c, hc, rfl⟩)
              · exact stay _ rfl
        · exact stay _ rfl
      · exact stay _ rfl

private def q1stay {σ : Type} (P : σ → Prop) : ForInStep σ → Prop
  | .done s => P s
  | .yield s => P s

private theorem q1loopS {β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Id (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → q1stay P (f x s)) : P (Id.run (forIn a init f)) := by
  refine q1loopI a init f h0 fun x hx s hs => ?_
  have := step x hx s hs
  cases h : f x s <;> (rw [h] at this; exact this)

private abbrev q1c (c : Char) (s : String) : ℕ := s.toList.count c

private theorem q1c_append (c : Char) (s t : String) : q1c c (s ++ t) = q1c c s + q1c c t := by
  simp [q1c, String.toList_append, List.count_append]

private theorem q1c_push (c d : Char) (s : String) : q1c c (s.push d) = q1c c s + q1c c (String.singleton d) := by
  simp [q1c, String.toList_push, List.count_append]

/-- The condition written for a list of codes is well formed: it has as many question marks as the values it adds, after those already there, and
as many parentheses that open as that close. -/
theorem q1_auth_name_code_in (list : Array (Crs α × Int)) (params : Array String) (p : String) (h : ∀ c ∈ ['?', '(', ')'], c ∉ p.toList) :
    let r := auth_name_code_in (α := α) list params p
    r.2.size = params.size + r.1.toList.count '?' ∧ r.1.toList.count '(' = r.1.toList.count ')' := by
  have h1 : q1c '?' p = 0 := List.count_eq_zero.mpr (h _ (by simp))
  have h2 : q1c '(' p = 0 := List.count_eq_zero.mpr (h _ (by simp))
  have h3 : q1c ')' p = 0 := List.count_eq_zero.mpr (h _ (by simp))
  have lit : ∀ s : String, ∀ a b c, (q1c '?' s = a ∧ q1c '(' s = b ∧ q1c ')' s = c) → (q1c '?' s = a ∧ q1c '(' s = b ∧ q1c ')' s = c) := fun _ _ _ _ h => h
  have l1 := lit "( " 0 1 0 (by decide)
  have l2 := lit "auth_name = ? AND " 1 0 0 (by decide)
  have l3 := lit "code IN (" 0 1 0 (by decide)
  have l4 := lit " OR " 0 0 0 (by decide)
  have l5 := lit "))" 0 0 2 (by decide)
  have l6 := lit (String.singleton '?') 1 0 0 (by decide)
  have l7 := lit (String.singleton ',') 0 0 0 (by decide)
  have l8 := lit (String.singleton ')') 0 0 1 (by decide)
  have l9 := lit "(" 0 1 0 (by decide)
  obtain ⟨G, eG⟩ : ∃ G : String × Array String → Prop, G = fun r => r.2.size = params.size + q1c '?' r.1 ∧ q1c '(' r.1 = q1c ')' r.1 := ⟨_, rfl⟩
  suffices G (auth_name_code_in list params p) by rw [eG] at this; exact this
  unfold auth_name_code_in
  extract_lets -underBinder params0 first ids authorities sql0
  clear_value authorities ids
  refine q1bindI (Q := G) (fun s : Array String × String => s.1.size = params.size + q1c '?' s.2 ∧ q1c '(' s.2 = q1c ')' s.2 + 1)
    (q1loopS (P := fun s : Array String × String => s.1.size = params.size + q1c '?' s.2 ∧ q1c '(' s.2 = q1c ')' s.2 + 1) _ _ _ ?_ ?_) ?_
  · show params.size = params.size + q1c '?' "(" ∧ q1c '(' "(" = q1c ')' "(" + 1
    omega
  · rintro ⟨index, authority⟩ _ ⟨ps, sql⟩ ⟨a, b⟩
    dsimp -zeta only at a b ⊢
    extract_lets -underBinder params1 sql1 body
    have body_ok : ∀ u sql', ps.size = params.size + q1c '?' sql' → q1c '(' sql' = q1c ')' sql' + 1 →
        q1stay (fun s : Array String × String => s.1.size = params.size + q1c '?' s.2 ∧ q1c '(' s.2 = q1c ')' s.2 + 1) (body u sql') := by
      intro u sql' a b
      dsimp -zeta only [body]
      extract_lets -underBinder sql2 ps2 first2
      refine q1bindI (Q := q1stay (fun s : Array String × String => s.1.size = params.size + q1c '?' s.2 ∧ q1c '(' s.2 = q1c ')' s.2 + 1))
        (fun s : Array String × String × Bool => s.1.size = params.size + q1c '?' s.2.1 ∧ q1c '(' s.2.1 = q1c ')' s.2.1 + 3)
        (q1loopS (P := fun s : Array String × String × Bool => s.1.size = params.size + q1c '?' s.2.1 ∧ q1c '(' s.2.1 = q1c ')' s.2.1 + 3) _ _ _ ?_ ?_) ?_
      · dsimp only [ps2, sql2, params1]
        simp only [q1c_append, Array.size_push]
        omega
      · rintro ⟨space, code⟩ _ ⟨ps3, sql3, g⟩ ⟨a, b⟩
        dsimp only at a b ⊢
        by_cases k : space = authority
        · by_cases m : g = true
          · simp only [k, m, not_true_eq_false, ite_true, ite_false]
            show _ ∧ _
            simp only [q1c_push, Array.size_push]
            omega
          · simp only [k, m, not_false_eq_true, ite_true]
            show _ ∧ _
            simp only [q1c_push, Array.size_push]
            omega
        · simp only [k, ite_false]
          exact ⟨a, b⟩
      · rintro ⟨ps3, sql3, g⟩ ⟨a, b⟩
        dsimp only at a b
        show _ ∧ _
        dsimp only
        simp only [q1c_append]
        omega
    by_cases k : index > 0
    · simp only [k, ite_true]
      have a' : ps.size = params.size + q1c '?' (sql ++ " OR ") := by rw [q1c_append]; omega
      have b' : q1c '(' (sql ++ " OR ") = q1c ')' (sql ++ " OR ") + 1 := by rw [q1c_append, q1c_append]; omega
      exact body_ok () _ a' b'
    · simp only [k, ite_false]
      exact body_ok () _ a b
  · rintro ⟨ps, sql⟩ ⟨a, b⟩
    dsimp only at a b
    rw [eG]
    show ps.size = params.size + q1c '?' (sql.push ')') ∧ q1c '(' (sql.push ')') = q1c ')' (sql.push ')')
    simp only [q1c_push]
    omega

end ProjModel.Q1Link
