import ProjProofs.LemmasA
import ProjModel.Gen.crs_text

/-! # The PROJ text made from a CRS: the name of the method, its parameters, its ellipsoid -/

namespace ProjModel.Q2CrsText

open ProjModel Gen.crs_text LotA

variable {α : Type} [Num α]

private theorem q2_bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

private theorem q2_ite {β : Type} {P c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x)
    (h1 : c → a = x → P) (h2 : ¬ c → b = x → P) : P := by
  by_cases k : c
  · exact h1 k ((ite_eq_left k).symm.trans h)
  · exact h2 k ((ite_eq_right k).symm.trans h)

/-! ## The name of a method -/

/-- One character of `norm`: the text so far and whether the last character was a space. -/
def q2Step (s : List Char × Bool) (ch : Char) : List Char × Bool :=
  let c := if ch = '_' ∨ ch = '-' then ' ' else Rs.lowerC ch
  if Rs.isAsciiWs (Rs.cp c) = true then (if s.2 = false ∧ s.1 ≠ [] then s.1 ++ [' '] else s.1, true) else (s.1 ++ [c], false)

private theorem q2_norm_fold (name : String) : norm (α := α) name = String.ofList (name.toList.foldl q2Step ([], false)).1 := by
  have key : ∀ (l : List Char) (o : String) (b : Bool), forIn (m := Id) l (o, b) (fun ch (s : String × Bool) =>
      let c := if (ch = '_') ∨ (ch = '-') then ' ' else (Rs.lowerC ch)
      if (Rs.isAsciiWs (Rs.cp c)) = true then
        if (¬ (s.2 = true)) ∧ (¬ (s.1.isEmpty = true)) then pure (.yield (s.1.push ' ', true)) else pure (.yield (s.1, true))
      else pure (.yield (s.1.push c, false))) = (String.ofList (l.foldl q2Step (o.toList, b)).1, (l.foldl q2Step (o.toList, b)).2) := by
    intro l
    induction l with
    | nil => intro o b; simp; rfl
    | cons ch l ih =>
      intro o b
      rw [List.forIn_cons, List.foldl_cons]
      dsimp only [q2Step]
      by_cases c : Rs.isAsciiWs (Rs.cp (if ch = '_' ∨ ch = '-' then ' ' else Rs.lowerC ch)) = true
      · by_cases d : (¬ (b = true)) ∧ (¬ (o.isEmpty = true))
        · have d' : b = false ∧ o.toList ≠ [] := by simpa using d
          simp only [c, ite_true, ite_eq_left d, ite_eq_left d']
          refine (ih _ _).trans ?_
          rw [String.toList_push]
        · have d' : ¬ (b = false ∧ o.toList ≠ []) := by simpa using d
          simp only [c, ite_true, ite_eq_right d, ite_eq_right d']
          exact ih _ _
      · simp only [c]
        refine (ih _ _).trans ?_
        simp
  have h := key name.toList "" false
  unfold Gen.crs_text.norm
  simp only [Rs.chars, List.forIn_toArray, Id.run]
  dsimp only at h ⊢
  have e := congrArg Prod.fst h
  refine Eq.trans ?_ e
  congr 1

private theorem q2_upper (c : Char) (h : Rs.isUpper (Rs.cp c) = true) : ∃ n : Nat, 65 ≤ n ∧ n ≤ 90 ∧ c = Char.ofNat n := by
  refine ⟨c.toNat, ?_, ?_, (Char.ofNat_toNat c).symm⟩ <;> (simp [Rs.isUpper, Rs.cp] at h; omega)

private theorem q2_lower_facts (c : Char) : Rs.lowerC (Rs.lowerC c) = Rs.lowerC c ∧ (Rs.lowerC c = '_' ↔ c = '_') ∧ (Rs.lowerC c = '-' ↔ c = '-') := by
  by_cases h : Rs.isUpper (Rs.cp c) = true
  · obtain ⟨n, h1, h2, rfl⟩ := q2_upper c h
    interval_cases n <;> decide
  · have : Rs.lowerC c = c := by unfold Rs.lowerC; exact ite_eq_right h
    rw [this, this]; exact ⟨rfl, Iff.rfl, Iff.rfl⟩

private theorem q2_step_lower (s : List Char × Bool) (c : Char) : q2Step s (Rs.lowerC c) = q2Step s c := by
  obtain ⟨h1, h2, h3⟩ := q2_lower_facts c
  simp only [q2Step, h1, h2, h3]

private theorem q2_fold_inv (l : List Char) (o : List Char) (b : Bool)
    (h : ∃ b', o.foldl q2Step ([], false) = (o, b') ∧ (b = false → b' = false) ∧ (b = true → o = [] ∨ b' = true)) :
    ∃ b', (l.foldl q2Step (o, b)).1.foldl q2Step ([], false) = ((l.foldl q2Step (o, b)).1, b') := by
  induction l generalizing o b with
  | nil => obtain ⟨b', h, -⟩ := h; exact ⟨b', h⟩
  | cons ch l ih =>
    obtain ⟨b', h1, h2, h3⟩ := h
    rw [List.foldl_cons]
    by_cases c : Rs.isAsciiWs (Rs.cp (if ch = '_' ∨ ch = '-' then ' ' else Rs.lowerC ch)) = true
    · by_cases d : b = false ∧ o ≠ []
      · have e : q2Step (o, b) ch = (o ++ [' '], true) := by simp only [q2Step, c, ite_true, ite_eq_left d]
        rw [e]
        refine ih _ _ ⟨true, ?_, by simp, by simp⟩
        rw [List.foldl_append, h1, h2 d.1]
        show q2Step (o, false) ' ' = _
        have w : Rs.isAsciiWs (Rs.cp (if (' ' : Char) = '_' ∨ (' ' : Char) = '-' then ' ' else Rs.lowerC ' ')) = true := by decide
        simp only [q2Step, w, ite_true]
        rw [ite_eq_left ⟨trivial, d.2⟩]
      · have e : q2Step (o, b) ch = (o, true) := by simp only [q2Step, c, ite_true, ite_eq_right d]
        rw [e]
        refine ih _ _ ⟨b', h1, by simp, fun _ => ?_⟩
        cases b with
        | true => exact h3 rfl
        | false => left; by_contra k; exact d ⟨rfl, k⟩
    · have e : q2Step (o, b) ch = (o ++ [if ch = '_' ∨ ch = '-' then ' ' else Rs.lowerC ch], false) := by
        simp only [q2Step]; exact ite_eq_right c
      rw [e]
      refine ih _ _ ⟨false, ?_, by simp, by simp⟩
      rw [List.foldl_append, h1]
      have k : ¬ (ch = '_' ∨ ch = '-') := by
        intro k; rw [ite_eq_left k] at c; exact c (by decide)
      rw [ite_eq_right k] at c ⊢
      show q2Step (o, b') (Rs.lowerC ch) = _
      rw [q2_step_lower]
      simp only [q2Step, ite_eq_right k]
      exact ite_eq_right c

/-- The name of a method is compared in one form only: that form does not change when it is taken again, two names that
differ by their capitals have the same one, and an underscore or a hyphen counts as a space. -/
theorem q2_norm (a b : String) :
    Gen.crs_text.norm (α := α) (Gen.crs_text.norm (α := α) a) = Gen.crs_text.norm (α := α) a ∧
    (Rs.lower a = Rs.lower b → Gen.crs_text.norm (α := α) a = Gen.crs_text.norm (α := α) b) ∧
    Gen.crs_text.norm (α := α) (String.ofList (a.toList.map fun c => if c = '_' ∨ c = '-' then ' ' else c)) = Gen.crs_text.norm (α := α) a := by
  have low : ∀ (l : List Char) s, (l.map Rs.lowerC).foldl q2Step s = l.foldl q2Step s := by
    intro l s; rw [List.foldl_map]; simp only [q2_step_lower]
  refine ⟨?_, ?_, ?_⟩
  · rw [q2_norm_fold, q2_norm_fold]
    obtain ⟨b', h⟩ := q2_fold_inv a.toList [] false ⟨false, rfl, by simp, by simp⟩
    rw [String.toList_ofList, h]
  · intro h
    rw [q2_norm_fold, q2_norm_fold, ← low a.toList, ← low b.toList]
    rw [Rs.lower, Rs.lower] at h
    rw [String.ofList_injective h]
  · rw [q2_norm_fold, q2_norm_fold, String.toList_ofList, List.foldl_map]
    congr 2
    refine congrArg (fun f => List.foldl f ([], false) a.toList) ?_
    funext s c
    by_cases k : c = '_' ∨ c = '-'
    · rcases k with rfl | rfl <;> rfl
    · rw [ite_eq_right k]

/-! ## Numbers and ellipsoid -/

private theorem q2_drop_zero (t : String) (h : Rs.endsWith t (Rs.pChar '0') = true) :
    t = String.ofList t.toList.dropLast ++ "0" := by
  unfold Rs.endsWith at h
  rw [List.any_eq_true] at h
  obtain ⟨k, hk, h⟩ := h
  rw [List.mem_range] at hk
  have hl : t.length = t.toList.length := rfl
  cases e : t.toList.drop k with
  | nil => rw [e] at h; simp [Rs.pChar, Rs.pFn] at h
  | cons c r =>
    rw [e] at h
    by_cases c0 : c = '0'
    · subst c0
      have h1 : 1 = t.length - k := by simpa [Rs.pChar, Rs.pFn] using h
      have h2 : r = [] := by
        have := congrArg List.length e
        rw [List.length_drop, List.length_cons] at this
        exact List.length_eq_zero_iff.mp (by omega)
      subst h2
      have h3 : t.toList.dropLast = t.toList.take k := by rw [List.dropLast_eq_take]; congr 1; omega
      apply String.toList_injective
      rw [String.toList_append, String.toList_ofList, h3]
      conv_lhs => rw [← List.take_append_drop k t.toList, e]
      rfl
    · simp [Rs.pChar, Rs.pFn, c0] at h

/-- A number is written with fifteen decimals, less some zeros at its end: no other digit is lost. -/
theorem q2_format_number (x : α) :
    ∃ k : Nat, Num.fixed 15 x = Gen.crs_text.format_number (α := α) x ++ String.ofList (List.replicate k '0') := by
  unfold Gen.crs_text.format_number
  simp only [Id.run]
  split
  · next dot _ =>
    have := range_inv_id [0:Rs.loopFuel] (fun _ (t : String) =>
        if ¬ (((Rs.endsWith t (Rs.pChar '0')) = true) ∧ ((Rs.slen t) > (dot + (2 : Int)))) then (pure (.done t) : Id (ForInStep String))
        else pure (.yield (String.ofList t.toList.dropLast)))
      (fun (t : String) => ∃ k : Nat, Num.fixed 15 x = t ++ String.ofList (List.replicate k '0'))
      (fun (t : String) => ∃ k : Nat, Num.fixed 15 x = t ++ String.ofList (List.replicate k '0')) ?_ ?_ (Num.fixed 15 x) ⟨0, by simp⟩
    · exact or_self_iff.mp this
    · intro i s t hs k
      by_cases c : ¬ (((Rs.endsWith s (Rs.pChar '0')) = true) ∧ ((Rs.slen s) > (dot + (2 : Int))))
      · rw [ite_eq_left c] at k; cases k
      · rw [ite_eq_right c] at k
        cases k
        obtain ⟨n, hn⟩ := hs
        refine ⟨n + 1, ?_⟩
        rw [hn]
        conv_lhs => rw [q2_drop_zero s (not_not.mp c).1]
        apply String.toList_injective
        simp [List.replicate_succ]
    · intro i s t hs k
      split at k <;> cases k
      exact hs
  · exact ⟨0, by simp [pure]⟩

/-- The ellipsoid is always written with two numbers, the semi-major axis first; with neither a flattening above zero nor a
semi-minor axis it is the sphere of that radius. -/
theorem q2_clause (s : Shape α) :
    (∃ (k : String) (v : α), (k = "rf" ∨ k = "b") ∧
      s.clause = "+a=" ++ Gen.crs_text.format_number (α := α) s.a ++ " +" ++ k ++ "=" ++ Gen.crs_text.format_number (α := α) v) ∧
    ((∀ r, s.rf = some r → ¬ r > 0.0) → s.b = none →
      s.clause = "+a=" ++ Gen.crs_text.format_number (α := α) s.a ++ " +b=" ++ Gen.crs_text.format_number (α := α) s.a) := by
  have e1 : (" +rf=" : String) = " +" ++ "rf" ++ "=" := by decide
  have e2 : (" +b=" : String) = " +" ++ "b" ++ "=" := by decide
  constructor
  · unfold Shape.clause
    split
    · next r _ => exact ⟨"rf", r, .inl rfl, by rw [e1]; simp only [String.append_assoc]⟩
    · split
      · next b _ => exact ⟨"b", b, .inr rfl, by rw [e2]; simp only [String.append_assoc]⟩
      · exact ⟨"b", s.a, .inr rfl, by rw [e2]; simp only [String.append_assoc]⟩
  · intro h k
    have : s.rf.filter (fun (rf : α) => decide (rf > (0.0 : α))) = none := by
      rw [Option.filter_eq_none_iff]; intro r hr; simpa using h r hr
    unfold Shape.clause
    rw [this, k]

end ProjModel.Q2CrsText
