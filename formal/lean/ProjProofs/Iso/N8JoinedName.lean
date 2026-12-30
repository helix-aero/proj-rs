import ProjProofs.LemmasC
import ProjProofs.Iso.M8Names
import ProjModel.Gen.iso19111.geodetic_ops.s00

/-! # The inverse of a name that joins several steps -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8JoinedName

open ProjModel Gen.iso19111

variable {α : Type} [Num α]

/-- `" + "` with something after it. -/
def sep (l : List Char) : Bool := decide (l[0]? = some ' ' ∧ l[1]? = some '+' ∧ l[2]? = some ' ' ∧ 3 < l.length)

/-- The cut of a text at each `" + "` that is not between quotes and that something follows. -/
def cut : Bool → List Char → String → Array String → Array String × String
  | _, [], cur, done => (done, cur)
  | true, c :: r, cur, done => cut (!decide (c = '\'')) r (cur.push c) done
  | false, c :: r, cur, done =>
    if sep (c :: r) = true then cut false (r.drop 2) "" (done.push cur)
    else cut (decide (c = '\'')) r (cur.push c) done
termination_by _ l => l.length

/-- The steps of a joined name. -/
def steps (name : String) : Array String :=
  let (done, cur) := cut false name.toList "" #[]
  if cur = "" then done else done.push cur

/-- One step, inverted: `Inverse of ` is taken off or put in front; an axis order change keeps its name. -/
def inv (t : String) : String :=
  match Rs.stripPrefix t (Rs.pStr "Inverse of ") with
  | some rest => rest
  | _ => if (t = "axis order change (2D)") ∨ (t = "axis order change (geographic3D horizontal)") then t else "Inverse of " ++ t

theorem via {σ β : Type} (x : Id σ) (k : σ → Id β) (G : β → Prop) (Q : σ → Prop) (h : Q (Id.run x))
    (g : ∀ s, Q s → G (Id.run (k s))) : G (Id.run (x >>= k)) := g _ h

/-- One step more at the end of the answer. -/
def glue (acc t : String) : String := if acc = "" then inv t else acc ++ " + " ++ inv t

theorem glue_loop (l : Array String) (f : String → String → Id (ForInStep String)) (h : ∀ t s, f t s = pure (.yield (glue s t))) (init : String) :
    Id.run (forIn l init f) = l.toList.foldl glue init := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h, List.foldl_cons]
    exact ih _

/-- The state of the first loop. -/
def Reach (name : String) (s : Array String × String × Bool × ℤ) : Prop :=
  0 ≤ s.2.2.2 ∧ s.2.2.2 ≤ name.toList.length ∧ cut s.2.2.1 (name.toList.drop s.2.2.2.toNat) s.2.1 s.1 = cut false name.toList "" #[]

/-- What the first loop leaves. -/
def Cut (name : String) (s : Array String × String × Bool × ℤ) : Prop := (s.1, s.2.1) = cut false name.toList "" #[]

theorem idx_chars (name : String) (k : ℤ) (h : k.toNat < name.toList.length) : Rs.idx (Rs.chars name) k = name.toList[k.toNat] := by
  unfold Rs.chars
  rw [LotC.idx_eq _ _ (by simpa using h)]
  simp

/-- `inverse_joined_name` cuts the name at each `" + "` that is not between quotes, and writes the steps from the last to the
first, each one inverted, for a name of fewer than a million characters. -/
theorem n8_inverse_joined_name (name : String) (h : name.toList.length < 1000000) :
    geodetic_ops.inverse_joined_name (α := α) name = (steps name).toList.reverse.foldl glue "" := by
  let G (r : String) : Prop := r = (steps name).toList.reverse.foldl glue ""
  change G _
  unfold geodetic_ops.inverse_joined_name
  dsimp only
  have size : (Rs.chars name).size = name.toList.length := by simp [Rs.chars]
  refine via _ _ G (Cut name) (LotC.while_inv Rs.loopFuel _ _ (Reach name) _
    (fun s => (name.toList.length - s.2.2.2).toNat) ⟨le_rfl, Int.natCast_nonneg _, rfl⟩ ?_ ?_) ?_
  · show ((name.toList.length : ℤ) - 0).toNat < 1000000
    omega
  · rintro - ⟨done, cur, q, i⟩ ⟨i0, i1, hr⟩
    dsimp only at i0 i1 hr ⊢
    simp only [Int.ofNat_eq_natCast, size]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le i0
    simp only [Int.toNat_natCast] at hr
    by_cases c0 : (k : ℤ) < name.toList.length
    · rw [ite_eq_right (not_not.2 c0)]
      have hk : k < name.toList.length := by omega
      have e0 : Rs.idx (Rs.chars name) (k : ℤ) = name.toList[k] := idx_chars name k (by simpa using hk)
      have ed := List.drop_eq_getElem_cons hk
      rw [ed] at hr
      have go : ∀ (q' : Bool), cut q' (name.toList.drop (k + 1)) (cur.push name.toList[k]) done = cut false name.toList "" #[] →
          Reach name (done, cur.push name.toList[k], q', (k : ℤ) + 1) := by
        intro q' hq
        refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
        dsimp only
        rw [show ((k : ℤ) + 1).toNat = k + 1 by omega]
        exact hq
      have dec : ((name.toList.length : ℤ) - ((k : ℤ) + 1)).toNat < ((name.toList.length : ℤ) - (k : ℤ)).toNat := by omega
      rw [e0]
      right
      cases q with
      | true =>
        rw [ite_eq_left rfl]
        rw [cut] at hr
        by_cases c1 : name.toList[k] = '\''
        · rw [ite_eq_left c1]
          exact ⟨_, rfl, go false (by simpa [c1] using hr), dec⟩
        · rw [ite_eq_right c1]
          exact ⟨_, rfl, go true (by simpa [c1] using hr), dec⟩
      | false =>
        rw [ite_eq_right (by decide)]
        rw [cut] at hr
        have hs : sep (name.toList[k] :: name.toList.drop (k + 1)) = true ↔
            (((k : ℤ) + 3 < name.toList.length ∧ name.toList[k] = ' ') ∧ Rs.idx (Rs.chars name) ((k : ℤ) + 1) = '+') ∧
              Rs.idx (Rs.chars name) ((k : ℤ) + 2) = ' ' := by
          rw [← ed]
          unfold sep
          simp only [decide_eq_true_eq, List.getElem?_drop, List.length_drop]
          by_cases big : k + 3 < name.toList.length
          · have e1 := idx_chars name ((k : ℤ) + 1) (by omega)
            have e2 := idx_chars name ((k : ℤ) + 2) (by omega)
            simp only [show ((k : ℤ) + 1).toNat = k + 1 by omega] at e1
            simp only [show ((k : ℤ) + 2).toNat = k + 2 by omega] at e2
            rw [e1, e2, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
            simp only [Option.some.injEq, add_zero]
            constructor
            · rintro ⟨a, b, c, d⟩; exact ⟨⟨⟨by omega, a⟩, b⟩, c⟩
            · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨b, c, d, by omega⟩
          · constructor
            · rintro ⟨_, _, _, d⟩; omega
            · rintro ⟨⟨⟨a, _⟩, _⟩, _⟩; omega
        by_cases c1 : sep (name.toList[k] :: name.toList.drop (k + 1)) = true
        · rw [ite_eq_left (hs.1 c1)]
          rw [ite_eq_left c1, List.drop_drop] at hr
          have big := (hs.1 c1).1.1.1
          refine ⟨_, rfl, ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
          dsimp only
          rw [show ((k : ℤ) + 2 + 1).toNat = k + 1 + 2 by omega]
          exact hr
        · rw [ite_eq_right (fun g => c1 (hs.2 g))]
          rw [ite_eq_right c1] at hr
          by_cases c2 : name.toList[k] = '\''
          · rw [ite_eq_left c2]
            exact ⟨_, rfl, go true (by simpa [c2] using hr), dec⟩
          · rw [ite_eq_right c2]
            exact ⟨_, rfl, go false (by simpa [c2] using hr), dec⟩
    · rw [ite_eq_left c0]
      refine Or.inl ⟨_, rfl, ?_⟩
      rw [List.drop_eq_nil_of_le (by omega)] at hr
      unfold Cut
      rw [← hr, cut]
  · rintro ⟨done, cur, q, i⟩ hs
    unfold Cut at hs
    dsimp only at hs ⊢
    have each : ∀ t s, (if ¬s.isEmpty = true then
                    match Rs.stripPrefix t (Rs.pStr "Inverse of ") with
                    | some rest => pure (ForInStep.yield (s ++ " + " ++ rest))
                    | _ =>
                      if t = "axis order change (2D)" ∨ t = "axis order change (geographic3D horizontal)" then
                        pure (ForInStep.yield (s ++ " + " ++ t))
                      else pure (ForInStep.yield (s ++ " + " ++ "Inverse of " ++ t))
                  else
                    match Rs.stripPrefix t (Rs.pStr "Inverse of ") with
                    | some rest => pure (ForInStep.yield (s ++ rest))
                    | _ =>
                      if t = "axis order change (2D)" ∨ t = "axis order change (geographic3D horizontal)" then
                        pure (ForInStep.yield (s ++ t))
                      else pure (ForInStep.yield (s ++ "Inverse of " ++ t)) : Id (ForInStep String)) = pure (.yield (glue s t)) := by
      intro t s
      unfold glue inv
      by_cases e : s = ""
      · subst e
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        cases Rs.stripPrefix t (Rs.pStr "Inverse of ") with
        | some r => simp
        | none => dsimp only; split <;> simp
      · rw [ite_eq_left (by simpa using e), ite_eq_right e]
        cases Rs.stripPrefix t (Rs.pStr "Inverse of ") with
        | some r => rfl
        | none =>
          dsimp only
          split
          · rfl
          · have : s ++ " + " ++ "Inverse of " ++ t = s ++ " + " ++ ("Inverse of " ++ t) := String.append_assoc
            rw [this]
    have hd : steps name = if cur = "" then done else done.push cur := by unfold steps; rw [← hs]
    by_cases e : cur = ""
    · rw [ite_eq_right (by simpa using e)]
      show _ = _
      rw [hd, ite_eq_left e, ← Array.toList_reverse]
      exact glue_loop _ _ each ""
    · rw [ite_eq_left (by simpa using e)]
      show _ = _
      rw [hd, ite_eq_right e, ← Array.toList_reverse]
      exact glue_loop _ _ each ""

/-! ## Twice is the name again -/

/-- Steps joined as the names of operations are. -/
def join : List String → String
  | [] => ""
  | [a] => a
  | a :: b :: l => a ++ " + " ++ join (b :: l)

/-- A step that a cut keeps whole. -/
def Simple (t : String) : Prop := t ≠ "" ∧ '\'' ∉ t.toList ∧ '+' ∉ t.toList

theorem cut_through (rest : List Char) (hr : rest[0]? ≠ some '+') : ∀ (t : List Char) (cur : String) (done : Array String),
    '\'' ∉ t → '+' ∉ t → cut false (t ++ rest) cur done = cut false rest (cur ++ String.ofList t) done := by
  intro t
  induction t with
  | nil => intro cur done _ _; simp
  | cons c t ih =>
    intro cur done h1 h2
    simp only [List.mem_cons, not_or] at h1 h2
    rw [List.cons_append, cut]
    have hs : ¬ sep (c :: (t ++ rest)) = true := by
      unfold sep
      simp only [decide_eq_true_eq, not_and]
      intro _ g
      exfalso
      cases t with
      | nil => exact hr (by simpa using g)
      | cons d t => simp at g; exact h2.2 (by simp [g])
    rw [ite_eq_right hs, decide_eq_false (Ne.symm h1.1), ih _ _ h1.2 h2.2]
    congr 1
    apply String.toList_injective
    simp

theorem join_head (l : List String) (h : ∀ t ∈ l, Simple t) (hl : l ≠ []) : ∃ c r, (join l).toList = c :: r := by
  have ne : ∀ t : String, t ≠ "" → ∃ c r, t.toList = c :: r := by
    intro t ht
    cases e : t.toList with
    | nil => exact absurd (String.toList_injective (by simpa using e)) ht
    | cons c r => exact ⟨c, r, rfl⟩
  match l, hl with
  | [a], _ => exact ne a (h a (by simp)).1
  | a :: b :: l, _ =>
    obtain ⟨c, r, e⟩ := ne a (h a (by simp)).1
    exact ⟨c, r ++ (" + " ++ join (b :: l)).toList, by simp [join, e]⟩

theorem cut_join : ∀ (l : List String) (done : Array String), (∀ t ∈ l, Simple t) → l ≠ [] →
    ∃ d c, cut false (join l).toList "" done = (d, c) ∧ c ≠ "" ∧ d.push c = done ++ l.toArray := by
  intro l
  induction l with
  | nil => intro _ _ h; exact absurd rfl h
  | cons a l ih =>
    intro done h _
    have ha := h a (by simp)
    cases l with
    | nil =>
      have := cut_through [] (by simp) a.toList "" done ha.2.1 ha.2.2
      rw [List.append_nil, cut] at this
      refine ⟨done, a, by simpa [join] using this, ha.1, by simp⟩
    | cons b l =>
      obtain ⟨c, r, e⟩ := join_head (b :: l) (fun t ht => h t (by simp [ht])) (by simp)
      have e1 : (join (a :: b :: l)).toList = a.toList ++ (' ' :: '+' :: ' ' :: (join (b :: l)).toList) := by simp [join]
      obtain ⟨d, x, h1, h2, h3⟩ := ih (done.push a) (fun t ht => h t (by simp [ht])) (by simp)
      refine ⟨d, x, ?_, h2, by rw [h3]; simp⟩
      rw [e1, cut_through _ (by simp) _ _ _ ha.2.1 ha.2.2, cut]
      have hs : sep (' ' :: '+' :: ' ' :: (join (b :: l)).toList) = true := by rw [e]; simp [sep]
      rw [ite_eq_left hs]
      simpa using h1

theorem steps_join (l : List String) (h : ∀ t ∈ l, Simple t) (hl : l ≠ []) : (steps (join l)).toList = l := by
  obtain ⟨d, c, h1, h2, h3⟩ := cut_join l #[] h hl
  unfold steps
  rw [h1]
  dsimp only
  rw [ite_eq_right h2, h3]
  simp

theorem glue_join : ∀ (l : List String) (acc : String), acc ≠ "" → l.foldl glue acc = join (acc :: l.map inv) := by
  intro l
  induction l with
  | nil => intro acc _; rfl
  | cons a l ih =>
    intro acc h
    have e : glue acc a = acc ++ " + " ++ inv a := ite_eq_right h
    have ne : acc ++ " + " ++ inv a ≠ "" := by
      intro g
      have := congrArg (fun s : String => s.toList.length) g
      simp at this
    rw [List.foldl_cons, e, ih _ ne]
    cases l <;> simp [join, String.append_assoc]

theorem glue_all (l : List String) (h : ∀ t ∈ l, inv t ≠ "") : l.foldl glue "" = join (l.map inv) := by
  cases l with
  | nil => rfl
  | cons a l => exact glue_join l (inv a) (h a (by simp))

/-- A step that is not inverted yet. -/
def Direct (t : String) : Prop := Simple t ∧ ¬ "Inverse of ".toList <+: t.toList

theorem inv_direct (t : String) (h : Direct t) : Simple (inv t) ∧ inv (inv t) = t := by
  have e : inv t = if (t = "axis order change (2D)") ∨ (t = "axis order change (geographic3D horizontal)") then t else "Inverse of " ++ t := by
    conv_lhs => unfold inv
    rw [M8Names.stripPrefix_none _ _ h.2]
  by_cases c : (t = "axis order change (2D)") ∨ (t = "axis order change (geographic3D horizontal)")
  · rw [ite_eq_left c] at e
    rw [e, e]
    exact ⟨h.1, rfl⟩
  · rw [ite_eq_right c] at e
    rw [e]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro g
      have := congrArg (fun s : String => s.toList.length) g
      simp at this
    · simpa using h.1.2.1
    · simpa using h.1.2.2
    · unfold inv
      rw [M8Names.stripPrefix_append]

/-- For steps without a quote nor a `+`, that are not already inverted: the inverse of their joined name is the names of
the inverted steps joined in the other order. -/
theorem n8_inverse_joined_steps (l : List String) (hl : l ≠ []) (h : ∀ t ∈ l, Direct t) (h1 : (join l).toList.length < 1000000) :
    geodetic_ops.inverse_joined_name (α := α) (join l) = join (l.reverse.map inv) := by
  rw [n8_inverse_joined_name _ h1, steps_join l (fun t ht => (h t ht).1) hl]
  exact glue_all _ (fun t ht => (inv_direct t (h t (by simpa using ht))).1.1)

/-- For the same steps, the inverse of the inverse is the name again. -/
theorem n8_inverse_joined_twice (l : List String) (hl : l ≠ []) (h : ∀ t ∈ l, Direct t) (h1 : (join l).toList.length < 1000000)
    (h2 : (join (l.reverse.map inv)).toList.length < 1000000) :
    geodetic_ops.inverse_joined_name (α := α) (geodetic_ops.inverse_joined_name (α := α) (join l)) = join l := by
  rw [n8_inverse_joined_steps l hl h h1, n8_inverse_joined_name _ h2, steps_join _ ?_ (by simpa using hl), ← List.map_reverse, List.reverse_reverse]
  · rw [glue_all]
    · congr 1
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun t ht => (inv_direct t (h t ht)).2
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      rw [(inv_direct u (h u hu)).2]
      exact (h u hu).1.1
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact (inv_direct u (h u (by simpa using hu))).1

end ProjModel.N8JoinedName
