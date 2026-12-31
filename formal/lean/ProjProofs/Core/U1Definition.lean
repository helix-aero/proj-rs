import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: the layout of a definition, and its axis of heights -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Definition

open Gen.bin.cs2cs Gen.height_axis LotC

variable {α : Type} [Num α]

theorem u1_locate_pre (c : Char) (l : List Char) : ∀ k j n, Rs.locate (Rs.pChar c) l k = some (j, n) → ∃ a b, l = a ++ c :: b ∧ j = k + a.length ∧ n = 1 ∧ c ∉ a := by
  induction l with
  | nil => intro k j n h; simp [Rs.locate, Rs.pChar, Rs.pFn] at h
  | cons x l ih =>
    intro k j n h
    rw [Rs.locate] at h
    by_cases q : x = c
    · subst q
      simp [Rs.pChar, Rs.pFn] at h
      exact ⟨[], l, rfl, by simp [h.1], h.2.symm, by simp⟩
    · have e : Rs.pChar c (x :: l) = none := by simp [Rs.pChar, Rs.pFn, q]
      rw [e] at h
      obtain ⟨a, b, rfl, hj, hn, ha⟩ := ih _ _ _ h
      exact ⟨x :: a, b, rfl, by simp [hj]; omega, hn, by simp [ha, Ne.symm q]⟩

/-- A text cut at the first `c`. -/
theorem u1_split_once (s a b : String) (c : Char) (h : Rs.splitOnce s (Rs.pChar c) = some (a, b)) : s.toList = a.toList ++ c :: b.toList ∧ c ∉ a.toList := by
  unfold Rs.splitOnce at h
  cases e : Rs.locate (Rs.pChar c) s.toList 0 with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨j, n⟩ := p
    rw [e] at h
    obtain ⟨x, y, hs, hj, hn, hx⟩ := u1_locate_pre c _ _ _ _ e
    have h := Option.some.inj h
    dsimp only at h
    rw [hs, hj, hn, Nat.zero_add] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    subst h1; subst h2
    rw [hs, String.toList_ofList, String.toList_ofList]
    simp [hx, List.drop_append]

theorem u1_trim_mem (s : String) (c : Char) (h : c ∈ (Rs.trim s).toList) : c ∈ s.toList := by
  unfold Rs.trim Rs.trimEnd Rs.trimStart Rs.dropWs at h
  rw [String.toList_ofList, String.toList_ofList, List.mem_reverse] at h
  have h1 := (List.dropWhile_sublist _).subset h
  rw [List.mem_reverse] at h1
  exact (List.dropWhile_sublist _).subset h1

theorem u1_dated (d t : String) (e : α) (h : dated_text d = some (t, e)) : '@' ∈ d.toList ∧ '@' ∉ t.toList ∧ ∀ c ∈ t.toList, c ∈ d.toList := by
  unfold dated_text at h
  dsimp only [bind, Option.bind] at h
  cases hs : Rs.splitOnce d (Rs.pChar '@') with
  | none => rw [hs] at h; exact absurd h.symm (Option.some_ne_none _)
  | some p =>
    obtain ⟨a, b⟩ := p
    obtain ⟨h1, h2⟩ := u1_split_once _ _ _ _ hs
    have ht : t = Rs.trim a := by
      rw [hs] at h
      dsimp only at h
      by_cases q : projish (α := α) d = true
      · rw [ite_eq_left q] at h; exact absurd h.symm (Option.some_ne_none _)
      rw [ite_eq_right q] at h
      cases hd : Gen.iso19111.factory.DatabaseContext.create (α := α) with
      | error e => rw [hd] at h; exact absurd h.symm (Option.some_ne_none _)
      | ok db =>
        rw [hd] at h
        dsimp only [Except.toOption] at h
        split at h
        · next x m _ =>
          revert h
          cases m.coordinate_epoch with
          | none => intro h; exact absurd h.symm (Option.some_ne_none _)
          | some y => intro h; exact (Prod.mk.inj (Option.some.inj h)).1.symm
        · exact absurd h.symm (Option.some_ne_none _)
    subst ht
    refine ⟨by rw [h1]; simp, fun m => h2 (u1_trim_mem _ _ m), fun c hc => ?_⟩
    rw [h1]; exact List.mem_append_left _ (u1_trim_mem _ _ hc)

theorem u1_compound (d t : String) (h : compound_notation (α := α) d = some t) : '+' ∈ d.toList ∧ '+' ∉ t.toList ∧ ∀ c ∈ t.toList, c ∈ d.toList := by
  unfold compound_notation at h
  dsimp only [bind, Option.bind] at h
  split at h
  · exact absurd h.symm (Option.some_ne_none _)
  cases hs : Rs.splitOnce (Rs.trim d) (Rs.pChar '+') with
  | none => rw [hs] at h; exact absurd h.symm (Option.some_ne_none _)
  | some p =>
    obtain ⟨a, b⟩ := p
    obtain ⟨h1, h2⟩ := u1_split_once _ _ _ _ hs
    have ht : a = t := by
      rw [hs] at h
      dsimp only at h
      split at h
      · exact absurd h.symm (Option.some_ne_none _)
      revert h
      cases first_auth (α := α) a with
      | none => intro h; exact absurd h.symm (Option.some_ne_none _)
      | some y => intro h; exact Option.some.inj h
    subst ht
    refine ⟨u1_trim_mem _ _ (by rw [h1]; simp), h2, fun c hc => u1_trim_mem _ _ ?_⟩
    rw [h1]; exact List.mem_append_left _ hc

/-- What a definition looks like, `ask` being the answer for a shorter text, in this order: a text with an epoch has the axis order of the text without it, no layout and no moving datum; a text of a CRS is read as this CRS; a PROJ string by its projection; `init=` by its row in the database, with no layout when a geoid model comes with it or when its angles are not in degrees; `horizontal+vertical` is its horizontal part with no layout; `registry:code` is its row; anything else is a name. -/
def u1_look (ask : String → Side α) (self : Catalog α) (d : String) : Side α :=
  match dated_text (α := α) d with
  | some (text, _) => { ask text with layout := .Other, dynamic := false }
  | none => match object_text (α := α) d with
    | some crs => side_of crs
    | none => match explicit_proj (α := α) d with
      | some name => layout_from_proj name d
      | none => match init_authority (α := α) d with
        | some (auth, code) =>
          if ((Rs.words d).any (fun token => Rs.startsWith (Rs.trimStartMatches token (Rs.pChar '+')) (Rs.pStr "geoidgrids=")) ||
              (match (self.authority auth code).layout with | .AngularLongLat _ => true | _ => false)) = true then
            { self.authority auth code with layout := .Other } else self.authority auth code
        | none => match compound_notation (α := α) d with
          | some horizontal => { ask horizontal with layout := .Other }
          | none => match first_auth (α := α) d with
            | some (auth, code) => self.authority auth code
            | none => self.by_name (Rs.trim d)

theorem u1_layout_once (rec' : Catalog α → String → Side α) (self : Catalog α) (d : String) : Catalog.layout.once rec' self d = u1_look (rec' self) self d := by
  unfold Catalog.layout.once u1_look
  cases dated_text (α := α) d with
  | some p => rfl
  | none =>
    dsimp only
    cases object_text (α := α) d with
    | some crs => rfl
    | none =>
      dsimp only
      cases explicit_proj (α := α) d with
      | some name => rfl
      | none =>
        dsimp only
        cases init_authority (α := α) d with
        | some p =>
          obtain ⟨auth, code⟩ := p
          dsimp only
          generalize self.authority auth code = side
          generalize (Rs.words d).any _ = g
          obtain ⟨l, y, f⟩ := side
          cases g <;> cases l <;> rfl
        | none =>
          dsimp only
          cases compound_notation (α := α) d with
          | some h => rfl
          | none =>
            dsimp only
            cases first_auth (α := α) d with
            | none => (generalize self.by_name (Rs.trim d) = side; rfl)
            | some p => (obtain ⟨auth, code⟩ := p; dsimp only; generalize self.authority auth code = side; rfl)

theorem u1_look_congr (r r' : String → Side α) (self : Catalog α) (d : String) (h1 : ∀ t e, dated_text (α := α) d = some (t, e) → r t = r' t)
    (h2 : ∀ t, compound_notation (α := α) d = some t → r t = r' t) : u1_look r self d = u1_look r' self d := by
  unfold u1_look
  cases e : dated_text (α := α) d with
  | some p => dsimp only; rw [h1 p.1 p.2 e]
  | none =>
    dsimp only
    cases e' : compound_notation (α := α) d with
    | some t => dsimp only; rw [h2 t e']
    | none => dsimp only

/-- How many of `@` and `+` a text holds: 0, 1 or 2. -/
def u1_marks (d : String) : ℕ := (if '@' ∈ d.toList then 1 else 0) + (if '+' ∈ d.toList then 1 else 0)

theorem u1_deep_stable (self : Catalog α) (k : ℕ) : ∀ (d : String) (n m : ℕ), u1_marks d < k → k ≤ n → k ≤ m →
    Catalog.layout.deep n self d = Catalog.layout.deep m self d := by
  induction k with
  | zero => intro d n m h; omega
  | succ k ih =>
    intro d n m h hn hm
    obtain ⟨n, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
    rw [Catalog.layout.deep, Catalog.layout.deep]
    dsimp only
    rw [u1_layout_once, u1_layout_once]
    refine u1_look_congr _ _ self d (fun t e he => ih t n m ?_ (by omega) (by omega)) (fun t he => ih t n m ?_ (by omega) (by omega))
    · obtain ⟨a, b, c⟩ := u1_dated d t e he
      unfold u1_marks at h ⊢
      rw [ite_eq_left a] at h; rw [ite_eq_right b]
      by_cases q : '+' ∈ t.toList
      · rw [ite_eq_left (c _ q)] at h; rw [ite_eq_left q]; omega
      · rw [ite_eq_right q]; omega
    · obtain ⟨a, b, c⟩ := u1_compound d t he
      unfold u1_marks at h ⊢
      rw [ite_eq_left a] at h; rw [ite_eq_right b]
      by_cases q : '@' ∈ t.toList
      · rw [ite_eq_left (c _ q)] at h; rw [ite_eq_left q]; omega
      · rw [ite_eq_right q]; omega

/-- The layout of a definition is `u1_look`, which asks the layout of a shorter text at most twice: the search always ends, and the bound of the model is never met. -/
theorem u1_layout (self : Catalog α) (d : String) : self.layout d = u1_look self.layout self d := by
  have k : ∀ t : String, Catalog.layout.deep Rs.loopFuel self t = Catalog.layout self t := by
    intro t
    have e : Catalog.layout self t = Catalog.layout.deep (Rs.loopFuel + 1) self t := by rw [Catalog.layout.deep]; rfl
    rw [e]
    refine u1_deep_stable self 3 t _ _ ?_ (by unfold Rs.loopFuel; omega) (by unfold Rs.loopFuel; omega)
    unfold u1_marks; split_ifs <;> omega
  have e : self.layout d = u1_look (Catalog.layout.deep Rs.loopFuel self) self d := by
    rw [← u1_layout_once]; rfl
  rw [e]
  exact u1_look_congr _ _ self d (fun t _ _ => k t) (fun t _ => k t)

/-- The word is `axis=` and three letters of which the last is `d`, signs `+` aside. -/
def u1_down (word : String) : Bool :=
  ((Rs.stripPrefix (Rs.trimStartMatches word (Rs.pChar '+')) (Rs.pStr "axis=")).map fun axis => decide (Rs.slen axis = 3) && Rs.endsWith axis (Rs.pChar 'd')).getD false

/-- The word is a step of a pipeline or an exchange of axes. -/
def u1_step (word : String) : Prop := Rs.trimStartMatches word (Rs.pChar '+') = "step" ∨ Rs.trimStartMatches word (Rs.pChar '+') = "proj=axisswap"

/-- The heights of a PROJ string point down exactly when it has a projection, no step and no exchange of axes, and a word `axis=..d`. Then this word, and it alone, has its last letter changed to `u`; every other word, the spaces and the order are kept. Any other text comes back as it was, with the heights up. -/
theorem u1_height_split (definition : String) :
    ((∃ word ∈ (Rs.split definition (Rs.pChar ' ')).toList, Rs.startsWith (Rs.trimStartMatches word (Rs.pChar '+')) (Rs.pStr "proj=") = true) ∧
      (∀ word ∈ (Rs.split definition (Rs.pChar ' ')).toList, ¬ u1_step word) ∧ (∃ word ∈ (Rs.split definition (Rs.pChar ' ')).toList, u1_down word = true) →
      HeightAxis.split (α := α) definition = (.Down, " ".intercalate ((Rs.split definition (Rs.pChar ' ')).toList.map fun word =>
        if u1_down word then Rs.sliceStr word 0 (Rs.slen word - 1) ++ "u" else word))) ∧
    (¬ ((∃ word ∈ (Rs.split definition (Rs.pChar ' ')).toList, Rs.startsWith (Rs.trimStartMatches word (Rs.pChar '+')) (Rs.pStr "proj=") = true) ∧
      (∀ word ∈ (Rs.split definition (Rs.pChar ' ')).toList, ¬ u1_step word) ∧ (∃ word ∈ (Rs.split definition (Rs.pChar ' ')).toList, u1_down word = true)) →
      HeightAxis.split (α := α) definition = (.Up, definition)) := by
  have st : ∀ word : String, (match Rs.trimStartMatches word (Rs.pChar '+') with | "step" | "proj=axisswap" => true | _ => false) = true ↔ u1_step word := by
    intro w; unfold u1_step; split <;> simp_all
  unfold HeightAxis.split
  dsimp only
  generalize Rs.split definition (Rs.pChar ' ') = words
  have g : ((¬ ((words.any (fun (word : String) => Rs.startsWith (Rs.trimStartMatches word (Rs.pChar '+')) (Rs.pStr "proj="))) = true)) ∨
      ((words.any (fun (word : String) => match Rs.trimStartMatches word (Rs.pChar '+') with | "step" | "proj=axisswap" => true | _ => false)) = true)) ∨ (¬ ((words.any (fun (word : String) => u1_down word)) = true)) ↔
      ¬ ((∃ word ∈ words.toList, Rs.startsWith (Rs.trimStartMatches word (Rs.pChar '+')) (Rs.pStr "proj=") = true) ∧ (∀ word ∈ words.toList, ¬ u1_step word) ∧ (∃ word ∈ words.toList, u1_down word = true)) := by
    rw [Array.any_eq_true', Array.any_eq_true', Array.any_eq_true']
    simp only [st, Array.mem_toList_iff, not_and_or, or_assoc, not_forall, not_not, exists_prop]
  constructor
  · intro h
    refine (ite_eq_right (fun q => g.1 q h)).trans ?_
    show (HeightAxis.Down, " ".intercalate (words.map _).toList) = _
    rw [Array.toList_map]; rfl
  · intro h
    exact ite_eq_left (g.2 h)

theorem u1_slen_ofList (l : List Char) : Rs.slen (String.ofList l) = (Rs.bytesOf l : Int) := by
  have : (String.ofList l).utf8ByteSize = Rs.bytesOf l := by
    induction l with
    | nil => rfl
    | cons c r ih =>
      rw [show String.ofList (c :: r) = String.singleton c ++ String.ofList r by
        rw [show c :: r = [c] ++ r from rfl, String.ofList_append, ← String.singleton_eq_ofList]]
      rw [String.utf8ByteSize_append, ih, String.utf8ByteSize_singleton]
      simp [Rs.bytesOf]
  unfold Rs.slen; exact_mod_cast this

theorem u1_takeBytes_append (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [hb, hn, List.cons_append, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

/-- The cut of `u1_height_split` takes the last letter `d` and nothing else. -/
theorem u1_cut_last (a : String) : Rs.sliceStr (a ++ "d") 0 (Rs.slen (a ++ "d") - 1) = a := by
  have e : a ++ "d" = String.ofList (a.toList ++ ['d']) := by apply String.toList_inj.1; simp
  have n : Rs.slen (a ++ "d") - 1 = Rs.bytesOf a.toList := by
    rw [e, u1_slen_ofList]; unfold Rs.bytesOf; rw [List.map_append, List.sum_append]
    have : ((['d'].map Char.utf8Size).sum : ℕ) = 1 := by decide
    rw [this]; push_cast; omega
  rw [n]
  unfold Rs.sliceStr Rs.getStr
  rw [ite_eq_right (by simp), Int.toNat_natCast, e, String.toList_ofList, u1_takeBytes_append]
  have z : Rs.takeBytes (a.toList ++ ['d']) (0 : Int).toNat = some [] := by cases a.toList <;> rfl
  rw [z]
  simp

end ProjModel.U1Definition
