import ProjProofs.LemmasC
import ProjModel.Gen.projsync

/-! # The files that `projsync` keeps -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.X4Select

open Gen.projsync LotC

variable {α : Type} [Num α]

/-- The files kept, of a list of decisions. -/
def x4_kept (d : Array (Decision α)) : List (Entry α) := d.toList.filterMap fun x => match x with | .Matched e => some e | _ => none

/-- The version `a` is not after the version `b`: the major numbers first, then the minor ones. -/
def x4_upto (a b : ℤ × ℤ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- The file is in the data of the version `d`: added in this version or before, and not yet removed. A version that cannot be read says nothing. -/
def X4In (d : ℤ × ℤ) (e : Entry α) : Prop :=
  (∀ t a, e.version_added = some t → version_pair (α := α) t = some a → x4_upto a d) ∧ (∀ t r, e.version_removed = some t → version_pair (α := α) t = some r → ¬ x4_upto r d)

/-- The words asked are in the text, or no word is asked. -/
def X4Asks (all : Bool) (word text : String) : Prop := all = true ∨ word.isEmpty = true ∨ Rs.contains text (Rs.pStr word) = true

/-- What a file must be to be kept for a query. -/
def X4Wanted (q : Query α) (data : Option (ℤ × ℤ)) (e : Entry α) : Prop :=
  (∀ d, data = some d → 0 < d.1 → q.version_filtering = .Apply → X4In d e) ∧ (∃ s, e.source_id = some s ∧ X4Asks q.all q.source_id s) ∧ X4Asks q.all q.area_of_use (e.area_of_use.getD "") ∧ X4Asks q.all q.file e.name ∧
    bbox_matches (α := α) e.geometry q = true

theorem x4_walk {σ β : Type} (l : List β) (f : β → σ → Id (ForInStep σ)) (m : σ → List β) (P : β → Prop) [DecidablePred P] (step : ∀ e s, ∃ t, f e s = .yield t ∧ m t = m s ++ if P e then [e] else []) :
    ∀ s, m (forIn (m := Id) l s f) = m s ++ l.filter (fun e => decide (P e)) := by
  induction l with
  | nil => intro s; simp
  | cons a l ih =>
    intro s
    obtain ⟨t, h1, h2⟩ := step a s
    rw [List.forIn_cons, h1]
    refine (ih t).trans ?_
    rw [h2, List.append_assoc, List.filter_cons]
    by_cases p : P a <;> simp [p]

/-- What `select` does of a file that is in the data: a helper, tied to the code in `x4_select`. -/
def x4_tail (query : Query α) (entry : Entry α) (s : Selection α) : Id (ForInStep (Selection α)) := do
  let mut selection := s
  let t'5 := !(selection.files.contains entry.name)
  selection := ({ selection with files := Rs.setPut (some Rs.cmpS) selection.files entry.name } : (Gen.projsync.Selection α))
  let u_names := t'5
  let some source_id := entry.source_id
    | return .yield selection
  let t'7 := !(selection.source_ids.contains source_id)
  selection := ({ selection with source_ids := Rs.setPut (some Rs.cmpS) selection.source_ids source_id } : (Gen.projsync.Selection α))
  let u_sources := t'7
  let area_of_use := entry.area_of_use.getD ""
  match entry.area_of_use with
  | some area =>
    let t'9 := !(selection.areas_of_use.contains area)
    selection := ({ selection with areas_of_use := Rs.setPut (some Rs.cmpS) selection.areas_of_use area } : (Gen.projsync.Selection α))
    let u_areas := t'9
  | _ =>
    pure ()
  let matches_source := (query.all || query.source_id.isEmpty) || (Rs.contains source_id (Rs.pStr query.source_id))
  if (¬ (query.source_id.isEmpty = true)) ∧ ((Rs.contains source_id (Rs.pStr query.source_id)) = true) then
    selection := ({ selection with found_source_id := true } : (Gen.projsync.Selection α))
  let matches_area := (query.all || query.area_of_use.isEmpty) || (Rs.contains area_of_use (Rs.pStr query.area_of_use))
  if (¬ (query.area_of_use.isEmpty = true)) ∧ ((Rs.contains area_of_use (Rs.pStr query.area_of_use)) = true) then
    selection := ({ selection with found_area_of_use := true } : (Gen.projsync.Selection α))
  let matches_file := (query.all || query.file.isEmpty) || (Rs.contains entry.name (Rs.pStr query.file))
  if (¬ (query.file.isEmpty = true)) ∧ ((Rs.contains entry.name (Rs.pStr query.file)) = true) then
    selection := ({ selection with found_file := true } : (Gen.projsync.Selection α))
  let matches_bbox := (Gen.projsync.bbox_matches (α := α)) entry.geometry query
  if (((matches_file = true) ∧ (matches_source = true)) ∧ (matches_area = true)) ∧ (matches_bbox = true) then
    selection := ({ selection with decisions := selection.decisions.push (Gen.projsync.Decision.Matched entry) } : (Gen.projsync.Selection α))
  return .yield selection

open Classical in
theorem x4_tail_eq (q : Query α) (e : Entry α) (s : Selection α) (K : Prop)
    (hK : K ↔ (∃ x, e.source_id = some x ∧ X4Asks q.all q.source_id x) ∧ X4Asks q.all q.area_of_use (e.area_of_use.getD "") ∧ X4Asks q.all q.file e.name ∧ bbox_matches (α := α) e.geometry q = true) : ∃ t, x4_tail q e s = .yield t ∧
    x4_kept t.decisions = x4_kept s.decisions ++ if K then [e] else [] := by
  have push : ∀ d : Array (Decision α), x4_kept (d.push (.Matched e)) = x4_kept d ++ [e] := fun d => by simp [x4_kept]
  have asks : ∀ word text, ((q.all || word.isEmpty) || Rs.contains text (Rs.pStr word)) = true ↔ X4Asks q.all word text := fun word text => by simp [X4Asks, or_assoc]
  unfold x4_tail
  simp only [id_pure, asks]
  cases hs : e.source_id with
  | none =>
    have k : ¬ K := fun h => by obtain ⟨⟨x, h, -⟩, -⟩ := hK.mp h; rw [hs] at h; cases h
    exact ⟨_, rfl, by rw [if_neg k, List.append_nil]⟩
  | some x =>
    by_cases r : ((X4Asks q.all q.file e.name ∧ X4Asks q.all q.source_id x) ∧ X4Asks q.all q.area_of_use (e.area_of_use.getD "")) ∧ bbox_matches (α := α) e.geometry q = true
    · simp only [if_pos r]
      have k : K := hK.mpr ⟨⟨x, hs, r.1.1.2⟩, r.1.2, r.1.1.1, r.2⟩
      simp only [if_pos k]
      cases e.area_of_use <;> dsimp only <;> split_ifs <;> exact ⟨_, rfl, push _⟩
    · simp only [if_neg r]
      have k : ¬ K := fun h => by
        obtain ⟨⟨y, h1, h2⟩, h3, h4, h5⟩ := hK.mp h
        obtain rfl : x = y := by rw [hs] at h1; simpa using h1
        exact r ⟨⟨⟨h4, h2⟩, h3⟩, h5⟩
      simp only [if_neg k, List.append_nil]
      cases e.area_of_use <;> dsimp only <;> split_ifs <;> exact ⟨_, rfl, rfl⟩

open Classical in
/-- The files kept are those of the index, in its order, that are in the data of the version told, have a source, hold the words asked in their name, their source and their area of use, and have an area that the query accepts. -/
theorem x4_select (index : Index α) (q : Query α) (data : Option (ℤ × ℤ)) : x4_kept (select index q data).decisions = index.entries.toList.filter fun e => decide (X4Wanted q data e) := by
  unfold select
  simp only [id_run, id_pure]
  rw [← Array.forIn_toList]
  refine (x4_walk index.entries.toList _ (fun s : Selection α => x4_kept s.decisions) (X4Wanted q data) ?_ _).trans ?_
  · intro e s
    have wanted : (∀ d, data = some d → 0 < d.1 → q.version_filtering = .Apply → X4In d e) → ∃ t, x4_tail q e s = .yield t ∧ x4_kept t.decisions = x4_kept s.decisions ++ if X4Wanted q data e then [e] else [] := by
      intro h
      exact x4_tail_eq q e s (X4Wanted q data e) ⟨fun h => h.2, fun k => ⟨h, k⟩⟩
    have no : ∀ d, data = some d → 0 < d.1 → q.version_filtering = .Apply → ¬ X4In d e → ¬ X4Wanted q data e := fun d h1 h2 h3 h4 h5 => h4 (h5.1 d h1 h2 h3)
    cases hd : data.filter (fun x => decide (x.1 > 0) && decide (q.version_filtering = VersionFiltering.Apply)) with
    | none =>
      refine wanted fun d h1 h2 h3 => ?_
      rw [h1] at hd
      simp [Option.filter, h2, h3] at hd
    | some d =>
      obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨M, m⟩ := d
      have only : ∀ d, data = some d → d = (M, m) := fun d h => by rw [h1] at h; simpa using h.symm
      have go : (∀ t r, e.version_removed = some t → version_pair (α := α) t = some r → ¬ x4_upto r (M, m)) → (∀ t a, e.version_added = some t → version_pair (α := α) t = some a → x4_upto a (M, m)) →
          ∃ t, x4_tail q e s = .yield t ∧ x4_kept t.decisions = x4_kept s.decisions ++ if X4Wanted q data e then [e] else [] :=
        fun a b => wanted fun d h _ _ => by rw [only d h]; exact ⟨b, a⟩
      have old : ∀ t r, e.version_removed = some t → version_pair (α := α) t = some r → x4_upto r (M, m) → ∃ u : Selection α, (.yield { s with decisions := s.decisions.push (.Removed e t) } : ForInStep (Selection α)) = .yield u ∧
          x4_kept u.decisions = x4_kept s.decisions ++ if X4Wanted q data e then [e] else [] := fun t r a b c =>
        ⟨_, rfl, by rw [if_neg (no _ h1 h2.1 h2.2 fun h => h.2 t r a b c)]; simp [x4_kept]⟩
      have late : ∀ t a, e.version_added = some t → version_pair (α := α) t = some a → ¬ x4_upto a (M, m) → ∃ u : Selection α, (.yield { s with decisions := s.decisions.push (.TooRecent e t) } : ForInStep (Selection α)) = .yield u ∧
          x4_kept u.decisions = x4_kept s.decisions ++ if X4Wanted q data e then [e] else [] := fun t r a b c =>
        ⟨_, rfl, by rw [if_neg (no _ h1 h2.1 h2.2 fun h => c (h.1 t r a b))]; simp [x4_kept]⟩
      have second : (∀ t a, e.version_added = some t → version_pair (α := α) t = some a → x4_upto a (M, m)) → ∃ u, (match e.version_removed with
          | some version => match version_pair (α := α) version with
            | some (a, b) => if M > a ∨ M = a ∧ m ≥ b then (.yield { s with decisions := s.decisions.push (.Removed e version) } : Id (ForInStep (Selection α))) else x4_tail q e s
            | _ => x4_tail q e s
          | _ => x4_tail q e s) = .yield u ∧ x4_kept u.decisions = x4_kept s.decisions ++ if X4Wanted q data e then [e] else [] := by
        intro first
        cases r1 : e.version_removed with
        | none => exact go (fun t r a _ => by rw [r1] at a; cases a) first
        | some t =>
          dsimp only
          cases r2 : version_pair (α := α) t with
          | none => exact go (fun t' r a b => by rw [r1] at a; cases a; rw [r2] at b; cases b) first
          | some p =>
            obtain ⟨a, b⟩ := p
            dsimp only
            by_cases c : M > a ∨ M = a ∧ m ≥ b
            · rw [if_pos c]
              exact old t (a, b) r1 r2 (by unfold x4_upto; dsimp only; omega)
            · rw [if_neg c]
              refine go (fun t' r h1 h2 => ?_) first
              rw [r1] at h1; cases h1; rw [r2] at h2; cases h2
              unfold x4_upto; dsimp only; omega
      dsimp only
      cases r1 : e.version_added with
      | none => exact second fun t r a _ => by rw [r1] at a; cases a
      | some t =>
        dsimp only
        cases r2 : version_pair (α := α) t with
        | none => exact second fun t' r a b => by rw [r1] at a; cases a; rw [r2] at b; cases b
        | some p =>
          obtain ⟨a, b⟩ := p
          dsimp only
          by_cases c : M < a ∨ M = a ∧ m < b
          · rw [if_pos c]
            exact late t (a, b) r1 r2 (by unfold x4_upto; dsimp only; omega)
          · rw [if_neg c]
            refine second fun t' r h1 h2 => ?_
            rw [r1] at h1; cases h1; rw [r2] at h2; cases h2
            unfold x4_upto; dsimp only; omega
  · simp [x4_kept]

/-! ## Versions -/

/-- The number that decimal digits write. -/
def x4_value (l : List Char) : ℤ := l.foldl (fun n c => n * 10 + ((c.toNat : ℤ) - 48)) 0

def X4Digits (l : List Char) : Prop := l ≠ [] ∧ ∀ c ∈ l, 48 ≤ c.toNat ∧ c.toNat ≤ 57

theorem x4_front (l : List Char) (h : X4Digits l) : ∃ c t, l = c :: t ∧ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil h.1
  exact ⟨c, t, rfl, h.2 c (by simp)⟩

theorem x4_other (c d : Char) (h : 48 ≤ c.toNat ∧ c.toNat ≤ 57) (hd : d.toNat < 48) : (c == d) = false := by
  rw [beq_eq_false_iff_ne]
  rintro rfl
  omega

theorem x4_atoi (l : List Char) (h : X4Digits l) (small : x4_value l < 2 ^ 63) : atoi (α := α) (String.ofList l) = x4_value l := by
  obtain ⟨c, t, e, hc⟩ := x4_front l h
  have ws : Rs.isWs c = false := by
    unfold Rs.isWs
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    omega
  have trim : Rs.trimStart (String.ofList l) = String.ofList l := by
    unfold Rs.trimStart Rs.dropWs
    rw [String.toList_ofList, e, List.dropWhile_cons_of_neg (by simp [ws])]
  have strip : ∀ d : Char, d.toNat < 48 → Rs.stripPrefix (String.ofList l) (Rs.pChar d) = none := by
    intro d hd
    unfold Rs.stripPrefix Rs.pChar Rs.pFn
    rw [String.toList_ofList, e]
    simp only [x4_other c d hc hd]
    rfl
  have all : (Rs.takeWhileA (fun x => Rs.isDigit (Rs.cp x)) (Rs.chars (String.ofList l))).toList = l := by
    unfold Rs.takeWhileA Rs.chars
    rw [String.toList_ofList, List.takeWhile_toArray, List.takeWhile_eq_self_iff.mpr]
    intro x hx
    have := h.2 x hx
    unfold Rs.isDigit Rs.cp
    simp; omega
  have fold : ∀ (m : List Char) (n : ℕ), (∀ c ∈ m, 48 ≤ c.toNat ∧ c.toNat ≤ 57) → ((m.foldl (fun n c => 10 * n + (c.toNat - 48)) n : ℕ) : ℤ) = m.foldl (fun n c => n * 10 + ((c.toNat : ℤ) - 48)) (n : ℤ) := by
    intro m
    induction m with
    | nil => intro n _; rfl
    | cons c m ih =>
      intro n h
      have hc := h c (by simp)
      rw [List.foldl_cons, List.foldl_cons, ih _ fun d hd => h d (by simp [hd])]
      congr 1
      push_cast [Nat.cast_sub hc.1]
      ring
  have num : ∃ n : ℕ, Rs.digits l = some n ∧ (n : ℤ) = x4_value l := by
    refine ⟨_, ?_, fold l 0 h.2⟩
    unfold Rs.digits
    rw [if_neg]
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.isEmpty_eq_false_iff, Bool.not_eq_false', List.all_eq_true]
    refine ⟨h.1, fun x hx => ?_⟩
    have := h.2 x hx
    unfold Rs.isDigit Rs.cp
    simp; omega
  have int : Rs.parseInt (-2 ^ 63) (2 ^ 63 - 1) (String.ofList l) = .ok (x4_value l) := by
    obtain ⟨n, n1, n2⟩ := num
    have c1 : c ≠ '+' := by rintro rfl; exact absurd hc.1 (by decide)
    have c2 : c ≠ '-' := by rintro rfl; exact absurd hc.1 (by decide)
    unfold Rs.parseInt
    rw [String.toList_ofList]
    subst e
    dsimp only
    split
    · rename_i x q
      split at q
      · rename_i k; cases k; exact absurd rfl c1
      · rename_i k; cases k; exact absurd rfl c2
      · rw [n1] at q
        have q' : (n : ℤ) = x := by simpa using q
        rw [if_pos ⟨by omega, by omega⟩, ← q', n2]
    · rename_i q
      split at q
      · rename_i k; cases k; exact absurd rfl c1
      · rename_i k; cases k; exact absurd rfl c2
      · rw [n1] at q; cases q
  unfold atoi
  dsimp only
  rw [trim, strip '-' (by decide), strip '+' (by decide)]
  dsimp only [Option.getD_none]
  rw [all, int]
  simp [Except.toOption]

/-- A version `M.m`, or `M.m` and more after another dot, is read as its two numbers: so 1.9 comes before 1.10. -/
theorem x4_version (a b r : List Char) (ha : X4Digits a) (hb : X4Digits b) (sa : x4_value a < 2 ^ 63) (sb : x4_value b < 2 ^ 63) (hr : r = [] ∨ ∃ t, r = '.' :: t) :
    version_pair (α := α) (String.ofList (a ++ '.' :: (b ++ r))) = some (x4_value a, x4_value b) := by
  have find : ∀ (l t : List Char) (k : ℕ), X4Digits l ∨ l = [] → Rs.locate (Rs.pChar '.') (l ++ '.' :: t) k = some (k + l.length, 1) := by
    intro l
    induction l with
    | nil => intro t k _; unfold Rs.locate Rs.pChar Rs.pFn; simp
    | cons c l ih =>
      intro t k h
      have hl : X4Digits (c :: l) := by simpa using h
      unfold Rs.locate
      have : Rs.pChar '.' (c :: l ++ '.' :: t) = none := by
        unfold Rs.pChar Rs.pFn
        rw [List.cons_append]
        simp only [x4_other c '.' (hl.2 c (by simp)) (by decide)]
        rfl
      rw [this]
      dsimp only [List.cons_append]
      rw [ih t (k + 1) (by by_cases q : l = []; exact .inr q; exact .inl ⟨q, fun d hd => hl.2 d (by simp [hd])⟩), List.length_cons]
      congr 2; omega
  have parts : ∃ rest, Rs.split (String.ofList (a ++ '.' :: (b ++ r))) (Rs.pChar '.') = (String.ofList a :: String.ofList b :: rest).toArray := by
    unfold Rs.split
    rw [String.length_ofList, String.toList_ofList]
    obtain ⟨n, hn⟩ : ∃ n, (a ++ '.' :: (b ++ r)).length = n + 2 := ⟨a.length + (b ++ r).length - 1, by
      have := List.length_pos_iff.mpr ha.1; simp; omega⟩
    rw [hn, Rs.splitGo, find a _ 0 (.inl ha)]
    dsimp only
    rw [show List.take (0 + a.length) (a ++ '.' :: (b ++ r)) = a by simp, show List.drop (0 + a.length + 1) (a ++ '.' :: (b ++ r)) = b ++ r by simp [List.drop_append], Rs.splitGo]
    rcases hr with rfl | ⟨t, rfl⟩
    · have none' : ∀ (l : List Char) (k : ℕ), (∀ c ∈ l, 48 ≤ c.toNat ∧ c.toNat ≤ 57) → Rs.locate (Rs.pChar '.') l k = none := by
        intro l
        induction l with
        | nil => intro k _; rfl
        | cons c l ih =>
          intro k h
          unfold Rs.locate Rs.pChar Rs.pFn
          simp only [x4_other c '.' (h c (by simp)) (by decide)]
          exact ih _ fun d hd => h d (by simp [hd])
      rw [List.append_nil, none' b 0 hb.2]
      exact ⟨[], rfl⟩
    · rw [find b _ 0 (.inl hb)]
      dsimp only
      rw [show List.take (0 + b.length) (b ++ '.' :: t) = b by simp]
      exact ⟨_, rfl⟩
  obtain ⟨rest, hp⟩ := parts
  unfold version_pair
  dsimp only
  rw [hp]
  have g0 : Rs.getO (String.ofList a :: String.ofList b :: rest).toArray 0 = some (String.ofList a) := rfl
  have g1 : Rs.getO (Rs.slice (String.ofList a :: String.ofList b :: rest).toArray 1 (Int.ofNat (String.ofList a :: String.ofList b :: rest).toArray.size)) 0 = some (String.ofList b) := by
    unfold Rs.getO Rs.slice
    simp
  rw [g0, g1]
  simp only [Option.bind_eq_bind, Option.bind_some, x4_atoi a ha sa, x4_atoi b hb sb]

end ProjModel.X4Select
