import ProjProofs.LemmasC
import ProjModel.Gen.projsync

/-! # `projsync`: the files a query asks for -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6Projsync

open Gen.projsync LotC

variable {α : Type} [Num α]

/-! ## Boxes, over the reals -/

theorem box_cases (w s e n : ℝ) : Bbox.new w s e n =
    if 180 < w ∧ w < e then ⟨w - 360, s, e - 360, n⟩
    else if w < -180 ∧ w < e then ⟨w + 360, s, e + 360, n⟩
    else if (|w| < 180 ∧ |e| < 180) ∧ e < w then ⟨w, s, e + 360, n⟩
    else ⟨w, s, e, n⟩ := by
  unfold Bbox.new
  simp only [id_run, id_pure, num_lt, num_gt, num_sub, num_add]
  have a : ∀ x : ℝ, Num.abs x = |x| := fun _ => rfl
  have h1 : (180.0 : ℝ) = 180 := by norm_num
  have h2 : (-180.0 : ℝ) = -180 := by norm_num
  have h3 : (360.0 : ℝ) = 360 := by norm_num
  simp only [a, h1, h2, h3]

/-- A query box is moved by whole turns: a box that does not cross the antimeridian keeps its width, one that does
(east below west, both inside a turn) gets the width it has across it. The latitudes are kept. -/
theorem m6_bbox_new (w s e n : ℝ) :
    (Bbox.new w s e n).south = s ∧ (Bbox.new w s e n).north = n ∧
      (w < e → (Bbox.new w s e n).east - (Bbox.new w s e n).west = e - w) ∧
      (|w| < 180 → |e| < 180 → e < w → (Bbox.new w s e n).west = w ∧ (Bbox.new w s e n).east = e + 360) ∧
      (-540 ≤ w → w ≤ 540 → w < e → -180 ≤ (Bbox.new w s e n).west ∧ (Bbox.new w s e n).west ≤ 180) := by
  rw [box_cases]
  split
  · next h => refine ⟨rfl, rfl, fun _ => by ring, fun h1 _ h3 => absurd h.2 (by linarith), fun h1 h2 _ => ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith [h.1]
  · next h =>
    split
    · next h' => refine ⟨rfl, rfl, fun _ => by ring, fun h1 _ h3 => absurd h'.2 (by linarith), fun h1 h2 _ => ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith [h'.1]
    · next h' =>
      split
      · next k => exact ⟨rfl, rfl, fun h1 => absurd k.2 (by linarith), fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h1 => absurd k.2 (by linarith)⟩
      · next k =>
        refine ⟨rfl, rfl, fun _ => rfl, fun h1 h2 h3 => absurd ⟨⟨h1, h2⟩, h3⟩ k, fun _ _ h1 => ⟨?_, ?_⟩⟩
        · by_contra c; exact h' ⟨not_le.1 c, h1⟩
        · by_contra c; exact h ⟨not_le.1 c, h1⟩

/-- Making a box of a box already made changes nothing (west between -540 and 540). -/
theorem m6_bbox_idempotent (w s e n : ℝ) (h1 : -540 ≤ w) (h2 : w ≤ 540) :
    let b := Bbox.new w s e n
    Bbox.new b.west b.south b.east b.north = b := by
  intro b
  have hb : b = Bbox.new w s e n := rfl
  rw [box_cases] at hb
  split at hb
  · next h =>
    rw [hb, box_cases, ite_eq_right (by dsimp only; rintro ⟨a, -⟩; linarith), ite_eq_right (by dsimp only; rintro ⟨a, -⟩; linarith [h.1]),
      ite_eq_right (by dsimp only; rintro ⟨-, a⟩; linarith [h.2])]
  · next h =>
    split at hb
    · next h' =>
      rw [hb, box_cases, ite_eq_right (by dsimp only; rintro ⟨a, -⟩; linarith [h'.1]), ite_eq_right (by dsimp only; rintro ⟨a, -⟩; linarith),
        ite_eq_right (by dsimp only; rintro ⟨-, a⟩; linarith [h'.2])]
    · next h' =>
      split at hb
      · next k =>
        have a1 := abs_lt.1 k.1.1
        have a2 := abs_lt.1 k.1.2
        rw [hb, box_cases, ite_eq_right (by dsimp only; rintro ⟨a, -⟩; linarith [a1.2]), ite_eq_right (by dsimp only; rintro ⟨a, -⟩; linarith [a1.1]),
          ite_eq_right (by dsimp only; rintro ⟨-, a⟩; linarith [a1.2, a2.1])]
      · next k => rw [hb, box_cases, ite_eq_right h, ite_eq_right h', ite_eq_right k]

/-! ## The filter on the area -/

/-- With `--all`, only an unreadable area is left aside, and a world wide file when these are excluded. Without `--all`
and without a box, every file is kept. -/
theorem m6_bbox_matches_all (g : Geometry α) (q : Query α) :
    (q.all = true → (bbox_matches g q = true ↔ (match g with | .Unusable => False | .World _ _ => q.world_coverage = .Include | _ => True))) ∧
    (q.all = false → q.bbox = none → bbox_matches g q = true) := by
  constructor
  · intro h
    unfold bbox_matches
    simp only [h, not_true_eq_false, false_and, ite_false, id_run, id_pure, ite_true]
    cases g with
    | World s n => cases q.world_coverage <;> simp
    | _ => simp
  · intro h h2
    unfold bbox_matches
    simp [h, h2]

/-- Over the reals, for a file whose area is a true box: what the query contains, it also intersects. -/
theorem m6_contains_intersects (w s e n : ℝ) (q : Query ℝ) (hw : w < e) (hs : s < n) (ht : q.spatial_test = .Contains)
    (h : bbox_matches (.Bounds w s e n) q = true) : bbox_matches (.Bounds w s e n) { q with spatial_test := .Intersects } = true := by
  unfold bbox_matches at h ⊢
  simp only [ht, id_run, id_pure] at h ⊢
  by_cases c : (¬ (q.all = true)) ∧ (q.bbox.isNone = true)
  · rw [ite_eq_left c]
  · rw [ite_eq_right c] at h ⊢
    by_cases ha : q.all = true
    · simp only [ha, ite_true]
    · simp only [ha, ite_false] at h ⊢
      cases hb : q.bbox with
      | none => simp [hb, ha] at c
      | some b =>
        simp only [hb] at h ⊢
        simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq, num_lt, num_le, num_ge, num_gt, num_sub] at h ⊢
        by_cases k : b.west < (-180.0 : ℝ) ∧ (180.0 : ℝ) < e
        · rw [ite_eq_left k] at h ⊢
          have h' := h
          rw [ite_eq_right Bool.false_ne_true] at h' ⊢
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h'
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
          obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h'
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> linarith
        · rw [ite_eq_right k] at h ⊢
          have h' := h
          rw [ite_eq_right Bool.false_ne_true] at h' ⊢
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h'
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
          obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h'
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> linarith

/-! ## Members, names, versions -/

/-- A key given twice in an object of `files.geojson` has its last value; a key that is not there has none. -/
theorem m6_member (m : Array (String × Json α)) (k u : String) (v : Json α) :
    member (m.push (k, v)) u = (if u = k then some v else member m u) ∧ member (#[] : Array (String × Json α)) u = none := by
  refine ⟨?_, rfl⟩
  unfold member
  rw [← Array.find?_toList, ← Array.find?_toList]
  simp only [Array.toList_reverse, Array.toList_push, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.find?_cons]
  by_cases h : u = k
  · subst h; simp
  · have : decide (k = u) = false := by simpa using Ne.symm h
    simp only [this, h, ite_false]

theorem locate_first (f : Char → Bool) (a : List Char) (k : ℕ) :
    (Rs.locate (Rs.pFn f) a k = none ∧ ∀ c ∈ a, f c = false) ∨
      ∃ l c r, a = l ++ c :: r ∧ (∀ c ∈ l, f c = false) ∧ f c = true ∧ Rs.locate (Rs.pFn f) a k = some (k + l.length, 1) := by
  induction a generalizing k with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons c a ih =>
    cases hc : f c with
    | true => exact .inr ⟨[], c, a, rfl, by simp, hc, by unfold Rs.locate; simp [Rs.pFn, hc]⟩
    | false =>
      have e : Rs.locate (Rs.pFn f) (c :: a) k = Rs.locate (Rs.pFn f) a (k + 1) := by
        conv_lhs => unfold Rs.locate
        simp [Rs.pFn, hc]
      rw [e]
      rcases ih (k + 1) with ⟨h, h'⟩ | ⟨l, d, r, rfl, hl, hd, h⟩
      · exact .inl ⟨h, by simpa [hc] using h'⟩
      · exact .inr ⟨c :: l, d, r, rfl, by simpa [hc] using hl, hd, by rw [h]; simp; omega⟩

/-- No piece of a cut text holds a character it is cut at, and its characters are those of the text. -/
theorem splitGo_pieces (f : Char → Bool) (n : ℕ) (a : List Char) (hn : a.length ≤ n) :
    ∀ p ∈ Rs.splitGo (Rs.pFn f) n a, ∀ c ∈ p.toList, f c = false ∧ c ∈ a := by
  induction n generalizing a with
  | zero =>
    have : a = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simp [Rs.splitGo]
  | succ n ih =>
    unfold Rs.splitGo
    rcases locate_first f a 0 with ⟨h, h'⟩ | ⟨l, d, r, rfl, hl, hd, h⟩
    · rw [h]
      intro p hp c hc
      simp only [List.mem_singleton] at hp
      subst hp
      rw [String.toList_ofList] at hc
      exact ⟨h' c hc, hc⟩
    · rw [h]
      intro p hp c hc
      simp only [Nat.zero_add, List.take_left, List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [String.toList_ofList] at hc
        exact ⟨hl c hc, by simp [hc]⟩
      · rw [show l ++ d :: r = (l ++ [d]) ++ r by simp, List.drop_left' (by simp)] at hp
        obtain ⟨h1, h2⟩ := ih r (by simp at hn; omega) p hp c hc
        exact ⟨h1, by simp [h2]⟩

theorem split_pieces (f : Char → Bool) (s p : String) (h : p ∈ Rs.split s (Rs.pFn f)) :
    ∀ c ∈ p.toList, f c = false ∧ c ∈ s.toList := by
  refine splitGo_pieces f s.length s.toList (le_of_eq String.length_toList) p ?_
  unfold Rs.split at h
  exact List.mem_toArray.1 h

theorem contains_iff (f : Char → Bool) (s : String) : Rs.contains s (Rs.pFn f) = true ↔ ∃ c ∈ s.toList, f c = true := by
  unfold Rs.contains
  rcases locate_first f s.toList 0 with ⟨h, h'⟩ | ⟨l, d, r, e, hl, hd, h⟩
  · rw [h]; simp; exact h'
  · rw [h, e]; simp only [Option.isSome_some, true_iff]; exact ⟨d, by simp, hd⟩

theorem contains_char (c : Char) (s : String) : Rs.contains s (Rs.pChar c) = true ↔ c ∈ s.toList := by
  rw [show Rs.pChar c = Rs.pFn (· == c) from rfl, contains_iff]; simp

/-- The name of the file written on disk for an address: never empty, `.` or `..`, with no `/` and no `?` in it, so that
no address can write outside of the directory asked for. -/
theorem m6_file_name_safe (url name : String) (h : file_name_of (α := α) url = some name) :
    name ≠ "" ∧ name ≠ "." ∧ name ≠ ".." ∧ '/' ∉ name.toList ∧ '?' ∉ name.toList := by
  unfold file_name_of at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h hm
  split at h
  · next c =>
    cases h
    have h1 : p ∈ Rs.split url (Rs.pChar '?') := by
      unfold Rs.getO at hp; exact Array.mem_of_getElem? hp
    have h2 : name ∈ Rs.split p (Rs.pChar '/') := by
      unfold Rs.getO at hm; exact Array.mem_reverse.1 (Array.mem_of_getElem? hm)
    have q1 := split_pieces (· == '?') url p h1
    have q2 := split_pieces (· == '/') p name h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at c
    refine ⟨?_, c.1.2, c.2, fun hc => ?_, fun hc => ?_⟩
    · rintro rfl; exact absurd c.1.1 (by decide)
    · simpa using (q2 _ hc).1
    · simpa using (q1 _ (q2 _ hc).2).1
  · cases h

theorem split_two (c : Char) (s : String) : (∃ x, (Rs.split s (Rs.pChar c))[1]? = some x) ↔ c ∈ s.toList := by
  unfold Rs.split
  rw [show Rs.pChar c = Rs.pFn (· == c) from rfl]
  cases hs : s.toList with
  | nil =>
    have : s.length = 0 := by rw [← String.length_toList, hs]; rfl
    rw [this]; simp [Rs.splitGo]
  | cons a l =>
    have : s.length = l.length + 1 := by rw [← String.length_toList, hs]; rfl
    rw [this]
    unfold Rs.splitGo
    rcases locate_first (· == c) (a :: l) 0 with ⟨h, h'⟩ | ⟨l', d, r, e, hl, hd, h⟩
    · rw [h]
      constructor
      · rintro ⟨x, hx⟩; simp at hx
      · intro hm; exact absurd (h' c hm) (by simp)
    · rw [h]
      have : d = c := by simpa using hd
      subst this
      constructor
      · intro _; rw [e]; simp
      · intro _
        have ne : ∀ (n : ℕ) (z : List Char), ∃ x xs, Rs.splitGo (Rs.pFn (· == d)) n z = x :: xs := by
          intro n z
          cases n with
          | zero => exact ⟨_, _, rfl⟩
          | succ n =>
            unfold Rs.splitGo
            split <;> exact ⟨_, _, rfl⟩
        obtain ⟨x, xs, k⟩ := ne l.length ((a :: l).drop (0 + l'.length + 1))
        refine ⟨x, ?_⟩
        dsimp only
        rw [k]
        rfl

/-- A version is read from a text exactly when there is a dot in it. -/
theorem m6_version_pair (t : String) : (version_pair (α := α) t).isSome = true ↔ '.' ∈ t.toList := by
  rw [← split_two]
  unfold version_pair
  generalize Rs.split t (Rs.pChar '.') = p
  rcases p with ⟨l⟩
  rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp [Rs.getO, Rs.slice]
  · simp [Rs.getO, Rs.slice]
  · have : Rs.getO (Rs.slice (⟨a :: b :: r⟩ : Array String) 1 (Int.ofNat (⟨a :: b :: r⟩ : Array String).size)) 0 = some b := by
      unfold Rs.slice Rs.getO
      rw [show (1 : Int).toNat = 1 from rfl, show ∀ n : Nat, (Int.ofNat n).toNat = n from fun n => rfl]
      simp
    dsimp only
    rw [this]
    simp [Rs.getO]

/-! ## The choice -/

/-- When no version of the data is known, no file is left aside for its version: every decision is a file of the index
that has a source and whose area the query accepts. -/
theorem m6_select_unversioned (index : Index α) (q : Query α) : ∀ d ∈ (select index q none).decisions,
    ∃ e, d = .Matched e ∧ e ∈ index.entries ∧ bbox_matches e.geometry q = true ∧ e.source_id.isSome = true := by
  let Good : Decision α → Prop := fun d => ∃ e, d = .Matched e ∧ e ∈ index.entries ∧ bbox_matches e.geometry q = true ∧ e.source_id.isSome = true
  show ∀ d ∈ (select index q none).decisions, Good d
  unfold select
  simp only [id_run, id_pure, id_bind, Option.filter_none]
  refine array_inv _ _ _ (fun _ (s : Selection α) => ∀ d ∈ s.decisions, Good d) (fun (s : Selection α) => ∀ d ∈ s.decisions, Good d) ?_ (fun _ h => h) ?_
  · intro d hd; exact absurd hd (by simp)
  · intro i hi s hs
    have hm : index.entries[i] ∈ index.entries := Array.getElem_mem hi
    generalize index.entries[i] = e at hm ⊢
    right
    cases hsrc : e.source_id with
    | none => exact ⟨_, rfl, hs⟩
    | some src =>
      have add : bbox_matches e.geometry q = true → ∀ x ∈ s.decisions.push (.Matched e), Good x := by
        intro hb x hx
        rcases Array.mem_push.1 hx with hx | rfl
        exacts [hs x hx, ⟨e, rfl, hm, hb, by simp [hsrc]⟩]
      dsimp only
      cases e.area_of_use <;> dsimp only <;>
      · split <;> split <;> split <;> split <;> rename_i c <;> first
          | exact ⟨_, rfl, hs⟩
          | exact ⟨_, rfl, add c.2⟩

end ProjModel.M6Projsync
