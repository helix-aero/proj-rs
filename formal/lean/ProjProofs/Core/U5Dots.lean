import ProjProofs.Core.U5Http

/-! # `network_http::without_dot_segments` -/

set_option linter.unusedSectionVars false

namespace ProjModel.U5Dots

open LotC Gen.network_http

variable {α : Type} [Num α]

/-- What a segment does to the segments kept so far, last one first (RFC 3986, 5.2.4). -/
def u5_keep (kept : List String) (segment : String) : List String :=
  if segment = ".." then kept.tail else if segment = "." then kept else segment :: kept

/-- The segments of a path, after its first `/`. -/
def u5_segments (path : String) : List String := (Rs.split path (Rs.pChar '/')).toList.tail

def u5_is_dot (segment : String) : Prop := segment = "." ∨ segment = ".."

instance (s : String) : Decidable (u5_is_dot s) := by unfold u5_is_dot; infer_instance

private theorem u5_dot_match (s : String) : (match s with | "." | ".." => true | _ => false) = decide (u5_is_dot s) := by
  unfold u5_is_dot
  split
  · rfl
  · rfl
  · rename_i h1 h2; simp only [show s ≠ "." from fun k => h1 k, show s ≠ ".." from fun k => h2 k, or_self, decide_false]

/-- Every path: the segments are read from the left, `.` is left out, `..` takes away the last one kept, and a `/` ends the path when its last segment
is one of the two. -/
theorem u5_without_dots (path : String) :
    without_dot_segments (α := α) path =
      let kept := (u5_segments path).foldl u5_keep []
      "/" ++ Rs.join kept.reverse.toArray "/" ++
        (if (∃ s, (u5_segments path).getLast? = some s ∧ u5_is_dot s) ∧ kept ≠ [] then "/" else "") := by
  let F : Array String × Bool → String → Array String × Bool :=
    fun p s => (if s = ".." then p.1.pop else if s ≠ "." then p.1.push s else p.1, decide (u5_is_dot s))
  have loop : ∀ (l : List String) (kept : List String) (folder : Bool), l.foldl F (kept.reverse.toArray, folder) =
        ((l.foldl u5_keep kept).reverse.toArray, match l.getLast? with | some s => decide (u5_is_dot s) | none => folder) := by
    intro l
    induction l with
    | nil => intro kept folder; rfl
    | cons s l ih =>
      intro kept folder
      rw [List.foldl_cons, List.foldl_cons]
      have e : F (kept.reverse.toArray, folder) s = ((u5_keep kept s).reverse.toArray, decide (u5_is_dot s)) := by
        unfold u5_keep
        by_cases h1 : s = ".."
        · simp [F, h1]
        · by_cases h2 : s = "."
          · simp [F, h2]
          · simp [F, h1, h2]
      rw [e, ih]
      cases l with
      | nil => rfl
      | cons t l => rw [List.getLast?_cons_cons]; cases q : (t :: l).getLast? with
        | none => simp at q
        | some u => rfl
  have cut : Rs.slice (Rs.split path (Rs.pChar '/')) 1 (Int.ofNat (Rs.split path (Rs.pChar '/')).size) = (u5_segments path).toArray := by
    unfold Rs.slice u5_segments
    apply Array.toList_inj.1
    simp [Array.toList_extract, List.extract]
  unfold without_dot_segments
  rw [cut]
  simp only [id_run, id_pure]
  have body : (fun (segment : String) (r : Array String × Bool) =>
      if segment = ".." then ForInStep.yield (r.1.pop, match segment with | "." | ".." => true | _ => false) else
        if segment ≠ "." then ForInStep.yield (r.1.push segment, match segment with | "." | ".." => true | _ => false) else
          ForInStep.yield (r.1, match segment with | "." | ".." => true | _ => false)) = fun segment r => ForInStep.yield (F r segment) := by
    funext segment r
    simp only [u5_dot_match, F]
    split_ifs <;> rfl
  have run : (forIn (m := Id) (u5_segments path).toArray ((#[], false) : Array String × Bool) fun segment r => ForInStep.yield (F r segment)) =
      (u5_segments path).foldl F (([] : List String).reverse.toArray, false) := by
    rw [List.forIn_toArray]
    exact List.forIn_pure_yield_eq_foldl ..
  refine (congrArg (fun r : Array String × Bool => "/" ++ Rs.join r.1 "/" ++ if r.2 = true ∧ ¬ r.1.isEmpty = true then "/" else "")
    ((congrArg (fun g => (forIn (m := Id) (u5_segments path).toArray ((#[], false) : Array String × Bool) g)) body).trans (run.trans (loop _ _ _)))).trans ?_
  dsimp only
  congr 1
  apply if_congr _ rfl rfl
  apply and_congr
  · cases (u5_segments path).getLast? <;> simp
  · simp

/-! ## What the path is after it -/

private theorem u5_locate_not (c : Char) (l : List Char) (h : c ∉ l) (k : ℕ) : Rs.locate (Rs.pChar c) l k = none := by
  have := (U5Http.u5_split_once_none (String.ofList l) c).2 (by rwa [String.toList_ofList])
  induction l generalizing k with
  | nil => rfl
  | cons d l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_eq_false_iff_ne.2 (Ne.symm h.1), Bool.false_eq_true, ite_false]
    exact ih h.2 _ ((U5Http.u5_split_once_none (String.ofList l) c).2 (by rw [String.toList_ofList]; exact h.2))

private theorem u5_locate_first (c : Char) (a r : List Char) (h : c ∉ a) (k : ℕ) : Rs.locate (Rs.pChar c) (a ++ c :: r) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => unfold Rs.locate; simp [Rs.pChar, Rs.pFn]
  | cons d a ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append]
    unfold Rs.locate
    simp only [Rs.pChar, Rs.pFn, beq_eq_false_iff_ne.2 (Ne.symm h.1), Bool.false_eq_true, ite_false]
    have := ih h.2 (k + 1)
    simp only [Rs.pChar] at this
    rw [this]
    simp; omega

private theorem u5_split_go (c : Char) (ts : List (List Char)) (a : List Char) (ha : c ∉ a) (ht : ∀ t ∈ ts, c ∉ t) (n : ℕ) (hn : ts.length ≤ n) :
    Rs.splitGo (Rs.pChar c) n (a ++ ts.flatMap (c :: ·)) = String.ofList a :: ts.map String.ofList := by
  induction ts generalizing a n with
  | nil =>
    cases n with
    | zero => simp [Rs.splitGo]
    | succ n =>
      unfold Rs.splitGo
      simp only [List.flatMap_nil, List.append_nil, u5_locate_not c a ha, List.map_nil]
  | cons t ts ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    unfold Rs.splitGo
    rw [List.flatMap_cons, List.cons_append, u5_locate_first c a _ ha]
    simp only [Nat.zero_add, List.take_left, List.map_cons]
    rw [show a ++ c :: (t ++ ts.flatMap (c :: ·)) = (a ++ [c]) ++ (t ++ ts.flatMap (c :: ·)) by simp, List.drop_left' (by simp),
      ih t (ht t (by simp)) (fun u hu => ht u (by simp [hu])) n (by simpa using hn)]

/-- A path written from segments without `/`, one `/` in front of each, has these segments. -/
theorem u5_segments_of (l : List String) (h : ∀ s ∈ l, '/' ∉ s.toList) (p : String) (e : p.toList = l.flatMap fun s => '/' :: s.toList) :
    u5_segments p = l := by
  unfold u5_segments Rs.split
  have len : ∀ l : List String, l.length ≤ (l.flatMap fun s => '/' :: s.toList).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp at ih ⊢; omega
  have e' : p.toList = [] ++ (l.map String.toList).flatMap ('/' :: ·) := by rw [e, List.nil_append, List.flatMap_map]
  rw [e', u5_split_go '/' _ _ (by simp) (by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
    exact h v hv) _ (by rw [List.length_map, ← String.length_toList, e]; exact len l)]
  simp [Function.comp_def]

/-- The segments of a path that starts with `/` have no `/` and make the path again. -/
theorem u5_segments_back (p : String) (h : p.toList.head? = some '/') :
    (∀ s ∈ u5_segments p, '/' ∉ s.toList) ∧ p.toList = (u5_segments p).flatMap fun s => '/' :: s.toList := by
  have key : ∀ (n : ℕ) (r : List Char), r.length ≤ n → ∃ l : List String, (∀ s ∈ l, '/' ∉ s.toList) ∧ '/' :: r = l.flatMap fun s => '/' :: s.toList := by
    intro n
    induction n with
    | zero => intro r hr; exact ⟨[""], by simp, by simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hr)]⟩
    | succ n ih =>
      intro r hr
      by_cases m : '/' ∈ r
      · obtain ⟨x, y, e, hx⟩ := List.eq_append_cons_of_mem m
        obtain ⟨l, h1, h2⟩ := ih y (by rw [e] at hr; simp at hr; omega)
        refine ⟨String.ofList x :: l, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.1 hs with rfl | hs
          · rwa [String.toList_ofList]
          · exact h1 s hs
        · rw [List.flatMap_cons, String.toList_ofList, ← h2, e]; simp
      · exact ⟨[String.ofList r], by simpa using m, by simp⟩
  obtain ⟨r, hr⟩ : ∃ r, p.toList = '/' :: r := by
    cases q : p.toList with
    | nil => rw [q] at h; cases h
    | cons c l => rw [q] at h; cases h; exact ⟨l, rfl⟩
  obtain ⟨l, h1, h2⟩ := key r.length r le_rfl
  have := u5_segments_of l h1 p (hr.trans h2)
  rw [this]
  exact ⟨h1, hr.trans h2⟩

theorem u5_kept (l : List String) (kept : List String) (h : ∀ s ∈ kept, ¬ u5_is_dot s) :
    (∀ s ∈ l.foldl u5_keep kept, (s ∈ l ∨ s ∈ kept) ∧ ¬ u5_is_dot s) := by
  induction l generalizing kept with
  | nil => intro s hs; exact ⟨Or.inr hs, h s hs⟩
  | cons x l ih =>
    intro s hs
    rw [List.foldl_cons] at hs
    have sub : ∀ t ∈ u5_keep kept x, (t = x ∨ t ∈ kept) ∧ ¬ u5_is_dot t := by
      intro t ht
      unfold u5_keep at ht
      split_ifs at ht with h1 h2
      · exact ⟨Or.inr (List.mem_of_mem_tail ht), h t (List.mem_of_mem_tail ht)⟩
      · exact ⟨Or.inr ht, h t ht⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨Or.inl rfl, fun k => k.elim h2 h1⟩
        · exact ⟨Or.inr ht, h t ht⟩
    obtain ⟨h1, h2⟩ := ih _ (fun t ht => (sub t ht).2) s hs
    refine ⟨?_, h2⟩
    rcases h1 with h1 | h1
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · rcases (sub s h1).1 with rfl | h1
      · exact Or.inl List.mem_cons_self
      · exact Or.inr h1

private theorem u5_join (l : List String) (h : l ≠ []) : ("/" ++ Rs.join l.toArray "/").toList = l.flatMap fun s => '/' :: s.toList := by
  rw [String.toList_append]
  unfold Rs.join
  rw [String.toList_intercalate]
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have := ih (by simp)
      simp only [List.map_cons, List.flatMap_cons] at this ⊢
      rw [List.intercalate_cons_cons]
      simp only [show "/".toList = ['/'] from rfl, List.cons_append, List.nil_append, List.append_assoc] at this ⊢
      rw [this]

/-- The segments of the path that comes out: those kept, and an empty one when the path ends with `/`. -/
theorem u5_out (path : String) : ∃ kept last : List String, (without_dot_segments (α := α) path).toList = (kept ++ last).flatMap (fun s => '/' :: s.toList) ∧
    (last = [] ∨ last = [""]) ∧ kept ++ last ≠ [] ∧ kept = ((u5_segments path).foldl u5_keep []).reverse := by
  rw [u5_without_dots]
  dsimp only
  generalize (u5_segments path).foldl u5_keep [] = kept
  by_cases k : kept = []
  · subst k
    refine ⟨[], [""], ?_, Or.inr rfl, by simp, rfl⟩
    simp [Rs.join]
  · have k' : kept.reverse ≠ [] := by simpa using k
    split_ifs
    · refine ⟨kept.reverse, [""], ?_, Or.inr rfl, by simp, rfl⟩
      rw [String.toList_append, u5_join _ k', List.flatMap_append]; simp
    · refine ⟨kept.reverse, [], ?_, Or.inl rfl, by simpa using k, rfl⟩
      rw [String.toList_append, u5_join _ k', List.append_nil]; simp

/-- For a path that starts with `/`: the path that comes out starts with `/`, none of its segments is `.` or `..`, and it has no other character than
those of the path. It never leads above the root. -/
theorem u5_no_dots (path : String) (h : path.toList.head? = some '/') :
    (without_dot_segments (α := α) path).toList.head? = some '/' ∧
      (∀ s ∈ u5_segments (without_dot_segments (α := α) path), ¬ u5_is_dot s) ∧
      ∀ c ∈ (without_dot_segments (α := α) path).toList, c ∈ path.toList := by
  obtain ⟨kept, last, e, hl, ne, hk⟩ := u5_out (α := α) path
  obtain ⟨b1, b2⟩ := u5_segments_back path h
  have sub := u5_kept (u5_segments path) [] (by simp)
  have mem : ∀ s ∈ kept ++ last, (s ∈ u5_segments path ∨ s = "") ∧ ¬ u5_is_dot s := by
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · rw [hk, List.mem_reverse] at hs
      obtain ⟨h1, h2⟩ := sub s hs
      exact ⟨Or.inl (h1.resolve_right (by simp)), h2⟩
    · rcases hl with rfl | rfl
      · simp at hs
      · rw [List.mem_singleton] at hs; subst hs; exact ⟨Or.inr rfl, by decide⟩
  have slash : ∀ s ∈ kept ++ last, '/' ∉ s.toList := by
    intro s hs
    rcases (mem s hs).1 with h1 | rfl
    · exact b1 s h1
    · simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    cases q : kept ++ last with
    | nil => exact absurd q ne
    | cons a l => rfl
  · rw [u5_segments_of _ slash _ e]
    exact fun s hs => (mem s hs).2
  · rw [e]
    intro c hc
    obtain ⟨s, hs, hc⟩ := List.mem_flatMap.1 hc
    have root : '/' ∈ path.toList := List.mem_of_mem_head? h
    rcases List.mem_cons.1 hc with rfl | hc
    · exact root
    · rcases (mem s hs).1 with h1 | rfl
      · rw [b2]; exact List.mem_flatMap.2 ⟨s, h1, List.mem_cons_of_mem _ hc⟩
      · simp at hc

/-- A path that starts with `/` and has no segment `.` or `..` is left as it is. -/
theorem u5_dots_id (path : String) (h : path.toList.head? = some '/') (g : ∀ s ∈ u5_segments path, ¬ u5_is_dot s) :
    without_dot_segments (α := α) path = path := by
  obtain ⟨b1, b2⟩ := u5_segments_back path h
  have all : ∀ (l kept : List String), (∀ s ∈ l, ¬ u5_is_dot s) → l.foldl u5_keep kept = l.reverse ++ kept := by
    intro l
    induction l with
    | nil => intro kept _; rfl
    | cons x l ih =>
      intro kept hx
      have hx' := hx x (by simp)
      unfold u5_is_dot at hx'
      rw [not_or] at hx'
      rw [List.foldl_cons, show u5_keep kept x = x :: kept by unfold u5_keep; rw [if_neg hx'.2, if_neg hx'.1], ih _ fun s hs => hx s (by simp [hs])]
      simp
  have ne : u5_segments path ≠ [] := by
    intro k; rw [k] at b2; rw [b2] at h; cases h
  apply String.toList_injective
  rw [u5_without_dots, all _ _ g]
  dsimp only
  rw [if_neg (by
    rintro ⟨⟨s, hs, hd⟩, -⟩
    exact g s (List.mem_of_getLast? hs) hd)]
  rw [String.toList_append, List.append_nil, List.reverse_reverse, u5_join _ ne, ← b2]
  simp

end ProjModel.U5Dots
