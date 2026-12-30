import ProjProofs.Core.TextFullF
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.bound_import.s04
import ProjModel.Gen.iso19111.projstring.s02

/-! # The parameters of a PROJ string, and `+towgs84` written and read back -/

set_option linter.unusedVariables false

namespace ProjModel.S6Words

open ProjModel Gen.iso19111 Gen.iso19111.projstring

variable {α : Type} [Num α]

/-! ### Cutting at a character -/

private theorem s6_locate_none (c : Char) (a : List Char) (h : c ∉ a) (k : ℕ) : Rs.locate (Rs.pChar c) a k = none := by
  induction a generalizing k with
  | nil => rfl
  | cons d a ih =>
    simp only [List.mem_cons, not_or] at h
    unfold Rs.locate
    simp only [Rs.pChar, Rs.pFn, beq_eq_false_iff_ne.2 (Ne.symm h.1), Bool.false_eq_true, ite_false]
    exact ih h.2 _

private theorem s6_locate_at (c : Char) (a r : List Char) (h : c ∉ a) (k : ℕ) :
    Rs.locate (Rs.pChar c) (a ++ c :: r) k = some (k + a.length, 1) := by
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

private theorem s6_split_once_none (w : String) (c : Char) (h : c ∉ w.toList) : Rs.splitOnce w (Rs.pChar c) = none := by
  unfold Rs.splitOnce
  rw [s6_locate_none c _ h]
  rfl

private theorem s6_split_once_at (a r : List Char) (c : Char) (h : c ∉ a) :
    Rs.splitOnce (String.ofList (a ++ c :: r)) (Rs.pChar c) = some (String.ofList a, String.ofList r) := by
  unfold Rs.splitOnce
  rw [String.toList_ofList, s6_locate_at c a r h]
  simp only [Option.map_some, Nat.zero_add, List.take_left]
  rw [show a ++ c :: r = (a ++ [c]) ++ r by simp, List.drop_left' (by simp)]

private theorem s6_split_go (c : Char) (ts : List (List Char)) (a : List Char) (ha : c ∉ a) (ht : ∀ t ∈ ts, c ∉ t) (n : ℕ)
    (hn : ts.length ≤ n) :
    Rs.splitGo (Rs.pChar c) n (a ++ ts.flatMap (c :: ·)) = String.ofList a :: ts.map String.ofList := by
  induction ts generalizing a n with
  | nil =>
    cases n with
    | zero => simp [Rs.splitGo]
    | succ n =>
      unfold Rs.splitGo
      simp only [List.flatMap_nil, List.append_nil, s6_locate_none c a ha, List.map_nil]
  | cons t ts ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    unfold Rs.splitGo
    rw [List.flatMap_cons, List.cons_append, s6_locate_at c a _ ha]
    simp only [Nat.zero_add, List.take_left, List.map_cons]
    rw [show a ++ c :: (t ++ ts.flatMap (c :: ·)) = (a ++ [c]) ++ (t ++ ts.flatMap (c :: ·)) by simp, List.drop_left' (by simp),
      ih t (ht t (by simp)) (fun u hu => ht u (by simp [hu])) n (by simpa using hn)]

private theorem s6_join (w : String) (ws : List String) :
    (Rs.join (w :: ws).toArray ",").toList = w.toList ++ (ws.map String.toList).flatMap (',' :: ·) := by
  unfold Rs.join
  rw [String.toList_intercalate]
  induction ws generalizing w with
  | nil => simp
  | cons v ws ih =>
    have := ih v
    simp only [List.map_cons] at this ⊢
    rw [List.intercalate_cons_cons, this]
    simp

private theorem s6_split_join (w : String) (ws : List String) (h : ∀ v ∈ w :: ws, ',' ∉ v.toList) :
    Rs.split (Rs.join (w :: ws).toArray ",") (Rs.pChar ',') = (w :: ws).toArray := by
  unfold Rs.split
  have len : ∀ l : List String, l.length ≤ ((l.map String.toList).flatMap (',' :: ·)).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp at ih ⊢; omega
  rw [s6_join, s6_split_go ',' _ _ (h w (by simp)) (by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
    exact h v (by simp [hv]))]
  · simp [Function.comp_def]
  · rw [← String.length_toList, s6_join, List.length_append, List.length_map]
    have := len ws
    omega

/-! ### Parameters -/

/-- Each word of a PROJ string gives one parameter, in order: a word without `=` is a key with an empty value, and any other is cut at
its first `=`, so that key, `=` and value make the word again. -/
theorem s6_proj_tokens (d : String) :
    (proj_tokens (α := α) d).size = (Gen.proj_words.words (α := α) (quote_title (α := α) (Rs.trim d))).size ∧
      ∀ i (h : i < (Gen.proj_words.words (α := α) (quote_title (α := α) (Rs.trim d))).size)
        (h' : i < (proj_tokens (α := α) d).size),
        let w := (Gen.proj_words.words (α := α) (quote_title (α := α) (Rs.trim d)))[i]
        let t := (proj_tokens (α := α) d)[i]
        ('=' ∉ w.toList → t = (w, "")) ∧ ('=' ∈ w.toList → '=' ∉ t.1.toList ∧ t.1 ++ "=" ++ t.2 = w) := by
  unfold proj_tokens
  refine ⟨by simp, fun i h h' => ?_⟩
  simp only [Array.getElem_map]
  generalize (Gen.proj_words.words (α := α) (quote_title (α := α) (Rs.trim d)))[i] = w
  refine ⟨fun k => by rw [s6_split_once_none w _ k], fun k => ?_⟩
  obtain ⟨a, r, e, ha⟩ := List.eq_append_cons_of_mem k
  have hw : w = String.ofList (a ++ '=' :: r) := by rw [← e, String.ofList_toList]
  rw [hw, s6_split_once_at a r '=' ha]
  refine ⟨by simpa using ha, ?_⟩
  rw [← String.toList_inj]
  simp

/-- A parameter as a PROJ string writes it: `key=value`, or the key alone. -/
def s6_param : List Char × Option (List Char) → List Char
  | (k, some v) => k ++ '=' :: v
  | (k, none) => k

private theorem s6_take_key (k r : List Char) (h : ∀ c ∈ k, c ≠ '=' ∧ c ≠ ' ') (hr : ∀ c, r.head? = some c → c = '=' ∨ c = ' ') :
    (k ++ r).takeWhile (fun c => decide (c ≠ '=' ∧ c ≠ ' ')) = k := by
  rw [List.takeWhile_append_of_pos (fun c hc => by simpa using h c hc)]
  cases r with
  | nil => simp
  | cons c r =>
    rw [List.takeWhile_cons_of_neg (by rcases hr c rfl with rfl | rfl <;> simp), List.append_nil]

private theorem s6_last (l : List Char) (ps : List (List Char)) (hl : l ≠ []) (hw : ∀ w ∈ ps, w ≠ []) (hc : ∀ c ∈ l, Rs.isWs c = false)
    (hp : ∀ w ∈ ps, ∀ c ∈ w, Rs.isWs c = false) :
    ∀ c, (l ++ ps.flatMap (fun p => ' ' :: '+' :: p)).getLast? = some c → Rs.isWs c = false := by
  induction ps generalizing l with
  | nil => intro c h; exact hc c (by simpa using List.mem_of_getLast? h)
  | cons p ps ih =>
    intro c h
    have k := ih ('+' :: p) (by simp) (fun w hw' => hw w (by simp [hw'])) (by
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · decide
      · exact hp p (by simp) d hd) (fun w hw' => hp w (by simp [hw'])) c
    have e : l ++ (p :: ps).flatMap (fun p => ' ' :: '+' :: p) = (l ++ [' ']) ++ ('+' :: p ++ ps.flatMap (fun p => ' ' :: '+' :: p)) := by
      simp
    rw [e, List.getLast?_append_of_ne_nil _ (by simp)] at h
    exact k h

/-- The parameters of `+k1=v1 +k2 +k3=v3 ...` are those written, in their order, a key alone with an empty value. Keys hold no `=`, and
the first is not `title`; no parameter holds a blank, `;` or a quote, starts with `+` or a comma, or ends in `=` or a comma; there is
one blank before each `+`, and less than a million characters. -/
theorem s6_proj_tokens_written (p0 : List Char × Option (List Char)) (ps : List (List Char × Option (List Char)))
    (hw : ∀ p ∈ p0 :: ps, TextE2S.Word (s6_param p) ∧ '=' ∉ p.1) (ht : p0.1 ≠ "title".toList)
    (hlen : ('+' :: s6_param p0 ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w)).length < Rs.loopFuel) :
    proj_tokens (α := α) (String.ofList ('+' :: s6_param p0 ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w)))
      = ((p0 :: ps).map fun p => (String.ofList p.1, String.ofList (p.2.getD []))).toArray := by
  have h0 := (hw p0 (by simp)).1
  have hs : ∀ w ∈ ps.map s6_param, TextE2S.Word w := by
    intro w h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact (hw p (by simp [hp])).1
  have plain : ∀ w, TextE2S.Word w → ∀ c ∈ w, Rs.isWs c = false := fun w h c hc => (h.plain c hc).1
  have trimmed : Rs.trim (String.ofList ('+' :: s6_param p0 ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w)))
      = String.ofList ('+' :: s6_param p0 ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w)) := by
    have st : Rs.trimStart (String.ofList ('+' :: s6_param p0 ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w)))
        = String.ofList ('+' :: s6_param p0 ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w)) := by
      unfold Rs.trimStart Rs.dropWs
      rw [String.toList_ofList, List.cons_append, List.dropWhile_cons_of_neg (by decide)]
    unfold Rs.trim
    rw [st]
    refine TextE2S.trimEnd_id _ (s6_last _ _ (by simp) (fun w h => (hs w h).ne) ?_ fun w h => plain w (hs w h))
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · decide
    · exact plain _ h0 c hc
  have untitled : quote_title (α := α) (String.ofList ('+' :: s6_param p0 ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w)))
      = String.ofList ('+' :: s6_param p0 ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w)) := by
    have none : Rs.stripPrefix (String.ofList ('+' :: s6_param p0 ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w)))
        (Rs.pStr "+title=") = none := by
      unfold Rs.stripPrefix Rs.pStr
      rw [String.toList_ofList, ite_eq_right, Option.map_none]
      intro h
      obtain ⟨r, e⟩ := List.isPrefixOf_iff_prefix.1 h
      have e' : "title".toList ++ '=' :: r = s6_param p0 ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w) := by
        have : "+title=".toList = '+' :: ("title".toList ++ ['=']) := by decide
        rw [this] at e
        simpa using e
      have key : ∃ t, s6_param p0 ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w) = p0.1 ++ t ∧
          ∀ c, t.head? = some c → c = '=' ∨ c = ' ' := by
        obtain ⟨k, _ | v⟩ := p0
        · refine ⟨_, rfl, ?_⟩
          cases ps with
          | nil => simp
          | cons p ps => intro c hc; simp at hc; exact .inr hc.symm
        · exact ⟨'=' :: v ++ (ps.map s6_param).flatMap (fun w => ' ' :: '+' :: w), by simp [s6_param], by simp⟩
      obtain ⟨t, et, hh⟩ := key
      have good : ∀ c ∈ p0.1, c ≠ '=' ∧ c ≠ ' ' := by
        intro c hc
        have m : c ∈ s6_param p0 := by
          obtain ⟨k, _ | v⟩ := p0 <;> simp_all [s6_param]
        exact ⟨fun q => (hw p0 (by simp)).2 (q ▸ hc), h0.noSpace c m⟩
      have a := s6_take_key p0.1 t good hh
      have b := s6_take_key "title".toList ('=' :: r) (by simp) (by simp)
      rw [← et, ← e', b] at a
      exact ht a.symm
    unfold quote_title
    simp only [none]
    rfl
  unfold proj_tokens
  rw [trimmed, untitled, TextF2.words_plus _ _ h0 hs hlen]
  rw [show (s6_param p0 :: ps.map s6_param) = (p0 :: ps).map s6_param from rfl, List.map_toArray, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hk := (hw p hp).2
  obtain ⟨k, _ | v⟩ := p
  · simp only [Function.comp_def, s6_param]
    rw [s6_split_once_none _ _ (by simpa using hk)]
    simp
  · simp only [Function.comp_def, s6_param]
    rw [s6_split_once_at k v '=' hk]
    simp

/-! ### Seven parameters -/

/-- What `+towgs84` writes is read back as the same numbers, as many as there are and in their order, when the text of each number has no
comma and reads as this number. -/
theorem s6_towgs84_round_trip (vs : Array α) (h0 : vs ≠ #[])
    (hc : ∀ v ∈ vs, ',' ∉ (pipeline.proj_number v).toList) (hr : ∀ v ∈ vs, (Rs.parseF (Rs.trim (pipeline.proj_number v)) : Except Unit α) = .ok v) :
    ∃ text, towgs84_clause vs = "+towgs84=" ++ text ∧ bound_import.parse_towgs84 text none = .ok vs := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨l⟩ := vs
  cases l with
  | nil => exact absurd rfl h0
  | cons w ws =>
    unfold bound_import.parse_towgs84
    have e : (Array.map (fun value => pipeline.proj_number value) (w :: ws).toArray)
        = (pipeline.proj_number w :: ws.map fun v => pipeline.proj_number v).toArray := by simp
    have loop : ∀ (l : List α) (acc : Array α), (∀ v ∈ l, (Rs.parseF (Rs.trim (pipeline.proj_number v)) : Except Unit α) = .ok v) →
        forIn (m := Except model.FactoryError) (l.map fun v => pipeline.proj_number v) acc (fun part values => do
          let t ← Except.mapError (fun (_ : Unit) => model.FactoryError.Invalid "Non numerical value in towgs84 clause")
            (Rs.parseF (Rs.trim part) : Except Unit α)
          pure (ForInStep.yield (values.push t))) = .ok (acc ++ l.toArray) := by
      intro l
      induction l with
      | nil => intro acc _; simp [pure, Except.pure]
      | cons v l ih =>
        intro acc h
        rw [List.map_cons, List.forIn_cons, h v (by simp)]
        change forIn (m := Except model.FactoryError) (l.map fun v => pipeline.proj_number v) (acc.push v) _ = _
        rw [ih _ fun u hu => h u (by simp [hu])]
        simp
    dsimp only
    rw [e, s6_split_join _ _ (by
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hc w (by simp)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        exact hc u (by simp [hu])), ← Array.forIn_toList]
    have := loop (w :: ws) #[] (fun v hv => hr v (by simpa using hv))
    rw [List.map_cons] at this
    change (forIn (m := Except model.FactoryError) (pipeline.proj_number w :: ws.map fun v => pipeline.proj_number v) #[] _ >>= _) = _
    rw [this]
    change Except.ok (#[] ++ (w :: ws).toArray) = _
    rw [Array.empty_append]

end ProjModel.S6Words
