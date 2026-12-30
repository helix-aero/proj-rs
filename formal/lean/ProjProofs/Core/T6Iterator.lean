import ProjProofs.LemmasC
import ProjModel.Gen.proj.convert_iter.s19
import ProjModel.Gen.proj.s07

/-! # `Proj::convert_iter`: item after item -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.T6Iterator

open Gen.proj Gen.proj.convert_iter LotC

variable {α : Type} [Num α]

/-- What the iterator has still to give: the items converted ahead, the points of the small batch not yet given, then the points not yet read. -/
def T6Pending (s : ConvertIter α) : List (Except ProjError (α × α)) :=
  s.out.toList ++ (((s.small.toList.take s.small_len.toNat).drop s.small_next.toNat).filterMap fun x => x).map s.proj.convert ++ s.points.toList.map s.proj.convert

/-- The small batch has eight places, and those between the next one and the last one hold a point. -/
def T6Ready (s : ConvertIter α) : Prop :=
  s.small.size = 8 ∧ 0 ≤ s.small_next ∧ 0 ≤ s.small_len ∧ s.small_len ≤ 8 ∧
    ∀ j : ℕ, s.small_next ≤ j → (j : ℤ) < s.small_len → ∃ p, s.small[j]? = some (some p)

/-- When the array conversion of this transform answers for eight points or more, each slot holds what `convert` gives for its point. -/
def T6ArraySame (proj : Proj α) : Prop :=
  ∀ (a b d : Array (α × α)), 8 ≤ a.size → proj.convert_array a = .ok (b, d) → d.size = a.size ∧ ∀ (i : ℕ) (p : α × α), a[i]? = some p → ∃ q, proj.convert p = .ok q ∧ d[i]? = some q

theorem t6_id_bind {σ γ : Type} (x : Id σ) (K : σ → Id γ) (P : σ → Prop) (Q : γ → Prop) (hx : P (Id.run x)) (hK : ∀ s, P s → Q (Id.run (K s))) :
    Q (Id.run (x >>= K)) := hK _ hx

theorem t6_set_get {β : Type} (a : Array β) (i j : ℕ) (v : β) (h : i < a.size) : (Rs.setIdx a i v)[j]? = if i = j then some v else a[j]? := by
  simp only [Rs.setIdx, Int.toNat_natCast, Array.getElem?_setIfInBounds]
  split <;> simp_all

theorem t6_idx_of {β : Type} [Inhabited β] (a : Array β) (i : ℕ) (p : β) (h : a[i]? = some p) : Rs.idx a i = p := by
  simp [Rs.idx, Array.getD_eq_getD_getElem?, h]

theorem t6_take_succ {β : Type} (l : List β) (i : ℕ) (p : β) (h : l[i]? = some p) : l.take (i + 1) = l.take i ++ [p] := by
  rw [List.take_add_one, h]; rfl

/-- What a call of `refill` leaves. -/
def T6Refilled (s : ConvertIter α) (r : Bool × ConvertIter α) : Prop :=
  r.2.points.size ≤ s.points.size ∧ r.2.proj = s.proj ∧ T6Ready r.2 ∧ T6Pending r.2 = s.points.toList.map s.proj.convert ∧
    (r.1 = true ↔ s.points ≠ #[]) ∧ (r.1 = true → r.2.out ≠ #[] ∨ r.2.small_next < r.2.small_len)

/-- A call of `refill` when nothing is left ahead: every point of the input that was not read is still to come, in order and once, whatever was read ahead; it answers `true` exactly when the input held a point, and then an item is ready. -/
theorem t6_refill (s : ConvertIter α) (h : s.points.size < 8 ∨ T6ArraySame s.proj) (h1 : s.small.size = 8) (h2 : s.out = #[]) : T6Refilled s s.refill := by
  obtain ⟨proj, pts, blk, org, out, small, sn, sl⟩ := s
  dsimp only at h h1 h2
  subst h2
  unfold ConvertIter.refill
  dsimp only
  rw [show SMALL_BATCH (α := α) = 8 from rfl]
  refine t6_id_bind _ _ (fun (r : ConvertIter α) => ∃ (n : ℕ) (P : Array (α × α)) (sm : Array (Option (α × α))), n = min 8 pts.size ∧ P.toList = pts.toList.drop n ∧ sm.size = 8 ∧
      (∀ j < n, sm[j]? = some pts[j]?) ∧ r = ⟨proj, P, blk, org, #[], sm, 0, n⟩) _ ?_ ?_
  · refine range_inv 0 8 (by norm_num) _ _ (fun i (r : ConvertIter α) => ∃ (n : ℕ) (P : Array (α × α)) (sm : Array (Option (α × α))), (n : ℤ) = i ∧ n ≤ pts.size ∧ P.toList = pts.toList.drop n ∧ sm.size = 8 ∧
      (∀ j < n, sm[j]? = some pts[j]?) ∧ r = ⟨proj, P, blk, org, #[], sm, 0, n⟩) (fun (r : ConvertIter α) => ∃ (n : ℕ) (P : Array (α × α)) (sm : Array (Option (α × α))), n = min 8 pts.size ∧ P.toList = pts.toList.drop n ∧ sm.size = 8 ∧
      (∀ j < n, sm[j]? = some pts[j]?) ∧ r = ⟨proj, P, blk, org, #[], sm, 0, n⟩) ?_ ?_ ?_
    · exact ⟨0, pts, small, rfl, by omega, rfl, h1, fun j hj => by omega, rfl⟩
    · rintro r ⟨n, P, sm, a, b, c, d, e, f⟩
      exact ⟨n, P, sm, by omega, c, d, e, f⟩
    · rintro i r - hi ⟨n, P, sm, rfl, b, c, d, e, rfl⟩
      dsimp only
      have pz : P.size = pts.size - n := by rw [← Array.length_toList, c]; simp
      by_cases q : P.isEmpty = true
      · left
        rw [ite_eq_left q]
        refine ⟨_, rfl, n, P, sm, ?_, c, d, e, rfl⟩
        have : P.size = 0 := by simpa using q
        omega
      · right
        rw [ite_eq_right q]
        have hp : P.size ≠ 0 := by simpa using q
        have p0 : P[0]? = pts[n]? := by rw [← Array.getElem?_toList, c, List.getElem?_drop]; simp
        have hv : pts[n]? = some (pts[n]'(by omega)) := Array.getElem?_eq_getElem _
        refine ⟨_, rfl, n + 1, P.eraseIdxIfInBounds 0, Rs.setIdx sm n (some (Rs.idx P 0)), by push_cast; rfl, by omega, ?_, by simp [Rs.setIdx, d], ?_, by push_cast; rfl⟩
        · rw [← List.drop_drop, ← c]
          obtain ⟨l⟩ := P
          cases l with
          | nil => simp at hp
          | cons a l => simp [Array.eraseIdxIfInBounds]
        · intro j hj
          rw [t6_set_get _ _ _ _ (by omega)]
          by_cases w : n = j
          · subst w; rw [ite_eq_left rfl]
            have := t6_idx_of P 0 _ (p0.trans hv)
            rw [hv, ← this]; rfl
          · rw [ite_eq_right w]; exact e j (by omega)
  · rintro r ⟨n, P, sm, hn, hP, hs, hsm, rfl⟩
    dsimp only
    have psz : P.size = pts.size - n := by rw [← Array.length_toList, hP]; simp
    by_cases n0 : n = 0
    · subst n0
      have : pts = #[] := by apply Array.eq_empty_of_size_eq_zero; omega
      subst this
      have : P = #[] := by apply Array.toList_inj.1; rw [hP]; rfl
      subst this
      rw [ite_eq_left (by rfl)]
      exact ⟨le_refl _, rfl, ⟨hs, le_refl _, le_refl _, by simp, fun j a b => by simp at b; omega⟩, by simp [T6Pending], by simp, by simp⟩
    rw [ite_eq_right (by omega)]
    have ne : pts ≠ #[] := by rintro rfl; simp at hn; omega
    by_cases n8 : n < 8
    · rw [ite_eq_left (by omega)]
      have sz : n = pts.size := by omega
      refine ⟨by show P.size ≤ pts.size; omega, rfl, ⟨hs, le_refl _, by simp, by simp; omega, fun j a b => ?_⟩, ?_, by simp [ne], fun _ => .inr (by simp; omega)⟩
      · have hj : j < n := by simpa using b
        exact ⟨pts[j]'(by omega), by show sm[j]? = _; rw [hsm j hj, Array.getElem?_eq_getElem]⟩
      · have : sm.toList.take n = pts.toList.map some := by
          apply List.ext_getElem?
          intro j
          by_cases hj : j < n
          · rw [List.getElem?_take_of_lt hj, Array.getElem?_toList, hsm j hj, List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]; rfl
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        have pe : P.toList = [] := by rw [hP]; exact List.drop_eq_nil_of_le (by simp; omega)
        simp only [T6Pending, id_run, id_pure, Int.toNat_natCast, Int.toNat_zero, List.drop_zero, this, pe]
        simp [List.filterMap_map]
    · rw [ite_eq_right (by omega)]
      have n8' : n = 8 := by omega
      replace h : T6ArraySame proj := h.resolve_left (by omega)
      subst n8'
      refine t6_id_bind _ _ (fun (r : ConvertIter α) => ∃ (b : Array (α × α)) (sm : Array (Option (α × α))), b.toList = pts.toList.take 8 ∧ sm.size = 8 ∧ r = ⟨proj, P, b, b, #[], sm, 0, 0⟩) _ ?_ ?_
      · refine range_inv 0 8 (by norm_num) _ _ (fun i (r : ConvertIter α) => ∃ (n : ℕ) (b : Array (α × α)) (sm : Array (Option (α × α))), (n : ℤ) = i ∧ b.toList = pts.toList.take n ∧ sm.size = 8 ∧
          (∀ j, n ≤ j → j < 8 → sm[j]? = some pts[j]?) ∧ r = ⟨proj, P, b, b, #[], sm, 0, 0⟩) (fun (r : ConvertIter α) => ∃ (b : Array (α × α)) (sm : Array (Option (α × α))), b.toList = pts.toList.take 8 ∧ sm.size = 8 ∧ r = ⟨proj, P, b, b, #[], sm, 0, 0⟩) ?_ ?_ ?_
        · exact ⟨0, #[], sm, rfl, rfl, hs, fun j _ hj => hsm j hj, rfl⟩
        · rintro r ⟨n, b, sm, a, c, d, e, f⟩
          have : n = 8 := by omega
          subst this
          exact ⟨b, sm, c, d, f⟩
        · rintro i r - hi ⟨n, b, sm, rfl, c, d, e, rfl⟩
          dsimp only
          have hv : pts[n]? = some (pts[n]'(by omega)) := Array.getElem?_eq_getElem _
          have e1 : Rs.idx sm n = some (pts[n]'(by omega)) := by rw [t6_idx_of sm n _ (e n (le_refl _) (by omega)), hv]
          rw [e1]
          right
          refine ⟨_, rfl, n + 1, b.push (pts[n]'(by omega)), Rs.setIdx sm n none, by push_cast; rfl, ?_, by simp [Rs.setIdx, d], ?_, rfl⟩
          · rw [t6_take_succ _ _ _ (by rw [Array.getElem?_toList]; exact hv), ← c]; simp
          · intro j a1 a2
            rw [t6_set_get _ _ _ _ (by omega), ite_eq_right (by omega)]; exact e j (by omega) a2
      · rintro r ⟨b, sm, hb, hs, rfl⟩
        dsimp only
        obtain ⟨more, hm⟩ : ∃ more : ℕ, more = min P.size 1016 := ⟨_, rfl⟩
        have em : Rs.imin (Int.ofNat P.size) (BLOCK (α := α) - 8) = (more : ℤ) := by
          rw [show BLOCK (α := α) = 1024 from rfl, hm]; unfold Rs.imin; simp
        simp only [em]
        have hz : (Rs.slice P 0 (more : ℤ)).size = more := by simp [Rs.slice]; omega
        refine t6_id_bind _ _ (fun (r : ConvertIter α) => ∃ (b : Array (α × α)), b.toList = pts.toList.take (8 + more) ∧ r = ⟨proj, P, b, b, #[], sm, 0, 0⟩) _ ?_ ?_
        · refine array_inv _ _ _ (fun i (r : ConvertIter α) => ∃ (b : Array (α × α)), b.toList = pts.toList.take (8 + i) ∧ r = ⟨proj, P, b, b, #[], sm, 0, 0⟩) (fun (r : ConvertIter α) => ∃ (b : Array (α × α)), b.toList = pts.toList.take (8 + more) ∧ r = ⟨proj, P, b, b, #[], sm, 0, 0⟩) ⟨b, hb, rfl⟩ ?_ ?_
          · rw [hz]; exact fun _ h => h
          · rintro i hi r ⟨b, c, rfl⟩
            right
            refine ⟨_, rfl, b.push (Rs.slice P 0 (more : ℤ))[i], ?_, rfl⟩
            rw [← Nat.add_assoc, t6_take_succ _ _ ((Rs.slice P 0 (more : ℤ))[i]) ?_, ← c]
            · simp
            · rw [← List.getElem?_drop, ← hP, Array.getElem?_toList, ← Array.getElem?_eq_getElem hi]
              simp only [Rs.slice, Int.toNat_natCast, Int.toNat_zero, Array.getElem?_extract, Nat.zero_add]
              rw [ite_eq_left (by omega)]
        · rintro r ⟨b, hb, rfl⟩
          dsimp only
          have bz : b.size = 8 + more := by
            rw [← Array.length_toList, hb]; simp
            have : P.size = pts.size - 8 := by rw [← Array.length_toList, hP]; simp
            omega
          have rest : (Rs.slice P (more : ℤ) (Int.ofNat P.size)).toList = pts.toList.drop (8 + more) := by
            simp only [Rs.slice, Int.toNat_natCast, Int.ofNat_eq_natCast, Array.toList_extract, List.extract_eq_take_drop, hP, List.drop_drop]
            apply List.take_of_length_le
            simp
            have : P.size = pts.size - 8 := by rw [← Array.length_toList, hP]; simp
            omega
          have fin : ∀ (o : Array (Except ProjError (α × α))) (bb : Array (α × α)), o = b.map proj.convert →
              T6Refilled (⟨proj, pts, blk, org, #[], small, sn, sl⟩ : ConvertIter α) (true, ⟨proj, Rs.slice P (more : ℤ) (Int.ofNat P.size), bb, b, o, sm, 0, 0⟩) := by
            rintro o bb rfl
            refine ⟨by show (Rs.slice P (more : ℤ) (Int.ofNat P.size)).size ≤ pts.size; simp [Rs.slice]; omega, rfl, ⟨hs, le_refl _, le_refl _, by simp, fun j a b => by simp at b; omega⟩, ?_, by simp [ne], fun _ => .inl ?_⟩
            · simp only [T6Pending, rest, Array.toList_map, hb, Int.toNat_zero, List.take_zero, List.drop_nil, List.filterMap_nil, List.map_nil, List.append_nil]
              rw [← List.map_append, List.take_append_drop]
            · intro q
              have := congrArg Array.size q
              simp at this; rw [this] at bz; simp at bz; omega
          cases hc : proj.convert_array b with
          | ok x =>
            obtain ⟨x1, x2⟩ := x
            dsimp only
            rw [ite_eq_left (by rfl)]
            refine fin _ _ ?_
            obtain ⟨g1, g2⟩ := h b x1 x2 (by omega) hc
            apply Array.ext_getElem?
            intro j
            rw [Array.getElem?_map, Array.getElem?_map]
            by_cases hj : j < b.size
            · obtain ⟨q, q1, q2⟩ := g2 j _ (Array.getElem?_eq_getElem hj)
              rw [q2, Array.getElem?_eq_getElem hj, Option.map_some, Option.map_some, q1]
            · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]; rfl
          | error e =>
            dsimp only
            rw [ite_eq_right (by simp [Except.map, Except.toOption])]
            exact fin _ _ rfl

/-- What a call of `next` must do of the list of what is still to come. -/
def T6Step (proj : Proj α) (n : ℕ) (l : List (Except ProjError (α × α))) (r : Option (Except ProjError (α × α)) × ConvertIter α) : Prop :=
  r.2.points.size ≤ n ∧ r.2.proj = proj ∧ T6Ready r.2 ∧ r.1 = l.head? ∧ T6Pending r.2 = l.tail

/-- Each call gives the first item still to come and leaves the others, in order; it gives none exactly when nothing is left, and the loop of `next` always ends by itself. -/
theorem t6_next (s : ConvertIter α) (h : s.points.size < 8 ∨ T6ArraySame s.proj) (hs : T6Ready s) : T6Step s.proj s.points.size (T6Pending s) s.next := by
  unfold ConvertIter.next
  dsimp only
  generalize hL : T6Pending s = L
  generalize hj : s.proj = proj at h ⊢
  obtain ⟨size, hz⟩ : ∃ size, size = s.points.size := ⟨_, rfl⟩
  rw [← hz] at h ⊢
  refine t6_id_bind _ _ (fun (r : Option (Option (Except ProjError (α × α)) × ConvertIter α) × ConvertIter α) => ∃ x, r.1 = some x ∧ T6Step proj size L x) _ ?_ ?_
  · refine while_inv Rs.loopFuel _ _ (fun (r : Option (Option (Except ProjError (α × α)) × ConvertIter α) × ConvertIter α) => r.1 = none ∧ r.2.points.size ≤ size ∧ r.2.proj = proj ∧ T6Ready r.2 ∧ T6Pending r.2 = L)
      (fun (r : Option (Option (Except ProjError (α × α)) × ConvertIter α) × ConvertIter α) => ∃ x, r.1 = some x ∧ T6Step proj size L x)
      (fun r => if r.2.out ≠ #[] ∨ r.2.small_next < r.2.small_len then 0 else 1) ⟨rfl, hz ▸ le_refl _, hj, hs, hL⟩ (by unfold Rs.loopFuel; split <;> omega) ?_
    rintro - ⟨a, t⟩ ⟨h1, h0, h2, h3, h4⟩
    dsimp only at h1 h0 h2 h3 h4 ⊢
    subst h1
    obtain ⟨pj, pts, blk, org, out, small, sn, sl⟩ := t
    dsimp only at h0 h2 ⊢
    subst h2
    by_cases ho : out.isEmpty = true
    · have ho' : out = #[] := by simpa using ho
      subst ho'
      rw [ite_eq_right (by simp)]
      obtain ⟨g1, g2, g3, g4, g5⟩ := h3
      dsimp only at g1 g2 g3 g4 g5
      by_cases hn : sn < sl
      · rw [ite_eq_left hn]
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le g2
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le g3
        obtain ⟨p, hp⟩ := g5 n (le_refl _) hn
        rw [t6_idx_of _ _ _ hp]
        left
        have cut : (small.toList.take m).drop n = some p :: (small.toList.take m).drop (n + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]
          congr 1
          have : (small.toList.take m)[n]? = some (some p) := by rw [List.getElem?_take_of_lt (by omega), Array.getElem?_toList, hp]
          rw [List.getElem?_eq_getElem (by simp; omega)] at this
          exact Option.some.inj this
        have same : ((Rs.setIdx small n none).toList.take m).drop (n + 1) = (small.toList.take m).drop (n + 1) := by
          apply List.ext_getElem?
          intro j
          rw [List.getElem?_drop, List.getElem?_drop]
          by_cases q : n + 1 + j < m
          · rw [List.getElem?_take_of_lt q, List.getElem?_take_of_lt q, Array.getElem?_toList, Array.getElem?_toList, t6_set_get _ _ _ _ (by omega), ite_eq_right (by omega)]
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        have hL' : L = pj.convert p :: ((((small.toList.take m).drop (n + 1)).filterMap fun x => x).map pj.convert ++ pts.toList.map pj.convert) := by
          rw [← h4]
          simp only [T6Pending, Int.toNat_natCast, cut]
          simp
        refine ⟨_, rfl, _, rfl, h0, rfl, ⟨by simp [Rs.setIdx, g1], by show (0 : ℤ) ≤ (n : ℤ) + 1; omega, by show (0 : ℤ) ≤ (m : ℤ); omega, g4, fun j a b => ?_⟩, ?_, ?_⟩
        · dsimp only at a b ⊢
          obtain ⟨q, hq⟩ := g5 j (by omega) b
          exact ⟨q, by rw [t6_set_get _ _ _ _ (by omega), ite_eq_right (by omega)]; exact hq⟩
        · rw [hL']; rfl
        · rw [hL']
          have e : ((n : ℤ) + 1).toNat = n + 1 := by omega
          simp only [T6Pending, Int.toNat_natCast, e, same]
          simp
      · rw [ite_eq_right hn]
        have hL' : L = pts.toList.map pj.convert := by
          rw [← h4]
          simp only [T6Pending]
          rw [List.drop_eq_nil_of_le (by simp; omega)]
          simp
        obtain ⟨r0, r1, r2, r3, r4, r5⟩ := t6_refill ⟨pj, pts, blk, org, #[], small, sn, sl⟩ (h.imp (fun q => by show pts.size < 8; omega) id) g1 rfl
        generalize ConvertIter.refill (⟨pj, pts, blk, org, #[], small, sn, sl⟩ : ConvertIter α) = r at r0 r1 r2 r3 r4 r5 ⊢
        dsimp only at r0 r1 r2 r3 r4 r5
        by_cases c : r.1 = true
        · right
          rw [ite_eq_right (by simp [c])]
          refine ⟨_, rfl, ⟨rfl, r0.trans h0, r1, r2, by rw [r3, hL']⟩, ?_⟩
          dsimp only
          rw [ite_eq_left (r5 c), ite_eq_right (by simp; omega)]
          omega
        · left
          rw [ite_eq_left c]
          have : pts = #[] := by by_contra q; exact c (r4.2 q)
          subst this
          refine ⟨_, rfl, _, rfl, r0.trans h0, r1, r2, ?_, ?_⟩
          · rw [hL']; rfl
          · rw [r3, hL']; rfl
    · rw [ite_eq_left ho]
      left
      obtain ⟨l⟩ := out
      cases l with
      | nil => simp at ho
      | cons a l =>
        refine ⟨_, rfl, _, rfl, h0, rfl, h3, ?_, ?_⟩
        · rw [← h4]; rfl
        · rw [← h4]; simp [T6Pending, Array.eraseIdxIfInBounds]
  · rintro ⟨a, b⟩ ⟨x, rfl, hx⟩
    exact hx

/-- The answer of the call number `k` of `next`, counted from zero. -/
def t6_call (s : ConvertIter α) : ℕ → Option (Except ProjError (α × α))
  | 0 => s.next.1
  | k + 1 => t6_call s.next.2 k

theorem t6_calls (k : ℕ) (s : ConvertIter α) (h : s.points.size < 8 ∨ T6ArraySame s.proj) (hs : T6Ready s) : t6_call s k = (T6Pending s)[k]? := by
  induction k generalizing s with
  | zero =>
    obtain ⟨-, -, -, e, -⟩ := t6_next s h hs
    rw [t6_call, e, List.head?_eq_getElem?]
  | succ k ih =>
    obtain ⟨z, a, b, -, e⟩ := t6_next s h hs
    rw [t6_call, ih _ (h.imp (fun q => by omega) (fun q => by rw [a]; exact q)) b, e, List.getElem?_tail]

/-- `convert_iter` gives, call after call, what `convert` gives for each point, the errors included, in the order of the points: the call number `k` gives the item of the point number `k`, none is lost or given twice, and every call after the last point gives nothing. A point that fails does not stop it. Under eight points this holds of every transform; from eight on, of those whose array conversion agrees with `convert`. -/
theorem t6_convert_iter (proj : Proj α) (points : Array (α × α)) (h : points.size < 8 ∨ T6ArraySame proj) (k : ℕ) :
    t6_call (proj.convert_iter points) k = points[k]?.map proj.convert ∧
    proj.convert_iter points = Gen.proj.convert_iter.convert_iter proj points ∧ T6Pending (Gen.proj.convert_iter.convert_iter proj points) = points.toList.map proj.convert := by
  have p : T6Pending (Gen.proj.convert_iter.convert_iter proj points) = points.toList.map proj.convert := by
    simp [T6Pending, Gen.proj.convert_iter.convert_iter]
  refine ⟨?_, rfl, p⟩
  show t6_call (Gen.proj.convert_iter.convert_iter proj points) k = _
  rw [t6_calls k _ h ⟨by simp [Gen.proj.convert_iter.convert_iter, SMALL_BATCH], le_refl _, le_refl _, by simp [Gen.proj.convert_iter.convert_iter], fun j a b => by
    simp [Gen.proj.convert_iter.convert_iter] at b; omega⟩, p]
  simp

end ProjModel.T6Iterator
