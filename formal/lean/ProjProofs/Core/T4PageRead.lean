import ProjProofs.LemmasC
import ProjModel.Gen.projdb_exe.s00
import ProjModel.Gen.projdb_exe.s02
import ProjModel.Gen.projdb_pages.s01

/-! # `projdb_pages` and `projdb_exe`: a range of the database, wherever it is asked for -/

namespace ProjModel.T4PageRead

open Gen.projdb_pages Gen.projdb_exe

variable {α : Type} [Num α]

theorem t4_idx_setIdx (a : Array Int) (i j v : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i < a.size) :
    Rs.idx (Rs.setIdx a i v) j = if j = i then v else Rs.idx a j := by
  have hi' : i.toNat < a.size := by omega
  unfold Rs.idx Rs.setIdx
  by_cases e : j = i
  · subst e; simp [Array.getD, hi']
  · have e' : ¬ i.toNat = j.toNat := by omega
    simp only [if_neg e, Array.getD, Array.size_setIfInBounds]
    split_ifs with q
    · exact Array.getElem_setIfInBounds_ne q e'
    · rfl

theorem t4_idx_slice (a : Array Int) (lo hi i : Int) (h0 : 0 ≤ lo) (hi0 : 0 ≤ i) (h : lo + i < hi) (hs : hi ≤ a.size) :
    Rs.idx (Rs.slice a lo hi) i = Rs.idx a (lo + i) := by
  have e : (lo + i).toNat = lo.toNat + i.toNat := by omega
  have h1 : lo.toNat + i.toNat < a.size := by omega
  have h2 : i.toNat < min hi.toNat a.size - lo.toNat := by omega
  simp [Rs.idx, Rs.slice, Array.getD, e, h1, h2]

theorem t4_ext (a b : Array Int) (hs : a.size = b.size) (h : ∀ i : Int, 0 ≤ i → i < a.size → Rs.idx a i = Rs.idx b i) :
    a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i (by omega) (by exact_mod_cast h1)
  simpa [Rs.idx, Array.getD, h1, h2] using this

/-- Page `i` as `decode` gives it: an answer and 4096 bytes. -/
def t4_page (α : Type) [Num α] (p : Pages) (i : Int) : Option Unit × Array Int :=
  p.decode (α := α) i (Array.replicate (Int.toNat (PAGE (α := α))) 0)

theorem t4_page_past (p : Pages) (i : Int) (h : p.count ≤ i) : (t4_page α p i).1 = none := by
  unfold t4_page Pages.decode
  rw [if_pos h]; rfl

/-- What is left of the loop of `read`: its answer when it stopped inside, else the buffer. -/
def t4_end (s : Option (Option Unit × Array Int) × Int × Array Int × Int) : Option Unit × Array Int :=
  match s.1 with
  | some r => r
  | none => (some (), s.2.2.1)

theorem t4_bind {σ γ : Type} (x : Id σ) (k : σ → Id γ) (g : σ → γ) (h : ∀ s, Id.run (k s) = g s) :
    Id.run (x >>= k) = g (Id.run x) := h _

theorem t4_read_loop (p : Pages) (o : Int) (out : Array Int) :
    ∃ f : Nat → Option (Option Unit × Array Int) × Int × Array Int × Int →
        Id (ForInStep (Option (Option Unit × Array Int) × Int × Array Int × Int)),
      p.read (α := α) o out = t4_end (Id.run (forIn [0:Rs.loopFuel] (none, o, out, 0) f))
      ∧ ∀ i s, f i s = if ¬ s.2.2.2 < Int.ofNat s.2.2.1.size then .done (none, s.2.1, s.2.2.1, s.2.2.2)
        else match (t4_page α p (Int.tdiv s.2.1 4096)).1 with
          | some _ => .yield (none, s.2.1 + Rs.imin (4096 - Int.tmod s.2.1 4096) (Int.ofNat s.2.2.1.size - s.2.2.2),
            Id.run (forIn (Rs.rangeI 0 (Rs.imin (4096 - Int.tmod s.2.1 4096) (Int.ofNat s.2.2.1.size - s.2.2.2))) s.2.2.1
              fun slot b => .yield (Rs.setIdx b (s.2.2.2 + slot)
                (Rs.idx (t4_page α p (Int.tdiv s.2.1 4096)).2 (Int.tmod s.2.1 4096 + slot)))),
            s.2.2.2 + Rs.imin (4096 - Int.tmod s.2.1 4096) (Int.ofNat s.2.2.1.size - s.2.2.2))
          | none => .done (some (none, s.2.2.1), s.2.1, s.2.2.1, s.2.2.2) := by
  unfold Pages.read
  dsimp only
  refine ⟨_, t4_bind _ _ t4_end (by rintro ⟨_ | _, _⟩ <;> rfl), ?_⟩
  rintro i ⟨r, off, buf, at'⟩
  simp only [show (PAGE (α := α) : Int) = 4096 from rfl]
  have pg : ∀ i, p.decode (α := α) i (Array.replicate (Int.toNat 4096) 0) = t4_page α p i := fun _ => rfl
  simp only [pg]
  split_ifs with c
  · cases (t4_page α p (Int.tdiv off 4096)).1 <;> rfl
  · rfl

theorem t4_read_all (p : Pages) (o : Int) (out : Array Int) (ho : 0 ≤ o) (hf : (out.size : Int) ≤ 4096 * 999998) :
    (p.read (α := α) o out).2.size = out.size
    ∧ (((p.read (α := α) o out).1 = some () ∧ ∀ k : Int, 0 ≤ k → k < out.size → (t4_page α p ((o + k) / 4096)).1 = some ()
        ∧ Rs.idx (p.read (α := α) o out).2 k = Rs.idx (t4_page α p ((o + k) / 4096)).2 ((o + k) % 4096))
      ∨ (p.read (α := α) o out).1 = none ∧ ∃ k : Int, 0 ≤ k ∧ k < out.size ∧ (t4_page α p ((o + k) / 4096)).1 = none) := by
  let Good : Option Unit × Array Int → Prop := fun r => r.2.size = out.size
    ∧ ((r.1 = some () ∧ ∀ k : Int, 0 ≤ k → k < out.size → (t4_page α p ((o + k) / 4096)).1 = some ()
        ∧ Rs.idx r.2 k = Rs.idx (t4_page α p ((o + k) / 4096)).2 ((o + k) % 4096))
      ∨ r.1 = none ∧ ∃ k : Int, 0 ≤ k ∧ k < out.size ∧ (t4_page α p ((o + k) / 4096)).1 = none)
  show Good (p.read (α := α) o out)
  obtain ⟨f, hr, hf0⟩ := t4_read_loop (α := α) p o out
  rw [hr]
  refine LotC.while_inv (σ := Option (Option Unit × Array Int) × Int × Array Int × Int) Rs.loopFuel (none, o, out, 0) f
    (fun s => s.1 = none ∧ 0 ≤ s.2.2.2 ∧ s.2.2.2 ≤ out.size ∧ s.2.1 = o + s.2.2.2 ∧ s.2.2.1.size = out.size
      ∧ ∀ k : Int, 0 ≤ k → k < s.2.2.2 → (t4_page α p ((o + k) / 4096)).1 = some ()
        ∧ Rs.idx s.2.2.1 k = Rs.idx (t4_page α p ((o + k) / 4096)).2 ((o + k) % 4096))
    (fun s => Good (t4_end s))
    (fun s => if s.2.2.2 < out.size then ((out.size - s.2.2.2 + s.2.1 % 4096 + 4095) / 4096).toNat else 0)
    ⟨rfl, le_rfl, by simp, by simp, rfl, fun k h1 h2 => by simp only at h2; omega⟩ ?_ ?_
  · show (if (0 : Int) < out.size then ((out.size - 0 + o % 4096 + 4095) / 4096).toNat else 0) < 1000000
    split_ifs <;> omega
  · rintro n ⟨r, off, buf, at'⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    rw [hf0 n]
    simp only at h1 h2 h3 h4 h5 h6 ⊢
    subst h1; subst h4
    by_cases c : at' < Int.ofNat buf.size
    · have c' : at' < out.size := by simp only [Int.ofNat_eq_natCast] at c; omega
      simp only [if_neg (not_not.2 c)]
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega)]
      cases e : (t4_page α p ((o + at') / 4096)).1 with
      | none => exact .inl ⟨_, rfl, h5, .inr ⟨rfl, at', h2, c', e⟩⟩
      | some u =>
        right
        have ht : Rs.imin (4096 - (o + at') % 4096) (Int.ofNat buf.size - at') = min (4096 - (o + at') % 4096) (out.size - at') := by
          simp only [Rs.imin, Int.ofNat_eq_natCast, h5]
        rw [ht]
        generalize hT : min (4096 - (o + at') % 4096) ((out.size : Int) - at') = T
        have T1 : 0 < T := by omega
        have T2 : T ≤ 4096 - (o + at') % 4096 := by omega
        have T3 : at' + T ≤ out.size := by omega
        have inner : ∀ f : Int → Array Int → Id (ForInStep (Array Int)),
            (∀ i s, f i s = .yield (Rs.setIdx s (at' + i) (Rs.idx (t4_page α p ((o + at') / 4096)).2 ((o + at') % 4096 + i)))) →
            (Id.run (forIn (Rs.rangeI 0 T) buf f)).size = out.size ∧ ∀ k : Int, 0 ≤ k → Rs.idx (Id.run (forIn (Rs.rangeI 0 T) buf f)) k
              = if at' ≤ k ∧ k < at' + T then Rs.idx (t4_page α p ((o + at') / 4096)).2 ((o + at') % 4096 + (k - at')) else Rs.idx buf k := by
          intro f hf'
          refine LotC.range_inv 0 T T1.le buf f
            (fun n s => s.size = out.size ∧ ∀ k : Int, 0 ≤ k → Rs.idx s k
              = if at' ≤ k ∧ k < at' + n then Rs.idx (t4_page α p ((o + at') / 4096)).2 ((o + at') % 4096 + (k - at')) else Rs.idx buf k)
            (fun s => s.size = out.size ∧ ∀ k : Int, 0 ≤ k → Rs.idx s k
              = if at' ≤ k ∧ k < at' + T then Rs.idx (t4_page α p ((o + at') / 4096)).2 ((o + at') % 4096 + (k - at')) else Rs.idx buf k)
            ⟨h5, fun k hk => by rw [if_neg (by omega)]⟩ (fun s h => h) ?_
          rintro n s hn0 hn ⟨q1, q2⟩
          refine .inr ⟨_, hf' n s, by simp [Rs.setIdx, q1], fun k hk => ?_⟩
          rw [t4_idx_setIdx _ _ _ _ (by omega) hk (by omega), q2 k hk]
          by_cases w : k = at' + n
          · rw [if_pos w, if_pos (by omega), w, show at' + n - at' = n by ring]
          · rw [if_neg w]
            by_cases z : at' ≤ k ∧ k < at' + n
            · rw [if_pos z, if_pos (by omega)]
            · rw [if_neg z, if_neg (by omega)]
        obtain ⟨q1, q2⟩ := inner _ fun i s => rfl
        refine ⟨_, rfl, ⟨rfl, ?_, ?_, ?_, q1, ?_⟩, ?_⟩
        · show 0 ≤ at' + T; omega
        · exact T3
        · show o + at' + T = o + (at' + T); ring
        · intro k k0 k1
          have k1' : k < at' + T := k1
          by_cases w : k < at'
          · refine ⟨(h6 k k0 w).1, (q2 k k0).trans ?_⟩
            rw [if_neg (by omega)]; exact (h6 k k0 w).2
          · have d1 : (o + k) / 4096 = (o + at') / 4096 := by omega
            have d2 : (o + k) % 4096 = (o + at') % 4096 + (k - at') := by omega
            refine ⟨by rw [d1, e], (q2 k k0).trans ?_⟩
            rw [if_pos (by omega), d1, d2]
        · show (if at' + T < out.size then ((out.size - (at' + T) + (o + at' + T) % 4096 + 4095) / 4096).toNat else 0)
            < if at' < out.size then ((out.size - at' + (o + at') % 4096 + 4095) / 4096).toNat else 0
          rw [if_pos c']
          split_ifs <;> omega
    · simp only [if_pos c]
      simp only [Int.ofNat_eq_natCast] at c
      exact .inl ⟨_, rfl, h5, .inl ⟨rfl, fun k k0 k1 => h6 k k0 (by omega)⟩⟩

/-- `read`, for a buffer under 4 GB (the number of rounds the model allows): it answers exactly when every page it touches is
decoded, and byte `k` of the buffer is then byte `(offset + k) % 4096` of page `(offset + k) / 4096`, over any number of page
limits. The size of the buffer never changes. -/
theorem t4_read (p : Pages) (o : Int) (out : Array Int) (ho : 0 ≤ o) (hf : (out.size : Int) ≤ 4096 * 999998) :
    ((p.read (α := α) o out).1 = some () ↔ ∀ k : Int, 0 ≤ k → k < out.size → (t4_page α p ((o + k) / 4096)).1 = some ())
    ∧ ((p.read (α := α) o out).1 = some () → ∀ k : Int, 0 ≤ k → k < out.size →
      Rs.idx (p.read (α := α) o out).2 k = Rs.idx (t4_page α p ((o + k) / 4096)).2 ((o + k) % 4096))
    ∧ (p.read (α := α) o out).2.size = out.size := by
  obtain ⟨h0, h | ⟨h, k, k0, k1, k2⟩⟩ := t4_read_all (α := α) p o out ho hf
  · exact ⟨⟨fun _ k a b => (h.2 k a b).1, fun _ => h.1⟩, fun _ k a b => (h.2 k a b).2, h0⟩
  · refine ⟨⟨fun q => ?_, fun q => ?_⟩, fun q => ?_, h0⟩
    · rw [h] at q; cases q
    · have := q k k0 k1; rw [k2] at this; cases this
    · rw [h] at q; cases q

/-- `whole` is `read` of everything: an answer when every page is decoded, and it holds all the pages one after the other. -/
theorem t4_whole (p : Pages) (img : Array Int) (h0 : 0 ≤ p.len) (hf : p.len ≤ 4096 * 999998) :
    p.whole (α := α) = some img ↔ (img.size : Int) = p.len ∧ ∀ k : Int, 0 ≤ k → k < p.len →
      (t4_page α p (k / 4096)).1 = some () ∧ Rs.idx img k = Rs.idx (t4_page α p (k / 4096)).2 (k % 4096) := by
  have hs : ((Array.replicate p.len.toNat (0 : Int)).size : Int) = p.len := by rw [Array.size_replicate]; omega
  have r := t4_read (α := α) p 0 (Array.replicate p.len.toNat 0) le_rfl (by omega)
  simp only [zero_add, hs] at r
  unfold Pages.whole
  cases e : (p.read (α := α) 0 (Array.replicate p.len.toNat 0)).1 with
  | none =>
    simp only [e]
    constructor
    · intro h; cases h
    · rintro ⟨-, h⟩
      have := r.1.2 fun k a b => (h k a b).1
      rw [e] at this; cases this
  | some u =>
    simp only [e]
    have q := r.1.1 e
    have q2 := r.2.1 e
    constructor
    · intro h; cases h
      exact ⟨by rw [r.2.2]; exact hs, fun k a b => ⟨q k a b, q2 k a b⟩⟩
    · rintro ⟨s, h⟩
      show some _ = _
      congr 1
      refine t4_ext _ _ (by have := r.2.2; omega) fun k a b => ?_
      rw [r.2.2, hs] at b
      rw [q2 k a b, (h k a b).2]

/-- A read is a part of the image: once `whole` answers, `read` answers for a range that is not empty exactly when it is inside
the database, and gives the bytes of the image that are there. -/
theorem t4_read_image (p : Pages) (img : Array Int) (o : Int) (out : Array Int) (hw : p.whole (α := α) = some img)
    (hl : p.count * 4096 = p.len) (h0 : 0 ≤ p.len) (hf : p.len ≤ 4096 * 999998) (ho : 0 ≤ o) (hs : 0 < out.size)
    (hf' : (out.size : Int) ≤ 4096 * 999998) :
    ((p.read (α := α) o out).1 = some () ↔ o + out.size ≤ p.len)
    ∧ (o + out.size ≤ p.len → p.read (α := α) o out = (some (), Rs.slice img o (o + out.size))) := by
  obtain ⟨w1, w2⟩ := (t4_whole (α := α) p img h0 hf).1 hw
  obtain ⟨r1, r2, r3⟩ := t4_read (α := α) p o out ho hf'
  have i : (p.read (α := α) o out).1 = some () ↔ o + out.size ≤ p.len := by
    rw [r1]
    constructor
    · intro h
      by_contra c
      have a := h (out.size - 1) (by omega) (by omega)
      rw [t4_page_past p _ (by omega)] at a
      cases a
    · intro h k a b
      exact (w2 (o + k) (by omega) (by omega)).1
  refine ⟨i, fun h => ?_⟩
  refine Prod.ext (i.2 h) ?_
  have z : (Rs.slice img o (o + out.size)).size = out.size := by simp only [Rs.slice, Array.size_extract]; omega
  refine t4_ext _ _ (by rw [r3, z]) fun k a b => ?_
  rw [r3] at b
  rw [r2 (i.2 h) k a b, t4_idx_slice _ _ _ _ ho a (by omega) (by omega), (w2 (o + k) (by omega) (by omega)).2]

/-- Reading nothing always answers, wherever it is. -/
theorem t4_read_empty (p : Pages) (o : Int) (out : Array Int) (ho : 0 ≤ o) (hs : out.size = 0) :
    p.read (α := α) o out = (some (), out) := by
  obtain ⟨r1, -, r3⟩ := t4_read (α := α) p o out ho (by omega)
  exact Prod.ext (r1.2 fun k a b => by omega)
    ((Array.eq_empty_of_size_eq_zero (r3.trans hs)).trans (Array.eq_empty_of_size_eq_zero hs).symm)

/-- What SQLite gets from `xRead`. No database or a negative number is an error of reading. Otherwise, with the image `img` and
a buffer of `amount` bytes: the bytes asked for and `SQLITE_OK` when they are all there; past the end, the bytes that are
there, zeros for the rest, and `SQLITE_IOERR_SHORT_READ` (522), as SQLite asks. -/
theorem t4_io_read (p : Pages) (img buffer : Array Int) (amount offset : Int) :
    io_read (α := α) none buffer amount offset = (266, buffer)
    ∧ ((amount < 0 ∨ offset < 0) → io_read (α := α) (some p) buffer amount offset = (266, buffer))
    ∧ (p.whole (α := α) = some img → p.count * 4096 = p.len → 0 ≤ p.len → p.len ≤ 4096 * 999998 → 0 ≤ amount →
      amount < 2 ^ 31 → 0 ≤ offset → offset < 2 ^ 63 → (buffer.size : Int) = amount →
      io_read (α := α) (some p) buffer amount offset =
        if amount = 0 ∨ offset + amount ≤ p.len then (0, Rs.slice img offset (offset + amount))
        else (522, Rs.slice img offset p.len ++ Array.replicate (amount - max 0 (p.len - offset)).toNat 0)) := by
  refine ⟨rfl, fun h => ?_, ?_⟩
  · unfold io_read
    simp only [if_pos h]; rfl
  · intro hw hl h0 hf a0 a1 o0 o1 hb
    have hi := ((t4_whole (α := α) p img h0 hf).1 hw).1
    unfold io_read
    have wa : Rs.wrapU 64 amount = amount := Int.emod_eq_of_lt a0 (by omega)
    have wo : Rs.wrapU 64 offset = offset := Int.emod_eq_of_lt o0 (by omega)
    simp only [if_neg (show ¬ (amount < 0 ∨ offset < 0) by omega), wa, wo, show p.len' (α := α) = p.len from rfl]
    have hc : Rs.imin amount (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (p.len - offset))) = min amount (max 0 (p.len - offset)) := by
      simp only [Rs.imin, Rs.imax]; omega
    rw [hc]
    generalize hC : min amount (max 0 (p.len - offset)) = C
    have hs : ((Rs.slice buffer 0 C).size : Int) = C := by simp only [Rs.slice, Array.size_extract]; omega
    have hr : p.read (α := α) offset (Rs.slice buffer 0 C) = (some (), Rs.slice img offset (offset + C)) := by
      by_cases z : C = 0
      · have e1 : Rs.slice buffer 0 C = #[] := Array.eq_empty_of_size_eq_zero (by omega)
        have e2 : Rs.slice img offset (offset + C) = #[] := by
          apply Array.eq_empty_of_size_eq_zero; simp only [Rs.slice, Array.size_extract]; omega
        rw [e1, e2]; exact t4_read_empty p offset #[] o0 rfl
      · have := (t4_read_image (α := α) p img offset (Rs.slice buffer 0 C) hw hl h0 hf o0 (by omega) (by omega)).2 (by omega)
        rw [hs] at this; exact this
    rw [hr]
    simp only [Option.isNone_some, Bool.false_eq_true, if_false]
    by_cases q : amount = 0 ∨ offset + amount ≤ p.len
    · have e : amount = C := by omega
      rw [if_pos e, if_pos q, ← e]; rfl
    · have e : ¬ amount = C := by omega
      rw [if_neg e, if_neg q]
      have s1 : Rs.slice (Rs.slice img offset (offset + C)) 0 amount = Rs.slice img offset p.len := by
        have z1 : Rs.slice (Rs.slice img offset (offset + C)) 0 amount = Rs.slice img offset (offset + C) := by
          have : (Rs.slice img offset (offset + C)).size ≤ amount.toNat := by
            simp only [Rs.slice, Array.size_extract]; omega
          exact Array.extract_eq_self_of_le this
        rw [z1]
        by_cases w : offset ≤ p.len
        · rw [show offset + C = p.len by omega]
        · rw [Array.eq_empty_of_size_eq_zero (xs := Rs.slice img offset (offset + C)) (by simp only [Rs.slice, Array.size_extract]; omega),
            Array.eq_empty_of_size_eq_zero (xs := Rs.slice img offset p.len) (by simp only [Rs.slice, Array.size_extract]; omega)]
      have s2 : amount.toNat - (Rs.slice img offset (offset + C)).size = (amount - max 0 (p.len - offset)).toNat := by
        simp only [Rs.slice, Array.size_extract]; omega
      rw [s1, s2]; rfl

/-- `xRead` fails with `SQLITE_IOERR_READ` (266) for one more reason only: a page it touches, among those before the end of the
database, is not decoded. The bytes of the buffer past the end of the database are then those received. -/
theorem t4_io_read_refused (p : Pages) (buffer : Array Int) (amount offset : Int) (h0 : 0 ≤ p.len) (a0 : 0 ≤ amount)
    (a1 : amount < 2 ^ 31) (o0 : 0 ≤ offset) (o1 : offset < 2 ^ 63) (hb : (buffer.size : Int) = amount) :
    ((io_read (α := α) (some p) buffer amount offset).1 = 266 ↔
      ∃ k : Int, 0 ≤ k ∧ k < amount ∧ offset + k < min p.len (offset + (2 ^ 64 - 1)) ∧ (t4_page α p ((offset + k) / 4096)).1 = none)
    ∧ ((io_read (α := α) (some p) buffer amount offset).1 = 266 → ∀ i : Nat, p.len ≤ offset + i →
      (io_read (α := α) (some p) buffer amount offset).2[i]? = buffer[i]?) := by
  have wa : Rs.wrapU 64 amount = amount := Int.emod_eq_of_lt a0 (by omega)
  have wo : Rs.wrapU 64 offset = offset := Int.emod_eq_of_lt o0 (by omega)
  unfold io_read
  simp only [if_neg (show ¬ (amount < 0 ∨ offset < 0) by omega), wa, wo, show p.len' (α := α) = p.len from rfl]
  have hc : Rs.imin amount (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (p.len - offset))) = min amount (max 0 (min (2 ^ 64 - 1) (p.len - offset))) := by
    simp only [Rs.imin, Rs.imax]
  rw [hc]
  generalize hC : min amount (max 0 (min (2 ^ 64 - 1) (p.len - offset))) = C
  have hs : ((Rs.slice buffer 0 C).size : Int) = C := by simp only [Rs.slice, Array.size_extract]; omega
  have hz := (t4_read (α := α) p offset (Rs.slice buffer 0 C) o0 (by omega)).2.2
  have hr := (t4_read (α := α) p offset (Rs.slice buffer 0 C) o0 (by omega)).1
  rw [hs] at hr
  cases e : (p.read (α := α) offset (Rs.slice buffer 0 C)).1 with
  | none =>
    refine ⟨iff_of_true rfl ?_, fun _ i hi => ?_⟩
    swap
    · show ((p.read (α := α) offset (Rs.slice buffer 0 C)).2 ++ Rs.slice buffer C (Int.ofNat buffer.size))[i]? = _
      have z : ((p.read (α := α) offset (Rs.slice buffer 0 C)).2.size : Int) = C := by rw [hz, hs]
      have z2 : (p.read (α := α) offset (Rs.slice buffer 0 C)).2.size = C.toNat := by omega
      rw [Array.getElem?_append, z2]
      split
      · next q => omega
      · simp only [Rs.slice, Array.getElem?_extract, Int.ofNat_eq_natCast]
        by_cases q : i < buffer.size
        · rw [ite_eq_left (by omega)]; congr 1; omega
        · rw [ite_eq_right (by omega), Array.getElem?_eq_none (by omega)]
    by_contra n
    have : ∀ k : Int, 0 ≤ k → k < C → (t4_page α p ((offset + k) / 4096)).1 = some () := by
      intro k k0 k1
      cases q : (t4_page α p ((offset + k) / 4096)).1 with
      | some u => rfl
      | none => exact absurd ⟨k, k0, by omega, by omega, q⟩ n
    rw [hr.2 this] at e; cases e
  | some u =>
    have n : ¬ ∃ k : Int, 0 ≤ k ∧ k < amount ∧ offset + k < min p.len (offset + (2 ^ 64 - 1))
        ∧ (t4_page α p ((offset + k) / 4096)).1 = none := by
      rintro ⟨k, k0, k1, k2, k3⟩
      have := hr.1 e k k0 (by omega)
      rw [k3] at this; cases this
    simp only [Option.isNone_some, Bool.false_eq_true, if_false]
    by_cases w : amount = C
    · rw [if_pos w]
      exact ⟨iff_of_false (fun h => absurd (show (0 : Int) = 266 from h) (by norm_num)) n,
        fun h => absurd (show (0 : Int) = 266 from h) (by norm_num)⟩
    · rw [if_neg w]
      exact ⟨iff_of_false (fun h => absurd (show (522 : Int) = 266 from h) (by norm_num)) n,
        fun h => absurd (show (522 : Int) = 266 from h) (by norm_num)⟩

end ProjModel.T4PageRead
