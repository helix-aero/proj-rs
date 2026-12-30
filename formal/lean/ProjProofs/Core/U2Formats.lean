import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: the format of `-f`, `%[+][width][.precision]spec` -/

namespace ProjModel.U2Formats

open ProjModel Gen.bin.cs2cs

variable {α : Type} [Num α]

/-! ## The grammar -/

/-- The number a run of digits writes. -/
def u2_val (digits : List Int) : Int := digits.foldl (fun n d => 10 * n + (d - 48)) 0

/-- The letter at the end, with nothing after it. -/
def u2_letter (make : Int → NumFmt) : List Int → Option NumFmt
  | [c] => if c ∈ [101, 69, 102, 70, 103, 71] then some (make c) else none
  | _ => none

/-- A point and the digits after it, 1000 at most; the point alone is a precision of 0. -/
def u2_precision (make : Option Int → Int → NumFmt) : List Int → Option NumFmt
  | 46 :: r =>
    if u2_val (r.takeWhile Rs.isDigit) ≤ 1000 then u2_letter (make (some (u2_val (r.takeWhile Rs.isDigit)))) (r.dropWhile Rs.isDigit)
    else none
  | r => u2_letter (make none) r

private theorem u2_precision_point (make : Option Int → Int → NumFmt) (r : List Int) : u2_precision make (46 :: r) =
    if u2_val (r.takeWhile Rs.isDigit) ≤ 1000 then u2_letter (make (some (u2_val (r.takeWhile Rs.isDigit)))) (r.dropWhile Rs.isDigit)
    else none := rfl

/-- A width, 1000 at most; a zero in front asks for zeros. -/
def u2_width (plus : Bool) (r : List Int) : Option NumFmt :=
  let digits := r.takeWhile Rs.isDigit
  if digits = [] then
    u2_precision (fun p c => ⟨plus, false, none, p, c⟩) r
  else if u2_val digits ≤ 1000 then
    u2_precision (fun p c => ⟨plus, decide (digits.head? = some 48), some (u2_val digits), p, c⟩) (r.dropWhile Rs.isDigit)
  else none

/-- A percent sign, then a plus sign or not. -/
def u2_format : List Int → Option NumFmt
  | 37 :: 43 :: r => u2_width true r
  | 37 :: r => u2_width false r
  | _ => none

/-! ## The scan is that grammar -/

private abbrev E := Option NumFmt × Int × Int

private def u2_digit (b : Array Int) (i : Int) : Prop := ((Option.map (fun x => Rs.isDigit x) (Rs.getO b i)).getD false) = true

local instance (b : Array Int) (i : Int) : Decidable (u2_digit b i) := by unfold u2_digit; infer_instance

private def u2_next (b : Array Int) (i v : Int) : Int :=
  Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (v * 10)) + (Rs.idx b i - 48)))

private theorem u2_get (b : Array Int) (i : ℕ) : Rs.getO b (i : Int) = (b.toList.drop i).head? := by
  simp [Rs.getO, List.head?_drop]

private theorem u2_drop (b : Array Int) (i : ℕ) (c : Int) (r : List Int) (h : b.toList.drop i = c :: r) :
    b.toList.drop (i + 1) = r ∧ i < b.size ∧ Rs.idx b (i : Int) = c := by
  have hl : i < b.size := by
    by_contra hn
    rw [List.drop_eq_nil_of_le (by simpa using hn)] at h
    cases h
  refine ⟨by rw [← List.drop_drop, h]; rfl, hl, ?_⟩
  have := u2_get b i
  rw [h] at this
  simp only [Rs.getO, Int.toNat_natCast, List.head?_cons] at this
  simp [Rs.idx, Array.getD_eq_getD_getElem?, this]

private theorem u2_val_mono (l : List Int) (h : ∀ d ∈ l, 48 ≤ d) : ∀ v, 0 ≤ v → v ≤ l.foldl (fun n d => 10 * n + (d - 48)) v := by
  induction l with
  | nil => intro v _; exact le_refl v
  | cons d l ih =>
    intro v hv
    have h1 := h d (by simp)
    have := ih (fun e he => h e (by simp [he])) (10 * v + (d - 48)) (by omega)
    rw [List.foldl_cons]; omega

private theorem u2_number (b : Array Int) (f : ℕ → E → Option (ForInStep E))
    (hf : ∀ a i v, f a (none, i, v) = if ¬ u2_digit b i then some (.done (none, i, v))
      else if u2_next b i v > 1000 then none else some (.yield (none, i + 1, u2_next b i v))) (l : List ℕ) :
    ∀ (i : ℕ) (v : Int) (r : List Int), b.toList.drop i = r → 0 ≤ v → v ≤ 1000 → r.length < l.length →
      (forIn l ((none, (i : Int), v) : E) f : Option E) =
        if (r.takeWhile Rs.isDigit).foldl (fun n d => 10 * n + (d - 48)) v ≤ 1000 then
          some (none, ((i + (r.takeWhile Rs.isDigit).length : ℕ) : Int), (r.takeWhile Rs.isDigit).foldl (fun n d => 10 * n + (d - 48)) v)
        else none := by
  induction l with
  | nil => intro i v r _ _ _ h; simp at h
  | cons a l ih =>
    intro i v r hr h0 h1 hl
    rw [List.forIn_cons, hf]
    cases r with
    | nil =>
      have : ¬ u2_digit b i := by unfold u2_digit; rw [u2_get, hr]; simp
      rw [ite_eq_left this]
      simp [h1]
    | cons c r =>
      obtain ⟨e1, e2, e3⟩ := u2_drop b i c r hr
      by_cases hc : Rs.isDigit c = true
      · have : u2_digit b i := by unfold u2_digit; rw [u2_get, hr]; simpa using hc
        rw [ite_eq_right (not_not.mpr this)]
        have hr2 : 48 ≤ c ∧ c ≤ 57 := by
          unfold Rs.isDigit at hc
          rwa [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
        have hn : u2_next b i v = 10 * v + (c - 48) := by
          unfold u2_next Rs.imax Rs.imin; rw [e3]; omega
        rw [hn, List.takeWhile_cons, ite_eq_left hc, List.foldl_cons]
        by_cases hv : 10 * v + (c - 48) > 1000
        · rw [ite_eq_left hv, ite_eq_right]
          · rfl
          · have := u2_val_mono (r.takeWhile Rs.isDigit) (fun d hd => by
              have := List.mem_takeWhile_imp hd
              unfold Rs.isDigit at this
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
              exact this.1) (10 * v + (c - 48)) (by omega)
            omega
        · rw [ite_eq_right hv]
          have := ih (i + 1) (10 * v + (c - 48)) r e1 (by omega) (by omega) (by simpa using hl)
          change forIn l ((none, (i : Int) + 1, _) : E) f = _
          rw [show (i : Int) + 1 = ((i + 1 : ℕ) : Int) by push_cast; rfl, this]
          have e : i + 1 + (r.takeWhile Rs.isDigit).length = i + (c :: r.takeWhile Rs.isDigit).length := by
            rw [List.length_cons]; omega
          rw [e]
      · have : ¬ u2_digit b i := by unfold u2_digit; rw [u2_get, hr]; simpa using hc
        rw [ite_eq_left this, List.takeWhile_cons, ite_eq_right hc]
        simp [h1]

private theorem u2_number_range (b : Array Int) (hb : b.size < Rs.loopFuel) (f : ℕ → E → Option (ForInStep E))
    (hf : ∀ a i v, f a (none, i, v) = if ¬ u2_digit b i then some (.done (none, i, v))
      else if u2_next b i v > 1000 then none else some (.yield (none, i + 1, u2_next b i v)))
    (j : Int) (i : ℕ) (hj : j = i) (k : E → Option NumFmt) :
    ((forIn [0:Rs.loopFuel] ((none, j, 0) : E) f : Option E) >>= k) =
      if u2_val ((b.toList.drop i).takeWhile Rs.isDigit) ≤ 1000 then
        k (none, ((i + ((b.toList.drop i).takeWhile Rs.isDigit).length : ℕ) : Int), u2_val ((b.toList.drop i).takeWhile Rs.isDigit))
      else none := by
  subst hj
  rw [Std.Legacy.Range.forIn_eq_forIn_range', u2_number b f hf _ i 0 _ rfl (le_refl _) (by norm_num)]
  · unfold u2_val
    split_ifs <;> rfl
  · rw [List.length_range', List.length_drop]
    simp only [Std.Legacy.Range.size, Array.length_toList]
    omega

private theorem u2_end (b : Array Int) (j : Int) (i : ℕ) (hj : j = i) (make : Int → NumFmt) (K : Int → Option NumFmt)
    (hK : ∀ t, K t = if j + 1 ≠ Int.ofNat b.size ∨
      ¬ (decide (t = 101 ∨ t = 69 ∨ t = 102 ∨ t = 70 ∨ t = 103 ∨ t = 71)) = true then none else some (make t)) :
    (Rs.getO b j >>= K) = u2_letter make (b.toList.drop i) := by
  subst hj
  rw [u2_get]
  cases hr : b.toList.drop i with
  | nil => rfl
  | cons c r =>
    have hlen : (b.toList.drop i).length = b.size - i := by rw [List.length_drop, Array.length_toList]
    obtain ⟨_, e2, _⟩ := u2_drop b i c r hr
    rw [hr, List.length_cons] at hlen
    change K c = _
    rw [hK]
    unfold u2_letter
    cases r with
    | nil =>
      have : (i : Int) + 1 = Int.ofNat b.size := by simp at hlen ⊢; omega
      simp only [this, ne_eq, not_true_eq_false, false_or, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
      split_ifs <;> rfl
    | cons d r =>
      have : (i : Int) + 1 ≠ Int.ofNat b.size := by simp at hlen ⊢; omega
      rw [ite_eq_left (Or.inl this)]

private theorem u2_digit_run (b : Array Int) (i : ℕ) : u2_digit b i ↔ (b.toList.drop i).takeWhile Rs.isDigit ≠ [] := by
  unfold u2_digit
  rw [u2_get]
  cases b.toList.drop i with
  | nil => simp
  | cons c r =>
    by_cases hc : Rs.isDigit c = true <;> simp [hc]

private theorem u2_after (b : Array Int) (i : ℕ) :
    b.toList.drop (i + ((b.toList.drop i).takeWhile Rs.isDigit).length) = (b.toList.drop i).dropWhile Rs.isDigit := by
  rw [← List.drop_drop]
  generalize b.toList.drop i = r
  conv_lhs => rw [← List.takeWhile_append_dropWhile (p := Rs.isDigit) (l := r)]
  rw [List.drop_left' (by simp)]

private theorem u2_point (b : Array Int) (hb : b.size < Rs.loopFuel) (j : Int) (i : ℕ) (hj : j = i)
    (make : Option Int → Int → NumFmt) (f : ℕ → E → Option (ForInStep E)) (k : E → Option NumFmt) (K1 K2 : Int → Option NumFmt)
    (hf : ∀ a i v, f a (none, i, v) = if ¬ u2_digit b i then some (.done (none, i, v))
      else if u2_next b i v > 1000 then none else some (.yield (none, i + 1, u2_next b i v)))
    (hk : ∀ n v, k (none, n, v) = (Rs.getO b n >>= fun t => if n + 1 ≠ Int.ofNat b.size ∨
      ¬ (decide (t = 101 ∨ t = 69 ∨ t = 102 ∨ t = 70 ∨ t = 103 ∨ t = 71)) = true then none else some (make (some v) t)))
    (hK1 : ∀ t, K1 t = if j + 1 + 1 ≠ Int.ofNat b.size ∨
      ¬ (decide (t = 101 ∨ t = 69 ∨ t = 102 ∨ t = 70 ∨ t = 103 ∨ t = 71)) = true then none else some (make (some 0) t))
    (hK2 : ∀ t, K2 t = if j + 1 ≠ Int.ofNat b.size ∨
      ¬ (decide (t = 101 ∨ t = 69 ∨ t = 102 ∨ t = 70 ∨ t = 103 ∨ t = 71)) = true then none else some (make none t)) :
    (if Rs.getO b j = some 46 then
      if u2_digit b (j + 1) then ((forIn [0:Rs.loopFuel] ((none, j + 1, 0) : E) f : Option E) >>= k) else (Rs.getO b (j + 1) >>= K1)
    else (Rs.getO b j >>= K2)) = u2_precision make (b.toList.drop i) := by
  have hj1 : j + 1 = ((i + 1 : ℕ) : Int) := by rw [hj]; push_cast; rfl
  have h46 : Rs.getO b j = some 46 ↔ ∃ r, b.toList.drop i = 46 :: r := by
    rw [hj, u2_get]
    cases b.toList.drop i <;> simp
  by_cases h : Rs.getO b j = some 46
  · obtain ⟨r, hr⟩ := h46.mp h
    obtain ⟨e1, e2, _⟩ := u2_drop b i 46 r hr
    rw [ite_eq_left h, hr, u2_precision_point]
    by_cases hd : u2_digit b (j + 1)
    · rw [ite_eq_left hd, u2_number_range b hb f hf (j + 1) (i + 1) hj1 k]
      have ha := u2_after b (i + 1)
      rw [e1] at ha ⊢
      split_ifs with hv
      · rw [hk, u2_end b _ (i + 1 + (r.takeWhile Rs.isDigit).length) rfl _ _ (fun _ => rfl), ha]
      · rfl
    · rw [ite_eq_right hd, u2_end b (j + 1) (i + 1) hj1 (make (some 0)) K1 hK1, e1]
      rw [hj1, u2_digit_run, e1, not_not] at hd
      have : r.dropWhile Rs.isDigit = r := by
        have := List.takeWhile_append_dropWhile (p := Rs.isDigit) (l := r)
        rwa [hd, List.nil_append] at this
      rw [hd, this]
      rfl
  · rw [ite_eq_right h, u2_end b j i hj (make none) K2 hK2]
    have hn : ∀ r, b.toList.drop i ≠ 46 :: r := fun r hr => h (h46.mpr ⟨r, hr⟩)
    generalize b.toList.drop i = r at hn
    unfold u2_precision
    split
    · rename_i r' ; exact absurd rfl (hn r')
    · rfl

private theorem u2_digits (b : Array Int) (hb : b.size < Rs.loopFuel) (j : Int) (i : ℕ) (hj : j = i) (plus : Bool)
    (f : ℕ → E → Option (ForInStep E)) (k : E → Option NumFmt) (X : Option NumFmt)
    (hf : ∀ a i v, f a (none, i, v) = if ¬ u2_digit b i then some (.done (none, i, v))
      else if u2_next b i v > 1000 then none else some (.yield (none, i + 1, u2_next b i v)))
    (hk : ∀ (m : ℕ) v, k (none, (m : Int), v) = u2_precision (fun p c =>
      ⟨plus, decide (Rs.idx b j = 48), some v, p, c⟩) (b.toList.drop m))
    (hX : X = u2_precision (fun p c => ⟨plus, false, none, p, c⟩) (b.toList.drop i)) :
    (if u2_digit b j then ((forIn [0:Rs.loopFuel] ((none, j, 0) : E) f : Option E) >>= k) else X) =
      u2_width plus (b.toList.drop i) := by
  unfold u2_width
  by_cases hd : u2_digit b j
  · have hd' := hd
    rw [hj, u2_digit_run] at hd'
    rw [ite_eq_left hd, u2_number_range b hb f hf j i hj k]
    simp only [hd', ite_false]
    have hz : (((b.toList.drop i).takeWhile Rs.isDigit).head? = some 48) = (Rs.idx b j = 48) := by
      cases hr : b.toList.drop i with
      | nil => rw [hr] at hd'; exact absurd rfl hd'
      | cons c r =>
        obtain ⟨_, _, e3⟩ := u2_drop b i c r hr
        rw [hr] at hd'
        by_cases hc : Rs.isDigit c = true
        · rw [List.takeWhile_cons, ite_eq_left hc, hj, e3]; simp
        · rw [List.takeWhile_cons, ite_eq_right hc] at hd'; exact absurd rfl hd'
    simp only [hz]
    split_ifs with hv
    · rw [hk, u2_after]
    · rfl
  · have hd' := hd
    rw [hj, u2_digit_run, not_not] at hd'
    rw [ite_eq_right hd, hX]
    simp only [hd', ite_true]

theorem u2_parse_num_fmt (fmt : String) (h : (Rs.bytes fmt).size < Rs.loopFuel) :
    parse_num_fmt (α := α) fmt = u2_format (Rs.bytes fmt).toList := by
  unfold parse_num_fmt
  dsimp only []
  generalize Rs.bytes fmt = b at h ⊢
  have g0 := u2_get b 0
  have g1 := u2_get b 1
  simp only [Nat.cast_zero, Nat.cast_one, List.drop_zero] at g0 g1
  by_cases h0 : Rs.getO b 0 ≠ some 37 ∨ Int.ofNat b.size < 2
  · rw [ite_eq_left h0]
    rw [g0] at h0
    have hs : Int.ofNat b.size = b.toList.length := by simp
    rw [hs] at h0
    generalize b.toList = l at h0 ⊢
    match l with
    | [] => rfl
    | [c] =>
      unfold u2_format
      split
      · rename_i heq; cases heq
      · rename_i heq; cases heq; rfl
      · rfl
    | c :: d :: r =>
      have hc : c ≠ 37 := by
        rcases h0 with h0 | h0
        · simpa using h0
        · simp at h0; omega
      unfold u2_format
      split
      · rename_i heq; cases heq; exact absurd rfl hc
      · rename_i heq; cases heq; exact absurd rfl hc
      · rfl
  · rw [ite_eq_right h0]
    rw [not_or, not_not] at h0
    obtain ⟨h37, h2⟩ := h0
    obtain ⟨l, hl⟩ : ∃ l, b.toList = 37 :: l := by
      rw [g0] at h37
      cases hb : b.toList with
      | nil => rw [hb] at h37; simp at h37
      | cons c l => rw [hb] at h37; simp at h37; exact ⟨l, by rw [h37]⟩
    have e1 : b.toList.drop 1 = l := by rw [hl]; rfl
    by_cases h43 : Rs.getO b 1 = some 43
    · rw [ite_eq_left h43]
      obtain ⟨r, hr⟩ : ∃ r, l = 43 :: r := by
        rw [g1, e1] at h43
        cases l with
        | nil => simp at h43
        | cons c l => simp at h43; exact ⟨l, by rw [h43]⟩
      have e2 : b.toList.drop 2 = r := by rw [hl, hr]; rfl
      rw [hl, hr]
      change _ = u2_width true r
      rw [← e2]
      refine u2_digits b h (1 + 1) 2 (by norm_num) true _ _ _ (fun _ _ _ => rfl) (fun m v => ?_) ?_
      · exact u2_point b h m m rfl _ _ _ _ _ (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      · exact u2_point b h (1 + 1) 2 (by norm_num) _ _ _ _ _ (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · rw [ite_eq_right h43, hl]
      have : u2_format (37 :: l) = u2_width false l := by
        unfold u2_format
        split
        · rename_i heq; cases heq; exact absurd (by rw [g1, e1]; rfl) h43
        · rename_i heq; cases heq; rfl
        · rename_i hn; exact absurd rfl (hn l)
      rw [this, ← e1]
      refine u2_digits b h 1 1 rfl false _ _ _ (fun _ _ _ => rfl) (fun m v => ?_) ?_
      · exact u2_point b h m m rfl _ _ _ _ _ (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      · exact u2_point b h 1 1 rfl _ _ _ _ _ (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

end ProjModel.U2Formats
