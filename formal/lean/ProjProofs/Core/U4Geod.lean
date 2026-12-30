import ProjProofs.Reals
import ProjModel.Gen.bin.geod_cli
import ProjModel.Gen.bin.proj_cli.s00

/-! # The parts of `geod` -/

namespace ProjModel

section text

/-- The place of the first character `f` takes. -/
theorem u4_locate (f : Char → Bool) : ∀ (l : List Char) (k : ℕ), Rs.locate (Rs.pFn f) l k =
    if l.any f = true then some (k + (l.takeWhile fun c => !f c).length, 1) else none
  | [], k => by simp [Rs.locate, Rs.pFn]
  | c :: l, k => by
    rw [Rs.locate.eq_def]
    cases h : f c with
    | true => simp [Rs.pFn, h]
    | false =>
      simp only [Rs.pFn, h, Bool.false_eq_true, ite_false, u4_locate f l (k + 1), List.any_cons, Bool.false_or, List.takeWhile_cons, Bool.not_false, ite_true, List.length_cons]
      split <;> simp; omega

theorem u4_split_once (s : String) (c : Char) : Rs.splitOnce s (Rs.pChar c) =
    if c ∈ s.toList then some (String.ofList (s.toList.takeWhile (· ≠ c)), String.ofList ((s.toList.dropWhile (· ≠ c)).drop 1)) else none := by
  unfold Rs.splitOnce Rs.pChar
  rw [u4_locate]
  have h : (s.toList.any fun x => x == c) = true ↔ c ∈ s.toList := by simp
  have t : ∀ l : List Char, l.takeWhile (fun x => !(x == c)) = l.takeWhile (· ≠ c) := by
    intro l; congr 1
  by_cases k : c ∈ s.toList
  · rw [ite_eq_left (h.mpr k), ite_eq_left k, t]
    have e := List.takeWhile_append_dropWhile (p := fun x : Char => decide (x ≠ c)) (l := s.toList)
    generalize s.toList.takeWhile (fun x : Char => decide (x ≠ c)) = a at *
    generalize s.toList.dropWhile (fun x : Char => decide (x ≠ c)) = b at *
    rw [← e]
    simp [List.drop_append]
  · rw [ite_eq_right (fun q => k (h.mp q)), ite_eq_right k]; rfl

private theorem u4_key_split (key t : String) (h : '=' ∉ key.toList) :
    Rs.splitOnce (key ++ "=" ++ t) (Rs.pChar '=') = some (key, t) := by
  rw [u4_split_once, ite_eq_left (by simp)]
  have e : (key ++ "=" ++ t).toList = key.toList ++ '=' :: t.toList := by simp
  have p : ∀ a ∈ key.toList, decide (a ≠ '=') = true := by intro a ha; simp; rintro rfl; exact h ha
  rw [e, List.takeWhile_append_of_pos p, List.dropWhile_append_of_pos p]
  simp

private theorem u4_split_key (s a b : String) (h : Rs.splitOnce s (Rs.pChar '=') = some (a, b)) : s = a ++ "=" ++ b := by
  rw [u4_split_once] at h
  split at h
  swap
  · cases h
  next k =>
    cases h
    apply String.toList_inj.mp
    have e := List.takeWhile_append_dropWhile (p := fun x : Char => decide (x ≠ '=')) (l := s.toList)
    have d : s.toList.dropWhile (fun x : Char => decide (x ≠ '=')) = '=' :: (s.toList.dropWhile (fun x : Char => decide (x ≠ '='))).drop 1 := by
      have ne : s.toList.dropWhile (fun x : Char => decide (x ≠ '=')) ≠ [] := by
        intro z; rw [List.dropWhile_eq_nil_iff] at z; have := z _ k; simp at this
      have hd := List.head_dropWhile_not (fun x : Char => decide (x ≠ '=')) ne
      generalize s.toList.dropWhile (fun x : Char => decide (x ≠ '=')) = l at *
      cases l with
      | nil => exact absurd rfl ne
      | cons x l =>
        have : x = '=' := Decidable.not_not.mp (of_decide_eq_false hd)
        rw [this]; rfl
    conv_lhs => rw [← e, d]
    simp

theorem u4_slen (l : List Char) : Rs.slen (String.ofList l) = (Rs.bytesOf l : Int) := by
  have : (String.ofList l).utf8ByteSize = Rs.bytesOf l := by
    induction l with
    | nil => rfl
    | cons c r ih =>
      rw [show String.ofList (c :: r) = String.singleton c ++ String.ofList r by
        rw [show c :: r = [c] ++ r from rfl, String.ofList_append, ← String.singleton_eq_ofList]]
      rw [String.utf8ByteSize_append, ih, String.utf8ByteSize_singleton]
      simp [Rs.bytesOf]
  unfold Rs.slen; exact_mod_cast this

theorem u4_take_bytes (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [hb, hn, List.cons_append, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

theorem u4_slice_front (a b : List Char) : Rs.sliceStr (String.ofList (a ++ b)) 0 (Rs.bytesOf a) = String.ofList a := by
  unfold Rs.sliceStr Rs.getStr
  rw [ite_eq_right (by simp)]
  rw [String.toList_ofList, Int.toNat_natCast, u4_take_bytes]
  simp [Rs.takeBytes]

/-- The digits at the front of a text. -/
theorem u4_front_digits (s : String) : Rs.sliceStr s 0 ((Rs.find s (Rs.pFn fun c => !(Rs.isDigit (Rs.cp c)))).getD (Rs.slen s)) =
    String.ofList (s.toList.takeWhile fun c => Rs.isDigit (Rs.cp c)) := by
  have e := List.takeWhile_append_dropWhile (p := fun c => Rs.isDigit (Rs.cp c)) (l := s.toList)
  have hs : s = String.ofList (s.toList.takeWhile (fun c => Rs.isDigit (Rs.cp c)) ++ s.toList.dropWhile fun c => Rs.isDigit (Rs.cp c)) := by rw [e]; simp
  unfold Rs.find
  rw [u4_locate]
  simp only [Bool.not_not, Nat.zero_add]
  by_cases h : (s.toList.any fun c => !(Rs.isDigit (Rs.cp c))) = true
  · rw [ite_eq_left h]
    simp only [Option.map_some, Option.getD_some]
    generalize s.toList.takeWhile (fun c => Rs.isDigit (Rs.cp c)) = a at *
    generalize s.toList.dropWhile (fun c => Rs.isDigit (Rs.cp c)) = b at *
    rw [← e, List.take_left' rfl, hs]
    exact u4_slice_front a b
  · rw [ite_eq_right h]
    have all : s.toList.takeWhile (fun c => Rs.isDigit (Rs.cp c)) = s.toList := by
      rw [List.takeWhile_eq_self_iff]; intro c hc
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true', Bool.not_eq_false] at h
      exact h c hc
    rw [all]
    have := u4_slice_front s.toList []
    rw [List.append_nil, String.ofList_toList] at this
    simp only [Option.map_none, Option.getD_none]
    rw [show Rs.slen s = (Rs.bytesOf s.toList : Int) by have := u4_slen s.toList; rwa [String.ofList_toList] at this, this]
    simp

private theorem u4_digit_sign (c : Char) (h : Rs.isDigit (Rs.cp c) = true) : c ≠ '+' ∧ c ≠ '-' := by
  constructor <;> (rintro rfl; revert h; decide)

/-- The number digits write in base ten. -/
def u4_value (l : List Char) : ℕ := l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- Digits read as a signed number of 64 bits. -/
theorem u4_parse_digits (l : List Char) (h : ∀ c ∈ l, Rs.isDigit (Rs.cp c) = true) :
    (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (String.ofList l)).toOption =
      if l = [] ∨ 2 ^ 63 ≤ u4_value l then none else some (u4_value l : Int) := by
  unfold Rs.parseInt
  rw [String.toList_ofList]
  cases l with
  | nil => simp [Rs.digits, Except.toOption]
  | cons c l =>
    have hd : Rs.digits (c :: l) = some (u4_value (c :: l)) := by
      unfold Rs.digits
      rw [ite_eq_right (by simp only [List.isEmpty_cons, Bool.false_or, Bool.not_eq_true', Bool.not_eq_false]; exact List.all_eq_true.mpr h)]; rfl
    obtain ⟨n1, n2⟩ := u4_digit_sign c (h c (by simp))
    split
    · rename_i e; exact absurd (List.cons.inj e).1 n1
    · rename_i e; exact absurd (List.cons.inj e).1 n2
    · rw [hd]
      simp only [Option.map_some, reduceCtorEq, false_or, Int.ofNat_eq_natCast]
      generalize u4_value (c :: l) = v
      by_cases q : 2 ^ 63 ≤ v
      · have : ¬ (-2 ^ 63 ≤ (v : Int) ∧ (v : Int) ≤ 2 ^ 63 - 1) := by omega
        simp only [this, q, ite_true, ite_false]; rfl
      · have : (-2 ^ 63 ≤ (v : Int) ∧ (v : Int) ≤ 2 ^ 63 - 1) := by omega
        simp only [this, q, ite_true, ite_false, and_self]; rfl

end text

/-- What `atoi` reads: white space, one sign, the digits that follow; 0 without a digit or beyond 64 bits. -/
def u4_atoi (l : List Char) : Int :=
  let l := l.dropWhile Rs.isWs
  let minus := l.head? = some '-'
  let l := if minus ∨ l.head? = some '+' then l.drop 1 else l
  let ds := l.takeWhile fun c => Rs.isDigit (Rs.cp c)
  if ds = [] ∨ 2 ^ 63 ≤ u4_value ds then 0 else if minus then -(u4_value ds : Int) else u4_value ds

variable {α : Type} [Num α]

/-- `-d` of `proj` reads its number as `atoi` does. -/
theorem u4_proj_atoi (s : String) : Gen.bin.proj_cli.atoi (α := α) s = u4_atoi s.toList := by
  have strip : ∀ (c : Char) (t : String), Rs.stripPrefix t (Rs.pChar c) = if t.toList.head? = some c then some (String.ofList (t.toList.drop 1)) else none := by
    intro c t
    unfold Rs.stripPrefix Rs.pChar Rs.pFn
    cases h : t.toList with
    | nil => simp
    | cons a l => by_cases k : a = c <;> simp [k]
  have fin : ∀ (sign : Int) (d : List Char), (Option.map (fun value : Int => sign * value) (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1)
      (String.ofList (d.takeWhile fun c => Rs.isDigit (Rs.cp c)))).toOption).getD 0 =
      if d.takeWhile (fun c => Rs.isDigit (Rs.cp c)) = [] ∨ 2 ^ 63 ≤ u4_value (d.takeWhile fun c => Rs.isDigit (Rs.cp c)) then 0
      else sign * (u4_value (d.takeWhile fun c => Rs.isDigit (Rs.cp c))) := by
    intro sign d
    rw [u4_parse_digits _ (fun c hc => by have := List.mem_takeWhile_imp hc; simpa using this)]
    split <;> rfl
  have ht : (Rs.trimStart s).toList = s.toList.dropWhile Rs.isWs := by simp [Rs.trimStart, Rs.dropWs]
  unfold Gen.bin.proj_cli.atoi u4_atoi
  simp only [strip, u4_front_digits, ht]
  generalize s.toList.dropWhile Rs.isWs = l at *
  by_cases h1 : l.head? = some '-'
  · simp only [h1, ite_true, true_or, String.toList_ofList]
    rw [fin, neg_one_mul]
  · by_cases h2 : l.head? = some '+'
    · simp only [h2, ite_true, or_true, String.toList_ofList, Option.getD_some, show ¬ ((some '+' : Option Char) = some '-') by decide, ite_false]
      rw [fin, one_mul]
    · simp only [h1, h2, ite_false, or_false, Option.getD_none, ht]
      rw [fin, one_mul]

section geod
open Gen.bin.geod_cli

/-- `+n_A=` and `+n_S=` of `geod`: 0 without the key, else what `atoi` reads. -/
theorem u4_geod_integer (o : Option String) : integer (α := α) o = (o.map fun s => u4_atoi s.toList).getD 0 := by
  cases o with
  | none => simp only [integer, Option.map_none]
  | some s =>
    have h := u4_proj_atoi (α := α) s
    unfold Gen.bin.proj_cli.atoi at h
    unfold integer
    simp only [Option.map_some, Option.getD_some]
    exact h

/-- The value of `key` in an argument: the text after `key=`, or the empty text for the key alone. Another key gives nothing. -/
theorem u4_geod_arg_value (parg key t : String) (h : '=' ∉ key.toList) :
    arg_value (α := α) parg key = some t ↔ parg = key ++ "=" ++ t ∨ (parg = key ∧ t = "") := by
  unfold arg_value
  cases k : Rs.splitOnce parg (Rs.pChar '=') with
  | none =>
    have no : ∀ t, parg ≠ key ++ "=" ++ t := by rintro t rfl; rw [u4_key_split key t h] at k; cases k
    by_cases e : parg = key
    · have n := no t
      subst e
      simp only [ite_true, Option.some.injEq, true_and]
      constructor
      · rintro rfl; exact .inr rfl
      · rintro (w | w)
        · exact absurd w n
        · exact w.symm
    · simp only [e, ite_false, reduceCtorEq, no t, false_and, or_self]
  | some ab =>
    obtain ⟨a, b⟩ := ab
    have e := u4_split_key parg a b k
    have ne : parg ≠ key := by
      rintro rfl; apply h; rw [e]; simp
    by_cases q : a = key
    · subst q
      simp only [ite_true, ne, false_and, or_false, Option.some.injEq]
      constructor
      · rintro rfl; exact e
      · intro w; rw [w, u4_key_split a t h] at k; cases k; rfl
    · simp only [q, ite_false, ne, false_and, or_false]
      constructor
      · intro w; cases w
      · intro w; rw [w, u4_key_split key t h] at k; cases k; exact absurd rfl q

/-- The key of an argument is its text up to the first `=`, without its value. -/
theorem u4_geod_key_of (parg : String) : key_of (α := α) parg = String.ofList (parg.toList.takeWhile (· ≠ '=')) := by
  unfold key_of
  rw [u4_split_once]
  by_cases h : '=' ∈ parg.toList
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h, List.takeWhile_eq_self_iff.mpr (by intro a ha; simp; rintro rfl; exact h ha)]; simp
/-! ## One geodesic -/

/-- A fresh state: both points at 0, no line, distances in metres. -/
theorem u4_geod_new (g : Gen.geod.Geod α) : Calc.new g =
    { geod := g, phi1 := 0.0, lam1 := 0.0, phi2 := 0.0, lam2 := 0.0, al12 := 0.0, al21 := 0.0, distance := 0.0, line := none, to_meter := 1.0, fr_meter := 1.0 } := rfl

/-- `pre` sets the line that leaves the first point on the first azimuth, in degrees, and nothing else. -/
theorem u4_geod_pre (c : Calc α) : c.pre =
    { c with line := some (c.geod.line (c.phi1 / DEG_TO_RAD) (c.lam1 / DEG_TO_RAD) (c.al12 / DEG_TO_RAD)) } := rfl

/-- `forward` without a line changes nothing. With one it sets the second point and the back azimuth, half a turn from the azimuth there;
the first point, the first azimuth, the distance and the line stay. -/
theorem u4_geod_forward (c : Calc α) :
    (c.line = none → c.forward = c) ∧
    ∀ l lat lon az, c.line = some l → l.position c.distance = (lat, lon, az) →
      c.forward = { c with phi2 := lat * DEG_TO_RAD, lam2 := lon * DEG_TO_RAD, al21 := (az + if az ≥ (0.0 : α) then -180.0 else 180.0) * DEG_TO_RAD } := by
  constructor
  · intro h; unfold Calc.forward; simp only [Id.run, pure, h]
  · intro l lat lon az h k; unfold Calc.forward; simp only [Id.run, pure, h, k]

/-- `inverse` sets both azimuths and the distance from the two points, which stay. Over the real numbers, with an azimuth between -180 and 180
at the second point, the back azimuth is half a turn from it and also between -180 and 180. -/
theorem u4_geod_inverse (c : Calc ℝ) (inv : _) (h : c.geod.inverse (c.phi1 / DEG_TO_RAD) (c.lam1 / DEG_TO_RAD) (c.phi2 / DEG_TO_RAD) (c.lam2 / DEG_TO_RAD) = inv)
    (range : |inv.azimuth2| ≤ 180) :
    ∃ back : ℝ, c.inverse = { c with al12 := inv.azimuth1 * DEG_TO_RAD, al21 := back * DEG_TO_RAD, distance := inv.distance } ∧
      back = (if 0 < inv.azimuth2 then inv.azimuth2 - 180 else inv.azimuth2 + 180) ∧ |back| ≤ 180 := by
  refine ⟨if 0 < inv.azimuth2 then inv.azimuth2 - 180 else inv.azimuth2 + 180, ?_, rfl, ?_⟩
  · unfold Calc.inverse
    simp only [Id.run, pure, h]
    congr 1
    congr 1
    obtain ⟨h1, h2⟩ := abs_le.mp range
    have e : (180.0 : ℝ) = 180 := by norm_num
    show (if -inv.azimuth2 < 0 then -|inv.azimuth2 + (if -inv.azimuth2 < 0 then -|(180.0 : ℝ)| else |(180.0 : ℝ)|)| else |inv.azimuth2 + (if -inv.azimuth2 < 0 then -|(180.0 : ℝ)| else |(180.0 : ℝ)|)|) = _
    rw [e, abs_of_pos (by norm_num : (0 : ℝ) < 180)]
    by_cases p : 0 < inv.azimuth2
    · simp only [neg_lt_zero, p, ite_true]
      rw [abs_of_nonpos (by linarith)]; ring
    · simp only [neg_lt_zero, p, ite_false]
      rw [abs_of_nonneg (by linarith)]
  · obtain ⟨h1, h2⟩ := abs_le.mp range
    split <;> (rw [abs_le]; constructor <;> linarith)

/-- A longitude is brought between -π and π (with 1e-12 above), by whole turns; one that is there already is left as it is. -/
theorem u4_geod_adjlon (x : ℝ) : |adjlon x| ≤ Real.pi + 1e-12 ∧ (∃ k : ℤ, adjlon x = x - k * (2 * Real.pi)) ∧ (|x| < Real.pi + 1e-12 → adjlon x = x) := by
  have hp := Real.pi_pos
  have e : adjlon x = if |x| < Real.pi + 1e-12 then x else x + Real.pi - 2 * Real.pi * ⌊(x + Real.pi) / (2 * Real.pi)⌋ - Real.pi := by
    unfold adjlon
    simp only [Id.run, pure]
    show (if |x| < Real.pi + (1.0e-12 : ℝ) then x else x + Real.pi - (2.0 : ℝ) * Real.pi * (⌊(x + Real.pi) / ((2.0 : ℝ) * Real.pi)⌋ : ℝ) - Real.pi) = _
    have a : (1.0e-12 : ℝ) = 1e-12 := by norm_num
    have b : (2.0 : ℝ) = 2 := by norm_num
    rw [a, b]
  rw [e]
  split
  · next h => exact ⟨h.le, ⟨0, by simp⟩, fun _ => rfl⟩
  · next h =>
    refine ⟨?_, ⟨⌊(x + Real.pi) / (2 * Real.pi)⌋, by ring⟩, fun k => absurd k h⟩
    have h1 := Int.floor_le ((x + Real.pi) / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one ((x + Real.pi) / (2 * Real.pi))
    rw [le_div_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ (by linarith)] at h2
    have : (0 : ℝ) < 1e-12 := by norm_num
    rw [abs_le]; constructor <;> nlinarith

/-- What `geod` reads of one line: each number starts where the one before it stopped, and the offset is where the last one stopped.
Inverse: latitude, longitude, latitude, longitude. Forward: latitude, longitude, azimuth, distance (in the unit of `+units`). With `-p` a negative azimuth gets a turn. -/
theorem u4_geod_parse_record (line : Array Int) (o : Options) (c : Calc α) :
    let at' := fun s : Int => Rs.slice line s (Int.ofNat line.size)
    let r1 := Gen.bin.dms.dmstor (α := α) (at' 0)
    let r2 := Gen.bin.dms.dmstor (α := α) (at' (0 + r1.2))
    let r3 := Gen.bin.dms.dmstor (α := α) (at' (0 + r1.2 + r2.2))
    let r4 := (if o.inverse = true then Gen.bin.dms.dmstor (α := α) else Gen.dms.strtod) (at' (0 + r1.2 + r2.2 + r3.2))
    let d := if o.inverse = true then ({ c with phi1 := r1.1, lam1 := r2.1, phi2 := r3.1, lam2 := r4.1 } : Calc α).inverse
      else ({ c with phi1 := r1.1, lam1 := r2.1, al12 := r3.1, distance := r4.1 * c.to_meter } : Calc α).pre.forward
    let turn := fun a : α => if a < 0.0 then a + 2.0 * Num.pi else a
    parse_record line o c = (0 + r1.2 + r2.2 + r3.2 + r4.2, if o.pos_azi = true then { d with al12 := turn d.al12, al21 := turn d.al21 } else d) := by
  intro at' r1 r2 r3 r4 d turn
  unfold parse_record
  simp only [Id.run, pure, ite_true]
  cases h : o.inverse <;> cases k : o.pos_azi <;> simp only [h, k, Bool.false_eq_true, ite_true, ite_false, r4, d]
  · rfl
  · simp only [turn]; split <;> split <;> rfl
  · rfl
  · simp only [turn]; split <;> split <;> rfl

/-! ## What is written -/

/-- The text of the numbers and azimuths of `geod`: `-f` takes degrees through a C format, a bad format writes nothing, and without `-f` they are in degrees, minutes and seconds. -/
theorem u4_geod_texts (f : String) (x phi lam : α) (o : Options) :
    number_text f x = (Gen.bin.dms.format_number f x).getD "" ∧
    azimuth_text x o = (match o.oform with
      | some f => number_text f (x * Gen.bin.dms.RAD_TO_DEG) | none => Gen.bin.dms.rtodms x o.dms 0 0) ∧
    print_ll phi lam o = (match o.oform with
      | some f => number_text f (phi * Gen.bin.dms.RAD_TO_DEG) ++ "\t" ++ number_text f (lam * Gen.bin.dms.RAD_TO_DEG)
      | none => Gen.bin.dms.rtodms phi o.dms ('N'.toNat : Int) ('S'.toNat : Int) ++ "\t" ++ Gen.bin.dms.rtodms lam o.dms ('E'.toNat : Int) ('W'.toNat : Int)) ∧
    push_line (α := α) f (print_ll phi lam o) = f ++ print_ll phi lam o ++ "\n" ∧
    o.tag' (α := α) = o.tag.getD ('#'.toNat : Int) ∧ o.osform' (α := α) = o.osform.getD "%.3f" ∧
    angle (none : Option String) = (0.0 : α) ∧ angle (some f) = (Gen.bin.dms.dmstor (α := α) (Rs.bytes f)).1 ∧
    number (none : Option String) = (none : Option α) ∧ number (some f) = some (Gen.dms.strtod (α := α) (Rs.bytes f)).1 ∧
    integer_of x = (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Num.fixed 0 x)).toOption.getD 0 := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold azimuth_text; cases o.oform <;> rfl
  · unfold print_ll; cases o.oform <;> rfl
  · unfold push_line; simp only [Id.run, pure]; apply String.toList_inj.mp; simp

/-- The columns of a record. `-a`: both points, both azimuths, the distance. Inverse: the azimuths and the distance. Forward: the second point and the back azimuth.
The distance is in the unit of `+units`, in the format of `-F`. -/
theorem u4_geod_record_text (o : Options) (c : Calc α) :
    let d := number_text (o.osform.getD "%.3f") (c.distance * c.fr_meter)
    record_text o c = String.intercalate "\t" (
      if o.full = true then [print_ll c.phi1 c.lam1 o, print_ll c.phi2 c.lam2 o, azimuth_text c.al12 o, azimuth_text c.al21 o, d]
      else if o.inverse = true then [azimuth_text c.al12 o, azimuth_text c.al21 o, d] else [print_ll c.phi2 c.lam2 o, azimuth_text c.al21 o]) := by
  intro d
  unfold record_text
  have : (o.osform' (α := α)) = o.osform.getD "%.3f" := rfl
  simp only [this]
  split
  · rfl
  · split <;> rfl
/-! ## Arcs and lines -/

private theorem u4_toDigits (n : ℕ) : ∀ c ∈ Nat.toDigits 10 n, Rs.isDigit (Rs.cp c) = true := by
  intro c hc
  have h := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) hc
  unfold Char.isDigit at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have h1 := UInt32.le_iff_toNat_le.mp h.1
  have h2 := UInt32.le_iff_toNat_le.mp h.2
  unfold Rs.isDigit Rs.cp
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The number of intervals, written then read, is itself. -/
theorem u4_geod_usize_as_f64 (n : ℕ) : usize_as_f64 (n : Int) = (n : ℝ) := by
  unfold usize_as_f64
  have ds := u4_toDigits n
  have v : (Rs.digits (Nat.toDigits 10 n)).getD 0 = n := by
    unfold Rs.digits
    have := Nat.length_toDigits_pos (b := 10) (n := n)
    have ne : (Nat.toDigits 10 n).isEmpty = false := by
      cases h : Nat.toDigits 10 n with
      | nil => rw [h] at this; simp at this
      | cons a b => rfl
    rw [List.all_eq_true.mpr ds, ne, ite_eq_right (by decide)]
    have := Nat.ofDigitChars_toDigits (b := 10) (n := n) (by omega) (by omega)
    rw [Nat.ofDigitChars_eq_foldl] at this
    exact this
  have ne : Nat.toDigits 10 n ≠ [] := by
    have := Nat.length_toDigits_pos (b := 10) (n := n)
    rintro h; rw [h] at this; simp at this
  rw [show toString (n : Int) = String.ofList (Nat.toDigits 10 n) from rfl]
  generalize Nat.toDigits 10 n = l at *
  obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil ne
  have hc := ds c (by simp)
  have n1 : c ≠ '+' := by rintro rfl; revert hc; decide
  have n2 : c ≠ '-' := by rintro rfl; revert hc; decide
  have low : Rs.lowerC c = c := by
    unfold Rs.lowerC
    have : Rs.isUpper (Rs.cp c) = false := by
      unfold Rs.isDigit at hc; unfold Rs.isUpper; simp at hc ⊢; omega
    simp [this]
  have w1 : (Rs.lower (String.ofList (c :: r)) == "inf") = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg (fun s => s.toList.head?) h
    simp [Rs.lower, low] at this; rw [this] at hc; revert hc; decide
  have w2 : (Rs.lower (String.ofList (c :: r)) == "infinity") = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg (fun s => s.toList.head?) h
    simp [Rs.lower, low] at this; rw [this] at hc; revert hc; decide
  have w3 : (Rs.lower (String.ofList (c :: r)) == "nan") = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg (fun s => s.toList.head?) h
    simp [Rs.lower, low] at this; rw [this] at hc; revert hc; decide
  have tw : (c :: r).takeWhile (fun c => Rs.isDigit (Rs.cp c)) = c :: r := List.takeWhile_eq_self_iff.mpr ds
  have dw : (c :: r).dropWhile (fun c => Rs.isDigit (Rs.cp c)) = [] := List.dropWhile_eq_nil_iff.mpr ds
  unfold Rs.parseF
  rw [String.toList_ofList]
  split
  · rename_i neg t h1
    have h2 : neg = false ∧ t = c :: r := by
      split at h1
      · rename_i e; exact absurd (List.cons.inj e).1 n2
      · rename_i e; exact absurd (List.cons.inj e).1 n1
      · cases h1; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := h2
    simp only [w1, w2, w3, tw, dw, Bool.or_self, Bool.false_eq_true, ite_false, List.append_nil, v, List.isEmpty_cons, Bool.false_and, List.length_nil, Nat.cast_zero, sub_self,
      show ¬ ((0 : Int) < -5000) by decide, show ¬ ((0 : Int) > 5000) by decide, show ¬ ((0 : Int) < 0) by decide, decide_false, Int.natAbs_zero]
    split
    · next h =>
      have h : n = 0 := by simpa using h
      subst h
      show ((OfScientific.ofScientific 0 true 0 : ℝ)) = _
      norm_num
    · show ((OfScientific.ofScientific n false 0 : ℝ)) = _
      simp [OfScientific.ofScientific, Rat.ofScientific]
      exact Rat.cast_natCast n

/-- One step of an arc: the azimuth turned by `step`, then the point at the same distance along the line that leaves on it. -/
def u4_arc (step : α) (c : Calc α) : Calc α := ({ c with al12 := adjlon (c.al12 + step) } : Calc α).pre.forward

/-- One step along a line: the point at the distance of the state, then `del` more. -/
def u4_along (del : α) (c : Calc α) : Calc α := { c.forward with distance := c.forward.distance + del }

private theorem u4_iterate {β γ ρ : Type} (F : β → ρ → Id (ForInStep ρ)) (st : ρ → γ) (out : ρ → String) (step : γ → γ) (txt : γ → String) (I : ρ → Prop)
    (h : ∀ a r, I r → ∃ t, F a r = ForInStep.yield t ∧ I t ∧ st t = step (st r) ∧ out t = out r ++ txt (st r)) (l : Array β) : ∀ r, I r →
    st (forIn (m := Id) l r F) = step^[l.size] (st r) ∧ out (forIn (m := Id) l r F) = out r ++ String.join ((List.range l.size).map fun k => txt (step^[k] (st r))) := by
  simp only [← Array.forIn_toList, ← Array.length_toList]
  induction l.toList with
  | nil => intro r hr; exact ⟨rfl, by simp only [List.forIn_nil, List.length_nil, List.range_zero, List.map_nil]; apply String.toList_inj.mp; simp [String.join, pure]⟩
  | cons a l ih =>
    intro r hr
    obtain ⟨t, k, ht, e1, e2⟩ := h a r hr
    simp only [List.forIn_cons, bind, k]
    obtain ⟨i1, i2⟩ := ih t ht
    refine ⟨by rw [i1, e1]; rfl, ?_⟩
    rw [i2, e2, e1, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    apply String.toList_inj.mp
    simp only [String.toList_append, String.toList_join, List.append_assoc]
    rfl

private theorem u4_line_end (out t : String) : push_line (α := α) out t = out ++ (t ++ "\n") := by
  unfold push_line; simp only [Id.run, pure]; apply String.toList_inj.mp; simp

private theorem u4_forward_keeps (c : Calc α) : c.forward.al12 = c.al12 ∧ c.forward.distance = c.distance ∧ c.forward.phi1 = c.phi1 ∧ c.forward.lam1 = c.lam1 := by
  unfold Calc.forward
  simp only [Id.run, pure]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- An arc of `n` azimuths writes `n + 1` points, one per line: the second point of the state, then one for each turn of `step`. -/
theorem u4_geod_run_mode_arc (c : Calc α) (o : Options) (n : ℕ) (step : α) : run_mode c o (.Arc n step) =
    (String.join ((List.range (n + 1)).map fun k => print_ll ((u4_arc step)^[k] c).phi2 ((u4_arc step)^[k] c).lam2 o ++ "\n"), (u4_arc step)^[n] c) := by
  unfold run_mode
  simp only [Id.run, pure, bind]
  generalize hr : forIn (m := Id) (Rs.rangeI 0 (n : Int)) _ _ = r
  obtain ⟨k1, k2⟩ := u4_iterate (γ := Calc α) (ρ := Calc α × String × α) _ (fun r => r.1) (fun r => r.2.1) (u4_arc step)
    (fun c => print_ll (u4_arc step c).phi2 (u4_arc step c).lam2 o ++ "\n") (fun r => r.2.2 = r.1.al12) (by
      rintro a ⟨c, out, az⟩ h
      simp only at h
      subst h
      refine ⟨_, rfl, ?_, rfl, ?_⟩
      · show _ = (Calc.forward _).al12
        rw [(u4_forward_keeps _).1]; rfl
      · exact u4_line_end (α := α) _ _) (Rs.rangeI 0 (n : Int)) _ rfl |> fun k => (by rw [hr] at k; exact k)
  have hn : (Rs.rangeI 0 (n : Int)).size = n := by simp [Rs.rangeI]
  rw [hn] at k1 k2
  rw [k1, k2, u4_line_end (α := α), List.range_succ_eq_map, List.map_cons, List.map_map]
  refine Prod.ext ?_ rfl
  apply String.toList_inj.mp
  simp only [String.toList_append, String.toList_join, List.append_assoc]
  simp [Function.comp_def, Function.iterate_succ_apply']

/-- A line cut in `n` intervals writes its first point, `n - 1` points between, then its second point as it was given. -/
theorem u4_geod_run_mode_line (c : Calc α) (o : Options) (n : ℕ) :
    let del := c.distance / usize_as_f64 (max (n : Int) 1)
    let at' := fun k => ((u4_along del)^[k] { c with distance := del }).forward
    (run_mode c o (.Line n)).1 = print_ll c.phi1 c.lam1 o ++ "\n" ++ String.join ((List.range (n - 1)).map fun k => print_ll (at' k).phi2 (at' k).lam2 o ++ "\n") ++ (print_ll c.phi2 c.lam2 o ++ "\n") := by
  intro del at'
  unfold run_mode
  simp only [Id.run, pure, bind]
  generalize hr : forIn (m := Id) (Rs.rangeI 1 (n : Int)) _ _ = r
  obtain ⟨k1, k2⟩ := u4_iterate (γ := Calc α) (ρ := Calc α × String) _ (fun r => r.1) (fun r => r.2) (u4_along del)
    (fun c => print_ll c.forward.phi2 c.forward.lam2 o ++ "\n") (fun _ => True) (by
      rintro a ⟨c, out⟩ -
      refine ⟨_, rfl, trivial, rfl, ?_⟩
      exact u4_line_end (α := α) _ _) (Rs.rangeI 1 (n : Int)) _ trivial |> fun k => (by rw [hr] at k; exact k)
  have hn : (Rs.rangeI 1 (n : Int)).size = n - 1 := by simp [Rs.rangeI]
  rw [hn] at k2
  rw [k2, u4_line_end (α := α), u4_line_end (α := α)]
  apply String.toList_inj.mp
  simp [at', del, Rs.imax]

/-- Over the real numbers the points between are at 1, 2, ... times the length of one interval, `distance / n`. -/
theorem u4_geod_line_even (c : Calc ℝ) (n k : ℕ) (hn : 0 < n) :
    c.distance / usize_as_f64 (max (n : Int) 1) = c.distance / n ∧
    ((u4_along (c.distance / n))^[k] { c with distance := c.distance / n }).distance = (k + 1) * (c.distance / n) := by
  constructor
  · rw [max_eq_left (by omega), u4_geod_usize_as_f64]
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      show (Calc.forward _).distance + c.distance / n = _
      rw [(u4_forward_keeps _).2.1, ih]; push_cast; ring
/-! ## The set up -/

private theorem u4_integer_small (o : Option String) : integer (α := α) o ≤ 2 ^ 64 - 1 := by
  rw [u4_geod_integer]
  cases o with
  | none => simp
  | some s =>
    simp only [Option.map_some, Option.getD_some]
    unfold u4_atoi
    simp only
    split
    · omega
    · split <;> omega

/-- What `setup` may answer, `v` being the value of each key. -/
def u4_set_up (v : String → Option String) : Except String (Calc α × Option (Mode α)) → Prop
  | .error m => m ∈ ["no arguments in initialization list", "ellipsoid setup failure", "incomplete geodesic/arc info", "del azimuth == 0", "no interval divisor selected"] ∨
      ∃ name, v "units" = some name ∧ m = name ++ " unknown unit conversion id"
  | .ok (_, none) => v "lat_1" = none
  | .ok (_, some (.Arc n step)) => v "lat_1" ≠ none ∧ 0 < integer (α := α) (v "n_A") ∧ n = integer (α := α) (v "n_A") ∧ step = angle (v "del_A") ∧ ¬ Num.eq step 0.0
  | .ok (_, some (.Line n)) => v "lat_1" ≠ none ∧ 0 ≤ n ∧ integer (α := α) (v "n_A") ≤ 0

private theorem u4_cast (n : Int) : 0 ≤ (if 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 then Except.ok n else Except.error () : Except Unit Int).toOption.getD 0 := by
  split
  · next h => exact h.1
  · exact le_rfl

/-- Every answer of `setup`. A refusal is one of six messages. The first two are for no `+` argument and for no argument that describes the ellipsoid. Without `lat_1` there is no mode.
An arc has a positive number of steps, the `n_A` that was written, and a step `del_A` that is not 0. A line comes from a first point too, without a positive `n_A`. -/
theorem u4_geod_setup (p : Array String) :
    let shape := (p.filter fun parg => (ELLIPSOID_KEYS (α := α)).contains (key_of (α := α) parg)).map fun parg => "+" ++ parg
    (p = #[] → setup (α := α) p = .error "no arguments in initialization list") ∧
    (p ≠ #[] → shape = #[] → setup (α := α) p = .error "ellipsoid setup failure") ∧
    u4_set_up (α := α) (fun key => p.findSome? fun parg => arg_value (α := α) parg key) (setup p) := by
  intro shape
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rfl
  · intro h1 h2
    have h1' : p.isEmpty = false := by simpa [Array.isEmpty_eq_false_iff] using h1
    unfold setup
    simp only [h1', Bool.false_eq_true, ite_false]
    have h2' : (shape.isEmpty = true) := by rw [h2]; rfl
    simp only [shape] at h2'
    simp only [h2', ite_true]
    rfl
  · generalize hr : setup (α := α) p = r
    unfold setup at hr
    extract_lets d v arc step steps del dt cnt t2 jp3 jp2 jp1 jp0 at hr
    subst hr
    have big : integer (α := α) (v "n_A") ≤ 2 ^ 64 - 1 := u4_integer_small _
    have tail3 : ∀ c, v "lat_1" ≠ none → u4_set_up (α := α) v (jp3 () c) := by
      intro c hl
      simp only [jp3]
      split
      · next h =>
        split
        · exact .inl (by simp)
        · next k =>
          refine ⟨hl, h, ?_, rfl, k⟩
          simp only [steps]
          rw [ite_eq_left ⟨le_of_lt h, big⟩]; rfl
      · next h =>
        split
        · exact ⟨hl, u4_cast _, not_lt.mp h⟩
        · split
          · exact .inl (by simp)
          · exact ⟨hl, u4_cast _, not_lt.mp h⟩
    have tail2 : ∀ c, u4_set_up (α := α) v (jp2 () c) := by
      intro c
      simp only [jp2]
      split
      · next h => exact Option.isNone_iff_eq_none.mp h
      · next h =>
        have hl : v "lat_1" ≠ none := fun k => h (by rw [k]; rfl)
        split
        · exact tail3 _ hl
        · split
          · exact .inl (by simp)
          · exact tail3 _ hl
    have tail1 : u4_set_up (α := α) v (jp1 ()) := by
      simp only [jp1]
      cases Gen.engine.Operation.create (α := α) d with
      | error _ => exact .inl (by simp)
      | ok op =>
        simp only [Except.mapError, bind, Except.bind]
        split
        · next name h =>
          cases (Option.map (fun unit => unit.conv_factor) (Array.find? (fun unit => decide (unit.short_name = name)) ((Gen.listing.linear_units (α := α)).getD default))) with
          | none => exact .inr ⟨name, h, rfl⟩
          | some f => exact tail2 _
        · exact tail2 _
    split
    · exact .inl (by simp)
    · simp only [jp0]
      split
      · exact .inl (by simp)
      · exact tail1

end geod

end ProjModel
