import ProjProofs.Core.ProjmathSeries

/-! # `projmath`: the meridian arc of the program against the arc of the ellipsoid

The eleven coefficients of the table and the four of the radius are checked as a whole: the derivative of the series is a
polynomial `P` in the third flattening `n` and `cos 2φ`, the derivative of the true arc is `(1 - n²)² / D^(3/2)`, and
`P² D³ - (1 - n²)⁴` has no term under `n⁷`. -/

namespace ProjModel.Gen.projmath

open Real LemmasB

/-! ## The coefficients -/

theorem polyval_0 (x : ℝ) (p : Array ℝ) :
    polyval x p 0 = Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 := ⟨999999, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, bind, pure]

theorem polyval_1 (x : ℝ) (p : Array ℝ) :
    polyval x p 1 = Rs.idx p 1 * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 := ⟨999998, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, bind, pure]

theorem polyval_2 (x : ℝ) (p : Array ℝ) :
    polyval x p 2 = (Rs.idx p 2 * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 := ⟨999997, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, bind, pure]

theorem polyval_3 (x : ℝ) (p : Array ℝ) :
    polyval x p 3 = ((Rs.idx p 3 * x + Rs.idx p 2) * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 + 1 := ⟨999996, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, bind, pure]

/-- The radius of the rectifying sphere, over the semi-major axis. -/
theorem rectifying_radius_eq (n : ℝ) :
    rectifying_radius n = (1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) / (1 + n) := by
  unfold rectifying_radius
  simp only
  rw [polyval_3]
  num_goal
  have i0 : ∀ a b c d : ℝ, Rs.idx #[a, b, c, d] 0 = a ∧ Rs.idx #[a, b, c, d] 1 = b ∧ Rs.idx #[a, b, c, d] 2 = c ∧
      Rs.idx #[a, b, c, d] 3 = d := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  simp only [(i0 _ _ _ _).1, (i0 _ _ _ _).2.1, (i0 _ _ _ _).2.2.1, (i0 _ _ _ _).2.2.2]
  norm_num
  ring

theorem slice_idx (a : Array ℝ) (o : ℕ) (j : ℕ) (h : o + j < a.size) :
    Rs.idx (Rs.slice a o (Int.ofNat a.size)) j = Rs.idx a ((o + j : ℕ) : ℤ) := by
  unfold Rs.idx Rs.slice
  simp only [Int.toNat_natCast, Int.ofNat_eq_natCast]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract_of_lt (by omega)]
  simp [h]

set_option maxRecDepth 100000 in
/-- The coefficients that go from the geographic latitude to the rectifying one. -/
theorem to_mu_eq (n : ℝ) : auxlat_coeffs n .Geographic .Rectifying = some
    #[n * (-(3 / 2) + n ^ 2 * (9 / 16 - n ^ 2 * (3 / 32))), n ^ 2 * (15 / 16 + n ^ 2 * (-(15 / 32) + n ^ 2 * (135 / 2048))),
      n ^ 3 * (-(35 / 48) + n ^ 2 * (105 / 256)), n ^ 4 * (315 / 512 - n ^ 2 * (189 / 512)), n ^ 5 * -(693 / 1280),
      n ^ 6 * (1001 / 2048)] := by
  have hs : (COEFFS (α := ℝ)).size = 150 := rfl
  have sl : ∀ (o j : ℕ) (v : ℝ), o + j < 150 → Rs.idx (COEFFS (α := ℝ)) ((o + j : ℕ) : ℤ) = v →
      Rs.idx (Rs.slice (COEFFS (α := ℝ)) o (Int.ofNat (COEFFS (α := ℝ)).size)) j = v := by
    intro o j v h hv; rw [slice_idx _ _ _ (by rw [hs]; exact h), hv]
  have c0 := (sl 54 0 (-3.0 / 2.0) (by norm_num) rfl).trans (show _ = (-3 / 2 : ℝ) by norm_num)
  have c1 := (sl 54 1 (9.0 / 16.0) (by norm_num) rfl).trans (show _ = (9 / 16 : ℝ) by norm_num)
  have c2 := (sl 54 2 (-3.0 / 32.0) (by norm_num) rfl).trans (show _ = (-3 / 32 : ℝ) by norm_num)
  have c3 := (sl 57 0 (15.0 / 16.0) (by norm_num) rfl).trans (show _ = (15 / 16 : ℝ) by norm_num)
  have c4 := (sl 57 1 (-15.0 / 32.0) (by norm_num) rfl).trans (show _ = (-15 / 32 : ℝ) by norm_num)
  have c5 := (sl 57 2 (135.0 / 2048.0) (by norm_num) rfl).trans (show _ = (135 / 2048 : ℝ) by norm_num)
  have c6 := (sl 60 0 (-35.0 / 48.0) (by norm_num) rfl).trans (show _ = (-35 / 48 : ℝ) by norm_num)
  have c7 := (sl 60 1 (105.0 / 256.0) (by norm_num) rfl).trans (show _ = (105 / 256 : ℝ) by norm_num)
  have c8 := (sl 62 0 (315.0 / 512.0) (by norm_num) rfl).trans (show _ = (315 / 512 : ℝ) by norm_num)
  have c9 := (sl 62 1 (-189.0 / 512.0) (by norm_num) rfl).trans (show _ = (-189 / 512 : ℝ) by norm_num)
  have c10 := (sl 64 0 (-693.0 / 1280.0) (by norm_num) rfl).trans (show _ = (-693 / 1280 : ℝ) by norm_num)
  have c11 := (sl 65 0 (1001.0 / 2048.0) (by norm_num) rfl).trans (show _ = (1001 / 2048 : ℝ) by norm_num)
  simp only [Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  have hk : AUX_NUMBER (α := ℝ) * AuxLat.index (α := ℝ) .Rectifying + AuxLat.index (α := ℝ) .Geographic = 18 := rfl
  have h1 : Rs.idx (PTRS (α := ℝ)) 18 = 54 := rfl
  have h2 : Rs.idx (PTRS (α := ℝ)) (18 + 1) = 66 := rfl
  have hr : (Rs.rangeI 0 (Int.ofNat (Array.replicate (Int.toNat (ORDER (α := ℝ))) (0.0 : ℝ)).size)).toList =
      [0, 1, 2, 3, 4, 5] := by
    rw [Array.size_replicate, show Int.toNat (ORDER (α := ℝ)) = 6 from rfl]
    simp [Rs.rangeI, List.range_succ]
  have ho : ORDER (α := ℝ) = 6 := rfl
  unfold auxlat_coeffs
  simp only [Id.run, bind, pure, hk, h1, h2, ← Array.forIn_toList, hr, List.forIn_cons, List.forIn_nil]
  simp only [ho, show ¬ (54 : ℤ) = 66 by norm_num, ite_false, AuxLat.toIdx]
  norm_num
  simp only [Except.toOption, Option.getD_some, polyval_0, polyval_1, polyval_2, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9,
    c10, c11]
  have h6 : ∀ a b c d e f : ℝ, Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Array.replicate 6 (0 : ℝ))
      0 a) 1 b) 2 c) 3 d) 4 e) 5 f = #[a, b, c, d, e, f] := by
    intros; rfl
  rw [h6]
  simp only [Option.some.injEq, Array.mk.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ## The identity -/

/-- `Σ q nⁱ cʲ` over a list of `(q, i, j)`. -/
noncomputable def evalList (l : List (ℤ × ℕ × ℕ)) (n c : ℝ) : ℝ :=
  (l.map fun t => (t.1 : ℝ) * n ^ t.2.1 * c ^ t.2.2).sum

theorem evalList_bound (l : List (ℤ × ℕ × ℕ)) {n c : ℝ} (r : ℚ) (hr : 0 ≤ r) (hn : |n| ≤ r) (hc : |c| ≤ 1) :
    |evalList l n c| ≤ ((l.map fun t => |(t.1 : ℚ)| * r ^ t.2.1).sum : ℚ) := by
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  unfold evalList
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ (by simpa using ih))
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    have h1 := pow_le_one₀ (n := t.2.2) (abs_nonneg c) hc
    calc |(t.1 : ℝ)| * |n| ^ t.2.1 * |c| ^ t.2.2 ≤ |(t.1 : ℝ)| * (r : ℝ) ^ t.2.1 * 1 := by gcongr
      _ = _ := mul_one _

/-- The quotient of `P² D³ - (1 - n²)⁴` by `n⁷`, times `4294967296`: part 1. -/
def rest1 : List (ℤ × ℕ × ℕ) :=
  [(-531602866176, 0, 1), (3614818959360, 0, 3), (-6510901985280, 0, 5), (3454764318720, 0, 7), (-93543464960, 1, 0),
  (848541253632, 1, 2), (89841991680, 1, 4), (-3813528305664, 1, 6), (3022918778880, 1, 8), (664503582720, 2, 1),
  (-3687028097024, 2, 3), (4957164011520, 2, 5), (-611227533312, 2, 7), (-1343519457280, 2, 9), (130103115776, 3, 0),
  (-794875133952, 3, 2), (-3168452739072, 3, 4), (11970124185600, 3, 6), (-9440807878656, 3, 8), (1209167511552, 3,
  10), (257495138304, 4, 1), (-3710393516032, 4, 3), (11685775540224, 4, 5), (-14057176301568, 4, 7), (7164575875072,
  4, 9), (-1374053990400, 4, 11), (17200971776, 5, 0), (-1009065394176, 5, 2), (7244307234816, 5, 4),
  (-17350900318208, 5, 6), (17954789916672, 5, 8), (-8592065298432, 5, 10), (1763369287680, 5, 12), (-404931870720, 6,
  1), (4509536354304, 6, 3), (-15397251710976, 6, 5), (25379003695104, 6, 7), (-23492271538176, 6, 9),
  (11867598618624, 6, 11), (-2441588244480, 6, 13), (-52528349184, 7, 0), (17565233971200, 7, 2), (-230440646344704,
  7, 4), (1184667163688960, 7, 6)]

/-- The quotient of `P² D³ - (1 - n²)⁴` by `n⁷`, times `4294967296`: part 2. -/
def rest2 : List (ℤ × ℕ × ℕ) :=
  [(-2990859721113600, 7, 8), (3957158962003968, 7, 10), (-2636277778219008, 7, 12), (698294237921280, 7, 14),
  (5838935875584, 8, 1), (-93496443748352, 8, 3), (434699438456832, 8, 5), (-446142200020992, 8, 7),
  (-1454285142360064, 8, 9), (4140588167331840, 8, 11), (-3797402196639744, 8, 13), (1210376679063552, 8, 15),
  (510858496256, 9, 0), (15087454236672, 9, 2), (-340684077920256, 9, 4), (2313361799872512, 9, 6),
  (-6960454925598720, 9, 8), (10413982310989824, 9, 10), (-7606236621570048, 9, 12), (2164712137555968, 9, 14),
  (7810999511040, 10, 1), (-156098116337664, 10, 3), (1025914690412544, 10, 5), (-2817833466396672, 10, 7),
  (3348976845914112, 10, 9), (-1023163672559616, 10, 11), (-990537090859008, 10, 13), (605188339531776, 10, 15),
  (616482359296, 11, 0), (-5353560757248, 11, 2), (-37863688501248, 11, 4), (615883719454720, 11, 6),
  (-2402818102444032, 11, 8), (4096284866150400, 11, 10), (-3239820165120000, 11, 12), (973247594102784, 11, 14),
  (2973963801984, 12, 1), (-63195574011136, 12, 3), (444174613561344, 12, 5), (-1337821718593536, 12, 7),
  (1900510335410176, 12, 9), (-1157972651458560, 12, 11), (97961098346496, 12, 13), (113472813662208, 12, 15)]

/-- The quotient of `P² D³ - (1 - n²)⁴` by `n⁷`, times `4294967296`: part 3. -/
def rest3 : List (ℤ × ℕ × ℕ) :=
  [(226365464160, 13, 0), (-4200721773120, 13, 2), (23380141713984, 13, 4), (2316076388352, 13, 6), (-254337170217984,
  13, 8), (606578452107264, 13, 10), (-555036531388416, 13, 12), (181120067960832, 13, 14), (546152570400, 14, 1),
  (-11665169523968, 14, 3), (82428099619200, 14, 5), (-249960989011968, 14, 7), (359178559545344, 14, 9),
  (-225203746553856, 14, 11), (25783911014400, 14, 13), (18912135610368, 14, 15), (41446976880, 15, 0),
  (-812707008096, 15, 2), (4990891119456, 15, 4), (-3789308408320, 15, 6), (-34829076506112, 15, 8), (94361858777088,
  15, 10), (-89857444841472, 15, 12), (29902541340672, 15, 14), (88663891944, 16, 1), (-1906440540624, 16, 3),
  (13562253547200, 16, 5), (-41480379924480, 16, 7), (60456207555072, 16, 9), (-39219323673600, 16, 11),
  (5842584760320, 16, 13), (2659519070208, 16, 15), (6700046025, 17, 0), (-142338586932, 17, 2), (980264412276, 17,
  4), (-1622243017088, 17, 6), (-2849774054400, 17, 8), (11328017073408, 17, 10), (-11773890610944, 17, 12),
  (4074519601152, 17, 14), (11339944110, 18, 1), (-250136963688, 18, 3), (1824239331192, 18, 5), (-5747050600704, 18,
  7)]

/-- The quotient of `P² D³ - (1 - n²)⁴` by `n⁷`, times `4294967296`: part 4. -/
def rest4 : List (ℤ × ℕ × ℕ) :=
  [(8771108021760, 18, 9), (-6288048539136, 18, 11), (1531200996864, 18, 13), (147751059456, 18, 15), (842852475, 19,
  0), (-21207767904, 19, 2), (180182240268, 19, 4), (-551429577360, 19, 6), (625833815040, 19, 8), (8980538112, 19,
  10), (-475356397824, 19, 12), (232281713664, 19, 14), (681565860, 20, 1), (-14715962616, 20, 3), (105126688080, 20,
  5), (-323215362144, 20, 7), (475088377344, 20, 9), (-314298593280, 20, 11), (52888163328, 20, 13), (18468882432, 20,
  15), (51370875, 21, 0), (-1140858576, 21, 2), (8308550700, 21, 4), (-17087189904, 21, 6), (-8986779648, 21, 8),
  (68636526336, 21, 10), (-77475670272, 21, 12), (27703323648, 21, 14), (73669950, 22, 1), (-1656187560, 22, 3),
  (12294168120, 22, 5), (-39522728448, 22, 7), (62135216640, 22, 9), (-47173142016, 22, 11), (13851661824, 22, 13),
  (5405625, 23, 0), (-154426500, 23, 2), (1466162100, 23, 4), (-5412153600, 23, 6), (9294082560, 23, 8), (-7507019520,
  23, 10), (2308610304, 23, 12)]

/-- `1 + n² + 2 n cos 2φ`. -/
def D (n c : ℝ) : ℝ := 1 + n ^ 2 + 2 * n * c

/-- The derivative of the series of the meridian arc, times `1 + n`, as a polynomial in `n` and `c = cos 2φ`. -/
noncomputable def P (n c : ℝ) : ℝ :=
  (1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) *
    (1 + 2 * (n * (-(3 / 2) + n ^ 2 * (9 / 16 - n ^ 2 * (3 / 32)))) * c +
      4 * (n ^ 2 * (15 / 16 + n ^ 2 * (-(15 / 32) + n ^ 2 * (135 / 2048)))) * (2 * c ^ 2 - 1) +
      6 * (n ^ 3 * (-(35 / 48) + n ^ 2 * (105 / 256))) * (4 * c ^ 3 - 3 * c) +
      8 * (n ^ 4 * (315 / 512 - n ^ 2 * (189 / 512))) * (8 * c ^ 4 - 8 * c ^ 2 + 1) +
      10 * (n ^ 5 * -(693 / 1280)) * (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) +
      12 * (n ^ 6 * (1001 / 2048)) * (32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem identity (n c : ℝ) : P n c ^ 2 * D n c ^ 3 - (1 - n ^ 2) ^ 4 =
    n ^ 7 * ((evalList rest1 n c + evalList rest2 n c + evalList rest3 n c + evalList rest4 n c) / 4294967296) := by
  unfold P D evalList
  simp only [rest1, rest2, rest3, rest4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- The quotient of `P - 1` by `n`, times `65536`. -/
def restP : List (ℤ × ℕ × ℕ) :=
  [(-196608, 0, 1), (-229376, 1, 0), (491520, 1, 2), (884736, 2, 1), (-1146880, 2, 3), (385024, 3, 0), (-2703360, 3,
  2), (2580480, 3, 4), (-2039808, 4, 1), (7454720, 4, 3), (-5677056, 4, 5), (-487424, 5, 0), (7802880, 5, 2),
  (-19353600, 5, 4), (12300288, 5, 6), (-553728, 6, 1), (1917440, 6, 3), (-1419264, 6, 5), (-142800, 7, 0), (2083200,
  7, 2), (-4959360, 7, 4), (3075072, 7, 6), (-31824, 8, 1), (116480, 8, 3), (-88704, 8, 5), (-7560, 9, 0), (121800, 9,
  2), (-302400, 9, 4), (192192, 9, 6), (-8868, 10, 1), (30240, 10, 3), (-22176, 10, 5), (-2325, 11, 0), (33210, 11,
  2), (-78120, 11, 4), (48048, 11, 6)]

theorem P_eq (n c : ℝ) : P n c = 1 + n * (evalList restP n c / 65536) := by
  unfold P evalList
  simp only [restP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem bounds {n c : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 100) (hc : |c| ≤ 1) :
    0.96 ≤ P n c ∧ |P n c ^ 2 * D n c ^ 3 - (1 - n ^ 2) ^ 4| ≤ 3305 * n ^ 7 := by
  have hn : |n| ≤ ((1 / 100 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have hr : (0 : ℚ) ≤ 1 / 100 := by norm_num
  have bP := evalList_bound restP (1 / 100) hr hn hc
  have b1 := evalList_bound rest1 (1 / 100) hr hn hc
  have b2 := evalList_bound rest2 (1 / 100) hr hn hc
  have b3 := evalList_bound rest3 (1 / 100) hr hn hc
  have b4 := evalList_bound rest4 (1 / 100) hr hn hc
  have qP : (restP.map fun t => |(t.1 : ℚ)| * (1 / 100) ^ t.2.1).sum ≤ 4 * 65536 := by decide +kernel
  have q1 : (rest1.map fun t => |(t.1 : ℚ)| * (1 / 100) ^ t.2.1).sum ≤ 3304.4 * 4294967296 := by decide +kernel
  have q2 : (rest2.map fun t => |(t.1 : ℚ)| * (1 / 100) ^ t.2.1).sum ≤ 0.1 * 4294967296 := by decide +kernel
  have q3 : (rest3.map fun t => |(t.1 : ℚ)| * (1 / 100) ^ t.2.1).sum ≤ 0.1 * 4294967296 := by decide +kernel
  have q4 : (rest4.map fun t => |(t.1 : ℚ)| * (1 / 100) ^ t.2.1).sum ≤ 0.1 * 4294967296 := by decide +kernel
  have wP := abs_le.mp (bP.trans (Rat.cast_le.mpr qP))
  have w1 := abs_le.mp (b1.trans (Rat.cast_le.mpr q1))
  have w2 := abs_le.mp (b2.trans (Rat.cast_le.mpr q2))
  have w3 := abs_le.mp (b3.trans (Rat.cast_le.mpr q3))
  have w4 := abs_le.mp (b4.trans (Rat.cast_le.mpr q4))
  push_cast at wP w1 w2 w3 w4
  constructor
  · rw [P_eq]
    have : -4 ≤ evalList restP n c / 65536 := by rw [le_div_iff₀ (by norm_num)]; linarith [wP.1]
    nlinarith
  · rw [identity, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    gcongr
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4294967296), div_le_iff₀ (by norm_num), abs_le]
    constructor <;> linarith [w1.1, w1.2, w2.1, w2.2, w3.1, w3.2, w4.1, w4.2]

/-! ## The arc -/

/-- The derivative of the meridian arc of the ellipsoid by the latitude, over the semi-major axis:
`(1 - e²) / (1 - e² sin² φ)^(3/2)`, with `e² = 4 n / (1 + n)²`. -/
noncomputable def arcRate (n φ : ℝ) : ℝ := (1 - n) ^ 2 * (1 + n) / D n (cos (2 * φ)) ^ (3 / 2 : ℝ)

theorem arcRate_eq {n : ℝ} (h0 : 0 ≤ n) (h1 : n < 1) (φ : ℝ) :
    arcRate n φ = (1 - 4 * n / (1 + n) ^ 2) / (1 - 4 * n / (1 + n) ^ 2 * sin φ ^ 2) ^ (3 / 2 : ℝ) := by
  have hn : 0 < 1 + n := by linarith
  have hs := sin_sq_add_cos_sq φ
  have e1 : 1 - 4 * n / (1 + n) ^ 2 * sin φ ^ 2 = D n (cos (2 * φ)) / (1 + n) ^ 2 := by
    unfold D
    rw [cos_two_mul]
    field_simp
    linear_combination -4 * n * hs
  have hD : 0 < D n (cos (2 * φ)) := by
    unfold D
    nlinarith [neg_one_le_cos (2 * φ), sq_nonneg (1 - n), pow_pos (sub_pos.mpr h1) 2]
  have e2 : ((1 + n) ^ 2) ^ (3 / 2 : ℝ) = (1 + n) ^ 3 := by
    rw [← rpow_natCast (1 + n) 2, ← rpow_mul hn.le, ← rpow_natCast (1 + n) 3]; norm_num
  unfold arcRate
  rw [e1, div_rpow hD.le (by positivity), e2]
  have : D n (cos (2 * φ)) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem cos_multiples (x : ℝ) : cos (2 * x) = 2 * cos x ^ 2 - 1 ∧ cos (3 * x) = 4 * cos x ^ 3 - 3 * cos x ∧
    cos (4 * x) = 8 * cos x ^ 4 - 8 * cos x ^ 2 + 1 ∧ cos (5 * x) = 16 * cos x ^ 5 - 20 * cos x ^ 3 + 5 * cos x ∧
    cos (6 * x) = 32 * cos x ^ 6 - 48 * cos x ^ 4 + 18 * cos x ^ 2 - 1 := by
  have next : ∀ k : ℝ, cos ((k + 2) * x) = 2 * cos x * cos ((k + 1) * x) - cos (k * x) := by
    intro k
    rw [show (k + 2) * x = (k + 1) * x + x by ring, show k * x = (k + 1) * x - x by ring, cos_add, cos_sub]; ring
  have a := cos_two_mul x
  have b := cos_three_mul x
  have c := next 2
  have d := next 3
  have e := next 4
  norm_num at c d e
  rw [b, a] at c
  rw [c, b] at d
  rw [d, c] at e
  refine ⟨a, b, by rw [c]; ring, by rw [d]; ring, by rw [e]; ring⟩

/-- The derivative of `Meridian::forward` is the polynomial `P / (1 + n)`. -/
theorem hasDerivAt_forward {n : ℝ} (h1 : 1 + n ≠ 0) (φ : ℝ) :
    HasDerivAt (Meridian.forward (Meridian.new n)) (P n (cos (2 * φ)) / (1 + n)) φ := by
  have hf : Meridian.forward (Meridian.new n) = fun φ => (1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) / (1 + n) *
      (φ + (n * (-(3 / 2) + n ^ 2 * (9 / 16 - n ^ 2 * (3 / 32))) * sin (2 * φ) +
        n ^ 2 * (15 / 16 + n ^ 2 * (-(15 / 32) + n ^ 2 * (135 / 2048))) * sin (4 * φ) +
        n ^ 3 * (-(35 / 48) + n ^ 2 * (105 / 256)) * sin (6 * φ) + n ^ 4 * (315 / 512 - n ^ 2 * (189 / 512)) * sin (8 * φ) +
        n ^ 5 * -(693 / 1280) * sin (10 * φ) + n ^ 6 * (1001 / 2048) * sin (12 * φ))) := by
    funext φ
    unfold Meridian.forward Meridian.new
    simp only [to_mu_eq, Option.getD_some, rectifying_radius_eq]
    num_goal
    rw [auxlat_eq _ _ (by simp [Rs.loopFuel])]
    simp only [List.size_toArray, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Array.getD]
  have hs : ∀ k : ℝ, HasDerivAt (fun t => sin (k * t)) (k * cos (k * φ)) φ := by
    intro k
    have := ((hasDerivAt_id φ).const_mul k).sin
    simpa [mul_comm] using this
  rw [hf]
  have key := (((hasDerivAt_id φ).add (((((((hs 2).const_mul (n * (-(3 / 2) + n ^ 2 * (9 / 16 - n ^ 2 * (3 / 32))))).add
    ((hs 4).const_mul (n ^ 2 * (15 / 16 + n ^ 2 * (-(15 / 32) + n ^ 2 * (135 / 2048)))))).add
    ((hs 6).const_mul (n ^ 3 * (-(35 / 48) + n ^ 2 * (105 / 256))))).add
    ((hs 8).const_mul (n ^ 4 * (315 / 512 - n ^ 2 * (189 / 512))))).add
    ((hs 10).const_mul (n ^ 5 * -(693 / 1280)))).add ((hs 12).const_mul (n ^ 6 * (1001 / 2048))))).const_mul
    ((1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) / (1 + n)))
  refine key.congr_deriv ?_
  obtain ⟨m2, m3, m4, m5, m6⟩ := cos_multiples (2 * φ)
  rw [show 4 * φ = 2 * (2 * φ) by ring, show 6 * φ = 3 * (2 * φ) by ring, show 8 * φ = 4 * (2 * φ) by ring,
    show 10 * φ = 5 * (2 * φ) by ring, show 12 * φ = 6 * (2 * φ) by ring, m2, m3, m4, m5, m6]
  unfold P
  ring

/-- At every latitude, the derivative of the program's arc is that of the ellipsoid's to `1900 n⁷`. -/
theorem rate_near {n : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 100) (φ : ℝ) :
    |P n (cos (2 * φ)) / (1 + n) - arcRate n φ| ≤ 1900 * n ^ 7 := by
  obtain ⟨hP, hQ⟩ := bounds h0 h1 (abs_cos_le_one (2 * φ))
  unfold arcRate
  set c := cos (2 * φ) with hc
  have c1 := neg_one_le_cos (2 * φ)
  have c2 := cos_le_one (2 * φ)
  rw [← hc] at c1 c2
  have d1 : 0.98 ≤ D n c := by unfold D; nlinarith
  have d2 : D n c ≤ 1.0201 := by unfold D; nlinarith
  have hD : 0 < D n c := by linarith
  set u := D n c ^ (3 / 2 : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu2 : u ^ 2 = D n c ^ 3 := by
    rw [hu, ← rpow_natCast, ← rpow_mul hD.le, ← rpow_natCast]; norm_num
  have hu3 : 0.94 ≤ u ^ 2 := by
    rw [hu2]
    calc (0.94 : ℝ) ≤ 0.98 ^ 3 := by norm_num
      _ ≤ D n c ^ 3 := by gcongr
  have hu4 : u ≤ 1.031 := by
    have : u ^ 2 ≤ 1.031 ^ 2 := by
      rw [hu2]
      calc D n c ^ 3 ≤ 1.0201 ^ 3 := by gcongr
        _ ≤ 1.031 ^ 2 := by norm_num
    exact (pow_le_pow_iff_left₀ hu0.le (by norm_num) two_ne_zero).mp this
  set R := (1 - n ^ 2) ^ 2 / u with hR
  have hRu : R * u = (1 - n ^ 2) ^ 2 := by rw [hR]; field_simp
  have hn2 : 0.9998 ≤ (1 - n ^ 2) ^ 2 := by nlinarith [sq_nonneg n]
  have hR1 : 0.969 ≤ R := by
    rw [hR, le_div_iff₀ hu0]; nlinarith
  have hn : 0 < 1 + n := by linarith
  have e1 : P n c / (1 + n) - (1 - n) ^ 2 * (1 + n) / u = (P n c - R) / (1 + n) := by
    rw [hR]; field_simp; ring
  rw [e1, abs_div, abs_of_pos hn]
  have e2 : (P n c - R) * ((P n c + R) * u ^ 2) = P n c ^ 2 * D n c ^ 3 - (1 - n ^ 2) ^ 4 := by
    rw [← hu2]; linear_combination -(R * u + (1 - n ^ 2) ^ 2) * hRu
  have e3 : 1.81 ≤ (P n c + R) * u ^ 2 := by nlinarith
  have e4 : |P n c - R| * ((P n c + R) * u ^ 2) ≤ 3305 * n ^ 7 := by
    rw [← abs_of_pos (show 0 < (P n c + R) * u ^ 2 by linarith), ← abs_mul, e2]; exact hQ
  have e5 : |P n c - R| ≤ 1900 * n ^ 7 := by
    have h7 : 0 ≤ n ^ 7 := by positivity
    have := mul_le_mul_of_nonneg_left e3 (abs_nonneg (P n c - R))
    linarith
  calc |P n c - R| / (1 + n) ≤ |P n c - R| / 1 := by gcongr; linarith
    _ ≤ 1900 * n ^ 7 := by rw [div_one]; exact e5

/-- For every ellipsoid of third flattening up to `1/100` (six times the Earth's), the program's arc is within
`1900 n⁷ |φ|` semi-major axes of the arc of the ellipsoid: under `1e-9` metre at the pole of the Earth. `m` is the arc:
any function that is zero on the equator and has the derivative of the arc. -/
theorem meridian_arc {n : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 100) (m : ℝ → ℝ) (m0 : m 0 = 0)
    (hm : ∀ φ, HasDerivAt m (arcRate n φ) φ) (φ : ℝ) :
    |Meridian.forward (Meridian.new n) φ - m φ| ≤ 1900 * n ^ 7 * |φ| := by
  have hn : 1 + n ≠ 0 := by linarith
  have hd := fun t => (hasDerivAt_forward hn t).sub (hm t)
  have key := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => rate_near h0 h1 t) (Set.mem_univ 0) (Set.mem_univ φ)
  have z : Meridian.forward (Meridian.new n) 0 = 0 := by
    unfold Meridian.forward Meridian.new
    simp only [to_mu_eq, Option.getD_some]
    num_goal
    rw [auxlat_equator _ (by simp [Rs.loopFuel]), mul_zero]
  simpa [z, m0, Real.norm_eq_abs] using key

end ProjModel.Gen.projmath
