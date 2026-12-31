import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.tinshift.s00

/-! # `tinshift` from a GeoPackage: the point written is the point read -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.X4Gpkg

open Gen.projections.models.tinshift LotC

theorem x4_slice (a m c : List ℤ) (lo hi : ℤ) (h1 : (a.length : ℤ) = lo) (h2 : hi = lo + m.length) : Rs.slice (a ++ m ++ c).toArray lo hi = m.toArray := by
  subst h1 h2
  unfold Rs.slice
  apply Array.toList_inj.mp
  rw [Array.toList_extract, List.extract_eq_drop_take]
  simp only [Int.toNat_natCast]
  rw [show ((a.length : ℤ) + (m.length : ℤ)).toNat = a.length + m.length by omega, Nat.add_sub_cancel_left, List.append_assoc, List.drop_left', List.take_left']
  · rfl
  · rfl

theorem x4_bytes (k : ℕ) (n : ℤ) (h0 : 0 ≤ n) (h1 : n < 256 ^ k) : Rs.leInt (Rs.leBytes k n).toArray = n := by
  unfold Rs.leInt
  induction k generalizing n with
  | zero => simp [Rs.leBytes] at h1 ⊢; omega
  | succ k ih =>
    have := ih (n / 256) (by omega) (by rw [pow_succ] at h1; omega)
    simp only [Rs.leBytes, List.foldr_cons] at this ⊢
    rw [this]; omega

theorem x4_bytes_length (k : ℕ) (n : ℤ) : (Rs.leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Rs.leBytes, ih]

/-- The number of bytes of the envelope that the standard gives to each of its five codes. -/
def x4_envelope (e : ℕ) : ℕ := match e with
  | 0 => 0
  | 1 => 32
  | 2 | 3 => 48
  | _ => 64

/-- The eight bytes of the bit pattern `n` of a real number, least significant byte first or last. -/
def x4_eight (little : Bool) (n : ℤ) : List ℤ := if little = true then Rs.leBytes 8 n else (Rs.leBytes 8 n).reverse

/-- A point as GeoPackage writes it (OGC 12-128, clause 2.1.3): `GP`, the version, the flags (byte order of the header `o`, code of the envelope `e`, other flags `r`), the number of the CRS, the envelope, then the
point in WKB: its byte order, its type, `X`, `Y`, and what follows (a height, a measure). -/
def x4_blob (version o r : ℤ) (e : ℕ) (srs env kind rest : List ℤ) (little : Bool) (X Y : ℤ) : List ℤ :=
  [71, 80, version, o + 2 * e + 16 * r] ++ srs ++ env ++ [if little = true then 1 else 0] ++ kind ++ x4_eight little X ++ x4_eight little Y ++ rest

/-- The point read is the point written: with any envelope that the standard has, in either byte order, with any CRS, any version, any type of point and anything after its two first numbers. -/
theorem x4_point (version o r : ℤ) (e : ℕ) (srs env kind rest : List ℤ) (little : Bool) (X Y : ℤ) (ho : o = 0 ∨ o = 1) (hr : 0 ≤ r) (he : e ≤ 4) (hs : srs.length = 4) (hv : env.length = x4_envelope e) (hk : kind.length = 4)
    (X0 : 0 ≤ X) (X1 : X < 2 ^ 64) (Y0 : 0 ≤ Y) (Y1 : Y < 2 ^ 64) :
    gpkg_xy (α := ℝ) (x4_blob version o r e srs env kind rest little X Y).toArray = some (Num.ofBits X, Num.ofBits Y) := by
  have l8 : ∀ n, (x4_eight little n).length = 8 := by intro n; unfold x4_eight; split <;> simp [x4_bytes_length]
  have back : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 64 → f64_bytes (α := ℝ) (x4_eight little n).toArray little = some (Num.ofBits n) := by
    intro n a b
    unfold f64_bytes x4_eight
    cases little
    · simp [id_run, id_pure, x4_bytes 8 n a (by norm_num at b ⊢; exact b)]
    · simp [id_run, id_pure, x4_bytes 8 n a (by norm_num at b ⊢; exact b)]
  obtain ⟨L, hL⟩ : ∃ L, L = x4_blob version o r e srs env kind rest little X Y := ⟨_, rfl⟩
  have size : L.length = 8 + x4_envelope e + 21 + rest.length := by rw [hL]; simp [x4_blob, l8, hs, hv, hk]; omega
  have b0 : Rs.idx L.toArray 0 = 71 := by rw [hL]; simp [x4_blob, Rs.idx]
  have b1 : Rs.idx L.toArray 1 = 80 := by rw [hL]; simp [x4_blob, Rs.idx]
  have b3 : Rs.idx L.toArray 3 = o + 2 * e + 16 * r := by rw [hL]; simp [x4_blob, Rs.idx]
  have code : Rs.bitAnd (Rs.shr (o + 2 * e + 16 * r) 1) 7 = e := by
    unfold Rs.bitAnd Rs.shr
    have : (o + 2 * e + 16 * r) / 2 ^ (1 : ℤ).toNat = ((e + 8 * r.toNat : ℕ) : ℤ) := by
      show _ / 2 ^ 1 = _
      push_cast; rw [Int.toNat_of_nonneg hr]; rcases ho with rfl | rfl <;> omega
    rw [this]
    show ((((e + 8 * r.toNat : ℕ) : ℤ).toNat &&& 7 : ℕ) : ℤ) = e
    rw [Int.toNat_natCast, show (7 : ℕ) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have at_ : Rs.getO L.toArray (8 + x4_envelope e) = some (if little = true then 1 else 0) := by
    have : L = ([71, 80, version, o + 2 * e + 16 * r] ++ srs ++ env) ++ ((if little = true then 1 else 0) :: (kind ++ x4_eight little X ++ x4_eight little Y ++ rest)) := by rw [hL]; simp [x4_blob]
    unfold Rs.getO
    rw [this, show ((8 : ℤ) + x4_envelope e).toNat = ([71, 80, version, o + 2 * e + 16 * r] ++ srs ++ env).length by simp [hs, hv]; omega]
    simp
  have sx : Rs.slice L.toArray (8 + x4_envelope e + 5) (8 + x4_envelope e + 13) = (x4_eight little X).toArray := by
    have : L = ([71, 80, version, o + 2 * e + 16 * r] ++ srs ++ env ++ [if little = true then 1 else 0] ++ kind) ++ x4_eight little X ++ (x4_eight little Y ++ rest) := by rw [hL]; simp [x4_blob]
    rw [this]
    exact x4_slice _ _ _ _ _ (by simp [hs, hv, hk]; omega) (by rw [l8]; ring)
  have sy : Rs.slice L.toArray (8 + x4_envelope e + 13) (8 + x4_envelope e + 21) = (x4_eight little Y).toArray := by
    have : L = ([71, 80, version, o + 2 * e + 16 * r] ++ srs ++ env ++ [if little = true then 1 else 0] ++ kind ++ x4_eight little X) ++ x4_eight little Y ++ rest := by rw [hL]; simp [x4_blob]
    rw [this]
    exact x4_slice _ _ _ _ _ (by simp [hs, hv, hk, l8]; omega) (by rw [l8]; ring)
  rw [← hL]
  have order : decide ((if little = true then (1 : ℤ) else 0) = 1) = little := by cases little <;> rfl
  have len : (Int.ofNat L.toArray.size) = 8 + x4_envelope e + 21 + rest.length := by
    rw [List.size_toArray, size]; push_cast; rfl
  unfold gpkg_xy
  rw [if_neg (by rw [b0, b1, len]; omega), b3, code]
  have go : ∀ n : ℤ, n = x4_envelope e → (do
      let t'7 ← Rs.getO L.toArray (8 + n)
      let t'8 ← if (8 + n + 5) ≤ (8 + n + 13) ∧ (8 + n + 13) ≤ Int.ofNat L.toArray.size then some (Rs.slice L.toArray (8 + n + 5) (8 + n + 13)) else none
      let t'9 ← f64_bytes (α := ℝ) t'8 (decide (t'7 = 1))
      let t'10 ← if (8 + n + 13) ≤ (8 + n + 21) ∧ (8 + n + 21) ≤ Int.ofNat L.toArray.size then some (Rs.slice L.toArray (8 + n + 13) (8 + n + 21)) else none
      let t'11 ← f64_bytes (α := ℝ) t'10 (decide (t'7 = 1))
      some (t'9, t'11)) = some ((Num.ofBits X : ℝ), (Num.ofBits Y : ℝ)) := by
    rintro n rfl
    have c1 : (8 + (x4_envelope e : ℤ) + 5) ≤ (8 + x4_envelope e + 13) ∧ (8 + (x4_envelope e : ℤ) + 13) ≤ Int.ofNat L.toArray.size := by rw [len]; constructor <;> omega
    have c2 : (8 + (x4_envelope e : ℤ) + 13) ≤ (8 + x4_envelope e + 21) ∧ (8 + (x4_envelope e : ℤ) + 21) ≤ Int.ofNat L.toArray.size := by rw [len]; constructor <;> omega
    simp only [at_, Option.bind_eq_bind, Option.bind_some, order, if_pos c1, if_pos c2, sx, sy, back X X0 X1, back Y Y0 Y1]
  interval_cases e
  · exact go 0 rfl
  · exact go 32 rfl
  · exact go 48 rfl
  · exact go 48 rfl
  · exact go 64 rfl

end ProjModel.X4Gpkg
