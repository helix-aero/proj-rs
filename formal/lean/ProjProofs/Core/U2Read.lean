import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: the box of `--bbox` and an angle in degrees, minutes and seconds -/

namespace ProjModel.U2Read

open ProjModel Gen.bin.cs2cs Gen.outside

variable {α : Type} [Num α]

/-! ## The box -/

/-- What is written about a latitude more than 10 degrees outside the globe, when the longitudes look like latitudes. -/
def u2_warned (west south east north : α) (err : Sink) : Sink :=
  let swapped := Num.abs west ≤ (90.0 : α) ∧ Num.abs east ≤ (90.0 : α)
  let err := if south < (-90.0 : α) - 10.0 ∧ swapped then
    Sink.print (α := α) err ("Warning: suspicious south latitude: " ++ Num.disp south ++ "\n") else err
  if north > (90.0 : α) + 10.0 ∧ swapped then
    Sink.print (α := α) err ("Warning: suspicious north latitude: " ++ Num.disp north ++ "\n") else err

private theorem u2_message (text e : String) (h : parse_locale_f64 (α := α) text = .error e) : e = text := by
  unfold parse_locale_f64 at h
  obtain ⟨value, next, consumed⟩ := strtod_full (α := α) (Rs.trim text) 0
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split_ifs at h
  exact (Except.error.inj h).symm

theorem u2_parse_bbox (text : String) (err : Sink) :
    let refuse := fun (part : String) => (.error ((⟨1, "Invalid value for option --bbox: " ++ text ++ ", " ++ part,
      true⟩ : AppError), err) : Except (AppError × Sink) (Gen.proj.Area α × Sink))
    let read := parse_locale_f64 (α := α)
    parse_bbox (α := α) text err = match (Rs.split text (Rs.pChar ',')).toList with
      | [a, b, c, d] =>
        match read a, read b, read c, read d with
        | .ok west, .ok south, .ok east, .ok north =>
          .ok (Gen.proj.Area.new (α := α) west south east north, u2_warned west south east north err)
        | .error _, _, _, _ => refuse a
        | _, .error _, _, _ => refuse b
        | _, _, .error _, _ => refuse c
        | _, _, _, .error _ => refuse d
      | _ => .error ({ code := 1, message := "Incorrect number of values for option --bbox: " ++ text, plain := true }, err) := by
  intro refuse read
  unfold parse_bbox
  dsimp only []
  generalize Rs.split text (Rs.pChar ',') = parts
  obtain ⟨l⟩ := parts
  have four : ∀ l : List String, l.length ≠ 4 → (∀ a b c d, l ≠ [a, b, c, d]) := by
    rintro l h a b c d rfl; exact h rfl
  by_cases h : l.length = 4
  · match l, h with
    | [a, b, c, d], _ =>
      rw [ite_eq_right (by simp)]
      simp only [← Array.forIn_toList, Array.toList_mapIdx, List.mapIdx_cons, List.mapIdx_nil, List.forIn_cons, List.forIn_nil]
      cases ha : read a with
      | error e =>
        have := u2_message a e ha
        subst this
        simp only [read] at ha
        simp only [ha]; rfl
      | ok w =>
        cases hb : read b with
        | error e =>
          have := u2_message b e hb
          subst this
          simp only [read] at ha hb
          simp only [ha, hb]; rfl
        | ok s =>
          cases hc : read c with
          | error e =>
            have := u2_message c e hc
            subst this
            simp only [read] at ha hb hc
            simp only [ha, hb, hc]; rfl
          | ok ea =>
            cases hd : read d with
            | error e =>
              have := u2_message d e hd
              subst this
              simp only [read] at ha hb hc hd
              simp only [ha, hb, hc, hd]; rfl
            | ok n =>
              simp only [read] at ha hb hc hd
              simp only [ha, hb, hc, hd]
              simp only [Except.mapError, bind, Except.bind, pure, Except.pure]
              have e0 : ∀ v : Array α, v = #[w, s, ea, n] → Rs.idx v 0 = w ∧ Rs.idx v 1 = s ∧ Rs.idx v 2 = ea ∧ Rs.idx v 3 = n := by
                rintro v rfl; exact ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨i0, i1, i2, i3⟩ := e0 (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Array.replicate (Int.toNat 4) (0.0 : α))
                ((0 : ℕ) : Int) w) ((0 + 1 : ℕ) : Int) s) ((0 + 1 + 1 : ℕ) : Int) ea) ((0 + 1 + 1 + 1 : ℕ) : Int) n) rfl
              simp only [i0, i1, i2, i3, and_assoc, u2_warned]
              split_ifs <;> rfl
  · rw [ite_eq_left (by simp; omega)]
    split
    · rename_i a b c d heq; exact absurd heq (four l h a b c d)
    · rfl

/-! ## Degrees, minutes and seconds -/

/-- What a number in place `which` counts for: a degree, a minute, a second. -/
def u2_scale (α : Type) [Num α] (which : Int) : α :=
  Rs.idx (DEGREE_SCALE (α := α)) ((if 0 ≤ which ∧ which ≤ (2 ^ 64 - 1) then Except.ok which else Except.error () : Except Unit Int).toOption.getD 0)

theorem u2_scale_values : u2_scale α 0 = 1.0 ∧ u2_scale α 1 = 1.0 / 60.0 ∧ u2_scale α 2 = 1.0 / 3600.0 := ⟨rfl, rfl, rfl⟩

/-- The numbers of an angle one after the other, `level` the first unit still allowed: the sum and the place after the last, or the
place where the angle is refused (`none`). -/
def u2_fields (token : String) : ℕ → Int → Int → α → Option α × Int
  | 0, _, s, value => (some value, s)
  | rounds + 1, level, s, value =>
    let bytes := Rs.bytes token
    let number := strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))
    if ¬ level < 3 then (some value, s)
    else if s ≥ Int.ofNat bytes.size ∨ ¬ (Rs.isDigit (Rs.idx bytes s) = true ∨ Rs.idx bytes s = 46) then (some value, s)
    else if number.2 = 0 then (some value, s)
    else if ¬ Num.isFinite number.1 = true then (none, s)
    else match dms_marker (α := α) bytes (s + number.2) with
      | .Unit which adv =>
        if which < level then (none, s + number.2)
        else u2_fields token rounds (which + 1) (s + number.2 + adv) (value + number.1 * u2_scale α which)
      | .Radians => if level ≠ 0 then (none, s + number.2) else (some (Rs.toDegrees number.1), s + number.2 + 1)
      | .Plain => (some (value + number.1 * u2_scale α level), s + number.2)

private abbrev T (α : Type) := Option (α × Int) × Int × α × Int

private theorem u2_fields_loop (token : String) (f : ℕ → T α → Id (ForInStep (T α)))
    (hf : ∀ a s value level, f a (none, s, value, level) =
      if ¬ level < 3 then pure (.done (none, s, value, level))
      else if s ≥ Int.ofNat (Rs.bytes token).size ∨
          ¬ (Rs.isDigit (Rs.idx (Rs.bytes token) s) = true ∨ Rs.idx (Rs.bytes token) s = 46) then pure (.done (none, s, value, level))
      else if (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2 = 0 then pure (.done (none, s, value, level))
      else if ¬ Num.isFinite (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).1 = true then
        pure (.done (some (Num.infinity, s), s, value, level))
      else match dms_marker (α := α) (Rs.bytes token) (s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2) with
        | .Unit which adv =>
          if which < level then pure (.done (some (Num.infinity, s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2),
            s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2, value, level))
          else pure (.yield (none, s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2 + adv,
            value + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).1 * u2_scale α which, which + 1))
        | .Radians =>
          if level ≠ 0 then pure (.done (some (Num.infinity, s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2),
            s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2, value, level))
          else pure (.yield (none, s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2 + 1,
            Rs.toDegrees (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).1, 4))
        | .Plain => pure (.yield (none, s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2,
            value + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).1 * u2_scale α level, 4))) (rounds : ℕ) :
    ∀ (l : List ℕ) (level s : Int) (value : α), 0 ≤ level → 3 - level ≤ rounds → rounds + 1 < l.length →
      ∃ t : T α, (forIn l ((none, s, value, level) : T α) f : Id (T α)) = pure t ∧
        match u2_fields token rounds level s value with
        | (none, p) => t.1 = some (Num.infinity, p)
        | (some v, p) => t.1 = none ∧ t.2.1 = p ∧ t.2.2.1 = v := by
  have stop : ∀ (l : List ℕ) (s : Int) (value : α) (level : Int), 3 ≤ level → 0 < l.length →
      (forIn l ((none, s, value, level) : T α) f : Id (T α)) = pure (none, s, value, level) := by
    intro l s value level h1 h2
    cases l with
    | nil => simp at h2
    | cons a l => rw [List.forIn_cons, hf, ite_eq_left (by omega)]; rfl
  induction rounds with
  | zero =>
    intro l level s value h0 h1 h2
    exact ⟨_, stop l s value level (by omega) (by omega), rfl, rfl, rfl⟩
  | succ n ih =>
    intro l level s value h0 h1 h2
    cases l with
    | nil => simp at h2
    | cons a l =>
      rw [List.length_cons] at h2
      rw [List.forIn_cons, hf]
      unfold u2_fields
      generalize strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token)) = number
      simp only
      by_cases c1 : ¬ level < 3
      · simp only [c1, not_false_eq_true, ite_true]; exact ⟨_, rfl, rfl, rfl, rfl⟩
      rw [ite_eq_right c1, ite_eq_right c1]
      by_cases c2 : s ≥ Int.ofNat (Rs.bytes token).size ∨
          ¬ (Rs.isDigit (Rs.idx (Rs.bytes token) s) = true ∨ Rs.idx (Rs.bytes token) s = 46)
      · rw [ite_eq_left c2, ite_eq_left c2]; exact ⟨_, rfl, rfl, rfl, rfl⟩
      rw [ite_eq_right c2, ite_eq_right c2]
      by_cases c3 : number.2 = 0
      · rw [ite_eq_left c3, ite_eq_left c3]; exact ⟨_, rfl, rfl, rfl, rfl⟩
      rw [ite_eq_right c3, ite_eq_right c3]
      by_cases c4 : ¬ Num.isFinite number.1 = true
      · rw [ite_eq_left c4, ite_eq_left c4]; exact ⟨_, rfl, rfl⟩
      · rw [ite_eq_right c4, ite_eq_right c4]
        have range : ∀ which adv, dms_marker (α := α) (Rs.bytes token) (s + number.2) = .Unit which adv → 0 ≤ which := by
          intro which adv h
          unfold dms_marker at h
          simp only [Id.run] at h
          split_ifs at h <;> cases h <;> norm_num
        cases hm : dms_marker (α := α) (Rs.bytes token) (s + number.2) with
        | Unit which adv =>
          have := range which adv hm
          simp only
          split_ifs with c5
          · exact ⟨_, rfl, rfl⟩
          · simp only [pure_bind]
            exact ih l _ _ _ (by omega) (by omega) (by omega)
        | Radians =>
          simp only
          split_ifs with c5
          · exact ⟨_, rfl, rfl⟩
          · simp only [pure_bind]
            exact ⟨_, stop l _ _ _ (by norm_num) (by omega), rfl, rfl, rfl⟩
        | Plain =>
          simp only [pure_bind]
          exact ⟨_, stop l _ _ _ (by norm_num) (by omega), rfl, rfl, rfl⟩

theorem u2_parse_dms_token (token : String) :
    let bytes := Rs.bytes token
    let signed := bytes[0]? = some 43 ∨ bytes[0]? = some 45
    parse_dms_token (α := α) token =
      match u2_fields token 3 0 (if signed then 1 else 0) (0.0 : α) with
      | (none, s) => (Num.infinity, s)
      | (some value, s) =>
        if s < Int.ofNat bytes.size ∧ is_hemisphere (α := α) (Rs.idx bytes s) = true then
          (value * (if Rs.idx bytes s ∈ [83, 115, 87, 119] then -1.0 else 1.0), s + 1)
        else (value * (if bytes[0]? = some 45 then -1.0 else 1.0), s) := by
  intro bytes signed
  have finish : ∀ (s0 : Int) (sign : α) (f : ℕ → T α → Id (ForInStep (T α))) (k : T α → Id (α × Int)),
      (∀ a s value level, f a (none, s, value, level) =
      if ¬ level < 3 then pure (.done (none, s, value, level))
      else if s ≥ Int.ofNat (Rs.bytes token).size ∨
          ¬ (Rs.isDigit (Rs.idx (Rs.bytes token) s) = true ∨ Rs.idx (Rs.bytes token) s = 46) then pure (.done (none, s, value, level))
      else if (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2 = 0 then pure (.done (none, s, value, level))
      else if ¬ Num.isFinite (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).1 = true then
        pure (.done (some (Num.infinity, s), s, value, level))
      else match dms_marker (α := α) (Rs.bytes token) (s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2) with
        | .Unit which adv =>
          if which < level then pure (.done (some (Num.infinity, s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2),
            s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2, value, level))
          else pure (.yield (none, s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2 + adv,
            value + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).1 * u2_scale α which, which + 1))
        | .Radians =>
          if level ≠ 0 then pure (.done (some (Num.infinity, s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2),
            s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2, value, level))
          else pure (.yield (none, s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2 + 1,
            Rs.toDegrees (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).1, 4))
        | .Plain => pure (.yield (none, s + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).2,
            value + (strtod_strict (α := α) (Rs.sliceStr token s (Rs.slen token))).1 * u2_scale α level, 4))) →
      (∀ e s value level, k (e, s, value, level) = pure (match e with
        | some r => r
        | none => if s < Int.ofNat bytes.size ∧ is_hemisphere (α := α) (Rs.idx bytes s) = true then
          (value * (if Rs.idx bytes s ∈ [83, 115, 87, 119] then -1.0 else 1.0), s + 1) else (value * sign, s))) →
      ((forIn [0:Rs.loopFuel] ((none, s0, 0.0, 0) : T α) f : Id (T α)) >>= k) =
        match u2_fields token 3 0 s0 (0.0 : α) with
        | (none, s) => (Num.infinity, s)
        | (some value, s) =>
          if s < Int.ofNat bytes.size ∧ is_hemisphere (α := α) (Rs.idx bytes s) = true then
            (value * (if Rs.idx bytes s ∈ [83, 115, 87, 119] then -1.0 else 1.0), s + 1) else (value * sign, s) := by
    intro s0 sign f k hf hk
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    obtain ⟨⟨e, p, v, lev⟩, h1, h2⟩ := u2_fields_loop token f hf 3 _ 0 s0 (0.0 : α) (le_refl _) (by norm_num)
      (show 3 + 1 < (List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel])).length by
        rw [List.length_range']; simp only [Std.Legacy.Range.size]; unfold Rs.loopFuel; norm_num)
    rw [h1, pure_bind, hk]
    cases hu : u2_fields token 3 0 s0 (0.0 : α) with
    | mk o q =>
      rw [hu] at h2
      cases o with
      | none => simp only at h2; subst h2; rfl
      | some w => simp only at h2; obtain ⟨rfl, rfl, rfl⟩ := h2; rfl
  have hemi : ∀ x : Int, (decide (x = 83 ∨ x = 115 ∨ x = 87 ∨ x = 119)) = true ↔ x ∈ ([83, 115, 87, 119] : List Int) := by
    intro x; simp
  have e0 : Rs.getO bytes 0 = bytes[0]? := rfl
  have e45 : Rs.idx bytes 0 = 45 ↔ bytes[0]? = some 45 := by
    unfold Rs.idx
    rw [Array.getD_eq_getD_getElem?]
    change bytes[0]?.getD (0 : Int) = 45 ↔ _
    cases bytes[0]? <;> simp
  unfold parse_dms_token
  dsimp only [Id.run]
  simp only [hemi]
  by_cases h1 : bytes[0]? = some 43 ∨ bytes[0]? = some 45
  · rw [ite_eq_left (show Rs.getO (Rs.bytes token) 0 = some 43 ∨ Rs.getO (Rs.bytes token) 0 = some 45 from h1)]
    simp only [signed, h1, ite_true]
    by_cases h2 : bytes[0]? = some 45
    · rw [ite_eq_left (e45.mpr h2)]
      simp only [h2, ite_true]
      refine finish 1 (-1.0) _ _ (fun _ _ _ _ => rfl) (fun e s v l => ?_)
      cases e with
      | some r => rfl
      | none => simp only; split_ifs <;> rfl
    · rw [ite_eq_right (fun h => h2 (e45.mp h))]
      simp only [h2, ite_false]
      refine finish 1 1.0 _ _ (fun _ _ _ _ => rfl) (fun e s v l => ?_)
      cases e with
      | some r => rfl
      | none => simp only; split_ifs <;> rfl
  · rw [ite_eq_right (show ¬ (Rs.getO (Rs.bytes token) 0 = some 43 ∨ Rs.getO (Rs.bytes token) 0 = some 45) from h1)]
    have h2 : ¬ bytes[0]? = some 45 := fun h => h1 (Or.inr h)
    simp only [signed, h1, h2, ite_false]
    refine finish 0 1.0 _ _ (fun _ _ _ _ => rfl) (fun e s v l => ?_)
    cases e with
    | some r => rfl
    | none => simp only; split_ifs <;> rfl

/-- Degrees, minutes, seconds and the letter of a hemisphere: the sum of the three with the sign of the letter, whatever sign was in
front, and nothing left before what follows the letter. -/
theorem u2_dms_sum (token : String) (d m x : ℝ) (w1 a1 w2 a2 w3 a3 : Int) (s0 : Int)
    (hs : s0 = if (Rs.bytes token)[0]? = some 43 ∨ (Rs.bytes token)[0]? = some 45 then 1 else 0)
    (rest : ∀ s ∈ [s0, s0 + w1 + a1, s0 + w1 + a1 + w2 + a2], s < (Rs.bytes token).size ∧
      (Rs.isDigit (Rs.idx (Rs.bytes token) s) = true ∨ Rs.idx (Rs.bytes token) s = 46))
    (hd : strtod_strict (α := ℝ) (Rs.sliceStr token s0 (Rs.slen token)) = (d, w1)) (h1 : w1 ≠ 0)
    (md : dms_marker (α := ℝ) (Rs.bytes token) (s0 + w1) = .Unit 0 a1)
    (hm : strtod_strict (α := ℝ) (Rs.sliceStr token (s0 + w1 + a1) (Rs.slen token)) = (m, w2)) (h2 : w2 ≠ 0)
    (mm : dms_marker (α := ℝ) (Rs.bytes token) (s0 + w1 + a1 + w2) = .Unit 1 a2)
    (hx : strtod_strict (α := ℝ) (Rs.sliceStr token (s0 + w1 + a1 + w2 + a2) (Rs.slen token)) = (x, w3)) (h3 : w3 ≠ 0)
    (mx : dms_marker (α := ℝ) (Rs.bytes token) (s0 + w1 + a1 + w2 + a2 + w3) = .Unit 2 a3)
    (hin : s0 + w1 + a1 + w2 + a2 + w3 + a3 < (Rs.bytes token).size)
    (letter : is_hemisphere (α := ℝ) (Rs.idx (Rs.bytes token) (s0 + w1 + a1 + w2 + a2 + w3 + a3)) = true) :
    parse_dms_token (α := ℝ) token =
      ((d + m / 60 + x / 3600) *
        (if Rs.idx (Rs.bytes token) (s0 + w1 + a1 + w2 + a2 + w3 + a3) ∈ [83, 115, 87, 119] then -1 else 1),
        s0 + w1 + a1 + w2 + a2 + w3 + a3 + 1) := by
  have r1 := rest s0 (by simp)
  have r2 := rest (s0 + w1 + a1) (by simp)
  have r3 := rest (s0 + w1 + a1 + w2 + a2) (by simp)
  have enter : ∀ s : Int, (s < (Rs.bytes token).size ∧
      (Rs.isDigit (Rs.idx (Rs.bytes token) s) = true ∨ Rs.idx (Rs.bytes token) s = 46)) →
      ¬ (s ≥ Int.ofNat (Rs.bytes token).size ∨
        ¬ (Rs.isDigit (Rs.idx (Rs.bytes token) s) = true ∨ Rs.idx (Rs.bytes token) s = 46)) := by
    rintro s ⟨a, b⟩ (c | c)
    · simp at c; omega
    · exact c b
  obtain ⟨v0, v1, v2⟩ := u2_scale_values (α := ℝ)
  have hf : u2_fields token 3 0 s0 (0.0 : ℝ) = (some (d + m / 60 + x / 3600), s0 + w1 + a1 + w2 + a2 + w3 + a3) := by
    unfold u2_fields
    simp only [hd, md, h1, ite_eq_right (enter _ r1), num_isFinite]
    unfold u2_fields
    simp only [Int.zero_add, hm, mm, h2, ite_eq_right (enter _ r2), num_isFinite]
    have e1 : (1 : Int) + 1 = 2 := by norm_num
    simp only [e1]
    unfold u2_fields
    simp only [hx, mx, h3, ite_eq_right (enter _ r3), num_isFinite, v0, v1, v2]
    norm_num [u2_fields]
    ring
  rw [u2_parse_dms_token, ← hs, hf]
  simp only
  rw [ite_eq_left ⟨by simpa using hin, letter⟩]
  split_ifs <;> norm_num

end ProjModel.U2Read
