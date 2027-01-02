import ProjProofs.Reals
import ProjModel.Gen.bin.proj_cli.s17

/-! # The arguments of proj -/

namespace ProjModel

open Gen.bin.proj_cli

variable {α : Type} [Num α]

/-- What the letters of one switch do: go on with the arguments left, stop the reading, or fail with a message. -/
inductive U4Switch (α : Type) where
  | next (rest : List String) (o : Options α) (scale : Option α)
  | stop (o : Options α)
  | fail (message : String)

/-- The letters of one switch, read one by one. `t` takes the next letter, `w` and `W` the next digit, `e`, `m`, `d` and `f` the next argument, `l` the rest of the letters. The letters after `d` are not read. -/
def u4_switch : List Char → List String → Options α → Option α → U4Switch α
  | [], rest, o, s => .next rest o s
  | c :: l, rest, o, s =>
    if c = 'E' then u4_switch l rest { o with echo := true } s
    else if c = 'I' then u4_switch l rest { o with inverse := true } s
    else if c = 'S' then u4_switch l rest { o with factors := true } s
    else if c = 'v' then u4_switch l rest { o with monitor := if o.monitor = .Off then .List else o.monitor } s
    else if c = 'V' then u4_switch l rest { o with monitor := .Figure } s
    else if c = 'b' then u4_switch l rest { o with binary := { o.binary with input := true, output := true } } s
    else if c = 'i' then u4_switch l rest { o with binary := { o.binary with input := true } } s
    else if c = 'o' then u4_switch l rest { o with binary := { o.binary with output := true } } s
    else if c = 'r' then u4_switch l rest { o with reversal := { o.reversal with input := true } } s
    else if c = 's' then u4_switch l rest { o with reversal := { o.reversal with output := true } } s
    else if c = 'l' then .stop { o with list := some (String.ofList l) }
    else if c = 'e' then match rest with
      | [] => .fail "missing argument for -e"
      | v :: rest => u4_switch l rest { o with error_text := v } s
    else if c = 'm' then match rest with
      | [] => .fail "missing argument for -m"
      | v :: rest => match scale_argument (α := α) v with
        | .error m => .fail m
        | .ok x => u4_switch l rest o (some x)
    else if c = 'd' then match rest with
      | [] => .fail "missing argument for -d"
      | v :: rest => if (Gen.bin.dms.format_number (α := α) ("%." ++ toString (atoi (α := α) v) ++ "f") 0.0).isNone = true then .fail ("invalid format string " ++ ("%." ++ toString (atoi (α := α) v) ++ "f")) else
          .next rest { o with oform := some ("%." ++ toString (atoi (α := α) v) ++ "f") } s
    else if c = 'f' then match rest with
      | [] => .fail "missing -f value"
      | v :: rest => if (Gen.bin.dms.format_number (α := α) v 0.0).isNone = true then .fail ("invalid format string " ++ v) else u4_switch l rest { o with oform := some v } s
    else if c = 't' then match l with
      | [] => .fail "missing -t col. 1 tag"
      | t :: l => if Rs.cp t > 255 then .fail "tag must be ASCII" else u4_switch l rest { o with tag := some (Rs.wrapU 8 (Rs.cp t)) } s
    else if c = 'w' ∨ c = 'W' then match l with
      | [] => .fail "-W argument missing or non-digit"
      | d :: l => match Rs.toDigit d 10 with
        | none => .fail "-W argument missing or non-digit"
        | some n => u4_switch l rest { o with dms := Gen.dms.DmsFormat.set (α := α) o.dms ((if 0 ≤ n ∧ n ≤ (2 ^ 64 - 1) then Except.ok n else Except.error ()).toOption.getD 0) (if c = 'W' then .Fixed else .Trimmed) } s
    else .fail ("invalid option: -" ++ String.singleton c)

/-- The arguments read one after the other, `n` at most: `-h` and `--help` are left out, then a switch, a parameter that starts with `+`, or the name of a CRS, once and only before the parameters. -/
def u4_reading : ℕ → List String → Options α → Option α → Array String → Except String (Options α × Option (Option α × Array String))
  | n + 1, a :: rest, o, s, plus =>
    if a = "-h" ∨ a = "--help" then u4_reading n rest o s plus
    else match (Rs.stripPrefix a (Rs.pChar '-')).filter fun rest => !rest.isEmpty with
      | some letters => match u4_switch letters.toList rest o s with
        | .next rest o s => u4_reading n rest o s plus
        | .stop o => .ok (o, none)
        | .fail m => .error m
      | none =>
        if Rs.startsWith a (Rs.pChar '+') = true then u4_reading n rest o s (plus.push a)
        else if o.crs.isNone = true ∧ plus.isEmpty = true then u4_reading n rest { o with crs := some a } s plus
        else .error ("unexpected argument " ++ a)
  | _, _, o, s, plus => .ok (o, some (s, plus))

/-- The options once the arguments are read: the parameters joined with blanks, and the scale of `-m`, that divides what goes in for the inverse and multiplies what comes out for the forward. -/
def u4_settled (o : Options α) (scale : Option α) (plus : Array String) : Options α :=
  match scale with
  | some factor => if o.inverse = true then { o with definition := Rs.join plus " ", prescale := some (1.0 / factor) } else { o with definition := Rs.join plus " ", postscale := some factor }
  | none => { o with definition := Rs.join plus " " }

/-- The options before an argument is read. -/
def u4_no_options (d : Gen.bin.dms.Direction) : Options α :=
  { inverse := decide (d = Gen.bin.dms.Direction.Inverse), echo := false, factors := false, oform := none, tag := none, dms := Gen.dms.DmsFormat.default' (α := α), definition := "", crs := none, reversal := default, binary := default,
    error_text := "*\t*", prescale := none, postscale := none, list := none, monitor := .Off }

private abbrev U4SwitchIn (α : Type) := Option (Options α) × Options α × Option α × Int × Array Char

private def u4_switch_step (args : Array String) (z : U4SwitchIn α) : Except String (ForInStep (U4SwitchIn α)) :=
  let o := z.2.1
  let s := z.2.2.1
  let i := z.2.2.2.1
  let l := Rs.slice z.2.2.2.2 1 (Int.ofNat z.2.2.2.2.size)
  match Rs.getO z.2.2.2.2 0 with
  | none => .ok (.done (none, o, s, i, l))
  | some c =>
    if c = 'E' then .ok (.yield (none, { o with echo := true }, s, i, l))
    else if c = 'I' then .ok (.yield (none, { o with inverse := true }, s, i, l))
    else if c = 'S' then .ok (.yield (none, { o with factors := true }, s, i, l))
    else if c = 'v' then .ok (.yield (none, { o with monitor := if o.monitor = .Off then .List else o.monitor }, s, i, l))
    else if c = 'V' then .ok (.yield (none, { o with monitor := .Figure }, s, i, l))
    else if c = 'b' then .ok (.yield (none, { o with binary := { o.binary with input := true, output := true } }, s, i, l))
    else if c = 'i' then .ok (.yield (none, { o with binary := { o.binary with input := true } }, s, i, l))
    else if c = 'o' then .ok (.yield (none, { o with binary := { o.binary with output := true } }, s, i, l))
    else if c = 'r' then .ok (.yield (none, { o with reversal := { o.reversal with input := true } }, s, i, l))
    else if c = 's' then .ok (.yield (none, { o with reversal := { o.reversal with output := true } }, s, i, l))
    else if c = 'l' then .ok (.done (some { o with list := some (String.ofList l.toList) }, { o with list := some (String.ofList l.toList) }, s, i, l))
    else if c = 'e' then match Rs.getO args (i + 1) with
      | none => .error "missing argument for -e"
      | some v => .ok (.yield (none, { o with error_text := v }, s, i + 1, l))
    else if c = 'm' then match Rs.getO args (i + 1) with
      | none => .error "missing argument for -m"
      | some v => match scale_argument (α := α) v with
        | .error m => .error m
        | .ok x => .ok (.yield (none, o, some x, i + 1, l))
    else if c = 'd' then match Rs.getO args (i + 1) with
      | none => .error "missing argument for -d"
      | some v => if (Gen.bin.dms.format_number (α := α) ("%." ++ toString (atoi (α := α) v) ++ "f") 0.0).isNone = true then .error ("invalid format string " ++ ("%." ++ toString (atoi (α := α) v) ++ "f")) else
          .ok (.done (none, { o with oform := some ("%." ++ toString (atoi (α := α) v) ++ "f") }, s, i + 1, l))
    else if c = 'f' then match Rs.getO args (i + 1) with
      | none => .error "missing -f value"
      | some v => if (Gen.bin.dms.format_number (α := α) v 0.0).isNone = true then .error ("invalid format string " ++ v) else .ok (.yield (none, { o with oform := some v }, s, i + 1, l))
    else if c = 't' then match Rs.getO l 0 with
      | none => .error "missing -t col. 1 tag"
      | some t => if Rs.cp t > 255 then .error "tag must be ASCII" else .ok (.yield (none, { o with tag := some (Rs.wrapU 8 (Rs.cp t)) }, s, i, Rs.slice l 1 (Int.ofNat l.size)))
    else if c = 'w' ∨ c = 'W' then match (Rs.getO l 0).bind fun d => Rs.toDigit d 10 with
      | none => .error "-W argument missing or non-digit"
      | some n => .ok (.yield (none, { o with dms := Gen.dms.DmsFormat.set (α := α) o.dms ((if 0 ≤ n ∧ n ≤ (2 ^ 64 - 1) then Except.ok n else Except.error ()).toOption.getD 0) (if c = 'W' then .Fixed else .Trimmed) }, s, i, Rs.slice l 1 (Int.ofNat l.size)))
    else .error ("invalid option: -" ++ String.singleton c)

private def U4SwitchAgree (args : Array String) (i0 : ℕ) (r : Except String (U4SwitchIn α)) : U4Switch α → Prop
  | .next rest o s => ∃ (i : ℕ) (l : Array Char), i0 ≤ i ∧ rest = args.toList.drop (i + 1) ∧ r = .ok (none, o, s, (i : Int), l)
  | .stop o => ∃ (s : Option α) (i : ℕ) (l : Array Char), r = .ok (some o, o, s, (i : Int), l)
  | .fail m => r = .error m

private theorem u4_switch_agree_mono (args : Array String) (i0 : ℕ) (r : Except String (U4SwitchIn α)) (x : U4Switch α) (h : U4SwitchAgree args (i0 + 1) r x) : U4SwitchAgree args i0 r x := by
  cases x with
  | next rest o => obtain ⟨i, j, a, b⟩ := h; exact ⟨i, j, by omega, b⟩
  | stop o => exact h
  | fail m => exact h

private theorem u4_switch_run (args : Array String) : ∀ (L : List ℕ) (i : ℕ) (l : List Char) (o : Options α) (s : Option α), l.length < L.length →
    U4SwitchAgree args i (forIn (m := Except String) L (none, o, s, (i : Int), l.toArray) fun _ z => u4_switch_step (α := α) args z) (u4_switch l (args.toList.drop (i + 1)) o s) := by
  intro L
  induction L with
  | nil => intro i l o s h; simp at h
  | cons a L ih =>
    intro i l o s h
    rw [List.forIn_cons]
    simp only [List.length_cons] at h
    cases l with
    | nil => exact ⟨i, _, le_refl i, rfl, rfl⟩
    | cons c l =>
      simp only [List.length_cons] at h
      have first : ∀ (c : Char) (l : List Char), Rs.getO (c :: l).toArray 0 = some c := by intro c l; simp [Rs.getO]
      have after : ∀ (c : Char) (l : List Char), Rs.slice (c :: l).toArray 1 (Int.ofNat (c :: l).toArray.size) = l.toArray := by
        intro c l; apply Array.toList_inj.mp; simp [Rs.slice]
      have none' : Rs.getO ([] : List Char).toArray 0 = none := rfl
      have nextArg : Rs.getO args ((i : Int) + 1) = (args.toList.drop (i + 1)).head? := by
        rw [List.head?_drop]; simp [Rs.getO]
      have tailArg : ∀ t l, args.toList.drop (i + 1) = t :: l → l = args.toList.drop (i + 1 + 1) := by
        intro t l e; rw [← List.tail_drop, e]; rfl
      unfold u4_switch_step u4_switch
      simp only [first, after, nextArg]
      by_cases c1 : c = 'E'
      · simp only [c1, ite_true]; exact ih i l _ _ (by omega)
      simp only [c1, ite_false]
      by_cases c2 : c = 'I'
      · simp only [c2, ite_true]; exact ih i l _ _ (by omega)
      simp only [c2, ite_false]
      by_cases c3 : c = 'S'
      · simp only [c3, ite_true]; exact ih i l _ _ (by omega)
      simp only [c3, ite_false]
      by_cases c4 : c = 'v'
      · simp only [c4, ite_true]; exact ih i l _ _ (by omega)
      simp only [c4, ite_false]
      by_cases c5 : c = 'V'
      · simp only [c5, ite_true]; exact ih i l _ _ (by omega)
      simp only [c5, ite_false]
      by_cases c6 : c = 'b'
      · simp only [c6, ite_true]; exact ih i l _ _ (by omega)
      simp only [c6, ite_false]
      by_cases c7 : c = 'i'
      · simp only [c7, ite_true]; exact ih i l _ _ (by omega)
      simp only [c7, ite_false]
      by_cases c8 : c = 'o'
      · simp only [c8, ite_true]; exact ih i l _ _ (by omega)
      simp only [c8, ite_false]
      by_cases c9 : c = 'r'
      · simp only [c9, ite_true]; exact ih i l _ _ (by omega)
      simp only [c9, ite_false]
      by_cases d1 : c = 's'
      · simp only [d1, ite_true]; exact ih i l _ _ (by omega)
      simp only [d1, ite_false]
      by_cases d2 : c = 'l'
      · simp only [d2, ite_true]; exact ⟨s, i, l.toArray, rfl⟩
      simp only [d2, ite_false]
      by_cases d3 : c = 'e'
      · simp only [d3, ite_true]
        cases k : args.toList.drop (i + 1) with
        | nil => exact rfl
        | cons t r => rw [tailArg t r k]; exact u4_switch_agree_mono args i _ _ (ih (i + 1) l _ _ (by omega))
      simp only [d3, ite_false]
      by_cases d4 : c = 'm'
      · simp only [d4, ite_true]
        cases k : args.toList.drop (i + 1) with
        | nil => exact rfl
        | cons t r =>
          simp only [List.head?_cons]
          cases scale_argument (α := α) t with
          | error m => exact rfl
          | ok x => rw [tailArg t r k]; exact u4_switch_agree_mono args i _ _ (ih (i + 1) l _ _ (by omega))
      simp only [d4, ite_false]
      by_cases d5 : c = 'd'
      · simp only [d5, ite_true]
        cases k : args.toList.drop (i + 1) with
        | nil => exact rfl
        | cons t r =>
          simp only [List.head?_cons]
          by_cases f : (Gen.bin.dms.format_number (α := α) ("%." ++ toString (atoi (α := α) t) ++ "f") 0.0).isNone = true
          · simp only [f, ite_true]; exact rfl
          · simp only [f, ite_false]; exact ⟨i + 1, l.toArray, by omega, tailArg t r k, rfl⟩
      simp only [d5, ite_false]
      by_cases d6 : c = 'f'
      · simp only [d6, ite_true]
        cases k : args.toList.drop (i + 1) with
        | nil => exact rfl
        | cons t r =>
          simp only [List.head?_cons]
          by_cases f : (Gen.bin.dms.format_number (α := α) t 0.0).isNone = true
          · simp only [f, ite_true]; exact rfl
          · simp only [f, ite_false]; rw [tailArg t r k]; exact u4_switch_agree_mono args i _ _ (ih (i + 1) l _ _ (by omega))
      simp only [d6, ite_false]
      by_cases d7 : c = 't'
      · simp only [d7, ite_true]
        cases l with
        | nil => exact rfl
        | cons t l =>
          simp only [first, after]
          simp only [List.length_cons] at h
          by_cases f : Rs.cp t > 255
          · simp only [f, ite_true]; exact rfl
          · simp only [f, ite_false]; exact ih i l _ _ (by omega)
      simp only [d7, ite_false]
      by_cases d8 : c = 'w' ∨ c = 'W'
      · simp only [d8, ite_true]
        cases l with
        | nil => exact rfl
        | cons t l =>
          simp only [first, after, Option.bind]
          simp only [List.length_cons] at h
          cases Rs.toDigit t 10 with
          | none => exact rfl
          | some n => exact ih i l _ _ (by omega)
      simp only [d8, ite_false]
      exact rfl

private abbrev U4ReadingOut (α : Type) := Option (Options α) × Options α × Option α × Array String × Int

private def u4_reading_step (args : Array String) (z : U4ReadingOut α) : Except String (ForInStep (U4ReadingOut α)) :=
  if ¬ z.2.2.2.2 < Int.ofNat args.size then .ok (.done (none, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2)) else
    let a := Rs.idx args z.2.2.2.2
    if a = "-h" ∨ a = "--help" then .ok (.yield (none, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2 + 1))
    else match (Rs.stripPrefix a (Rs.pChar '-')).filter fun rest => !rest.isEmpty with
      | some letters =>
        match forIn (m := Except String) [0:Rs.loopFuel] ((none, z.2.1, z.2.2.1, z.2.2.2.2, Rs.chars letters) : U4SwitchIn α) fun _ t => u4_switch_step (α := α) args t with
        | .error e => .error e
        | .ok v => match v.1 with
          | some r => .ok (.done (some r, v.2.1, v.2.2.1, z.2.2.2.1, v.2.2.2.1))
          | none => .ok (.yield (none, v.2.1, v.2.2.1, z.2.2.2.1, v.2.2.2.1 + 1))
      | none =>
        if Rs.startsWith a (Rs.pChar '+') = true then .ok (.yield (none, z.2.1, z.2.2.1, z.2.2.2.1.push a, z.2.2.2.2 + 1))
        else if z.2.1.crs.isNone = true ∧ z.2.2.2.1.isEmpty = true then .ok (.yield (none, { z.2.1 with crs := some a }, z.2.2.1, z.2.2.2.1, z.2.2.2.2 + 1))
        else .error ("unexpected argument " ++ a)

private def u4_reading_out : Except String (U4ReadingOut α) → Except String (Options α × Option (Option α × Array String))
  | .error e => .error e
  | .ok v => match v.1 with
    | some r => .ok (r, none)
    | none => .ok (v.2.1, some (v.2.2.1, v.2.2.2.1))

private theorem u4_reading_run (args : Array String) (size : ∀ a ∈ args, a.toList.length < 1000000) : ∀ (L : List ℕ) (i n : ℕ) (o : Options α) (s : Option α) (plus : Array String), args.size < i + L.length → args.size ≤ i + n →
    u4_reading_out (forIn (m := Except String) L ((none, o, s, plus, (i : Int)) : U4ReadingOut α) fun _ z => u4_reading_step (α := α) args z) = u4_reading (α := α) n (args.toList.drop i) o s plus := by
  intro L
  induction L with
  | nil =>
    intro i n o s plus h k
    have : args.toList.drop i = [] := by apply List.drop_eq_nil_of_le; simp at h ⊢; omega
    rw [this]; cases n <;> rfl
  | cons z L ih =>
    intro i n o s plus h k
    rw [List.forIn_cons]
    simp only [List.length_cons] at h
    by_cases q : i < args.size
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨a, ha, hd, hm⟩ : ∃ a, Rs.idx args (i : Int) = a ∧ args.toList.drop i = a :: args.toList.drop (i + 1) ∧ a ∈ args :=
        ⟨args[i], by simp [Rs.idx, q], by rw [List.drop_eq_getElem_cons (by simpa using q)]; simp, Array.getElem_mem q⟩
      have lt : ¬ ¬ (i : Int) < Int.ofNat args.size := by simp; exact q
      rw [hd]
      unfold u4_reading_step u4_reading
      simp only [ha, ite_eq_right lt]
      by_cases c1 : a = "-h" ∨ a = "--help"
      · simp only [c1, ite_true]; exact ih (i + 1) n _ _ _ (by omega) (by omega)
      simp only [c1, ite_false]
      cases g : (Rs.stripPrefix a (Rs.pChar '-')).filter fun rest => !rest.isEmpty with
      | none =>
        simp only
        by_cases c2 : Rs.startsWith a (Rs.pChar '+') = true
        · simp only [c2, ite_true]; exact ih (i + 1) n _ _ _ (by omega) (by omega)
        simp only [c2, ite_false]
        by_cases c3 : o.crs.isNone = true ∧ plus.isEmpty = true
        · simp only [c3, and_self, ite_true]; exact ih (i + 1) n _ _ _ (by omega) (by omega)
        simp only [c3, ite_false]; exact rfl
      | some letters =>
        simp only
        have short : letters.toList.length ≤ a.toList.length := by
          obtain ⟨g, _⟩ := Option.filter_eq_some_iff.mp g
          unfold Rs.stripPrefix at g
          obtain ⟨n, _, e⟩ := Option.map_eq_some_iff.mp g
          rw [← e]; simp
        have len : (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step).length = 1000000 := by simp [Std.Legacy.Range.size, Rs.loopFuel]
        have run := u4_switch_run (α := α) args (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) i letters.toList o s (by have := size a hm; rw [len]; omega)
        rw [Std.Legacy.Range.forIn_eq_forIn_range']
        cases w : u4_switch (α := α) letters.toList (args.toList.drop (i + 1)) o s with
        | next rest o' s' =>
          rw [w] at run
          obtain ⟨i', j', more, hr, r⟩ := run
          rw [show Rs.chars letters = letters.toList.toArray from rfl, r]
          simp only
          rw [hr]
          exact ih (i' + 1) n _ _ _ (by omega) (by omega)
        | stop o' =>
          rw [w] at run
          obtain ⟨s', i', j', r⟩ := run
          rw [show Rs.chars letters = letters.toList.toArray from rfl, r]; rfl
        | fail m =>
          rw [w] at run
          have r : _ = _ := run
          rw [show Rs.chars letters = letters.toList.toArray from rfl, r]; rfl
    · have : args.toList.drop i = [] := by apply List.drop_eq_nil_of_le; simp at q ⊢; omega
      have lt : ¬ (i : Int) < Int.ofNat args.size := by simp at q ⊢; exact q
      rw [this]
      unfold u4_reading_step
      simp only [ite_eq_left lt]
      cases n <;> rfl

private theorem u4_same_reading {ε σ : Type} (R : Std.Legacy.Range) (s : σ) (F G : ℕ → σ → Except ε (ForInStep σ)) (h : ∀ a s, F a s = G a s) :
    forIn (m := Except ε) R s F = forIn (m := Except ε) R s G := by
  rw [show F = G from funext fun a => funext fun s => h a s]

/-- The arguments of proj, read in order; fewer than a million arguments of fewer than a million letters. The model stops there, the program does not.
A list asked for with `l` ends the reading: the parameters and the scale read before it are left out. -/
theorem u4_proj_options_parse (args : Array String) (d : Gen.bin.dms.Direction) (count : args.size < 1000000) (size : ∀ a ∈ args, a.toList.length < 1000000) :
    Options.parse (α := α) args d = match u4_reading (α := α) args.size args.toList (u4_no_options d) none #[] with
      | .error m => .error m
      | .ok (o, none) => .ok o
      | .ok (o, some (scale, plus)) => .ok (u4_settled o scale plus) := by
  have len : (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step).length = 1000000 := by simp [Std.Legacy.Range.size, Rs.loopFuel]
  have run := u4_reading_run (α := α) args size (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) 0 args.size (u4_no_options d) none #[] (by rw [len]; omega) (by omega)
  rw [List.drop_zero] at run
  rw [← run, ← Std.Legacy.Range.forIn_eq_forIn_range']
  unfold Options.parse
  simp only [bind, pure, Except.bind, Except.pure]
  generalize hr : forIn (m := Except String) [0:Rs.loopFuel] ((none, _, none, #[], 0) : U4ReadingOut α) _ = r
  have same : r = forIn (m := Except String) [0:Rs.loopFuel] ((none, u4_no_options d, none, #[], ((0 : ℕ) : Int)) : U4ReadingOut α) fun _ s => u4_reading_step (α := α) args s := by
    refine hr.symm.trans (u4_same_reading _ _ _ _ ?_)
    intro _ s
    unfold u4_reading_step
    split
    · rfl
    · simp only
      split
      · rfl
      · split
        · next letters hl =>
          rw [hl]
          generalize hq : forIn (m := Except String) [0:Rs.loopFuel] ((none, s.2.1, s.2.2.1, s.2.2.2.2, Rs.chars letters) : U4SwitchIn α) _ = q
          have same : q = forIn (m := Except String) [0:Rs.loopFuel] ((none, s.2.1, s.2.2.1, s.2.2.2.2, Rs.chars letters) : U4SwitchIn α) fun _ t => u4_switch_step (α := α) args t := by
            refine hq.symm.trans (u4_same_reading _ _ _ _ ?_)
            intro _ t
            unfold u4_switch_step
            cases Rs.getO t.2.2.2.2 0 with
            | none => rfl
            | some c =>
              simp only
              generalize Rs.slice t.2.2.2.2 1 (Int.ofNat t.2.2.2.2.size) = l
              by_cases c1 : c = 'E'
              · subst c1; rfl
              by_cases c2 : c = 'I'
              · subst c2; rfl
              by_cases c3 : c = 'S'
              · subst c3; rfl
              by_cases c4 : c = 'v'
              · subst c4
                by_cases m : t.2.1.monitor = .Off
                · simp only [m, ite_true]; rfl
                · simp only [m, ite_false]; rfl
              by_cases c5 : c = 'V'
              · subst c5; rfl
              by_cases c6 : c = 'b'
              · subst c6; rfl
              by_cases c7 : c = 'i'
              · subst c7; rfl
              by_cases c8 : c = 'o'
              · subst c8; rfl
              by_cases c9 : c = 'r'
              · subst c9; rfl
              by_cases d1 : c = 's'
              · subst d1; rfl
              by_cases d2 : c = 'l'
              · subst d2; rfl
              by_cases d3 : c = 'e'
              · subst d3; cases Rs.getO args (t.2.2.2.1 + 1) <;> rfl
              by_cases d4 : c = 'm'
              · subst d4
                cases Rs.getO args (t.2.2.2.1 + 1) with
                | none => rfl
                | some v => simp only [Rs.okOr]; cases scale_argument (α := α) v <;> rfl
              by_cases d5 : c = 'd'
              · subst d5
                cases Rs.getO args (t.2.2.2.1 + 1) with
                | none => rfl
                | some v =>
                  simp only [Rs.okOr]
                  by_cases f : (Gen.bin.dms.format_number (α := α) ("%." ++ toString (atoi (α := α) v) ++ "f") 0.0).isNone = true
                  · simp only [f, ite_true]; rfl
                  · simp only [f, ite_false]; rfl
              by_cases d6 : c = 'f'
              · subst d6
                cases Rs.getO args (t.2.2.2.1 + 1) with
                | none => rfl
                | some v =>
                  simp only [Rs.okOr]
                  by_cases f : (Gen.bin.dms.format_number (α := α) v 0.0).isNone = true
                  · simp only [f, ite_true]; rfl
                  · simp only [f, ite_false]; rfl
              by_cases d7 : c = 't'
              · subst d7
                cases Rs.getO l 0 with
                | none => rfl
                | some v =>
                  simp only [Rs.okOr]
                  by_cases f : Rs.cp v > 255
                  · simp only [f, ite_true]; rfl
                  · simp only [f, ite_false]; rfl
              by_cases d8 : c = 'w'
              · subst d8; cases (Rs.getO l 0).bind fun d => Rs.toDigit d 10 <;> rfl
              by_cases d9 : c = 'W'
              · subst d9; cases (Rs.getO l 0).bind fun d => Rs.toDigit d 10 <;> rfl
              rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7, ite_eq_right c8, ite_eq_right c9, ite_eq_right d1, ite_eq_right d2,
                ite_eq_right d3, ite_eq_right d4, ite_eq_right d5, ite_eq_right d6, ite_eq_right d7, ite_eq_right (not_or.mpr ⟨d8, d9⟩)]
              split
              · exact absurd rfl c1
              · exact absurd rfl c2
              · exact absurd rfl c3
              · exact absurd rfl c4
              · split
                · exact absurd rfl c4
                · exact absurd rfl c5
                · exact absurd rfl c6
                · exact absurd rfl c7
                · exact absurd rfl c8
                · exact absurd rfl c9
                · exact absurd rfl d1
                · exact absurd rfl d2
                · exact absurd rfl d3
                · exact absurd rfl d4
                · exact absurd rfl d5
                · exact absurd rfl d6
                · exact absurd rfl d7
                · exact absurd rfl d8
                · exact absurd rfl d9
                · rfl
          simp only
          rw [← same]
          rcases q with e | ⟨w, v⟩
          · rfl
          · cases w <;> rfl
        · next hl =>
          cases g : (Rs.stripPrefix (Rs.idx args s.2.2.2.2) (Rs.pChar '-')).filter fun rest => !rest.isEmpty with
          | some letters => exact absurd g (hl letters)
          | none =>
            simp only
            split
            · rfl
            · split <;> rfl
  rw [← same]
  rcases r with e | ⟨w, v⟩
  · rfl
  · cases w with
    | some r => rfl
    | none =>
      simp only [u4_reading_out, u4_settled]
      cases v.2.1 with
      | none => rfl
      | some f => simp only; split <;> rfl

end ProjModel
