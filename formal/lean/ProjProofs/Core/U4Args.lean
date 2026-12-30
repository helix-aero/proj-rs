import ProjProofs.Reals
import ProjModel.Gen.bin.geod_cli

/-! # The arguments of geod -/

namespace ProjModel

open Gen.bin.geod_cli

variable {α : Type} [Num α]

/-- What the letters of one switch do: go on with the arguments left, stop the reading, or fail with a message. -/
inductive U4Letters where
  | next (rest : List String) (o : Options)
  | stop (o : Options)
  | fail (message : String) (o : Options)

/-- The letters of one switch, read one by one. `t` takes the next byte, `W` and `w` the next digit, `f` and `F` the next argument, `l` the rest of the letters. -/
def u4_letters : List Int → List String → Options → U4Letters
  | [], rest, o => .next rest o
  | c :: l, rest, o =>
    if c = 97 then u4_letters l rest { o with full := true }
    else if c = 73 then u4_letters l rest { o with inverse := true }
    else if c = 112 then u4_letters l rest { o with pos_azi := true }
    else if c = 108 then .stop { o with list := some (Rs.fromUtf8Lossy l.toArray) }
    else if c = 116 then match l with
      | [] => .fail "missing -t col. 1 tag" o
      | t :: l => u4_letters l rest { o with tag := some t }
    else if c = 87 ∨ c = 119 then match l with
      | [] => .fail "-W argument missing or non-digit" o
      | d :: l => if Rs.isDigit d = true then u4_letters l rest { o with dms := Gen.dms.DmsFormat.set (α := α) o.dms (d - 48) (if c = 87 then .Fixed else .Trimmed) } else .fail "-W argument missing or non-digit" o
    else if c = 102 ∨ c = 70 then match rest with
      | [] => .fail ("missing argument for -" ++ String.singleton (Char.ofNat c.toNat)) o
      | v :: rest => u4_letters l rest (if c = 102 then { o with oform := some v } else { o with osform := some v })
    else .fail ("invalid option: -" ++ String.singleton (Char.ofNat c.toNat)) o

/-- The arguments read one after the other, `n` at most: a switch, a parameter that starts with `+` (50 at most, kept without the sign), or a file. A `-` alone is a file. -/
def u4_words : ℕ → List String → Options → Array String → Array String → Except (String × Options × Array String × Array String) (Options × Array String × Array String)
  | n + 1, a :: rest, o, pargs, files =>
    if (Rs.bytes a).toList.head? = some 45 then
      let files := if (Rs.bytes a).size = 1 then files.push "-" else files
      match u4_letters (α := α) (Rs.bytes a).toList.tail rest o with
      | .next rest o => u4_words n rest o pargs files
      | .stop o => .ok (o, pargs, files)
      | .fail m o => .error (m, o, pargs, files)
    else if (Rs.bytes a).toList.head? = some 43 then
      if 50 ≤ pargs.size then .error ("overflowed + argument table", o, pargs, files) else u4_words n rest o (pargs.push (Rs.sliceStr a 1 (Rs.slen a))) files
    else u4_words n rest o pargs (files.push a)
  | _, _, o, pargs, files => .ok (o, pargs, files)

private abbrev U4Fail := String × Options × Array String × Array String
private abbrev U4In := Option (Options × Array String × Array String) × Options × Int × Int

private def u4_letter_step (args pargs files : Array String) (arg : Array Int) (s : U4In) : Except U4Fail (ForInStep U4In) :=
  if ¬ s.2.2.2 < Int.ofNat arg.size then .ok (.done (none, s.2.1, s.2.2.1, s.2.2.2)) else
    let c := Rs.idx arg s.2.2.2
    if c = 97 then .ok (.yield (none, { s.2.1 with full := true }, s.2.2.1, s.2.2.2 + 1))
    else if c = 73 then .ok (.yield (none, { s.2.1 with inverse := true }, s.2.2.1, s.2.2.2 + 1))
    else if c = 112 then .ok (.yield (none, { s.2.1 with pos_azi := true }, s.2.2.1, s.2.2.2 + 1))
    else if c = 108 then
      let o := { s.2.1 with list := some (Rs.fromUtf8Lossy (Rs.slice arg (s.2.2.2 + 1) (Int.ofNat arg.size))) }
      .ok (.done (some (o, pargs, files), o, s.2.2.1, s.2.2.2))
    else if c = 116 then match Rs.getO arg (s.2.2.2 + 1) with
      | none => .error ("missing -t col. 1 tag", s.2.1, pargs, files)
      | some t => .ok (.yield (none, { s.2.1 with tag := some t }, s.2.2.1, s.2.2.2 + 1 + 1))
    else if c = 87 ∨ c = 119 then match (Rs.getO arg (s.2.2.2 + 1)).filter fun x => Rs.isDigit x with
      | none => .error ("-W argument missing or non-digit", s.2.1, pargs, files)
      | some d => .ok (.yield (none, { s.2.1 with dms := Gen.dms.DmsFormat.set (α := α) s.2.1.dms (d - 48) (if c = 87 then .Fixed else .Trimmed) }, s.2.2.1, s.2.2.2 + 1 + 1))
    else if c = 102 ∨ c = 70 then match Rs.getO args (s.2.2.1 + 1) with
      | none => .error ("missing argument for -" ++ String.singleton (Char.ofNat c.toNat), s.2.1, pargs, files)
      | some v => .ok (.yield (none, (if c = 102 then { s.2.1 with oform := some v } else { s.2.1 with osform := some v }), s.2.2.1 + 1, s.2.2.2 + 1))
    else .error ("invalid option: -" ++ String.singleton (Char.ofNat c.toNat), s.2.1, pargs, files)

private def U4Agree (args pargs files : Array String) (i0 : ℕ) (r : Except U4Fail U4In) : U4Letters → Prop
  | .next rest o => ∃ (i j : ℕ), i0 ≤ i ∧ rest = args.toList.drop (i + 1) ∧ r = .ok (none, o, (i : Int), (j : Int))
  | .stop o => ∃ (i j : ℕ), r = .ok (some (o, pargs, files), o, (i : Int), (j : Int))
  | .fail m o => r = .error (m, o, pargs, files)

private theorem u4_agree_mono (args pargs files : Array String) (i0 : ℕ) (r : Except U4Fail U4In) (x : U4Letters) (h : U4Agree args pargs files (i0 + 1) r x) : U4Agree args pargs files i0 r x := by
  cases x with
  | next rest o => obtain ⟨i, j, a, b⟩ := h; exact ⟨i, j, by omega, b⟩
  | stop o => exact h
  | fail m o => exact h

private theorem u4_letters_run (args pargs files : Array String) (arg : Array Int) : ∀ (L : List ℕ) (i j : ℕ) (o : Options), arg.size < j + L.length →
    U4Agree args pargs files i (forIn (m := Except U4Fail) L (none, o, (i : Int), (j : Int)) fun _ s => u4_letter_step (α := α) args pargs files arg s) (u4_letters (α := α) (arg.toList.drop j) (args.toList.drop (i + 1)) o) := by
  intro L
  induction L with
  | nil =>
    intro i j o h
    have : arg.toList.drop j = [] := by apply List.drop_eq_nil_of_le; simp at h ⊢; omega
    rw [this]; exact ⟨i, j, le_refl i, rfl, rfl⟩
  | cons a L ih =>
    intro i j o h
    rw [List.forIn_cons]
    simp only [List.length_cons] at h
    by_cases q : j < arg.size
    · obtain ⟨c, hc, hd⟩ : ∃ c, Rs.idx arg (j : Int) = c ∧ arg.toList.drop j = c :: arg.toList.drop (j + 1) :=
        ⟨arg[j], by simp [Rs.idx, q], by rw [List.drop_eq_getElem_cons (by simpa using q)]; simp⟩
      have lt : ¬ ¬ (j : Int) < Int.ofNat arg.size := by simp; exact q
      have next : Rs.getO arg ((j : Int) + 1) = (arg.toList.drop (j + 1)).head? := by
        rw [List.head?_drop]; simp [Rs.getO]
      have nextArg : Rs.getO args ((i : Int) + 1) = (args.toList.drop (i + 1)).head? := by
        rw [List.head?_drop]; simp [Rs.getO]
      have tail : ∀ t l, arg.toList.drop (j + 1) = t :: l → l = arg.toList.drop (j + 1 + 1) := by
        intro t l e; rw [← List.tail_drop, e]; rfl
      have tailArg : ∀ t l, args.toList.drop (i + 1) = t :: l → l = args.toList.drop (i + 1 + 1) := by
        intro t l e; rw [← List.tail_drop, e]; rfl
      rw [hd]
      unfold u4_letter_step u4_letters
      simp only [hc, next, nextArg, ite_eq_right lt]
      by_cases c1 : c = 97
      · simp only [c1, ite_true]; exact ih i (j + 1) _ (by omega)
      simp only [c1, ite_false]
      by_cases c2 : c = 73
      · simp only [c2, ite_true]; exact ih i (j + 1) _ (by omega)
      simp only [c2, ite_false]
      by_cases c3 : c = 112
      · simp only [c3, ite_true]; exact ih i (j + 1) _ (by omega)
      simp only [c3, ite_false]
      by_cases c4 : c = 108
      · simp only [c4, ite_true]
        have e : Rs.slice arg ((j : Int) + 1) (Int.ofNat arg.size) = (arg.toList.drop (j + 1)).toArray := by
          apply Array.toList_inj.mp
          have : ((j : Int) + 1).toNat = j + 1 := by omega
          simp [Rs.slice, this]
        rw [e]; exact ⟨i, j, rfl⟩
      simp only [c4, ite_false]
      by_cases c5 : c = 116
      · simp only [c5, ite_true]
        cases k : arg.toList.drop (j + 1) with
        | nil => exact rfl
        | cons t l => rw [tail t l k]; exact ih i (j + 1 + 1) _ (by omega)
      simp only [c5, ite_false]
      by_cases c6 : c = 87 ∨ c = 119
      · simp only [c6, ite_true]
        cases k : arg.toList.drop (j + 1) with
        | nil => exact rfl
        | cons t l =>
          simp only [List.head?_cons, Option.filter]
          by_cases d : Rs.isDigit t = true
          · simp only [d, ite_true]; rw [tail t l k]; exact ih i (j + 1 + 1) _ (by omega)
          · simp only [d]; exact rfl
      simp only [c6, ite_false]
      by_cases c7 : c = 102 ∨ c = 70
      · simp only [c7, ite_true]
        cases k : args.toList.drop (i + 1) with
        | nil => exact rfl
        | cons t l => rw [tailArg t l k]; exact u4_agree_mono args pargs files i _ _ (ih (i + 1) (j + 1) _ (by omega))
      simp only [c7, ite_false]
      exact rfl
    · have : arg.toList.drop j = [] := by apply List.drop_eq_nil_of_le; simp at q ⊢; omega
      have lt : ¬ (j : Int) < Int.ofNat arg.size := by simp at q ⊢; exact q
      rw [this]
      unfold u4_letter_step u4_letters
      simp only [ite_eq_left lt]
      exact ⟨i, j, le_refl i, rfl, rfl⟩

private abbrev U4Out := Option (Options × Array String × Array String) × Options × Array String × Array String × Int

private def u4_word_step (args : Array String) (s : U4Out) : Except U4Fail (ForInStep U4Out) :=
  if ¬ s.2.2.2.2 < Int.ofNat args.size then .ok (.done (none, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2)) else
    let a := Rs.idx args s.2.2.2.2
    if Rs.getO (Rs.bytes a) 0 = some 45 then
      let files := if Int.ofNat (Rs.bytes a).size = 1 then s.2.2.2.1.push "-" else s.2.2.2.1
      match forIn (m := Except U4Fail) [0:Rs.loopFuel] (none, s.2.1, s.2.2.2.2, 1) fun _ t => u4_letter_step (α := α) args s.2.2.1 files (Rs.bytes a) t with
      | .error e => .error e
      | .ok v => match v.1 with
        | some r => .ok (.done (some r, v.2.1, s.2.2.1, files, v.2.2.1))
        | none => .ok (.yield (none, v.2.1, s.2.2.1, files, v.2.2.1 + 1))
    else if Rs.getO (Rs.bytes a) 0 = some 43 then
      if Int.ofNat s.2.2.1.size ≥ 50 then .error ("overflowed + argument table", s.2.1, s.2.2.1, s.2.2.2.1)
      else .ok (.yield (none, s.2.1, s.2.2.1.push (Rs.sliceStr a 1 (Rs.slen a)), s.2.2.2.1, s.2.2.2.2 + 1))
    else .ok (.yield (none, s.2.1, s.2.2.1, s.2.2.2.1.push a, s.2.2.2.2 + 1))

private def u4_out : Except U4Fail U4Out → Except U4Fail (Options × Array String × Array String)
  | .error e => .error e
  | .ok v => match v.1 with
    | some r => .ok r
    | none => .ok (v.2.1, v.2.2.1, v.2.2.2.1)

private theorem u4_words_run (args : Array String) (size : ∀ a ∈ args, (Rs.bytes a).size ≤ 1000000) : ∀ (L : List ℕ) (i n : ℕ) (o : Options) (pargs files : Array String), args.size < i + L.length → args.size ≤ i + n →
    u4_out (forIn (m := Except U4Fail) L (none, o, pargs, files, (i : Int)) fun _ s => u4_word_step (α := α) args s) = u4_words (α := α) n (args.toList.drop i) o pargs files := by
  intro L
  induction L with
  | nil =>
    intro i n o pargs files h k
    have : args.toList.drop i = [] := by apply List.drop_eq_nil_of_le; simp at h ⊢; omega
    rw [this]; cases n <;> rfl
  | cons z L ih =>
    intro i n o pargs files h k
    rw [List.forIn_cons]
    simp only [List.length_cons] at h
    by_cases q : i < args.size
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨a, ha, hd, hm⟩ : ∃ a, Rs.idx args (i : Int) = a ∧ args.toList.drop i = a :: args.toList.drop (i + 1) ∧ a ∈ args :=
        ⟨args[i], by simp [Rs.idx, q], by rw [List.drop_eq_getElem_cons (by simpa using q)]; simp, Array.getElem_mem q⟩
      have lt : ¬ ¬ (i : Int) < Int.ofNat args.size := by simp; exact q
      have first : Rs.getO (Rs.bytes a) 0 = (Rs.bytes a).toList.head? := by simp [Rs.getO, List.head?_eq_getElem?]
      have one : (Int.ofNat (Rs.bytes a).size = 1) ↔ (Rs.bytes a).size = 1 := by simp
      have fifty : (Int.ofNat pargs.size ≥ 50) ↔ 50 ≤ pargs.size := by simp
      rw [hd]
      unfold u4_word_step u4_words
      simp only [ha, first, one, fifty, ite_eq_right lt]
      by_cases c1 : (Rs.bytes a).toList.head? = some 45
      · simp only [c1, ite_true]
        generalize (if (Rs.bytes a).size = 1 then files.push "-" else files) = files
        have len : (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step).length = 1000000 := by simp [Std.Legacy.Range.size, Rs.loopFuel]
        have run := u4_letters_run (α := α) args pargs files (Rs.bytes a) (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) i 1 o (by have := size a hm; rw [len]; omega)
        rw [List.drop_one] at run
        rw [Std.Legacy.Range.forIn_eq_forIn_range']
        cases w : u4_letters (α := α) (Rs.bytes a).toList.tail (args.toList.drop (i + 1)) o with
        | next rest o' =>
          rw [w] at run
          obtain ⟨i', j', more, hr, r⟩ := run
          simp only [Nat.cast_one] at r
          rw [r]
          simp only
          rw [hr]
          exact ih (i' + 1) n _ _ _ (by omega) (by omega)
        | stop o' =>
          rw [w] at run
          obtain ⟨i', j', r⟩ := run
          simp only [Nat.cast_one] at r
          rw [r]; rfl
        | fail m o' =>
          rw [w] at run
          have r : _ = _ := run
          simp only [Nat.cast_one] at r
          rw [r]; rfl
      simp only [c1, ite_false]
      by_cases c2 : (Rs.bytes a).toList.head? = some 43
      · simp only [c2, ite_true]
        by_cases c3 : 50 ≤ pargs.size
        · simp only [c3, ite_true]; rfl
        · simp only [c3, ite_false]; exact ih (i + 1) n _ _ _ (by omega) (by omega)
      simp only [c2, ite_false]
      exact ih (i + 1) n _ _ _ (by omega) (by omega)
    · have : args.toList.drop i = [] := by apply List.drop_eq_nil_of_le; simp at q ⊢; omega
      have lt : ¬ (i : Int) < Int.ofNat args.size := by simp at q ⊢; exact q
      rw [this]
      unfold u4_word_step
      simp only [ite_eq_left lt]
      cases n <;> rfl

private theorem u4_same_loop {ε σ : Type} (R : Std.Legacy.Range) (s : σ) (F G : ℕ → σ → Except ε (ForInStep σ)) (h : ∀ a s, F a s = G a s) :
    forIn (m := Except ε) R s F = forIn (m := Except ε) R s G := by
  rw [show F = G from funext fun a => funext fun s => h a s]

/-- The arguments of geod, read in order; at most a million arguments of at most a million bytes. The model stops there, the program does not. -/
theorem u4_geod_parse_args (args : Array String) (o : Options) (pargs files : Array String) (count : args.size < 1000000) (size : ∀ a ∈ args, (Rs.bytes a).size ≤ 1000000) :
    parse_args (α := α) args o pargs files = u4_words (α := α) args.size args.toList o pargs files := by
  have len : (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step).length = 1000000 := by simp [Std.Legacy.Range.size, Rs.loopFuel]
  have run := u4_words_run (α := α) args size (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) 0 args.size o pargs files (by rw [len]; omega) (by omega)
  rw [List.drop_zero] at run
  rw [← run, ← Std.Legacy.Range.forIn_eq_forIn_range']
  unfold parse_args
  simp only [bind, pure, Except.bind, Except.pure]
  generalize hr : forIn (m := Except U4Fail) [0:Rs.loopFuel] ((none, o, pargs, files, 0) : U4Out) _ = r
  have same : r = forIn (m := Except U4Fail) [0:Rs.loopFuel] ((none, o, pargs, files, ((0 : ℕ) : Int)) : U4Out) fun _ s => u4_word_step (α := α) args s := by
    refine hr.symm.trans (u4_same_loop _ _ _ _ ?_)
    intro _ s
    unfold u4_word_step
    split
    · rfl
    · simp only
      split
      · split
        · generalize hq : forIn (m := Except U4Fail) [0:Rs.loopFuel] ((none, s.2.1, s.2.2.2.2, 1) : U4In) _ = q
          have same : q = forIn (m := Except U4Fail) [0:Rs.loopFuel] ((none, s.2.1, s.2.2.2.2, 1) : U4In) fun _ t => u4_letter_step (α := α) args s.2.2.1 (s.2.2.2.1.push "-") (Rs.bytes (Rs.idx args s.2.2.2.2)) t := by
            refine hq.symm.trans (u4_same_loop _ _ _ _ ?_)
            intro _ t
            unfold u4_letter_step
            split
            · rfl
            · simp only
              generalize Rs.idx (Rs.bytes (Rs.idx args s.2.2.2.2)) t.2.2.2 = c
              by_cases c1 : c = 97
              · subst c1; rfl
              by_cases c2 : c = 73
              · subst c2; rfl
              by_cases c3 : c = 112
              · subst c3; rfl
              by_cases c4 : c = 108
              · subst c4; rfl
              by_cases c5 : c = 116
              · subst c5; cases Rs.getO (Rs.bytes (Rs.idx args s.2.2.2.2)) (t.2.2.2 + 1) <;> rfl
              rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5]
              split
              · exact absurd rfl c1
              · exact absurd rfl c2
              · exact absurd rfl c3
              · exact absurd rfl c4
              · exact absurd rfl c5
              · by_cases c6 : c = 87 ∨ c = 119
                · simp only [c6, ite_true]
                  cases (Rs.getO (Rs.bytes (Rs.idx args s.2.2.2.2)) (t.2.2.2 + 1)).filter fun x => Rs.isDigit x <;> rfl
                · simp only [c6, ite_false]
                  by_cases c7 : c = 102 ∨ c = 70
                  · simp only [c7, ite_true]
                    cases Rs.getO args (t.2.2.1 + 1) with
                    | none => rfl
                    | some v => by_cases c8 : c = 102 <;> simp only [Rs.okOr, Except.mapError, c8, ite_true, ite_false]
                  · simp only [c7, ite_false]; rfl
          rw [← same]
          rcases q with e | ⟨w, v⟩
          · rfl
          · cases w <;> rfl
        · generalize hq : forIn (m := Except U4Fail) [0:Rs.loopFuel] ((none, s.2.1, s.2.2.2.2, 1) : U4In) _ = q
          have same : q = forIn (m := Except U4Fail) [0:Rs.loopFuel] ((none, s.2.1, s.2.2.2.2, 1) : U4In) fun _ t => u4_letter_step (α := α) args s.2.2.1 (s.2.2.2.1) (Rs.bytes (Rs.idx args s.2.2.2.2)) t := by
            refine hq.symm.trans (u4_same_loop _ _ _ _ ?_)
            intro _ t
            unfold u4_letter_step
            split
            · rfl
            · simp only
              generalize Rs.idx (Rs.bytes (Rs.idx args s.2.2.2.2)) t.2.2.2 = c
              by_cases c1 : c = 97
              · subst c1; rfl
              by_cases c2 : c = 73
              · subst c2; rfl
              by_cases c3 : c = 112
              · subst c3; rfl
              by_cases c4 : c = 108
              · subst c4; rfl
              by_cases c5 : c = 116
              · subst c5; cases Rs.getO (Rs.bytes (Rs.idx args s.2.2.2.2)) (t.2.2.2 + 1) <;> rfl
              rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5]
              split
              · exact absurd rfl c1
              · exact absurd rfl c2
              · exact absurd rfl c3
              · exact absurd rfl c4
              · exact absurd rfl c5
              · by_cases c6 : c = 87 ∨ c = 119
                · simp only [c6, ite_true]
                  cases (Rs.getO (Rs.bytes (Rs.idx args s.2.2.2.2)) (t.2.2.2 + 1)).filter fun x => Rs.isDigit x <;> rfl
                · simp only [c6, ite_false]
                  by_cases c7 : c = 102 ∨ c = 70
                  · simp only [c7, ite_true]
                    cases Rs.getO args (t.2.2.1 + 1) with
                    | none => rfl
                    | some v => by_cases c8 : c = 102 <;> simp only [Rs.okOr, Except.mapError, c8, ite_true, ite_false]
                  · simp only [c7, ite_false]; rfl
          rw [← same]
          rcases q with e | ⟨w, v⟩
          · rfl
          · cases w <;> rfl
      · split
        · split
          · next k => exact (ite_eq_left (show Int.ofNat s.2.2.1.size ≥ 50 from k)).symm
          · next k => exact (ite_eq_right (show ¬ Int.ofNat s.2.2.1.size ≥ 50 from k)).symm
        · rfl
  rw [← same]
  rcases r with e | ⟨w, v⟩
  · rfl
  · cases w <;> rfl

end ProjModel
