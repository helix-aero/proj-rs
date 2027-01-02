import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: a line of input -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Lines

open Gen.bin.cs2cs LotC

variable {α : Type} [Num α]

/-- How many bytes a word of an angle takes, of `n` at most: printable ASCII bytes, and the two bytes of the sign of degree in UTF-8. A sign of degree that starts on the last place is taken whole. -/
def u1_token : List Int → ℕ → ℕ
  | [], _ => 0
  | [c], n => if n = 0 then 0 else if Rs.isGraphic c = true then 1 else 0
  | c :: d :: r, n => if n = 0 then 0 else if c = 194 ∧ d = 176 then 2 + u1_token r (n - 2) else if Rs.isGraphic c = true then 1 + u1_token (d :: r) (n - 1) else 0

theorem u1_drop_cases (b : Array Int) (i : ℕ) : (b.toList.drop i = [] ∧ ¬ ((i : Int) < Int.ofNat b.size)) ∨
    (∃ c r, b.toList.drop i = c :: r ∧ b.toList.drop (i + 1) = r ∧ (i : Int) < Int.ofNat b.size ∧ Rs.idx b i = c) := by
  by_cases h : i < b.size
  · right
    have h' : i < b.toList.length := by simpa using h
    refine ⟨b[i], b.toList.drop (i + 1), ?_, rfl, by simpa using h, by simp [Rs.idx, Array.getD, h]⟩
    rw [List.drop_eq_getElem_cons h']; simp
  · left
    exact ⟨List.drop_eq_nil_of_le (by simpa using h), by simp; omega⟩

theorem u1_blank_loop (b : Array Int) (F : ℕ → Int → Id (ForInStep Int))
    (hF : ∀ x s, F x s = if ¬ (s < Int.ofNat b.size ∧ Rs.isAsciiWs (Rs.idx b s) = true) then ForInStep.done s else ForInStep.yield (s + 1)) :
    ∀ (fuel : List ℕ) (i : ℕ), (b.toList.drop i).length < fuel.length →
      (forIn fuel (i : Int) F : Id Int) = ((i + ((b.toList.drop i).takeWhile Rs.isAsciiWs).length : ℕ) : Int) := by
  intro fuel
  induction fuel with
  | nil => intro i h; simp at h
  | cons a fuel ih =>
    intro i h
    rw [List.forIn_cons, hF]
    rcases u1_drop_cases b i with ⟨h1, h2⟩ | ⟨c, r, h1, h2, h3, h4⟩
    · rw [ite_eq_left (fun q => h2 q.1), h1]
      show (i : Int) = _
      simp
    · rw [h1, h4]
      by_cases q : Rs.isAsciiWs c = true
      · rw [ite_eq_right (not_not_intro ⟨h3, q⟩)]
        have := ih (i + 1) (by rw [h2]; rw [h1] at h; simpa using h)
        rw [h2] at this
        refine this.trans ?_
        simp only [List.takeWhile_cons, q, ite_true, List.length_cons]
        congr 1; omega
      · rw [ite_eq_left (fun w => q w.2)]
        show (i : Int) = _
        simp [List.takeWhile_cons, q]

theorem u1_token_loop (b : Array Int) (F : ℕ → Int × Int → Id (ForInStep (Int × Int)))
    (hF : ∀ x s, F x s = if ¬ (s.1 < Int.ofNat b.size ∧ s.2 < 63) then ForInStep.done (s.1, s.2) else
      if (Rs.idx b s.1 = 194 ∧ s.1 + 1 < Int.ofNat b.size) ∧ Rs.idx b (s.1 + 1) = 176 then ForInStep.yield (s.1 + 2, s.2 + 2) else
      if Rs.isGraphic (Rs.idx b s.1) = true then ForInStep.yield (s.1 + 1, s.2 + 1) else ForInStep.done (s.1, s.2)) :
    ∀ (fuel : List ℕ) (i n : ℕ), (b.toList.drop i).length < fuel.length →
      (Id.run (forIn fuel ((i : Int), (n : Int)) F)).1 = ((i + u1_token (b.toList.drop i) (63 - n) : ℕ) : Int) := by
  intro fuel
  induction fuel with
  | nil => intro i n h; simp at h
  | cons a fuel ih =>
    intro i n h
    rw [List.forIn_cons, hF]
    dsimp only
    rcases u1_drop_cases b i with ⟨h1, h2⟩ | ⟨c, r, h1, h2, h3, h4⟩
    · rw [ite_eq_left (fun q => h2 q.1), h1]
      show (i : Int) = _
      simp [u1_token]
    · by_cases hn : 63 - n = 0
      · rw [ite_eq_left (fun q => by have := q.2; omega), h1]
        show (i : Int) = _
        cases r <;> simp [u1_token, hn]
      rw [ite_eq_right (not_not_intro ⟨h3, by omega⟩), h4]
      have one : Rs.isGraphic c = true → (Id.run (forIn fuel ((i : Int) + 1, (n : Int) + 1) F)).1 = ((i + (1 + u1_token r (63 - n - 1)) : ℕ) : Int) := by
        intro _
        have := ih (i + 1) (n + 1) (by rw [h2]; rw [h1] at h; simpa using h)
        rw [h2] at this
        refine this.trans ?_
        rw [show 63 - (n + 1) = 63 - n - 1 by omega]; congr 1; omega
      rcases u1_drop_cases b (i + 1) with ⟨k1, k2⟩ | ⟨d, r', k1, k2, k3, k4⟩
      · have e : r = [] := by rw [← h2, k1]
        subst e
        rw [ite_eq_right (fun q => k2 (by have := q.1.2; push_cast; exact this)), h1]
        by_cases g : Rs.isGraphic c = true
        · rw [ite_eq_left g]
          refine (one g).trans ?_
          simp [u1_token, hn, g]
        · rw [ite_eq_right g]
          show (i : Int) = _
          simp [u1_token, hn, g]
      · have e : r = d :: r' := by rw [← h2, k1]
        subst e
        have k3' : (i : Int) + 1 < Int.ofNat b.size := by have := k3; push_cast at this; exact this
        have k4' : Rs.idx b ((i : Int) + 1) = d := by have := k4; push_cast at this; exact this
        rw [h1, k4']
        by_cases g : c = 194 ∧ d = 176
        · rw [ite_eq_left ⟨⟨g.1, k3'⟩, g.2⟩]
          have := ih (i + 2) (n + 2) (by rw [show i + 2 = i + 1 + 1 by omega, k2]; rw [h1] at h; simp at h ⊢; omega)
          rw [show i + 2 = i + 1 + 1 by omega, k2] at this
          refine Eq.trans ?_ (this.trans ?_)
          · congr 3
          · rw [u1_token, ite_eq_right hn, ite_eq_left g, show 63 - (n + 2) = 63 - n - 2 by omega]; congr 1; omega
        · rw [ite_eq_right (fun q => g ⟨q.1.1, q.2⟩), u1_token, ite_eq_right hn, ite_eq_right g]
          by_cases g' : Rs.isGraphic c = true
          · rw [ite_eq_left g', ite_eq_left g']; exact one g'
          · rw [ite_eq_right g', ite_eq_right g']; rfl

/-- An angle read at `start`: the blanks are skipped, the word is the longest run of printable bytes and signs of degree, cut at 63 bytes, or 64 when a sign of degree is the last; the value is the one `parse_dms_token` reads in this word, and the place given back is after what it used, never after the end of the word. For a text under a million bytes. -/
theorem u1_dmstor_degrees (text : String) (start : ℕ) (h : (Rs.bytes text).size < 1000000) (from' : ℕ) (word : String)
    (h1 : from' = start + (((Rs.bytes text).toList.drop start).takeWhile Rs.isAsciiWs).length)
    (h2 : word = Rs.sliceStr text from' ((from' + u1_token ((Rs.bytes text).toList.drop from') 63 : ℕ) : Int)) :
    dmstor_degrees (α := α) text start = ((parse_dms_token (α := α) word).1, from' + min (parse_dms_token (α := α) word).2 (Rs.slen word)) := by
  unfold dmstor_degrees
  dsimp only
  generalize hb : Rs.bytes text = b at h h1 h2 ⊢
  have sz : ∀ i, (b.toList.drop i).length < (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1) 1).length := by intro i; simp [Rs.loopFuel]; omega
  have run : ∀ (F : ℕ → Int → Id (ForInStep Int)) (G : ℕ → Int × Int → Id (ForInStep (Int × Int))),
      (∀ x s, F x s = if ¬ (s < Int.ofNat b.size ∧ Rs.isAsciiWs (Rs.idx b s) = true) then ForInStep.done s else ForInStep.yield (s + 1)) →
      (∀ x s, G x s = if ¬ (s.1 < Int.ofNat b.size ∧ s.2 < 63) then ForInStep.done (s.1, s.2) else
        if (Rs.idx b s.1 = 194 ∧ s.1 + 1 < Int.ofNat b.size) ∧ Rs.idx b (s.1 + 1) = 176 then ForInStep.yield (s.1 + 2, s.2 + 2) else
        if Rs.isGraphic (Rs.idx b s.1) = true then ForInStep.yield (s.1 + 1, s.2 + 1) else ForInStep.done (s.1, s.2)) →
      (Id.run do
        let s ← (forIn [0:Rs.loopFuel] (start : Int) F : Id Int)
        let t ← (forIn [0:Rs.loopFuel] (s, (0 : Int)) G : Id (Int × Int))
        pure ((parse_dms_token (α := α) (Rs.sliceStr text s t.1)).1, s + Rs.imin (parse_dms_token (α := α) (Rs.sliceStr text s t.1)).2 (Rs.slen (Rs.sliceStr text s t.1)))) =
      ((parse_dms_token (α := α) word).1, from' + min (parse_dms_token (α := α) word).2 (Rs.slen word)) := by
    intro F G hF hG
    have r := u1_blank_loop b F hF _ start (sz start)
    rw [← h1] at r
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    dsimp only [bind]
    refine (congrArg (fun s : Int => Id.run ((forIn [0:Rs.loopFuel] (s, (0 : Int)) G : Id (Int × Int)) >>= fun t => pure ((parse_dms_token (α := α) (Rs.sliceStr text s t.1)).1, s + Rs.imin (parse_dms_token (α := α) (Rs.sliceStr text s t.1)).2 (Rs.slen (Rs.sliceStr text s t.1))))) r).trans ?_
    have t := u1_token_loop b G hG _ from' 0 (sz _)
    dsimp only [bind]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    dsimp only [id_run] at t ⊢
    rw [show ((0 : ℕ) : Int) = 0 from rfl, Nat.sub_zero] at t
    rw [h2, ← t]
    rfl
  exact run _ _ (fun _ _ => rfl) (fun _ _ => rfl)

/-- Bytes sent to an output: a closed one takes nothing. -/
def u1_put (out : Gen.outside.Sink) (text : String) : Gen.outside.Sink := if out.open' = true then { out with bytes := out.bytes ++ Rs.bytes (text ++ "\n") } else out

theorem u1_put_eq (out : Gen.outside.Sink) (text : String) :
    (match out.write_all (α := α) (Rs.bytes (text ++ "\n")) with | .ok s => s | .error _ => out) = u1_put out text := by
  unfold Gen.outside.Sink.write_all u1_put
  obtain ⟨b, o⟩ := out
  cases o <;> rfl

/-- The line without the mark U+FEFF that a first line may start with. -/
def u1_logical (line : String) (slot : LineSlot) : String :=
  match slot with
  | .First => (Rs.stripPrefix line (Rs.pChar '\ufeff')).getD line
  | .Later => line

/-- The warning about a point without its epoch: one line, about the source when both CRS move. -/
def u1_warned (job : Job α) (had_time : Bool) (err : Gen.outside.Sink) : Gen.outside.Sink :=
  if had_time = true then err
  else if job.src_dynamic = true then err.print (α := α) "Input coordinates lack a coordinate epoch, whereas the source CRS is dynamic. Results might be inaccurate.\n"
  else if job.dst_dynamic = true then err.print (α := α) "Input coordinates lack a coordinate epoch, whereas the destination CRS is dynamic. Results might be inaccurate.\n"
  else err

/-- What a point read gives, with the flag of the first use and the error output after it. -/
def u1_drawn (job : Job α) (p : Parsed α) (used : Bool) (err : Gen.outside.Sink) : Drawn α × Bool × Gen.outside.Sink :=
  if p.bad = true then (.Failed p.z, used, err)
  else match job.engine.apply p.x p.y (job.heights.1.apply p.z) (job.epoch.getD p.t) used err with
    | .ok ((x, y, z), used, err) => (.Value (x * job.dst_to_degrees) (y * job.dst_to_degrees) (job.heights.2.apply z), used, err)
    | .error (_, used, err) => (.Failed Num.infinity, used, err)

local macro "u1_rest" sd:term:max dd:term:max en:term:max p:ident out:ident hp:ident ht:term:max : tactic => `(tactic| (
  rw [← $hp]
  clear $hp
  obtain ⟨bytes, op⟩ := $out
  by_cases t : $ht = true
  · rw [ite_eq_left t, ite_eq_left t]; cases op <;> rfl
  · rw [ite_eq_right t, ite_eq_right t]
    obtain ⟨px, py, pz, pt, tail, had, bad⟩ := $p
    unfold u1_drawn u1_warned
    dsimp only
    cases ($sd) <;> cases ($dd) <;> cases had <;> cases bad <;> cases op <;>
      first
      | rfl
      | (simp only [Bool.false_eq_true, ite_false, ite_true, not_true, not_false_eq_true, true_and, false_and, true_or, or_true, or_self]
         generalize Gen.bin.cs2cs.Engine.apply $en _ _ _ _ _ _ = r
         rcases r with ⟨_, _, _⟩ | ⟨⟨_, _, _⟩, _, _⟩ <;> rfl)))

/-- One line out for one line in. A line that starts with the tag is copied, its byte order mark included, and nothing else happens. Any other line is read as a point; what is after the numbers read, from `tail` on, is copied after the answer, and what is before is the echo of `-E`; a point that cannot be read is not given to the engine. -/
theorem u1_emit_line (line : String) (slot : LineSlot) (job : Job α) (used : Bool) (out err : Gen.outside.Sink) (p : Parsed α)
    (hp : p = parse_point (u1_logical line slot) (if job.degree_in = true then .Dms else .Decimal) (if job.reverse_in = true then .Reversed else .Forward)) :
    emit_line line slot job used out err =
      (if Rs.startsWith (u1_logical line slot) (Rs.pChar job.tag) = true then (used, u1_put out line, err)
      else
        let r := u1_drawn job p used (u1_warned job p.had_time err)
        (r.2.1, u1_put out (render_point job r.1 (Rs.sliceStr (u1_logical line slot) 0 p.tail) (Rs.sliceStr (u1_logical line slot) p.tail (Rs.slen (u1_logical line slot)))), r.2.2)) := by
  unfold emit_line
  cases slot with
  | Later =>
    have e : u1_logical line .Later = line := rfl
    rw [e] at hp ⊢
    dsimp only
    rw [ite_eq_right (by simp)]
    u1_rest job.src_dynamic job.dst_dynamic job.engine p out hp (Rs.startsWith line (Rs.pChar job.tag))
  | First =>
    have e : u1_logical line .First = (Rs.stripPrefix line (Rs.pChar '\ufeff')).getD line := rfl
    rw [e] at hp ⊢
    dsimp only
    rw [ite_eq_left rfl]
    cases hs : Rs.stripPrefix line (Rs.pChar '\ufeff') with
    | none =>
      rw [hs, Option.getD_none] at hp
      rw [Option.getD_none]
      dsimp only
      u1_rest job.src_dynamic job.dst_dynamic job.engine p out hp (Rs.startsWith line (Rs.pChar job.tag))
    | some rest =>
      rw [hs, Option.getD_some] at hp
      rw [Option.getD_some]
      dsimp only
      u1_rest job.src_dynamic job.dst_dynamic job.engine p out hp (Rs.startsWith rest (Rs.pChar job.tag))

end ProjModel.U1Lines
