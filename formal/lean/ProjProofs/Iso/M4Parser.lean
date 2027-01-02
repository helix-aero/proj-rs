import ProjProofs.Reals
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.wkt_import.s04
import ProjModel.Gen.iso19111.wkt_import.s05
import ProjModel.Gen.iso19111.wkt_import.s06
import ProjModel.Gen.iso19111.wkt_import.s11

/-! # The reader of WKT: what is refused, what is only warned about, and the steps of a chain -/

namespace ProjModel.M4Parser

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

variable {α : Type} [Num α]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

local macro "run" : tactic => `(tactic| simp only [pure, Except.pure, bind, Except.bind, throw, throwThe,
  MonadExceptOf.throw])

/-! ## Strict and lenient reading -/

/-- A recoverable fault stops a strict reader with that message, and adds one warning, and nothing else, to a lenient one. -/
theorem m4_recover (p : WktParser α) (m : String) :
    (p.strict = true → WktParser.recover (α := α) p m = .error (invalid (α := α) m)) ∧
    (p.strict = false → WktParser.recover (α := α) p m = .ok { p with warnings := p.warnings.push m }) := by
  constructor <;> intro h <;> unfold WktParser.recover <;> run <;> simp [h]

/-- A fault of grammar stops a strict reader, and is kept beside its bytes by a lenient one. -/
theorem m4_grammar_bytes (p : WktParser α) (m : Array Int) :
    (p.strict = true → ∃ e, WktParser.grammar_bytes (α := α) p m = .error e) ∧
    (p.strict = false → ∃ q, WktParser.grammar_bytes (α := α) p m = .ok q ∧ q.warnings = p.warnings ∧
      q.grammar_error_bytes = p.grammar_error_bytes.push m ∧ q.grammar_errors.size = p.grammar_errors.size + 1) := by
  constructor <;> intro h <;> unfold WktParser.grammar_bytes <;> run <;> simp [h]

/-- A coordinate system without a unit is refused by a strict reader; a lenient one warns once and goes on. -/
theorem m4_missing_unit (p : WktParser α) (parent : String) (u : UnitOfMeasure α) :
    (p.strict = true → WktParser.missing_unit (α := α) p parent u =
      .error (invalid (α := α) ("buildCS: missing UNIT in " ++ parent))) ∧
    (p.strict = false → ∃ m, WktParser.missing_unit (α := α) p parent u = .ok { p with warnings := p.warnings.push m }) := by
  constructor <;> intro h
  · unfold WktParser.missing_unit
    simp only [h, not_true_eq_false, ite_false, (m4_recover p _).1 h]
    rfl
  · unfold WktParser.missing_unit
    simp only [(m4_recover p _).2 h]
    repeat' split
    all_goals exact ⟨_, rfl⟩

/-! ## Nodes with the wrong number of children -/

/-- `ANCHOR`: absent, no anchor; with one child, its text without quotes; with any other number, refused. -/
theorem m4_anchor (p : WktParser α) (n : WktNode) :
    (WktNode.child (α := α) n #["ANCHOR"] = none → WktParser.anchor_of (α := α) p n = .ok (none, p)) ∧
    ∀ a, WktNode.child (α := α) n #["ANCHOR"] = some a →
      (a.children.size = 1 → WktParser.anchor_of (α := α) p n =
        .ok (some (strip_quotes (α := α) (Rs.idx a.children 0)), p)) ∧
      (a.children.size ≠ 1 → ∃ e, WktParser.anchor_of (α := α) p n = .error e) := by
  refine ⟨fun h => ?_, fun a h => ⟨fun k => ?_, fun k => ?_⟩⟩
  · unfold WktParser.anchor_of; simp only [h]; rfl
  · unfold WktParser.anchor_of
    have : (Int.ofNat a.children.size) = 1 := by simpa using k
    simp only [h, this, ite_true]; rfl
  · unfold WktParser.anchor_of
    have : ¬ (Int.ofNat a.children.size) = 1 := by simpa using k
    simp only [h, this, ite_false]; exact ⟨_, rfl⟩

/-- `ANCHOREPOCH`: absent, no epoch; with a number of children other than one, refused. -/
theorem m4_anchor_epoch (p : WktParser α) (n : WktNode) :
    (WktNode.child (α := α) n #["ANCHOREPOCH"] = none → WktParser.anchor_epoch_of (α := α) p n = .ok (none, p)) ∧
    ∀ a, WktNode.child (α := α) n #["ANCHOREPOCH"] = some a → a.children.size ≠ 1 →
      ∃ e, WktParser.anchor_epoch_of (α := α) p n = .error e := by
  refine ⟨fun h => ?_, fun a h k => ?_⟩
  · unfold WktParser.anchor_epoch_of; simp only [h]; rfl
  · unfold WktParser.anchor_epoch_of
    have : ¬ (Int.ofNat a.children.size) = 1 := by simpa using k
    simp only [h, this, ne_eq, not_false_eq_true, ite_true]; exact ⟨_, rfl⟩

/-- `DYNAMIC` without `FRAMEEPOCH`, or with one that does not hold exactly one child, is refused. -/
theorem m4_dynamic (p : WktParser α) (n : WktNode) :
    (WktNode.child (α := α) n #["FRAMEEPOCH"] = none →
      WktParser.parse_dynamic (α := α) p n = .error (invalid (α := α) "missing FRAMEEPOCH")) ∧
    ∀ a, WktNode.child (α := α) n #["FRAMEEPOCH"] = some a → a.children.size ≠ 1 →
      WktParser.parse_dynamic (α := α) p n = .error (invalid (α := α) "Invalid FRAMEEPOCH node") := by
  refine ⟨fun h => ?_, fun a h k => ?_⟩
  · unfold WktParser.parse_dynamic; simp only [h]; rfl
  · unfold WktParser.parse_dynamic
    have : ¬ (Int.ofNat a.children.size) = 1 := by simpa using k
    simp only [h, this, ne_eq, not_false_eq_true, ite_true]; rfl

/-- `TOWGS84`: absent, the reader does not change; with neither three nor seven numbers, refused. -/
theorem m4_towgs84 (p : WktParser α) (n : WktNode) :
    (WktNode.child (α := α) n #["TOWGS84"] = none → WktParser.read_towgs84 (α := α) p n = .ok p) ∧
    ∀ a, WktNode.child (α := α) n #["TOWGS84"] = some a → a.children.size ≠ 3 → a.children.size ≠ 7 →
      WktParser.read_towgs84 (α := α) p n = .error (invalid (α := α) "Invalid TOWGS84 node") := by
  refine ⟨fun h => ?_, fun a h k l => ?_⟩
  · unfold WktParser.read_towgs84; simp only [h]; rfl
  · unfold WktParser.read_towgs84
    have k' : ¬ (Int.ofNat a.children.size) = 3 := by simp only [Int.ofNat_eq_natCast]; omega
    have l' : ¬ (Int.ofNat a.children.size) = 7 := by simp only [Int.ofNat_eq_natCast]; omega
    simp only [h, k', l', ne_eq, not_false_eq_true, and_self, ite_true]; rfl

/-- `VERTICALEXTENT` holds two numbers and at most a unit: fewer or more is refused. -/
theorem m4_vertical_extent (p : WktParser α) (n : WktNode) (h : n.children.size < 2 ∨ 3 < n.children.size) :
    WktParser.build_vertical_extent (α := α) p n =
      .error (invalid (α := α) "not the required number of children in VERTICALEXTENT node") := by
  unfold WktParser.build_vertical_extent
  have : (Int.ofNat n.children.size) < 2 ∨ (Int.ofNat n.children.size) > 3 := by
    simp only [Int.ofNat_eq_natCast]; omega
  simp only [this, ite_true]; rfl

/-- An identifier without a code is refused with the same message, strict or not. -/
theorem m4_id_refused (p : WktParser α) (n q : WktNode) (h : n.children.size < 2) :
    WktParser.build_id (α := α) p n q =
      .error (invalid (α := α) ("not enough children in " ++ n.value ++ " node")) := by
  unfold WktParser.build_id
  have : (Int.ofNat n.children.size) < 2 := by simp only [Int.ofNat_eq_natCast]; omega
  simp only [this, ite_true]
  cases hs : p.strict with
  | true => rw [(m4_recover p _).1 hs]; rfl
  | false => rw [(m4_recover p _).2 hs]; rfl

/-! ## The steps of a chain -/

/-- Two CRSs with one identifier each, and the same, are taken for the same CRS. -/
theorem m4_same_identifier (a b : Crs α) (i j : Identifier) (ha : Crs.identifiers (α := α) a = #[i])
    (hb : Crs.identifiers (α := α) b = #[j]) (hc : i.code = j.code) (hs : i.code_space = j.code_space) :
    are_more_or_less_equivalent (α := α) a b = true := by
  unfold are_more_or_less_equivalent are_more_or_less_equivalent.once
  simp [ha, hb, Identifier.code', Identifier.code_space', Rs.idx, hc, hs, Id.run, pure]

/-- Setting the ends of the first and last steps keeps the number of steps, and every step in between. -/
theorem m4_axis_order_ends (s t : Crs α) (l : Array (ConcatenatedStep α)) :
    (fix_axis_order_ends (α := α) s t l).size = l.size ∧
    (l.size < 2 → fix_axis_order_ends (α := α) s t l = l) ∧
    ∀ i : Int, 0 < i → i < l.size - 1 → Rs.idx (fix_axis_order_ends (α := α) s t l) i = Rs.idx l i := by
  unfold fix_axis_order_ends
  refine ⟨?_, fun h => ?_, fun i h0 h1 => ?_⟩
  · simp only [Id.run, pure, bind]
    repeat' split
    all_goals simp only [LotC.setIdx_size]
  · have : (Int.ofNat l.size) < 2 := by simp only [Int.ofNat_eq_natCast]; omega
    simp only [Id.run, pure, this, ite_true]
  · simp only [Id.run, pure, bind]
    have e0 : ¬ (0 : Int) = i := by omega
    have e1 : ¬ (Int.ofNat l.size - 1) = i := by simp only [Int.ofNat_eq_natCast]; omega
    have a0 : (0 : Int).toNat < l.size := by omega
    have a1 : (Int.ofNat l.size - 1).toNat < l.size := by simp only [Int.ofNat_eq_natCast]; omega
    have a2 : (0 : Int) ≤ Int.ofNat l.size - 1 := by simp only [Int.ofNat_eq_natCast]; omega
    repeat' split
    all_goals first
      | rfl
      | (rw [LotC.idx_setIdx _ _ _ _ a2 (by omega) (by simpa only [LotC.setIdx_size] using a1), ite_eq_right e1,
          LotC.idx_setIdx _ _ _ _ (le_refl _) (by omega) a0, ite_eq_right e0])
      | rw [LotC.idx_setIdx _ _ _ _ a2 (by omega) a1, ite_eq_right e1]
      | rw [LotC.idx_setIdx _ _ _ _ (le_refl _) (by omega) a0, ite_eq_right e0]

/-- A transformation of the chain is left as it is or inverted; no other step changes. -/
theorem m4_transformation_direction (s : Crs α) (l : Array (ConcatenatedStep α)) (i : Int) :
    fix_transformation_direction (α := α) s l i = l ∨
      fix_transformation_direction (α := α) s l i = Rs.setIdx l i
        { Rs.idx l i with operation := CoordinateOperation.inverse (α := α) (Rs.idx l i).operation } := by
  unfold fix_transformation_direction
  simp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact .inl rfl
    | exact .inr rfl

/-- An intermediate conversion is given its ends without adding or removing a step. -/
theorem m4_intermediate_conversion (l : Array (ConcatenatedStep α)) (i : Int) :
    (fix_intermediate_conversion (α := α) l i).size = l.size := by
  unfold fix_intermediate_conversion
  simp only [Id.run, pure, bind]
  repeat' split
  all_goals simp only [LotC.setIdx_size]

/-- A loop that fails fails in one of its turns. -/
theorem loop_error {β σ ε : Type} (l : Array β) (f : β → σ → Except ε (ForInStep σ)) (s : σ) (e : ε)
    (h : forIn l s f = .error e) : ∃ x s, f x s = .error e := by
  rw [← Array.forIn_toList] at h
  generalize l.toList = l at h
  induction l generalizing s with
  | nil => rw [List.forIn_nil] at h; cases h
  | cons x l ih =>
    rw [List.forIn_cons] at h
    cases hx : f x s with
    | error e' =>
      rw [hx] at h
      simp only [bind, Except.bind, Except.error.injEq] at h
      exact ⟨x, s, by rw [hx, h]⟩
    | ok t =>
      rw [hx] at h
      cases t with
      | done t => cases h
      | yield t => exact ih t h

/-- A chain is refused with one message only: its steps do not follow each other. -/
theorem m4_chaining_error (l : Array (ConcatenatedStep α)) (s t : Crs α) (e : FactoryError)
    (h : check_steps_chaining (α := α) l s t = .error e) :
    e = .Invalid "Inconsistent chaining of CRS in operations" := by
  unfold check_steps_chaining at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · rename_i hl
    simp only [Except.error.injEq] at h
    subst h
    obtain ⟨i, s, hi⟩ := loop_error _ _ _ _ hl
    repeat' split at hi
    all_goals first
      | (simp only [Except.error.injEq] at hi; exact hi.symm)
      | cases hi
  · repeat' split at h
    all_goals first
      | (simp only [Except.error.injEq] at h; exact h.symm)
      | cases h

/-- Repairing the ends of the steps of a chain neither adds nor removes a step. -/
theorem m4_fix_steps (s t : Crs α) (l : Array (ConcatenatedStep α)) : (fix_steps (α := α) s t l).size = l.size := by
  have hd : ∀ l i, (fix_transformation_direction (α := α) s l i).size = l.size := by
    intro l i
    rcases m4_transformation_direction s l i with h | h <;> rw [h]
    rw [LotC.setIdx_size]
  rw [← (m4_axis_order_ends s t l).1]
  unfold fix_steps
  simp only [Id.run, pure, bind]
  generalize fix_axis_order_ends (α := α) s t l = l
  refine LotC.array_inv _ _ _ (fun _ (m : Array (ConcatenatedStep α)) => m.size = l.size)
    (fun (m : Array (ConcatenatedStep α)) => m.size = l.size) rfl (fun _ h => h) ?_
  intro i hi m hm
  refine .inr ?_
  repeat' split
  all_goals first
    | exact ⟨_, rfl, by simp only [hd, m4_intermediate_conversion, LotC.setIdx_size, hm]⟩

/-! ## The body of an ellipsoid -/

/-- A semi-major axis near that of the Earth gives the Earth, whatever the name and the database. -/
theorem m4_guess_earth (p : WktParser ℝ) (a : ℝ) (n : String)
    (h : |a - EARTH_RADIUS (α := ℝ)| < BODY_RELATIVE (α := ℝ) * EARTH_RADIUS (α := ℝ)) :
    WktParser.guess_body (α := ℝ) p a n = "Earth" := by
  unfold WktParser.guess_body
  have : (Num.abs (a - EARTH_RADIUS (α := ℝ))) < BODY_RELATIVE (α := ℝ) * EARTH_RADIUS (α := ℝ) := h
  simp only [Id.run, pure, this, ite_true]

end ProjModel.M4Parser
