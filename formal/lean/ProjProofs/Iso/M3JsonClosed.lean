import ProjProofs.Reals
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.json.s06
import ProjModel.Gen.iso19111.json.s03

/-! # What the PROJJSON writer adds: nothing written before changes, and all that is opened is closed -/

namespace ProjModel.M3JsonClosed

open ProjModel Gen.iso19111.json Gen.iso19111.model

variable {α : Type} [Num α]

/-- From `w` to `w'` text is only added at the end, and the open objects and arrays are the same: as many, the same under
the innermost, and the indent is the one before as long as `d` more levels hold in a `usize`. -/
structure Kept (d : ℕ) (w w' : Writer) : Prop where
  out : ∃ t, w'.out = w.out ++ t
  size : w'.stack.size = w.stack.size
  under : w'.stack.pop = w.stack.pop
  form : w'.pretty = w.pretty ∧ w'.indent_width = w.indent_width
  indent : 0 ≤ w.indent → w.indent + d < 2 ^ 64 → w'.indent = w.indent

theorem Kept.refl (d : ℕ) (w : Writer) : Kept d w w := ⟨⟨"", by simp⟩, rfl, rfl, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem Kept.trans {d : ℕ} {a b c : Writer} (h : Kept d a b) (k : Kept d b c) : Kept d a c := by
  obtain ⟨⟨t, h1⟩, h2, h3, h4, h5⟩ := h
  obtain ⟨⟨s, k1⟩, k2, k3, k4, k5⟩ := k
  refine ⟨⟨t ++ s, by rw [k1, h1, String.append_assoc]⟩, by rw [k2, h2], by rw [k3, h3],
    ⟨by rw [k4.1, h4.1], by rw [k4.2, h4.2]⟩, fun p q => ?_⟩
  have e := h5 p q
  rw [k5 (by omega) (by omega), e]

theorem Kept.mono {d e : ℕ} {a b : Writer} (h : Kept d a b) (k : d ≤ e) : Kept e a b :=
  ⟨h.1, h.2, h.3, h.4, fun p q => h.5 p (by omega)⟩

theorem set_pop {β : Type} (s : Array β) (v : β) : (s.setIfInBounds (s.size - 1) v).pop = s.pop := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_pop, Array.size_setIfInBounds] at h1
    simp only [Array.getElem_pop]
    rw [Array.getElem_setIfInBounds_ne]
    omega

theorem set_pop2 {β : Type} (s : Array β) (u v : β) :
    ((s.setIfInBounds (s.size - 1) u).setIfInBounds (s.size - 1) v).pop = s.pop := by
  have h := set_pop (s.setIfInBounds (s.size - 1) u) v
  rw [Array.size_setIfInBounds] at h
  rw [h, set_pop]

theorem frame_index (n : ℕ) : (Int.ofNat n - 1).toNat = n - 1 := by
  rw [Int.ofNat_eq_natCast]; omega

theorem kept_out (d : ℕ) (w : Writer) (t : String) : Kept d w { w with out := w.out ++ t } :=
  ⟨⟨t, rfl⟩, rfl, rfl, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem kept_push (d : ℕ) (w : Writer) (c : Char) : Kept d w { w with out := w.out.push c } := by
  rw [← String.append_singleton]; exact kept_out d w _

theorem kept_frame (d : ℕ) (w : Writer) (f : Frame) :
    Kept d w { w with stack := w.stack.setIfInBounds (w.stack.size - 1) f } :=
  ⟨⟨"", by simp⟩, by simp, by simp [set_pop], ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem kept_newline (d : ℕ) (w : Writer) : Kept d w (Writer.newline (α := α) w) := by
  unfold Writer.newline
  by_cases h : w.pretty = true
  · rw [ite_eq_right (not_not.2 h)]
    exact (kept_push d w '\n').trans (kept_out d _ _)
  · rw [ite_eq_left h]; exact Kept.refl _ _

theorem kept_separator (d : ℕ) (w : Writer) : Kept d w (Writer.separator (α := α) w) := by
  unfold Writer.separator
  simp only [Id.run, pure, Rs.setIdx, frame_index]
  split_ifs <;> refine Kept.trans ?_ (kept_newline (α := α) d _)
  · exact ⟨⟨",", by simp [← String.append_singleton]⟩, by simp, by rw [set_pop2], ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  · exact ⟨⟨"", by simp⟩, by simp, by rw [set_pop2], ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  · exact kept_push d w _
  · exact Kept.refl _ _

theorem kept_before_value (d : ℕ) (w : Writer) : Kept d w (Writer.before_value (α := α) w) := by
  unfold Writer.before_value
  simp only [Id.run, pure, Rs.setIdx, frame_index]
  split_ifs
  · exact kept_frame d w _
  · exact Kept.refl _ _
  · exact Kept.refl _ _
  · exact kept_separator (α := α) d w

theorem string_raw_frame (w : Writer) (text : String) :
    ∃ t, Writer.string_raw (α := α) w text = { w with out := w.out ++ t } := by
  have key : ∀ (l : List Char) (s : Writer) (f : Char → Writer → Id (ForInStep Writer)),
      (∀ c s, ∃ t, f c s = pure (.yield { s with out := s.out ++ t })) →
      ∃ t, (forIn l s f : Id Writer) = pure { s with out := s.out ++ t } := by
    intro l
    induction l with
    | nil => intro s f _; exact ⟨"", by simp [List.forIn_nil]⟩
    | cons c l ih =>
      intro s f hf
      obtain ⟨t, h1⟩ := hf c s
      obtain ⟨u, h2⟩ := ih { s with out := s.out ++ t } f hf
      refine ⟨t ++ u, ?_⟩
      rw [List.forIn_cons, h1, pure_bind]
      change (forIn l _ f : Id Writer) = _
      rw [h2, String.append_assoc]
  unfold Writer.string_raw
  dsimp only
  rw [Rs.chars, ← Array.forIn_toList, List.toList_toArray]
  have fin : ∀ m : Id Writer, (∃ t, m = pure { w with out := w.out.push '"' ++ t }) →
      ∃ t, Id.run (m >>= fun s => pure { s with out := s.out.push '"' }) = { w with out := w.out ++ t } := by
    rintro _ ⟨t, rfl⟩
    refine ⟨String.singleton '"' ++ t ++ String.singleton '"', ?_⟩
    simp only [pure_bind, ← String.append_singleton, String.append_assoc]
    rfl
  refine fin _ (key text.toList { w with out := w.out.push '"' } _ ?_)
  intro c s
  split
  any_goals exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · exact ⟨String.singleton _, by rw [String.append_singleton]⟩

theorem kept_string_raw (d : ℕ) (w : Writer) (text : String) : Kept d w (Writer.string_raw (α := α) w text) := by
  obtain ⟨t, h⟩ := string_raw_frame (α := α) w text
  rw [h]; exact kept_out d w t

theorem kept_string (d : ℕ) (w : Writer) (text : String) : Kept d w (Writer.string (α := α) w text) :=
  (kept_before_value (α := α) d w).trans (kept_string_raw (α := α) d _ text)

theorem kept_raw_token (d : ℕ) (w : Writer) (text : String) : Kept d w (Writer.raw_token (α := α) w text) :=
  (kept_before_value (α := α) d w).trans (kept_out d _ text)

theorem kept_number (d : ℕ) (w : Writer) (x : α) : Kept d w (Writer.number (α := α) w x) :=
  (kept_before_value (α := α) d w).trans (kept_out d _ _)

theorem kept_key (d : ℕ) (w : Writer) (name : String) : Kept d w (Writer.key (α := α) w name) := by
  unfold Writer.key
  simp only [Id.run, pure, Rs.setIdx, frame_index]
  have h := (kept_separator (α := α) d w).trans (kept_string_raw (α := α) d _ name)
  split_ifs
  all_goals first
    | exact (h.trans (kept_out d _ _)).trans (kept_frame d _ _)
    | exact h.trans (kept_out d _ _)

/-- Closing what was opened: the frame that was pushed goes, and the indent comes back. -/
theorem kept_close (d : ℕ) (w b x : Writer) (c : Char) (f : Frame) (k : Kept (d + 1) w b)
    (h : Kept d { b with out := b.out.push c, indent := b.indent + 1, stack := b.stack.push f } x) :
    Kept (d + 1) w (Writer.end_container (α := α) x) := by
  refine k.trans ?_
  obtain ⟨⟨t, h1⟩, h2, h3, h4, h5⟩ := h
  simp only [Array.pop_push] at h3
  have e : Kept (d + 1) b { x with stack := x.stack.pop, indent := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (x.indent - 1)) } := by
    refine ⟨⟨String.singleton c ++ t, ?_⟩, congrArg Array.size h3, congrArg Array.pop h3, h4, fun p q => ?_⟩
    · change x.out = _
      rw [h1]; simp only [← String.append_singleton, String.append_assoc]
    · have := h5 (by change (0 : ℤ) ≤ b.indent + 1; omega) (by change b.indent + 1 + (d : ℤ) < 2 ^ 64; push_cast at q; omega)
      change x.indent = b.indent + 1 at this
      change max 0 (min (2 ^ 64 - 1) (x.indent - 1)) = b.indent
      push_cast at q
      omega
  unfold Writer.end_container
  simp only [Id.run, pure]
  split_ifs
  · exact e.trans (kept_newline (α := α) _ _)
  · exact e

/-- An object that is opened, filled and closed leaves the writer as it was, text apart. -/
theorem kept_object (d : ℕ) (w b x : Writer) (h : Kept d (Writer.start_object (α := α) b) x) (k : Kept (d + 1) w b) :
    Kept (d + 1) w (Writer.end_object (α := α) x) :=
  (kept_close (α := α) d w _ x _ _ (k.trans (kept_before_value (α := α) _ b)) h).trans (kept_push _ _ _)

/-- The same for an array. -/
theorem kept_array (d : ℕ) (w b x : Writer) (h : Kept d (Writer.start_array (α := α) b) x) (k : Kept (d + 1) w b) :
    Kept (d + 1) w (Writer.end_array (α := α) x) :=
  (kept_close (α := α) d w _ x _ _ (k.trans (kept_before_value (α := α) _ b)) h).trans (kept_push _ _ _)

attribute [local irreducible] Writer.key Writer.string Writer.raw_token Writer.number Writer.start_object
  Writer.end_object Writer.start_array Writer.end_array

local macro "steps" : tactic => `(tactic| repeat' first
  | exact Kept.refl _ _
  | refine Kept.trans ?_ (kept_key (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_string (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_number (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_raw_token (α := α) _ _ _)
  | apply kept_object (α := α)
  | apply kept_array (α := α))

theorem m3_write_code (w : Writer) (c : String) : Kept 0 w (write_code (α := α) w c) := by
  unfold write_code; simp only [Id.run, pure]; split <;> steps

theorem m3_write_id_code (w : Writer) (s c : String) : Kept 1 w (write_id_code (α := α) w s c) := by
  unfold write_id_code; simp only [Id.run, pure]
  apply kept_object (α := α)
  · refine Kept.trans ?_ (m3_write_code (α := α) _ _)
    steps
  · steps

theorem m3_write_name (w : Writer) (s : String) : Kept 0 w (write_name (α := α) w s) := by
  unfold write_name; simp only [Id.run, pure]; split <;> steps

theorem m3_write_temporal_extent (w : Writer) (a b : Option String) :
    Kept 1 w (write_temporal_extent (α := α) w a b) := by
  unfold write_temporal_extent; simp only [Id.run, pure]; repeat' split
  all_goals steps

theorem m3_write_deformation_models (w : Writer) (m : Option String) :
    Kept 2 w (write_deformation_models (α := α) w m) := by
  unfold write_deformation_models; simp only [Id.run, pure]; split <;> steps

theorem m3_write_unit_object (w : Writer) (u : UnitOfMeasure α) (p : Place) : Kept 2 w (write_unit_object w u p) := by
  unfold write_unit_object; simp only [Id.run, pure]; split
  · apply kept_object (α := α)
    · refine Kept.trans ?_ (m3_write_id_code (α := α) _ _ _)
      steps
    · steps
  · steps

local macro "steps2" : tactic => `(tactic| repeat' first
  | exact Kept.refl _ _
  | refine Kept.trans ?_ (kept_key (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_string (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_number (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_raw_token (α := α) _ _ _)
  | refine Kept.trans ?_ (Kept.mono (m3_write_code (α := α) _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_id_code (α := α) _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_name (α := α) _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_unit_object (α := α) _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_temporal_extent (α := α) _ _ _) (by decide))
  | apply kept_object (α := α)
  | apply kept_array (α := α))

attribute [local irreducible] write_code write_id_code write_name write_unit_object write_temporal_extent

theorem m3_write_parameter (w : Writer) (x : Parameter α) (c : Chain) : Kept 3 w (write_parameter w x c) := by
  unfold write_parameter; simp only [Id.run, pure]; repeat' split
  all_goals steps2

theorem m3_write_vertical_extent (w : Writer) (x : VerticalExtent α) : Kept 3 w (write_vertical_extent w x) := by
  unfold write_vertical_extent; simp only [Id.run, pure]; repeat' split
  all_goals steps2

theorem m3_write_angle (w : Writer) (x : Measure α) (p : Place) : Kept 3 w (write_angle w x p) := by
  unfold write_angle; simp only [Id.run, pure]; repeat' split
  all_goals steps2

theorem m3_write_length (w : Writer) (k : String) (x : Measure α) (p : Place) : Kept 3 w (write_length w k x p) := by
  unfold write_length; simp only [Id.run, pure]; repeat' split
  all_goals steps2

theorem m3_write_method (w : Writer) (x : OperationMethod α) : Kept 2 w (write_method w x) := by
  unfold write_method; simp only [Id.run, pure]; repeat' split
  all_goals steps2

theorem m3_write_anchor (w x : Writer) (a : Option String) (e : Option α) (h : write_anchor w a e = .ok x) :
    Kept 0 w x := by
  unfold write_anchor at h; simp only [pure, Except.pure] at h; repeat' split at h
  all_goals
    injection h with h; subst h
    steps2

theorem kept_loop {β : Type} (d : ℕ) (w a : Writer) (l : Array β) (f : β → Writer → Id (ForInStep Writer))
    (hf : ∀ x s, ∃ t, f x s = ForInStep.yield t ∧ Kept d s t) (h : Kept d w a) :
    Kept d w (forIn (m := Id) l a f) := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing a with
  | nil => exact h
  | cons c l ih =>
    obtain ⟨t, h1, h2⟩ := hf c a
    rw [List.forIn_cons, h1]
    exact ih t (h.trans h2)

attribute [local irreducible] write_parameter write_vertical_extent write_angle write_length write_method

local macro "steps3" : tactic => `(tactic| repeat' first
  | exact Kept.refl _ _
  | refine Kept.trans ?_ (kept_key (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_string (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_number (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_raw_token (α := α) _ _ _)
  | refine Kept.trans ?_ (Kept.mono (m3_write_unit_object (α := α) _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_vertical_extent (α := α) _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_temporal_extent (α := α) _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_angle (α := α) _ _ _) (by decide))
  | apply kept_object (α := α)
  | apply kept_array (α := α))

theorem m3_write_axis_members (w : Writer) (x : Axis α) (c : Chain) : Kept 4 w (write_axis_members w x c) := by
  unfold write_axis_members; simp only [Id.run, pure]
  repeat' split
  all_goals steps3

attribute [local irreducible] write_axis_members

theorem m3_write_axis (w : Writer) (x : Axis α) (c : Chain) : Kept 5 w (write_axis w x c) := by
  unfold write_axis; simp only [Id.run, pure]
  apply kept_object (α := α)
  · refine Kept.trans ?_ (m3_write_axis_members (α := α) _ _ _)
    steps3
  · steps3

theorem m3_write_domain_members (w : Writer) (x : ObjectDomain α) : Kept 3 w (write_domain_members w x) := by
  unfold write_domain_members; simp only [Id.run, pure]
  repeat' split
  all_goals steps3

attribute [local irreducible] write_domain_members

theorem m3_write_usage (w : Writer) (x : Array (ObjectDomain α)) (v : Option (VerticalExtent α)) (p : Place) :
    Kept 5 w (write_usage w x v p) := by
  unfold write_usage; simp only [Id.run, pure, bind]
  repeat' split
  any_goals (refine Kept.trans ?_ (Kept.mono (m3_write_vertical_extent (α := α) _ _) (by decide)))
  any_goals (refine Kept.trans ?_ (Kept.mono (m3_write_domain_members (α := α) _ _) (by decide)))
  any_goals exact Kept.refl _ _
  apply kept_array (α := α)
  · refine kept_loop _ _ _ _ _ (fun x s => ⟨_, rfl, ?_⟩) (Kept.refl _ _)
    refine Kept.mono (d := 4) ?_ (by decide)
    apply kept_object (α := α)
    · refine Kept.trans ?_ (m3_write_domain_members (α := α) _ _)
      steps3
    · steps3
  · steps3

theorem kept_loop_ok {β : Type} (d : ℕ) (a b : Writer) (l : Array β)
    (f : β → Writer → Except FactoryError (ForInStep Writer))
    (hf : ∀ x s r, f x s = .ok r → ∃ t, r = ForInStep.yield t ∧ Kept d s t) (h : forIn l a f = .ok b) : Kept d a b := by
  rw [← Array.forIn_toList] at h
  generalize l.toList = l at h
  induction l generalizing a with
  | nil => rw [List.forIn_nil] at h; injection h with h; subst h; exact Kept.refl _ _
  | cons c l ih =>
    rw [List.forIn_cons] at h
    cases e : f c a with
    | error x => rw [e] at h; cases h
    | ok r =>
      obtain ⟨t, rfl, h2⟩ := hf c a r e
      rw [e] at h
      exact h2.trans (ih t h)

local notation "Db" => Gen.iso19111.factory.DatabaseContext α

theorem m3_write_identifier (w : Writer) (i : Identifier) (db : Db) : Kept 1 w (write_identifier w i db) := by
  unfold write_identifier; simp only [Id.run, pure]
  repeat' split
  all_goals steps2

attribute [local irreducible] write_identifier write_usage write_axis

theorem m3_write_id (w : Writer) (i : Array Identifier) (db : Db) : Kept 2 w (write_id w i db) := by
  unfold write_id; simp only [Id.run, pure, bind]
  repeat' split
  · exact Kept.refl _ _
  · refine Kept.trans ?_ (Kept.mono (m3_write_identifier (α := α) _ _ _) (by decide))
    steps2
  · apply kept_array (α := α)
    · exact kept_loop _ _ _ _ _ (fun x s => ⟨_, rfl, m3_write_identifier (α := α) _ _ _⟩) (Kept.refl _ _)
    · steps2

attribute [local irreducible] write_id

theorem m3_write_id_if (w : Writer) (p : Place) (i : Array Identifier) (db : Db) : Kept 2 w (write_id_if w p i db) := by
  unfold write_id_if; simp only [Id.run, pure]
  split
  · exact m3_write_id (α := α) _ _ _
  · exact Kept.refl _ _

attribute [local irreducible] write_id_if

theorem m3_write_base (w : Writer) (i : Identified α) (p : Place) (db : Db) : Kept 5 w (write_base w i p db) := by
  unfold write_base; simp only [Id.run, pure]
  have h := (m3_write_usage w i.domains i.vertical_extent p).trans
    ((m3_write_id_if (write_usage w i.domains i.vertical_extent p) p i.identifiers db).mono (by decide : 2 ≤ 5))
  split
  · exact (h.trans (kept_key (α := α) _ _ _)).trans (kept_string (α := α) _ _ _)
  · exact h

attribute [local irreducible] write_base write_anchor write_deformation_models

local macro "steps4" : tactic => `(tactic| repeat' first
  | exact Kept.refl _ _
  | refine Kept.trans ?_ (kept_key (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_string (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_number (α := α) _ _ _)
  | refine Kept.trans ?_ (Kept.mono (m3_write_name (α := α) _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_temporal_extent (α := α) _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_deformation_models (α := α) _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_id_if (α := α) _ _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_id (α := α) _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_base (α := α) _ _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_usage (α := α) _ _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_length (α := α) _ _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_angle (α := α) _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_method (α := α) _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_anchor (α := α) _ _ _ _ (by assumption)) (by decide))
  | apply kept_object (α := α)
  | apply kept_array (α := α))

theorem m3_write_ellipsoid_members (w : Writer) (x : Ellipsoid α) (db : Db) (p : Place) :
    Kept 3 w (write_ellipsoid_members w x db p) := by
  unfold write_ellipsoid_members; simp only [Id.run, pure]
  repeat' split
  all_goals steps4

theorem m3_write_meridian_members (w : Writer) (x : PrimeMeridian α) (db : Db) (p : Place) :
    Kept 3 w (write_meridian_members w x db p) := by
  unfold write_meridian_members; simp only [Id.run, pure]
  repeat' split
  all_goals steps4

attribute [local irreducible] write_ellipsoid_members write_meridian_members

theorem m3_write_ellipsoid (w : Writer) (x : Ellipsoid α) (db : Db) (p : Place) :
    Kept 4 w (write_ellipsoid w x db p) := by
  unfold write_ellipsoid; simp only [Id.run, pure]
  exact kept_object (α := α) 3 _ _ _ (m3_write_ellipsoid_members (α := α) _ _ _ _) (Kept.refl _ _)

theorem m3_write_meridian (w : Writer) (x : PrimeMeridian α) (db : Db) (p : Place) :
    Kept 4 w (write_meridian w x db p) := by
  unfold write_meridian; simp only [Id.run, pure]
  exact kept_object (α := α) 3 _ _ _ (m3_write_meridian_members (α := α) _ _ _ _) (Kept.refl _ _)

theorem m3_write_conversion_members (w : Writer) (x : Conversion α) (db : Db) (p : Place) :
    Kept 4 w (write_conversion_members w x db p) := by
  unfold write_conversion_members; simp only [Id.run, pure, bind]
  repeat' split
  all_goals refine Kept.trans ?_ (Kept.mono (m3_write_id_if (α := α) _ _ _ _) (by decide))
  any_goals (steps4; done)
  all_goals
    apply kept_array (α := α)
    · try refine Kept.trans ?_ (m3_write_parameter (α := α) _ _ _)
      exact kept_loop _ _ _ _ _ (fun x s => ⟨_, rfl, m3_write_parameter (α := α) _ _ _⟩) (Kept.refl _ _)
    · steps4

attribute [local irreducible] write_ellipsoid write_meridian write_conversion_members

theorem m3_write_conversion (w x : Writer) (c : Conversion α) (db : Db) (p : Place)
    (h : write_conversion w c db p = .ok x) : Kept 5 w x := by
  unfold write_conversion at h; simp only [pure, Except.pure] at h
  injection h with h; subst h
  exact kept_object (α := α) 4 _ _ _ (m3_write_conversion_members (α := α) _ _ _ _) (Kept.refl _ _)

attribute [local irreducible] write_conversion

theorem m3_write_deriving_conversion (w x : Writer) (c : Conversion α) (db : Db) (p : Place)
    (h : write_deriving_conversion w c db p = .ok x) : Kept 5 w x := by
  unfold write_deriving_conversion at h; simp only [bind, Except.bind, pure, Except.pure, Except.map] at h
  repeat' split at h
  all_goals cases h
  · refine Kept.trans ?_ (m3_write_conversion (α := α) _ _ _ _ _ (by assumption))
    steps4
  · simp_all

theorem m3_write_cs (w x : Writer) (c : SystemParts α) (db : Db) (p : Chain)
    (h : write_cs w c db p = .ok x) : Kept 7 w x := by
  unfold write_cs at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  next v hv =>
  injection h with h; subst h
  apply kept_object (α := α)
  · refine Kept.trans ?_ (Kept.mono (m3_write_id_if (α := α) _ _ _ _) (by decide))
    apply kept_array (α := α)
    · refine kept_loop_ok _ _ _ _ _ ?_ hv
      intro x s r hr
      injection hr with hr
      exact ⟨_, hr.symm, m3_write_axis (α := α) _ _ _⟩
    · steps4
  · steps4

attribute [local irreducible] write_deriving_conversion write_cs

theorem m3_write_system (w x : Writer) (c : CoordinateSystem α) (db : Db) (p : Chain)
    (h : write_system w c db p = .ok x) : Kept 7 w x := by
  unfold write_system at h; simp only [bind, Except.bind, pure, Except.pure, Except.map] at h
  repeat' split at h
  all_goals cases h
  · exact m3_write_cs (α := α) _ _ _ _ _ (by assumption)
  · simp_all

theorem m3_write_datum_fields (w x : Writer) (c : GeodeticReferenceFrame α) (db : Db) (p : Place)
    (h : write_datum_fields w c db p = .ok x) : Kept 5 w x := by
  unfold write_datum_fields at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals
    refine Kept.trans ?_ (m3_write_base (α := α) _ _ _ _)
    refine Kept.trans ?_ (Kept.mono (m3_write_temporal_extent (α := α) _ _ _) (by decide))
    try refine Kept.trans ?_ (Kept.mono (m3_write_meridian (α := α) _ _ _ _) (by decide))
    steps4
    refine Kept.trans ?_ (Kept.mono (m3_write_ellipsoid (α := α) _ _ _ _) (by decide))
    steps4

attribute [local irreducible] write_system write_datum_fields

/-- Closes an object whose fields are written by a function that may fail. -/
theorem kept_fields (d : ℕ) (w v : Writer) (h : Kept d (Writer.start_object (α := α) w) v) :
    Kept (d + 1) w (Writer.end_object (α := α) v) := kept_object (α := α) d _ _ _ h (Kept.refl _ _)

theorem m3_write_datum (w x : Writer) (c : GeodeticReferenceFrame α) (db : Db) (p : Place)
    (h : write_datum w c db p = .ok x) : Kept 6 w x := by
  unfold write_datum at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  exact kept_fields (α := α) _ _ _ (m3_write_datum_fields (α := α) _ _ _ _ _ (by assumption))

theorem m3_write_plain_datum_fields (w x : Writer) (c : PlainDatum) (db : Db) (p : Place)
    (h : write_plain_datum_fields w c db p = .ok x) : Kept 2 w x := by
  unfold write_plain_datum_fields at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals steps4

attribute [local irreducible] write_datum write_plain_datum_fields

theorem m3_write_plain_datum_object (w x : Writer) (c : PlainDatum) (db : Db) (p : Place)
    (h : write_plain_datum_object w c db p = .ok x) : Kept 3 w x := by
  unfold write_plain_datum_object at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  exact kept_fields (α := α) _ _ _ (m3_write_plain_datum_fields (α := α) _ _ _ _ _ (by assumption))

theorem m3_write_vertical_datum_members (w x : Writer) (c : VerticalReferenceFrame α) (db : Db) (p : Place)
    (h : write_vertical_datum_members w c db p = .ok x) : Kept 5 w x := by
  unfold write_vertical_datum_members at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals steps4

attribute [local irreducible] write_plain_datum_object write_vertical_datum_members

theorem m3_write_vertical_datum (w x : Writer) (c : VerticalReferenceFrame α) (db : Db) (p : Place)
    (h : write_vertical_datum w c db p = .ok x) : Kept 6 w x := by
  unfold write_vertical_datum at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  exact kept_fields (α := α) _ _ _ (m3_write_vertical_datum_members (α := α) _ _ _ _ _ (by assumption))

theorem m3_write_ensemble_members (w x : Writer) (c : DatumEnsemble α) (db : Db)
    (h : write_ensemble_members w c db = .ok x) : Kept 5 w x := by
  unfold write_ensemble_members at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  next v hv =>
  have k : Kept 5 w (Writer.end_array (α := α) v) := by
    apply kept_array (α := α)
    · refine kept_loop_ok _ _ _ _ _ ?_ hv
      intro x s r hr
      have m : ∀ n i, Kept 4 s
          (Writer.end_object (α := α) (write_id (write_name (α := α) (Writer.start_object (α := α) s) n) i db)) :=
        fun n i => (kept_fields (α := α) 2 _ _ (((m3_write_name (α := α) _ _).mono (by decide)).trans
          (m3_write_id (α := α) _ _ _))).mono (by decide)
      repeat' split at hr
      any_goals (cases hr; exact ⟨_, rfl, m _ _⟩)
      all_goals simp_all [throw, throwThe, MonadExceptOf.throw]
    · steps4
  repeat' split at h
  all_goals cases h
  all_goals
    refine Kept.trans ?_ (Kept.mono (m3_write_id (α := α) _ _ _) (by decide))
    refine Kept.trans ?_ (kept_string (α := α) _ _ _)
    refine Kept.trans ?_ (kept_key (α := α) _ _ _)
    try refine Kept.trans ?_ (Kept.mono (m3_write_ellipsoid (α := α) _ _ _ _) (by decide))
    try refine Kept.trans ?_ (kept_key (α := α) _ _ _)
    exact k

attribute [local irreducible] write_ensemble_members write_vertical_datum

theorem m3_write_ensemble (w x : Writer) (c : DatumEnsemble α) (db : Db)
    (h : write_ensemble w c db = .ok x) : Kept 6 w x := by
  unfold write_ensemble at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  exact kept_fields (α := α) _ _ _ (m3_write_ensemble_members (α := α) _ _ _ _ (by assumption))

attribute [local irreducible] write_ensemble

theorem m3_write_datum_or_ensemble (w x : Writer) (d : Option (GeodeticReferenceFrame α)) (c : Option (DatumEnsemble α))
    (db : Db) (p : Chain) (h : write_datum_or_ensemble w d c db p = .ok x) : Kept 6 w x := by
  unfold write_datum_or_ensemble at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  · exact (kept_key (α := α) _ _ _).trans (m3_write_datum (α := α) _ _ _ _ _ (by assumption))
  · exact (kept_key (α := α) _ _ _).trans (m3_write_ensemble (α := α) _ _ _ _ (by assumption))
  · exact Kept.refl _ _

attribute [local irreducible] write_datum_or_ensemble

local macro "steps5" : tactic => `(tactic| repeat' first
  | exact Kept.refl _ _
  | refine Kept.trans ?_ (kept_key (α := α) _ _ _)
  | refine Kept.trans ?_ (kept_string (α := α) _ _ _)
  | refine Kept.trans ?_ (Kept.mono (m3_write_name (α := α) _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_deformation_models (α := α) _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_id_if (α := α) _ _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_base (α := α) _ _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_usage (α := α) _ _ _ _) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_datum_or_ensemble (α := α) _ _ _ _ _ _ (by assumption)) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_cs (α := α) _ _ _ _ _ (by assumption)) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_system (α := α) _ _ _ _ _ (by assumption)) (by decide))
  | refine Kept.trans ?_ (Kept.mono (m3_write_plain_datum_object (α := α) _ _ _ _ _ (by assumption)) (by decide)))

theorem m3_write_geocentric (w x : Writer) (c : GeocentricCRS α) (db : Db) (p : Place)
    (h : write_geocentric w c db p = .ok x) : Kept 7 w x := by
  unfold write_geocentric at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  steps5

theorem m3_write_geographic (w x : Writer) (c : GeographicCRS α) (db : Db) (p : Place)
    (h : write_geographic w c db p = .ok x) : Kept 7 w x := by
  unfold write_geographic at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  steps5

theorem m3_write_spherical (w x : Writer) (c : SphericalGeodeticCRS α) (db : Db) (p : Place)
    (h : write_spherical w c db p = .ok x) : Kept 7 w x := by
  unfold write_spherical at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  steps5

theorem m3_write_engineering (w x : Writer) (c : EngineeringCRS α) (db : Db) (p : Place)
    (h : write_engineering w c db p = .ok x) : Kept 7 w x := by
  unfold write_engineering at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  steps5

theorem m3_write_parametric (w x : Writer) (c : Gen.iso19111.niche.ParametricCRS α) (db : Db) (p : Place)
    (h : write_parametric w c db p = .ok x) : Kept 7 w x := by
  unfold write_parametric at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  steps5

theorem m3_write_temporal (w x : Writer) (c : Gen.iso19111.niche.TemporalCRS α) (db : Db) (p : Place)
    (h : write_temporal w c db p = .ok x) : Kept 7 w x := by
  unfold write_temporal at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals steps5

attribute [local irreducible] write_geocentric write_geographic write_spherical

theorem thrown (e : FactoryError) (v : Unit) (h : (throw e : Except FactoryError Unit) = .ok v) : False := by cases h

theorem m3_write_projected (w x : Writer) (c : ProjectedCRS α) (db : Db) (p : Place)
    (h : write_projected w c db p = .ok x) : Kept 8 w x := by
  unfold write_projected at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals
    refine Kept.trans ?_ (Kept.mono (m3_write_base (α := α) _ _ _ _) (by decide))
    refine Kept.trans ?_ (Kept.mono (m3_write_cs (α := α) _ _ _ _ _ (by assumption)) (by decide))
    refine Kept.trans ?_ (kept_key (α := α) _ _ _)
    refine Kept.trans ?_ (Kept.mono (m3_write_conversion (α := α) _ _ _ _ _ (by assumption)) (by decide))
    refine Kept.trans ?_ (kept_key (α := α) _ _ _)
    apply kept_object (α := α)
    · first
      | exact m3_write_geographic (α := α) _ _ _ _ _ (by assumption)
      | exact m3_write_geocentric (α := α) _ _ _ _ _ (by assumption)
      | exact m3_write_spherical (α := α) _ _ _ _ _ (by assumption)
    · steps5

attribute [local irreducible] write_projected

theorem m3_write_derived_projected (w x : Writer) (c : DerivedProjectedCRS α) (db : Db) (p : Place)
    (h : write_derived_projected w c db p = .ok x) : Kept 9 w x := by
  unfold write_derived_projected at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  refine Kept.trans ?_ (Kept.mono (m3_write_id_if (α := α) _ _ _ _) (by decide))
  refine Kept.trans ?_ (Kept.mono (m3_write_usage (α := α) _ _ _ _) (by decide))
  refine Kept.trans ?_ (Kept.mono (m3_write_system (α := α) _ _ _ _ _ (by assumption)) (by decide))
  refine Kept.trans ?_ (kept_key (α := α) _ _ _)
  refine Kept.trans ?_ (Kept.mono (m3_write_deriving_conversion (α := α) _ _ _ _ _ (by assumption)) (by decide))
  apply kept_object (α := α)
  · exact m3_write_projected (α := α) _ _ _ _ _ (by assumption)
  · steps5

end ProjModel.M3JsonClosed
