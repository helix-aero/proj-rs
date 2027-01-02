import ProjProofs.Iso.M3JsonClosed
import ProjProofs.Iso.TxJsonWriter
import ProjModel.Gen.iso19111.json.s17
import ProjModel.Gen.iso19111.model.s20
import ProjModel.Gen.iso19111.factory.s20
import ProjModel.Gen.iso19111.json_read.s20

/-! # The PROJJSON writer writes JSON

The grammar of RFC 8259 is written here as an inductive definition, apart from the writer. The writers of the model are
shown to give texts of this grammar: every object and array is closed, members have a name and a value, commas stand
between two members and nowhere else. -/

namespace ProjModel.N5JsonText

open ProjModel Gen.iso19111.json Gen.iso19111.model

variable {α : Type} [Num α]

/-- Spaces and line ends. -/
def Blank (s : String) : Prop := ∀ c ∈ s.toList, c = ' ' ∨ c = '\n'

/-- A string between quotes, its special characters escaped (`TxJsonWriter` proves that it reads back the same). -/
def quoted (t : String) : String := String.ofList ('"' :: (t.toList.flatMap TxJsonWriter.esc ++ ['"']))

variable (α) in
mutual
/-- A JSON value: a string, a number, an object or an array. `real` is the text the writer gives to a floating number. -/
inductive Value : String → Prop
  | string (t : String) : Value (quoted t)
  | real (x : α) : Value (format_json_number x)
  | whole (i : ℤ) : Value (toString i)
  | digits (t : String) (h : is_integer_token (α := α) t = true) : Value t
  | decimal (t : String) (h : is_number_token (α := α) t = true) : Value t
  | noMember : Value ("{" ++ "}")
  | object (m b : String) (hm : Members m) (hb : Blank b) : Value ("{" ++ m ++ b ++ "}")
  | noItem : Value ("[" ++ "]")
  | array (m b : String) (hm : Items m) (hb : Blank b) : Value ("[" ++ m ++ b ++ "]")
/-- One or more `"name": value`, with a comma between two of them. -/
inductive Members : String → Prop
  | one (a n b v : String) (ha : Blank a) (hb : Blank b) (hv : Value v) : Members (a ++ quoted n ++ ":" ++ b ++ v)
  | more (m n : String) (hm : Members m) (hn : Members n) : Members (m ++ "," ++ n)
/-- One or more values, with a comma between two of them. -/
inductive Items : String → Prop
  | one (a v : String) (ha : Blank a) (hv : Value v) : Items (a ++ v)
  | more (m n : String) (hm : Items m) (hn : Items n) : Items (m ++ "," ++ n)
end

/-- What is added to a container: nothing, or a list `P`, after a comma when something was there before. -/
def Added (P : String → Prop) (h h' : Bool) (t : String) : Prop :=
  (t = "" ∧ h' = h) ∨ (h' = true ∧ ∃ m, P m ∧ t = (if h then "," else "") ++ m)

/-- From `w`, inside an open container, to `x`: the same container is open, and only a list `P` was added to it. -/
def Fill (P : String → Prop) (w x : Writer) : Prop :=
  ∀ (S : Array Frame) (h : Bool), w.stack = S.push { has_child := h, expect_value := false } →
    ∃ t h', x.out = w.out ++ t ∧ x.stack = S.push { has_child := h', expect_value := false } ∧ Added P h h' t

variable (α) in
/-- From `w`, where a value is awaited, to `x`: exactly one value was written. -/
def Val (w x : Writer) : Prop :=
  ∃ v, Value α v ∧ x.out = (Writer.before_value (α := α) w).out ++ v ∧ x.stack = (Writer.before_value (α := α) w).stack

theorem Fill.refl (P : String → Prop) (w : Writer) : Fill P w w := fun S h e => ⟨"", h, by simp, e, .inl ⟨rfl, rfl⟩⟩

theorem fill_trans {P : String → Prop} (join : ∀ m n, P m → P n → P (m ++ "," ++ n)) {w y x : Writer}
    (h : Fill P w y) (k : Fill P y x) : Fill P w x := by
  intro S b e
  obtain ⟨t, b1, o1, s1, a1⟩ := h S b e
  obtain ⟨u, b2, o2, s2, a2⟩ := k S b1 s1
  refine ⟨t ++ u, b2, by rw [o2, o1, String.append_assoc], s2, ?_⟩
  rcases a1 with ⟨rfl, rfl⟩ | ⟨rfl, m, hm, rfl⟩
  · simpa using a2
  · rcases a2 with ⟨rfl, rfl⟩ | ⟨rfl, n, hn, rfl⟩
    · exact .inr ⟨rfl, m, hm, by simp⟩
    · exact .inr ⟨rfl, m ++ "," ++ n, join m n hm hn, by simp [String.append_assoc]⟩

theorem mem_trans {w y x : Writer} (h : Fill (Members α) w y) (k : Fill (Members α) y x) : Fill (Members α) w x :=
  fill_trans Members.more h k

theorem item_trans {w y x : Writer} (h : Fill (Items α) w y) (k : Fill (Items α) y x) : Fill (Items α) w x :=
  fill_trans Items.more h k

theorem last_index (n : ℕ) : (Int.ofNat (n + 1) - 1).toNat = n := by
  rw [Int.ofNat_eq_natCast]; omega

theorem n5_newline_blank (w : Writer) : ∃ b, Blank b ∧ Writer.newline (α := α) w = { w with out := w.out ++ b } := by
  unfold Writer.newline
  by_cases h : w.pretty = true
  · rw [ite_eq_right (not_not.2 h)]
    refine ⟨_, ?_, by dsimp only [Id.run, pure]; rw [← String.append_singleton, String.append_assoc]⟩
    intro c hc
    simp only [String.toList_append, List.mem_append, String.toList_singleton, List.mem_singleton, String.toList_ofList,
      Array.toList_replicate, List.mem_replicate] at hc
    rcases hc with rfl | ⟨-, rfl⟩
    · exact .inr rfl
    · exact .inl rfl
  · rw [ite_eq_left h]
    exact ⟨"", by intro c hc; simp at hc, by simp [Id.run, pure]⟩

theorem set_last (S : Array Frame) (f k g : Frame) : Rs.setIdx (S.push f) (Int.ofNat (S.push k).size - 1) g = S.push g := by
  rw [Array.size_push, Rs.setIdx, last_index]
  apply Array.ext
  · simp
  · intro i h1 h2
    rw [Array.getElem_setIfInBounds (by rw [Array.size_push] at h2 ⊢; exact h2)]
    split
    · next e => subst e; simp
    · next e =>
      rw [Array.size_push] at h2
      have h3 : i < S.size := by omega
      rw [Array.getElem_push_lt h3, Array.getElem_push_lt h3]

theorem get_last (S : Array Frame) (f k : Frame) : Rs.idx (S.push f) (Int.ofNat (S.push k).size - 1) = f := by
  rw [Array.size_push, Rs.idx, last_index]
  simp

theorem in_last (S : Array Frame) (f : Frame) :
    0 ≤ Int.ofNat (S.push f).size - 1 ∧ Int.ofNat (S.push f).size - 1 < Int.ofNat (S.push f).size := by
  rw [Array.size_push]; constructor <;> simp only [Int.ofNat_eq_natCast] <;> omega

theorem n5_separator_eq (w : Writer) (S : Array Frame) (h e : Bool)
    (k : w.stack = S.push { has_child := h, expect_value := e }) :
    ∃ b, Blank b ∧ (Writer.separator (α := α) w).out = w.out ++ (if h then "," else "") ++ b ∧
      (Writer.separator (α := α) w).stack = S.push { has_child := true, expect_value := false } := by
  unfold Writer.separator
  simp only [Id.run, pure, k, in_last, and_self, ite_true, set_last, get_last, Array.back?_push, Option.map_some,
    Option.getD_some]
  cases h
  · obtain ⟨b, hb, e⟩ := n5_newline_blank (α := α)
      { w with stack := S.push { has_child := true, expect_value := false } }
    exact ⟨b, hb, by simp [e], by simp [e]⟩
  · obtain ⟨b, hb, e⟩ := n5_newline_blank (α := α)
      { w with stack := S.push { has_child := true, expect_value := false }, out := w.out.push ',' }
    exact ⟨b, hb, by simp only [ite_true]; rw [e]; exact congrArg (· ++ b) (String.append_singleton).symm, by simp [e]⟩

theorem n5_before_member (w : Writer) (S : Array Frame) (h : Bool)
    (k : w.stack = S.push { has_child := h, expect_value := true }) :
    (Writer.before_value (α := α) w).out = w.out ∧
      (Writer.before_value (α := α) w).stack = S.push { has_child := h, expect_value := false } := by
  unfold Writer.before_value
  simp only [Id.run, pure, k, in_last, and_self, ite_true, set_last, get_last, Array.back?_push, Option.map_some,
    Option.getD_some]

theorem n5_before_item (w : Writer) (S : Array Frame) (h : Bool)
    (k : w.stack = S.push { has_child := h, expect_value := false }) :
    Writer.before_value (α := α) w = Writer.separator (α := α) w := by
  unfold Writer.before_value
  simp [Id.run, pure, k]

theorem n5_before_top (w : Writer) (k : w.stack = #[]) : Writer.before_value (α := α) w = w := by
  unfold Writer.before_value
  simp [Id.run, pure, k]

theorem string_raw_eq (w : Writer) (t : String) :
    Writer.string_raw (α := α) w t = { w with out := w.out ++ quoted t } := by
  obtain ⟨u, h⟩ := M3JsonClosed.string_raw_frame (α := α) w t
  have k := TxJsonWriter.string_raw_eq (α := α) w t
  rw [h] at k ⊢
  have : w.out ++ u = w.out ++ quoted t := by
    apply String.toList_inj.1
    simpa [quoted, String.toList_append] using k
  rw [this]

theorem n5_key_eq (w : Writer) (n : String) (S : Array Frame) (h : Bool)
    (k : w.stack = S.push { has_child := h, expect_value := false }) :
    ∃ a b, Blank a ∧ Blank b ∧
      (Writer.key (α := α) w n).out = w.out ++ (if h then "," else "") ++ a ++ quoted n ++ ":" ++ b ∧
      (Writer.key (α := α) w n).stack = S.push { has_child := true, expect_value := true } := by
  obtain ⟨a, ha, o, s⟩ := n5_separator_eq (α := α) w S h false k
  unfold Writer.key
  simp only [Id.run, pure, string_raw_eq, o, s, in_last, and_self, ite_true, set_last, get_last]
  refine ⟨a, if (Writer.separator (α := α) w).pretty = true then " " else "", ha, ?_, ?_, ?_⟩
  · intro c hc
    split at hc <;> simp at hc
    exact .inl hc
  · simp only [String.append_assoc]
    cases (Writer.separator (α := α) w).pretty <;> rfl
  · simp only

theorem mem_val {w y x : Writer} {n : String} (k : Fill (Members α) w y) (h : Val α (Writer.key (α := α) y n) x) :
    Fill (Members α) w x := by
  refine mem_trans k ?_
  intro S b e
  obtain ⟨a, c, ha, hc, o, s⟩ := n5_key_eq (α := α) y n S b e
  obtain ⟨v, hv, o2, s2⟩ := h
  obtain ⟨o3, s3⟩ := n5_before_member (α := α) _ _ _ s
  refine ⟨(if b then "," else "") ++ (a ++ quoted n ++ ":" ++ c ++ v), true, ?_, by rw [s2, s3],
    .inr ⟨rfl, _, .one a n c v ha hc hv, rfl⟩⟩
  rw [o2, o3, o]; simp only [String.append_assoc]

theorem item_val {w y x : Writer} (k : Fill (Items α) w y) (h : Val α y x) : Fill (Items α) w x := by
  refine item_trans k ?_
  intro S b e
  obtain ⟨v, hv, o2, s2⟩ := h
  obtain ⟨a, ha, o, s⟩ := n5_separator_eq (α := α) y S b false e
  rw [n5_before_item (α := α) _ _ _ e] at o2 s2
  refine ⟨(if b then "," else "") ++ (a ++ v), true, ?_, by rw [s2, s], .inr ⟨rfl, _, .one a v ha hv, rfl⟩⟩
  rw [o2, o]; simp only [String.append_assoc]

theorem n5_val_string (w : Writer) (t : String) : Val α w (Writer.string (α := α) w t) := by
  unfold Writer.string
  simp only [Id.run, pure, string_raw_eq]
  exact ⟨_, .string t, rfl, rfl⟩

theorem n5_val_number (w : Writer) (x : α) : Val α w (Writer.number (α := α) w x) := ⟨_, .real x, rfl, rfl⟩

theorem val_digits (w : Writer) (t : String) (h : is_integer_token (α := α) t = true) :
    Val α w (Writer.raw_token (α := α) w t) := ⟨_, .digits t h, rfl, rfl⟩

theorem n5_val_decimal (w : Writer) (t : String) (h : is_number_token (α := α) t = true) :
    Val α w (Writer.raw_token (α := α) w t) := ⟨_, .decimal t h, rfl, rfl⟩

theorem val_whole (w : Writer) (i : ℤ) : Val α w (Writer.raw_token (α := α) w (toString i)) := ⟨_, .whole i, rfl, rfl⟩

theorem close_eq (x : Writer) (S : Array Frame) (h : Bool)
    (k : x.stack = S.push { has_child := h, expect_value := false }) :
    ∃ b, Blank b ∧ (h = false → b = "") ∧ (Writer.end_container (α := α) x).out = x.out ++ b ∧
      (Writer.end_container (α := α) x).stack = S := by
  unfold Writer.end_container
  simp only [Id.run, pure, k, Array.back?_push, Option.map_some, Option.getD_some, Array.pop_push]
  cases h
  · exact ⟨"", by intro c hc; simp at hc, fun _ => rfl, by simp, rfl⟩
  · obtain ⟨b, hb, e⟩ := n5_newline_blank (α := α)
      { x with stack := S, indent := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (x.indent - 1)) }
    exact ⟨b, hb, fun h => (by cases h), by simp only [ite_true]; rw [e], by simp only [ite_true]; rw [e]⟩

/-- An object that is opened, filled with members and closed is a value. -/
theorem val_object {w x : Writer} (h : Fill (Members α) (Writer.start_object (α := α) w) x) :
    Val α w (Writer.end_object (α := α) x) := by
  obtain ⟨t, b, o, s, a⟩ := h (Writer.before_value (α := α) w).stack false rfl
  obtain ⟨e, he, hz, oe, se⟩ := close_eq (α := α) x _ _ s
  have o1 : (Writer.end_object (α := α) x).out = (Writer.before_value (α := α) w).out ++ ("{" ++ t ++ e ++ "}") := by
    change (Writer.end_container (α := α) x).out.push '}' = _
    rw [oe, o]
    change ((Writer.before_value (α := α) w).out.push '{' ++ t ++ e).push '}' = _
    simp only [← String.append_singleton, String.append_assoc]; rfl
  rcases a with ⟨rfl, rfl⟩ | ⟨rfl, m, hm, rfl⟩
  · refine ⟨_, .noMember, ?_, se⟩
    rw [o1, hz rfl]; simp
  · refine ⟨_, .object m e hm he, ?_, se⟩
    rw [o1]; simp

theorem val_array {w x : Writer} (h : Fill (Items α) (Writer.start_array (α := α) w) x) :
    Val α w (Writer.end_array (α := α) x) := by
  obtain ⟨t, b, o, s, a⟩ := h (Writer.before_value (α := α) w).stack false rfl
  obtain ⟨e, he, hz, oe, se⟩ := close_eq (α := α) x _ _ s
  have o1 : (Writer.end_array (α := α) x).out = (Writer.before_value (α := α) w).out ++ ("[" ++ t ++ e ++ "]") := by
    change (Writer.end_container (α := α) x).out.push ']' = _
    rw [oe, o]
    change ((Writer.before_value (α := α) w).out.push '[' ++ t ++ e).push ']' = _
    simp only [← String.append_singleton, String.append_assoc]; rfl
  rcases a with ⟨rfl, rfl⟩ | ⟨rfl, m, hm, rfl⟩
  · refine ⟨_, .noItem, ?_, se⟩
    rw [o1, hz rfl]; simp
  · refine ⟨_, .array m e hm he, ?_, se⟩
    rw [o1]; simp

theorem item_loop {β : Type} (w a : Writer) (l : Array β) (f : β → Writer → Id (ForInStep Writer))
    (h : Fill (Items α) w a) (hf : ∀ x s, ∃ t, f x s = ForInStep.yield t ∧ Fill (Items α) s t) :
    Fill (Items α) w (forIn (m := Id) l a f) := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing a with
  | nil => exact h
  | cons c l ih =>
    obtain ⟨t, h1, h2⟩ := hf c a
    rw [List.forIn_cons, h1]
    exact ih t (item_trans h h2)

theorem item_loop_ok {β : Type} {a b : Writer} {l : Array β} {f : β → Writer → Except FactoryError (ForInStep Writer)}
    (h : forIn l a f = .ok b) (hf : ∀ x s r, f x s = .ok r → ∃ t, r = ForInStep.yield t ∧ Fill (Items α) s t) :
    Fill (Items α) a b := by
  rw [← Array.forIn_toList] at h
  generalize l.toList = l at h
  induction l generalizing a with
  | nil => rw [List.forIn_nil] at h; injection h with h; subst h; exact Fill.refl _ _
  | cons c l ih =>
    rw [List.forIn_cons] at h
    cases e : f c a with
    | error x => rw [e] at h; cases h
    | ok r =>
      obtain ⟨t, rfl, h2⟩ := hf c a r e
      rw [e] at h
      exact item_trans h2 (ih h)

/-! ## Members with a value of each kind -/

theorem mem_string {w y : Writer} {n t : String} (k : Fill (Members α) w y) :
    Fill (Members α) w (Writer.string (α := α) (Writer.key (α := α) y n) t) := mem_val k (n5_val_string _ _)

theorem mem_number {w y : Writer} {n : String} {t : α} (k : Fill (Members α) w y) :
    Fill (Members α) w (Writer.number (α := α) (Writer.key (α := α) y n) t) := mem_val k (n5_val_number _ _)

theorem mem_object {w y x : Writer} {n : String}
    (h : Fill (Members α) (Writer.start_object (α := α) (Writer.key (α := α) y n)) x) (k : Fill (Members α) w y) :
    Fill (Members α) w (Writer.end_object (α := α) x) := mem_val k (val_object h)

theorem mem_array {w y x : Writer} {n : String}
    (h : Fill (Items α) (Writer.start_array (α := α) (Writer.key (α := α) y n)) x) (k : Fill (Members α) w y) :
    Fill (Members α) w (Writer.end_array (α := α) x) := mem_val k (val_array h)

theorem item_object {w y x : Writer} (h : Fill (Members α) (Writer.start_object (α := α) y) x) (k : Fill (Items α) w y) :
    Fill (Items α) w (Writer.end_object (α := α) x) := item_val k (val_object h)

attribute [local irreducible] Writer.key Writer.string Writer.raw_token Writer.number Writer.start_object
  Writer.end_object Writer.start_array Writer.end_array

local notation "Mem" => Fill (Members α)

theorem t_write_code (w : Writer) (c : String) : Val α w (write_code (α := α) w c) := by
  unfold write_code; simp only [Id.run, pure]; split
  · exact val_digits _ _ (by assumption)
  · exact n5_val_string _ _

attribute [local irreducible] write_code

theorem t_write_id_code (w : Writer) (s c : String) : Mem w (write_id_code (α := α) w s c) := by
  unfold write_id_code; simp only [Id.run, pure]
  exact mem_object (mem_val (mem_string (Fill.refl _ _)) (t_write_code _ _)) (Fill.refl _ _)

theorem t_write_name (w : Writer) (s : String) : Mem w (write_name (α := α) w s) := by
  unfold write_name; simp only [Id.run, pure]; split <;> exact mem_string (Fill.refl _ _)

attribute [local irreducible] write_id_code write_name

local macro "fill1" : tactic => `(tactic| repeat' first
  | exact Fill.refl _ _
  | refine mem_string ?_
  | refine mem_number ?_
  | refine mem_trans ?_ (t_write_id_code _ _ _)
  | refine mem_trans ?_ (t_write_name _ _)
  | apply mem_object
  | apply item_object
  | apply mem_array)

theorem t_write_temporal_extent (w : Writer) (a b : Option String) : Mem w (write_temporal_extent (α := α) w a b) := by
  unfold write_temporal_extent; simp only [Id.run, pure]; repeat' split
  all_goals fill1

theorem t_write_deformation_models (w : Writer) (m : Option String) : Mem w (write_deformation_models (α := α) w m) := by
  unfold write_deformation_models; simp only [Id.run, pure]; split <;> fill1

theorem t_write_unit_object (w : Writer) (u : UnitOfMeasure α) (p : Place) : Val α w (write_unit_object w u p) := by
  unfold write_unit_object; simp only [Id.run, pure]; split <;> apply val_object <;> fill1

theorem t_write_method (w : Writer) (x : OperationMethod α) : Val α w (write_method w x) := by
  unfold write_method; simp only [Id.run, pure]; split <;> apply val_object <;> fill1

attribute [local irreducible] write_temporal_extent write_deformation_models write_unit_object write_method

theorem t_write_parameter (w : Writer) (x : Parameter α) (c : Chain) : Val α w (write_parameter w x c) := by
  unfold write_parameter; simp only [Id.run, pure]; repeat' split
  all_goals apply val_object
  all_goals fill1
  all_goals first
    | refine mem_val ?_ (t_write_unit_object _ _ _)
    | refine mem_val ?_ (val_whole _ _)
  all_goals fill1

theorem t_write_vertical_extent (w : Writer) (x : VerticalExtent α) : Mem w (write_vertical_extent w x) := by
  unfold write_vertical_extent; simp only [Id.run, pure]; split
  · apply mem_object
    · refine mem_val ?_ (t_write_unit_object _ _ _)
      fill1
    · fill1
  · fill1

theorem t_write_angle (w : Writer) (x : Measure α) (p : Place) : Val α w (write_angle w x p) := by
  unfold write_angle; simp only [Id.run, pure]; split
  · exact n5_val_number _ _
  · apply val_object
    refine mem_val ?_ (t_write_unit_object _ _ _)
    fill1

theorem t_write_length (w : Writer) (k : String) (x : Measure α) (p : Place) : Mem w (write_length w k x p) := by
  unfold write_length; simp only [Id.run, pure]; split
  · fill1
  · apply mem_object
    · refine mem_val ?_ (t_write_unit_object _ _ _)
      fill1
    · fill1

theorem t_write_anchor {w x : Writer} {a : Option String} {e : Option α} (h : write_anchor w a e = .ok x) : Mem w x := by
  unfold write_anchor at h; simp only [pure, Except.pure] at h; repeat' split at h
  all_goals
    injection h with h; subst h
    fill1

attribute [local irreducible] write_parameter write_vertical_extent write_angle write_length write_anchor

local macro "fill2" : tactic => `(tactic| repeat' first
  | exact Fill.refl _ _
  | refine mem_string ?_
  | refine mem_number ?_
  | refine mem_val ?_ (t_write_unit_object _ _ _)
  | refine mem_val ?_ (t_write_angle _ _ _)
  | refine mem_trans ?_ (t_write_vertical_extent _ _)
  | refine mem_trans ?_ (t_write_temporal_extent _ _ _)
  | apply mem_object
  | apply mem_array)

theorem t_write_axis_members (w : Writer) (x : Axis α) (c : Chain) : Mem w (write_axis_members w x c) := by
  unfold write_axis_members; simp only [Id.run, pure]
  repeat' split
  all_goals fill2

theorem t_write_domain_members (w : Writer) (x : ObjectDomain α) : Mem w (write_domain_members w x) := by
  unfold write_domain_members; simp only [Id.run, pure]
  repeat' split
  all_goals fill2

attribute [local irreducible] write_axis_members write_domain_members

theorem t_write_axis (w : Writer) (x : Axis α) (c : Chain) : Val α w (write_axis w x c) := by
  unfold write_axis; simp only [Id.run, pure]
  exact val_object (t_write_axis_members _ _ _)

theorem t_write_usage (w : Writer) (x : Array (ObjectDomain α)) (v : Option (VerticalExtent α)) (p : Place) :
    Mem w (write_usage w x v p) := by
  unfold write_usage; simp only [Id.run, pure, bind]
  repeat' split
  any_goals (refine mem_trans ?_ (t_write_vertical_extent _ _))
  any_goals (refine mem_trans ?_ (t_write_domain_members _ _))
  any_goals exact Fill.refl _ _
  apply mem_array
  · exact item_loop _ _ _ _ (Fill.refl _ _)
      (fun x s => ⟨_, rfl, item_object (t_write_domain_members _ _) (Fill.refl _ _)⟩)
  · exact Fill.refl _ _

local notation "Db" => Gen.iso19111.factory.DatabaseContext α

theorem t_write_identifier (w : Writer) (i : Identifier) (db : Db) : Val α w (write_identifier w i db) := by
  unfold write_identifier; simp only [Id.run, pure]
  repeat' split
  all_goals
    apply val_object
    fill1
    try
      refine mem_val ?_ (n5_val_decimal _ _ (by assumption))
    refine mem_val ?_ (t_write_code _ _)
    fill1

attribute [local irreducible] write_identifier write_usage write_axis

theorem t_write_id (w : Writer) (i : Array Identifier) (db : Db) : Mem w (write_id w i db) := by
  unfold write_id; simp only [Id.run, pure, bind]
  repeat' split
  · exact Fill.refl _ _
  · exact mem_val (Fill.refl _ _) (t_write_identifier _ _ _)
  · apply mem_array
    · exact item_loop _ _ _ _ (Fill.refl _ _)
        (fun x s => ⟨_, rfl, item_val (Fill.refl _ _) (t_write_identifier _ _ _)⟩)
    · exact Fill.refl _ _

attribute [local irreducible] write_id

theorem t_write_id_if (w : Writer) (p : Place) (i : Array Identifier) (db : Db) : Mem w (write_id_if w p i db) := by
  unfold write_id_if; simp only [Id.run, pure]
  split
  · exact t_write_id _ _ _
  · exact Fill.refl _ _

attribute [local irreducible] write_id_if

theorem t_write_base (w : Writer) (i : Identified α) (p : Place) (db : Db) : Mem w (write_base w i p db) := by
  unfold write_base; simp only [Id.run, pure]
  have h := mem_trans (t_write_usage w i.domains i.vertical_extent p)
    (t_write_id_if (write_usage w i.domains i.vertical_extent p) p i.identifiers db)
  split
  · exact mem_string h
  · exact h

attribute [local irreducible] write_base

local macro "fill4" : tactic => `(tactic| repeat' first
  | exact Fill.refl _ _
  | refine mem_string ?_
  | refine mem_number ?_
  | refine mem_trans ?_ (t_write_name _ _)
  | refine mem_trans ?_ (t_write_id_if _ _ _ _)
  | refine mem_trans ?_ (t_write_id _ _ _)
  | refine mem_trans ?_ (t_write_base _ _ _ _)
  | refine mem_trans ?_ (t_write_usage _ _ _ _)
  | refine mem_trans ?_ (t_write_length _ _ _ _)
  | refine mem_val ?_ (t_write_angle _ _ _)
  | refine mem_val ?_ (t_write_method _ _)
  | refine mem_trans ?_ (t_write_temporal_extent _ _ _)
  | refine mem_trans ?_ (t_write_deformation_models _ _)
  | refine mem_trans ?_ (t_write_anchor (by assumption)))

theorem t_write_ellipsoid_members (w : Writer) (x : Ellipsoid α) (db : Db) (p : Place) :
    Mem w (write_ellipsoid_members w x db p) := by
  unfold write_ellipsoid_members; simp only [Id.run, pure]
  repeat' split
  all_goals fill4

theorem t_write_meridian_members (w : Writer) (x : PrimeMeridian α) (db : Db) (p : Place) :
    Mem w (write_meridian_members w x db p) := by
  unfold write_meridian_members; simp only [Id.run, pure]
  repeat' split
  all_goals fill4

attribute [local irreducible] write_ellipsoid_members write_meridian_members

theorem t_write_ellipsoid (w : Writer) (x : Ellipsoid α) (db : Db) (p : Place) : Val α w (write_ellipsoid w x db p) := by
  unfold write_ellipsoid; simp only [Id.run, pure]
  exact val_object (t_write_ellipsoid_members _ _ _ _)

theorem t_write_meridian (w : Writer) (x : PrimeMeridian α) (db : Db) (p : Place) : Val α w (write_meridian w x db p) := by
  unfold write_meridian; simp only [Id.run, pure]
  exact val_object (t_write_meridian_members _ _ _ _)

theorem t_write_conversion_members (w : Writer) (x : Conversion α) (db : Db) (p : Place) :
    Mem w (write_conversion_members w x db p) := by
  unfold write_conversion_members; simp only [Id.run, pure, bind]
  have loop : ∀ (l : Array (Parameter α)) (a : Writer),
      Fill (Items α) a (forIn (m := Id) l a fun y s => ForInStep.yield (write_parameter s y p.chain)) := fun l a =>
    item_loop _ _ _ _ (Fill.refl _ _) (fun x s => ⟨_, rfl, item_val (Fill.refl _ _) (t_write_parameter _ _ _)⟩)
  repeat' split
  all_goals refine mem_trans ?_ (t_write_id_if _ _ _ _)
  any_goals (fill4; done)
  all_goals
    apply mem_array
    · try refine item_val ?_ (t_write_parameter _ _ _)
      exact loop _ _
    · fill4

attribute [local irreducible] write_ellipsoid write_meridian write_conversion_members

theorem t_write_conversion {w x : Writer} {c : Conversion α} {db : Db} {p : Place}
    (h : write_conversion w c db p = .ok x) : Val α w x := by
  unfold write_conversion at h; simp only [pure, Except.pure] at h
  injection h with h; subst h
  exact val_object (t_write_conversion_members _ _ _ _)

attribute [local irreducible] write_conversion

theorem t_write_deriving_conversion {w x : Writer} {c : Conversion α} {db : Db} {p : Place}
    (h : write_deriving_conversion w c db p = .ok x) : Mem w x := by
  unfold write_deriving_conversion at h; simp only [bind, Except.bind, pure, Except.pure, Except.map] at h
  repeat' split at h
  all_goals cases h
  · exact mem_val (Fill.refl _ _) (t_write_conversion (by assumption))
  · simp_all

theorem t_write_cs {w x : Writer} {c : SystemParts α} {db : Db} {p : Chain} (h : write_cs w c db p = .ok x) : Val α w x := by
  unfold write_cs at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  next v hv =>
  injection h with h; subst h
  apply val_object
  refine mem_trans ?_ (t_write_id_if _ _ _ _)
  apply mem_array
  · refine item_loop_ok hv ?_
    intro x s r hr
    injection hr with hr
    exact ⟨_, hr.symm, item_val (Fill.refl _ _) (t_write_axis _ _ _)⟩
  · fill4

attribute [local irreducible] write_deriving_conversion write_cs

theorem t_write_system {w x : Writer} {c : CoordinateSystem α} {db : Db} {p : Chain}
    (h : write_system w c db p = .ok x) : Val α w x := by
  unfold write_system at h; simp only [bind, Except.bind, pure, Except.pure, Except.map] at h
  repeat' split at h
  all_goals cases h
  · exact t_write_cs (by assumption)
  · simp_all

theorem t_write_datum_fields {w x : Writer} {c : GeodeticReferenceFrame α} {db : Db} {p : Place}
    (h : write_datum_fields w c db p = .ok x) : Mem w x := by
  unfold write_datum_fields at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals
    fill4
    try refine mem_val ?_ (t_write_meridian _ _ _ _)
    refine mem_val ?_ (t_write_ellipsoid _ _ _ _)
    fill4

attribute [local irreducible] write_system write_datum_fields

theorem t_write_datum {w x : Writer} {c : GeodeticReferenceFrame α} {db : Db} {p : Place}
    (h : write_datum w c db p = .ok x) : Val α w x := by
  unfold write_datum at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  exact val_object (t_write_datum_fields (by assumption))

theorem t_write_plain_datum_fields {w x : Writer} {c : PlainDatum} {db : Db} {p : Place}
    (h : write_plain_datum_fields w c db p = .ok x) : Mem w x := by
  unfold write_plain_datum_fields at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals fill4

attribute [local irreducible] write_datum write_plain_datum_fields

theorem t_write_plain_datum_object {w x : Writer} {c : PlainDatum} {db : Db} {p : Place}
    (h : write_plain_datum_object w c db p = .ok x) : Val α w x := by
  unfold write_plain_datum_object at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  exact val_object (t_write_plain_datum_fields (by assumption))

theorem t_write_vertical_datum_members {w x : Writer} {c : VerticalReferenceFrame α} {db : Db} {p : Place}
    (h : write_vertical_datum_members w c db p = .ok x) : Mem w x := by
  unfold write_vertical_datum_members at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals fill4

attribute [local irreducible] write_plain_datum_object write_vertical_datum_members

theorem t_write_vertical_datum {w x : Writer} {c : VerticalReferenceFrame α} {db : Db} {p : Place}
    (h : write_vertical_datum w c db p = .ok x) : Val α w x := by
  unfold write_vertical_datum at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  exact val_object (t_write_vertical_datum_members (by assumption))

theorem t_write_ensemble_members {w x : Writer} {c : DatumEnsemble α} {db : Db} {p : Chain}
    (h : write_ensemble_members w c db p = .ok x) : Mem w x := by
  unfold write_ensemble_members at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  next v hv =>
  have k : Mem w (Writer.end_array (α := α) v) := by
    apply mem_array
    · refine item_loop_ok hv ?_
      intro x s r hr
      have m : ∀ n i, Fill (Items α) s
          (Writer.end_object (α := α) (write_id (write_name (α := α) (Writer.start_object (α := α) s) n) i db)) :=
        fun n i => item_object (mem_trans (t_write_name _ _) (t_write_id _ _ _)) (Fill.refl _ _)
      repeat' split at hr
      any_goals (cases hr; exact ⟨_, rfl, m _ _⟩)
      all_goals simp_all [throw, throwThe, MonadExceptOf.throw]
    · fill4
  repeat' split at h
  all_goals cases h
  all_goals
    refine mem_trans ?_ (t_write_id _ _ _)
    refine mem_string ?_
    try refine mem_val ?_ (t_write_ellipsoid _ _ _ _)
    exact k

attribute [local irreducible] write_ensemble_members write_vertical_datum

theorem t_write_ensemble {w x : Writer} {c : DatumEnsemble α} {db : Db} {p : Chain} (h : write_ensemble w c db p = .ok x) : Val α w x := by
  unfold write_ensemble at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  exact val_object (t_write_ensemble_members (by assumption))

attribute [local irreducible] write_ensemble

theorem t_write_datum_or_ensemble {w x : Writer} {d : Option (GeodeticReferenceFrame α)} {c : Option (DatumEnsemble α)}
    {db : Db} {p : Chain} (h : write_datum_or_ensemble w d c db p = .ok x) : Mem w x := by
  unfold write_datum_or_ensemble at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  · exact mem_val (Fill.refl _ _) (t_write_datum (by assumption))
  · exact mem_val (Fill.refl _ _) (t_write_ensemble (by assumption))
  · exact Fill.refl _ _

attribute [local irreducible] write_datum_or_ensemble

local macro "fill5" : tactic => `(tactic| repeat' first
  | exact Fill.refl _ _
  | refine mem_string ?_
  | refine mem_trans ?_ (t_write_name _ _)
  | refine mem_trans ?_ (t_write_deformation_models _ _)
  | refine mem_trans ?_ (t_write_id_if _ _ _ _)
  | refine mem_trans ?_ (t_write_base _ _ _ _)
  | refine mem_trans ?_ (t_write_usage _ _ _ _)
  | refine mem_trans ?_ (t_write_datum_or_ensemble (by assumption))
  | refine mem_val ?_ (t_write_cs (by assumption))
  | refine mem_val ?_ (t_write_system (by assumption))
  | refine mem_val ?_ (t_write_plain_datum_object (by assumption)))

/-! ## The CRSs -/

theorem t_write_geocentric {w x : Writer} {c : GeocentricCRS α} {db : Db} {p : Place}
    (h : write_geocentric w c db p = .ok x) : Mem w x := by
  unfold write_geocentric at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  fill5

theorem t_write_geographic {w x : Writer} {c : GeographicCRS α} {db : Db} {p : Place}
    (h : write_geographic w c db p = .ok x) : Mem w x := by
  unfold write_geographic at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  fill5

theorem t_write_spherical {w x : Writer} {c : SphericalGeodeticCRS α} {db : Db} {p : Place}
    (h : write_spherical w c db p = .ok x) : Mem w x := by
  unfold write_spherical at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  fill5

theorem t_write_engineering {w x : Writer} {c : EngineeringCRS α} {db : Db} {p : Place}
    (h : write_engineering w c db p = .ok x) : Mem w x := by
  unfold write_engineering at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  fill5

theorem t_write_parametric {w x : Writer} {c : Gen.iso19111.niche.ParametricCRS α} {db : Db} {p : Place}
    (h : write_parametric w c db p = .ok x) : Mem w x := by
  unfold write_parametric at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  fill5

theorem t_write_temporal {w x : Writer} {c : Gen.iso19111.niche.TemporalCRS α} {db : Db} {p : Place}
    (h : write_temporal w c db p = .ok x) : Mem w x := by
  unfold write_temporal at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  fill5

attribute [local irreducible] write_geographic write_geocentric write_spherical

theorem t_write_projected {w x : Writer} {c : ProjectedCRS α} {db : Db} {p : Place}
    (h : write_projected w c db p = .ok x) : Mem w x := by
  unfold write_projected at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals cases h
  all_goals
    fill5
    refine mem_val ?_ (t_write_conversion (by assumption))
    apply mem_object
    · first
      | exact t_write_geographic (by assumption)
      | exact t_write_geocentric (by assumption)
      | exact t_write_spherical (by assumption)
    · fill5

attribute [local irreducible] write_projected

theorem t_write_derived_projected {w x : Writer} {c : DerivedProjectedCRS α} {db : Db} {p : Place}
    (h : write_derived_projected w c db p = .ok x) : Mem w x := by
  unfold write_derived_projected at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  fill5
  refine mem_trans ?_ (t_write_deriving_conversion (by assumption))
  apply mem_object
  · exact t_write_projected (by assumption)
  · fill5

attribute [local irreducible] write_engineering write_temporal write_parametric write_derived_projected

local notation "Cyc" => write_abridged_transformation.Cycle α

/-- What the writers of the cycle give, when they succeed. -/
structure Writes (c : Cyc) : Prop where
  abridged : ∀ {w t db p s x}, c.iso19111_json_write_abridged_transformation w t db p s = .ok x → Val α w x
  bound : ∀ {w t db p x}, c.iso19111_json_write_bound w t db p = .ok x → Mem w x
  component : ∀ {w t db p a x}, c.iso19111_json_write_component w t db p a = .ok x → Val α w x
  compound : ∀ {w t db p x}, c.iso19111_json_write_compound w t db p = .ok x → Mem w x
  crs : ∀ {w t db p x}, c.iso19111_json_write_crs w t db p = .ok x → Mem w x
  derived : ∀ {w t db p x}, c.iso19111_json_write_derived w t db p = .ok x → Mem w x
  geoid : ∀ {w t db p x}, c.iso19111_json_write_geoid_model w t db p = .ok x → Val α w x
  geoids : ∀ {w t db p x}, c.iso19111_json_write_geoid_models w t db p = .ok x → Mem w x
  vertical : ∀ {w t db p x}, c.iso19111_json_write_vertical w t db p = .ok x → Mem w x

theorem parameters_loop {l : Array (Parameter α)} {c : Chain} {u v : Writer}
    (h : forIn l u (fun y s => (Except.ok (ForInStep.yield (write_parameter s y c)) : Except FactoryError _)) = .ok v) :
    Fill (Items α) u v :=
  item_loop_ok h (fun y s q hq => by cases hq; exact ⟨_, rfl, item_val (Fill.refl _ _) (t_write_parameter _ _ _)⟩)

theorem abridged_once {r : Unit → Cyc} (hr : Writes (r ())) {w x : Writer} {t : Transformation α} {db : Db} {p : Place}
    {s : Option (Crs α)} (h : write_abridged_transformation.once r w t db p s = .ok x) : Val α w x := by
  unfold write_abridged_transformation.once at h
  simp only [bind, Except.bind, pure, Except.pure, Except.map] at h
  split at h
  · split at h
    · split at h <;> cases h
      exact hr.abridged (by assumption)
    · simp_all
  · split at h
    · split at h
      · cases h
      split at h <;> cases h
      apply val_object
      refine mem_trans ?_ (t_write_id_if _ _ _ _)
      apply mem_array
      · exact parameters_loop (by assumption)
      · refine mem_val ?_ (t_write_method _ _)
        refine mem_val ?_ (hr.component (by assumption))
        fill5
    · split at h <;> cases h
      apply val_object
      refine mem_trans ?_ (t_write_id_if _ _ _ _)
      apply mem_array
      · exact parameters_loop (by assumption)
      · refine mem_val ?_ (t_write_method _ _)
        fill5

theorem bound_once {r : Unit → Cyc} (hr : Writes (r ())) {w x : Writer} {t : BoundCRS α} {db : Db} {p : Place}
    (h : write_bound.once r w t db p = .ok x) : Mem w x := by
  unfold write_bound.once at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals
    fill5
    refine mem_val ?_ (hr.abridged (by assumption))
    refine mem_val ?_ (hr.component (by assumption))
    refine mem_val ?_ (hr.component (by assumption))
    fill5

theorem component_once {r : Unit → Cyc} (hr : Writes (r ())) {w x : Writer} {t : Crs α} {db : Db} {p : Chain} {a : Allow}
    (h : write_component.once r w t db p a = .ok x) : Val α w x := by
  unfold write_component.once at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  exact val_object (hr.crs (by assumption))

theorem compound_once {r : Unit → Cyc} (hr : Writes (r ())) {w x : Writer} {t : CompoundCRS α} {db : Db} {p : Place}
    (h : write_compound.once r w t db p = .ok x) : Mem w x := by
  unfold write_compound.once at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  next v hv =>
  cases h
  fill5
  apply mem_array
  · refine item_loop_ok hv ?_
    intro y s q hq
    split at hq <;> cases hq
    exact ⟨_, rfl, item_val (Fill.refl _ _) (hr.component (by assumption))⟩
  · fill5

theorem crs_once {r : Unit → Cyc} (hr : Writes (r ())) {w x : Writer} {t : Crs α} {db : Db} {p : Place}
    (h : write_crs.once r w t db p = .ok x) : Mem w x := by
  unfold write_crs.once at h
  simp only [bind, Except.bind, pure, Except.pure, Except.map] at h
  repeat' split at h
  all_goals try (exfalso; simp_all; done)
  all_goals cases h
  all_goals first
    | exact hr.vertical (by assumption)
    | exact hr.compound (by assumption)
    | exact hr.bound (by assumption)
    | exact hr.derived (by assumption)
    | exact t_write_geographic (by assumption)
    | exact t_write_geocentric (by assumption)
    | exact t_write_spherical (by assumption)
    | exact t_write_projected (by assumption)
    | exact t_write_engineering (by assumption)
    | exact t_write_temporal (by assumption)
    | exact t_write_parametric (by assumption)
    | exact t_write_derived_projected (by assumption)

theorem derived_once {r : Unit → Cyc} (hr : Writes (r ())) {w x : Writer} {t : Gen.iso19111.niche.DerivedCRS α} {db : Db}
    {p : Place} (h : write_derived.once r w t db p = .ok x) : Mem w x := by
  unfold write_derived.once at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  fill5
  refine mem_trans ?_ (t_write_deriving_conversion (by assumption))
  refine mem_val ?_ (hr.component (by assumption))
  fill5

theorem geoid_once {r : Unit → Cyc} (hr : Writes (r ())) {w x : Writer} {t : GeoidModel α} {db : Db} {p : Chain}
    (h : write_geoid_model.once r w t db p = .ok x) : Val α w x := by
  unfold write_geoid_model.once at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals
    apply val_object
    refine mem_trans ?_ (t_write_id _ _ _)
    try refine mem_val ?_ (hr.component (by assumption))
    fill5

theorem geoids_once {r : Unit → Cyc} (hr : Writes (r ())) {w x : Writer} {t : Array (GeoidModel α)} {db : Db} {p : Chain}
    (h : write_geoid_models.once r w t db p = .ok x) : Mem w x := by
  unfold write_geoid_models.once at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h; exact Fill.refl _ _
  split at h
  · split at h <;> cases h
    exact mem_val (Fill.refl _ _) (hr.geoid (by assumption))
  · split at h
    · cases h
    next v hv =>
    cases h
    apply mem_array
    · refine item_loop_ok hv ?_
      intro y s q hq
      split at hq <;> cases hq
      exact ⟨_, rfl, item_val (Fill.refl _ _) (hr.geoid (by assumption))⟩
    · fill5

theorem vertical_once {r : Unit → Cyc} (hr : Writes (r ())) {w x : Writer} {t : VerticalCRS α} {db : Db} {p : Place}
    (h : write_vertical.once r w t db p = .ok x) : Mem w x := by
  unfold write_vertical.once at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals
    fill5
    refine mem_trans ?_ (hr.geoids (by assumption))
    fill5
    try refine mem_val ?_ (t_write_vertical_datum (by assumption))
    try refine mem_val ?_ (t_write_ensemble (by assumption))
    fill5

theorem deep_writes (n : ℕ) : Writes (write_abridged_transformation.deep (α := α) n ()) := by
  induction n with
  | zero => constructor <;> (intros; rename_i h; cases h)
  | succ n ih =>
    exact ⟨abridged_once ih, bound_once ih, component_once ih, compound_once ih, crs_once ih, derived_once ih, geoid_once ih,
      geoids_once ih, vertical_once ih⟩

/-- A CRS of any kind, whatever is nested in it, is written as the members of one JSON object. -/
theorem n5_crs_members {w x : Writer} {c : Crs α} {db : Db} {p : Place} (h : write_crs w c db p = .ok x) :
    Fill (Members α) w x := crs_once (deep_writes _) h

/-- A CRS inside another object is written as one JSON value. -/
theorem n5_component_value {w x : Writer} {c : Crs α} {db : Db} {p : Chain} {a : Allow}
    (h : write_component w c db p a = .ok x) : Val α w x := component_once (deep_writes _) h

theorem n5_vertical_members {w x : Writer} {c : VerticalCRS α} {db : Db} {p : Place} (h : write_vertical w c db p = .ok x) :
    Fill (Members α) w x := vertical_once (deep_writes _) h

theorem n5_compound_members {w x : Writer} {c : CompoundCRS α} {db : Db} {p : Place} (h : write_compound w c db p = .ok x) :
    Fill (Members α) w x := compound_once (deep_writes _) h

theorem n5_bound_members {w x : Writer} {c : BoundCRS α} {db : Db} {p : Place} (h : write_bound w c db p = .ok x) :
    Fill (Members α) w x := bound_once (deep_writes _) h

theorem n5_derived_members {w x : Writer} {c : Gen.iso19111.niche.DerivedCRS α} {db : Db} {p : Place}
    (h : write_derived w c db p = .ok x) : Fill (Members α) w x := derived_once (deep_writes _) h

theorem n5_geoid_models_members {w x : Writer} {c : Array (GeoidModel α)} {db : Db} {p : Chain}
    (h : write_geoid_models w c db p = .ok x) : Fill (Members α) w x := geoids_once (deep_writes _) h

theorem n5_geoid_model_value {w x : Writer} {c : GeoidModel α} {db : Db} {p : Chain}
    (h : write_geoid_model w c db p = .ok x) : Val α w x := geoid_once (deep_writes _) h

theorem n5_abridged_value {w x : Writer} {t : Transformation α} {db : Db} {p : Place} {s : Option (Crs α)}
    (h : write_abridged_transformation w t db p s = .ok x) : Val α w x := abridged_once (deep_writes _) h

/-! ## The operations -/

theorem transformation_once {r : Writer → Transformation α → Db → Place → Except FactoryError Writer}
    (hr : ∀ {w t db p x}, r w t db p = .ok x → Mem w x) {w x : Writer} {t : Transformation α} {db : Db} {p : Place}
    (h : write_transformation.once r w t db p = .ok x) : Mem w x := by
  unfold write_transformation.once at h
  simp only [bind, Except.bind, pure, Except.pure, Except.map] at h
  split at h
  · split at h
    · split at h <;> cases h
      exact hr (by assumption)
    · simp_all
  · repeat' split at h
    all_goals cases h
    all_goals
      fill5
      apply mem_array
      · exact parameters_loop (by assumption)
      · refine mem_val ?_ (t_write_method _ _)
        refine mem_val ?_ (n5_component_value (by assumption))
        try refine mem_val ?_ (n5_component_value (by assumption))
        try refine mem_val ?_ (n5_component_value (by assumption))
        fill5

theorem n5_transformation_members {w x : Writer} {t : Transformation α} {db : Db} {p : Place}
    (h : write_transformation w t db p = .ok x) : Fill (Members α) w x := by
  have hd : ∀ n {w} {t : Transformation α} {db : Db} {p x}, write_transformation.deep n w t db p = .ok x → Mem w x := by
    intro n
    induction n with
    | zero => intro w t db p x h; cases h
    | succ n ih =>
      intro w t db p x h
      exact transformation_once (r := write_transformation.deep n) (fun k => ih k) h
  exact transformation_once (hd _) h

local notation "OpCyc" => write_concatenated.Cycle α

/-- What the writers of an operation give, when they succeed. -/
structure OpWrites (c : OpCyc) : Prop where
  concatenated : ∀ {w t db p x}, c.iso19111_json_write_concatenated w t db p = .ok x → Mem w x
  operation : ∀ {w t db p x}, c.iso19111_json_write_operation w t db p = .ok x → Mem w x
  component : ∀ {w t db p x}, c.iso19111_json_write_operation_component w t db p = .ok x → Val α w x

theorem concatenated_once {r : Unit → OpCyc} (hr : OpWrites (r ())) {w x : Writer} {t : ConcatenatedOperation α} {db : Db}
    {p : Place} (h : write_concatenated.once r w t db p = .ok x) : Mem w x := by
  unfold write_concatenated.once at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals
    fill5
    apply mem_array
    · refine item_loop_ok (by assumption) ?_
      intro y s q hq
      split at hq <;> cases hq
      exact ⟨_, rfl, item_val (Fill.refl _ _) (hr.component (by assumption))⟩
    · refine mem_val ?_ (n5_component_value (by assumption))
      refine mem_val ?_ (n5_component_value (by assumption))
      fill5

theorem operation_once {r : Unit → OpCyc} (hr : OpWrites (r ())) {w x : Writer} {t : CoordinateOperation α} {db : Db}
    {p : Place} (h : write_operation.once r w t db p = .ok x) : Mem w x := by
  unfold write_operation.once at h
  simp only [bind, Except.bind, pure, Except.pure, Except.map] at h
  repeat' split at h
  all_goals try (exfalso; simp_all; done)
  all_goals cases h
  all_goals first
    | exact hr.concatenated (by assumption)
    | exact n5_transformation_members (by assumption)
    | (refine mem_trans ?_ (t_write_conversion_members _ _ _ _); fill5)

theorem op_component_once {r : Unit → OpCyc} (hr : OpWrites (r ())) {w x : Writer} {t : CoordinateOperation α} {db : Db}
    {p : Chain} (h : write_operation_component.once r w t db p = .ok x) : Val α w x := by
  unfold write_operation_component.once at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  exact val_object (hr.operation (by assumption))

theorem deep_op_writes (n : ℕ) : OpWrites (write_concatenated.deep (α := α) n ()) := by
  induction n with
  | zero => constructor <;> (intros; rename_i h; cases h)
  | succ n ih => exact ⟨concatenated_once ih, operation_once ih, op_component_once ih⟩

/-- An operation of any kind, whatever its steps, is written as the members of one JSON object. -/
theorem n5_operation_members {w x : Writer} {o : CoordinateOperation α} {db : Db} {p : Place}
    (h : write_operation w o db p = .ok x) : Fill (Members α) w x := operation_once (deep_op_writes _) h

theorem n5_concatenated_members {w x : Writer} {o : ConcatenatedOperation α} {db : Db} {p : Place}
    (h : write_concatenated w o db p = .ok x) : Fill (Members α) w x := concatenated_once (deep_op_writes _) h

/-- A step of a concatenated operation is written as one JSON value. -/
theorem n5_operation_component_value {w x : Writer} {o : CoordinateOperation α} {db : Db} {p : Chain}
    (h : write_operation_component w o db p = .ok x) : Val α w x := op_component_once (deep_op_writes _) h

/-! ## The whole texts -/

/-- The text of a writer that wrote one value from the start is that value. -/
theorem whole {f : JsonFormat} {x : Writer} (h : Val α (Writer.new (α := α) f) x) :
    Value α (Writer.finish (α := α) x) := by
  obtain ⟨v, hv, o, -⟩ := h
  rw [n5_before_top (α := α) _ rfl] at o
  have : Writer.finish (α := α) x = v := by
    change x.out = v
    rw [o]
    change "" ++ v = v
    simp
  rw [this]; exact hv

attribute [local irreducible] Writer.new Writer.finish write_crs write_operation write_transformation write_concatenated

local macro "text" : tactic => `(tactic| (
  apply whole
  apply val_object
  first
    | refine mem_trans ?_ (n5_crs_members (by assumption))
    | refine mem_trans ?_ (n5_operation_members (by assumption))
    | refine mem_trans ?_ (n5_transformation_members (by assumption))
    | refine mem_trans ?_ (n5_concatenated_members (by assumption))
    | refine mem_trans ?_ (t_write_datum_fields (by assumption))
    | refine mem_trans ?_ (t_write_plain_datum_fields (by assumption))
    | refine mem_trans ?_ (t_write_vertical_datum_members (by assumption))
    | refine mem_trans ?_ (t_write_ensemble_members (by assumption))
    | refine mem_trans ?_ (t_write_ellipsoid_members _ _ _ _)
    | refine mem_trans ?_ (t_write_meridian_members _ _ _ _)
    | refine mem_trans ?_ (t_write_axis_members _ _ _)
  fill5))

/-- The PROJJSON of a CRS, when it is given, is a JSON text. -/
theorem n5_crs_export {c : Crs α} {db : Db} {f : JsonFormat} {s : String} (h : Crs.export_to_json_with c db f = .ok s) :
    Value α s := by
  unfold Crs.export_to_json_with at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals text

theorem n5_crs_export_default {c : Crs α} {db : Db} {s : String} (h : Crs.export_to_json c db = .ok s) :
    Value α s := n5_crs_export h

/-- The PROJJSON of an operation, when it is given, is a JSON text. -/
theorem n5_operation_export {c : CoordinateOperation α} {db : Db} {f : JsonFormat} {s : String}
    (h : CoordinateOperation.export_to_json_with c db f = .ok s) : Value α s := by
  unfold CoordinateOperation.export_to_json_with at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals text

/-- The PROJJSON of an ellipsoid is a JSON text. -/
theorem n5_ellipsoid_export (e : Ellipsoid α) (db : Db) (f : JsonFormat) : Value α (Ellipsoid.export_to_json e db f) := by
  unfold Ellipsoid.export_to_json; simp only [Id.run, pure]
  split <;> text

/-- The PROJJSON of a coordinate system, when it is given, is a JSON text. -/
theorem n5_cs_export {c : CoordinateSystem α} {db : Db} {f : JsonFormat} {s : String}
    (h : CoordinateSystem.export_to_json_with c db f = .ok s) : Value α s := by
  unfold CoordinateSystem.export_to_json_with at h; simp only [bind, Except.bind, pure, Except.pure, ite_true] at h
  repeat' split at h
  all_goals cases h
  all_goals
    apply whole
    apply val_object
    refine mem_trans ?_ (t_write_id _ _ _)
    apply mem_array
    · refine item_loop_ok (by assumption) ?_
      intro y s q hq
      cases hq
      exact ⟨_, rfl, item_val (Fill.refl _ _) (t_write_axis _ _ _)⟩
    · fill5

theorem n5_plain_export {f : JsonFormat} {d : PlainDatum} {db : Db} {s : String} (h : export_plain f d db = .ok s) :
    Value α s := by
  unfold export_plain at h; simp only [bind, Except.bind, pure, Except.pure, ite_true] at h
  repeat' split at h
  all_goals cases h
  all_goals text

/-- The PROJJSON of whatever a user text names (CRS, operation, datum, ensemble, ellipsoid, prime meridian, dated CRS),
when it is given, is a JSON text. -/
theorem n5_user_object_export {o : UserObject α} {db : Db} {f : JsonFormat} {s : String}
    (h : UserObject.export_to_json o db f = .ok s) : Value α s := by
  unfold UserObject.export_to_json at h
  cases o <;> simp only [bind, Except.bind, pure, Except.pure, ite_true] at h
  case Crs => exact n5_crs_export h
  case Operation => exact n5_operation_export h
  case Ellipsoid => cases h; exact n5_ellipsoid_export _ _ _
  case ParametricDatum => exact n5_plain_export h
  case EngineeringDatum => exact n5_plain_export h
  case TemporalDatum => exact n5_plain_export h
  case CoordinateMetadata =>
    repeat' split at h
    all_goals cases h
    all_goals
      apply whole
      apply val_object
      try refine mem_number ?_
      apply mem_object
      · exact n5_crs_members (by assumption)
      · fill5
  all_goals
    repeat' split at h
    all_goals cases h
    all_goals text

theorem n5_meridian_export {m : PrimeMeridian α} {db : Db} {f : JsonFormat} {s : String}
    (h : PrimeMeridian.export_to_json m db f = .ok s) : Value α s := n5_user_object_export h

/-- The PROJJSON of an object of the database, when it is given, is a JSON text. -/
theorem n5_authority_export {o : Gen.iso19111.factory.AuthorityObject α} {db : Db} {f : JsonFormat} {s : String}
    (h : Gen.iso19111.factory.AuthorityObject.export_to_json_with o db f = .ok s) : Value α s := by
  unfold Gen.iso19111.factory.AuthorityObject.export_to_json_with at h; simp only [bind, Except.bind] at h
  split at h
  · cases h
  · exact n5_user_object_export h

/-- What was read from PROJJSON is written back, when it is, as a JSON text. -/
theorem n5_json_object_export {o : Gen.iso19111.json_read.JsonObject α} {db : Db} {f : JsonFormat} {s : String}
    (h : Gen.iso19111.json_read.JsonObject.export_to_json_with o db f = .ok s) : Value α s := by
  unfold Gen.iso19111.json_read.JsonObject.export_to_json_with at h
  cases o
  case Axis a =>
    have e : Gen.iso19111.json.user_object (.Axis a) = .error a := rfl
    rw [e] at h
    simp only [bind, Except.bind, pure, Except.pure, ite_true] at h
    repeat' split at h
    all_goals cases h
    all_goals text
  all_goals exact n5_user_object_export h

theorem n5_json_object_export_default {o : Gen.iso19111.json_read.JsonObject α} {db : Db} {s : String}
    (h : Gen.iso19111.json_read.JsonObject.export_to_json o db = .ok s) : Value α s := n5_json_object_export h

/-- The source CRS written in the transformation of a bound CRS is that of the transformation, or of the bound CRS when it
has none, and it is written only when it is not equivalent to the source of the bound CRS. -/
theorem n5_bound_source_to_write (c : BoundCRS α) (t : Transformation α) (s : Crs α)
    (h : bound_source_to_write c t = some s) :
    s = (Transformation.source_crs t).getD (BoundCRS.source_crs c) ∧
      Crs.is_equivalent_to (BoundCRS.source_crs c) s = false := by
  unfold bound_source_to_write at h
  simp only [Id.run, pure] at h
  split at h
  · cases h
  next k =>
  have e : ∀ b : Bool, (if b = true then some ((Transformation.source_crs t).getD (BoundCRS.source_crs c)) else none) =
      some s → s = (Transformation.source_crs t).getD (BoundCRS.source_crs c) := by
    intro b q
    split at q <;> cases q
    rfl
  have g := e _ h
  exact ⟨g, by rw [g]; simpa using k⟩

end ProjModel.N5JsonText
