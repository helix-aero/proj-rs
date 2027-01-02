import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.s10

/-! # The steps built on grids, their list of files, and the tags read around the samples -/

namespace ProjModel.Gen.projections.gridshift.Q5Steps

open ProjModel ProjModel.Gen.projections.gridshift ProjModel.Gen.projections.gridshift.geotiff

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

variable {α : Type} [Num α]

theorem q5_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-! ## Tags -/

/-- **A tag that may be missing is said missing only when the file has none**: a tag which is there but cannot be read (a text for a
number, bands that do not agree) is an error, never taken for a missing one, whether a number, a list of numbers, of short
numbers, or a text is asked for. -/
theorem q5_optional_tags (d d' : outside.Decoder) (tag : outside.Tag) :
    (tags.optional_u32 (α := α) d tag = .ok (none, d') ↔ outside.Decoder.find_tag (α := α) d tag = .ok none ∧ d' = d) ∧
    (tags.optional_f64s (α := α) d tag = .ok (none, d') ↔ outside.Decoder.find_tag (α := α) d tag = .ok none ∧ d' = d) ∧
    (tags.optional_u16s (α := α) d tag = .ok (none, d') ↔ outside.Decoder.find_tag (α := α) d tag = .ok none ∧ d' = d) ∧
    (tags.optional_string (α := α) d tag = .ok (none, d') ↔ outside.Decoder.find_tag (α := α) d tag = .ok none ∧ d' = d) := by
  unfold tags.optional_u32 tags.optional_f64s tags.optional_u16s tags.optional_string
  dsimp only
  cases h : outside.Decoder.find_tag (α := α) d tag with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok o =>
    cases o with
    | none => simp [Except.mapError, bind, Except.bind, pure, Except.pure, eq_comm]
    | some v =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases h : tags.unsigned_value (α := α) v <;> simp [Except.mapError, bind, Except.bind, pure, Except.pure, h]
      · cases h : outside.Value.into_f64_vec (α := α) v <;> simp [Except.mapError, bind, Except.bind, pure, Except.pure, h]
      · cases h : outside.Value.into_u16_vec (α := α) v <;> simp [Except.mapError, bind, Except.bind, pure, Except.pure, h]
      · cases h : outside.Value.into_string (α := α) v <;> simp [Except.mapError, bind, Except.bind, pure, Except.pure, h]

/-- **A tag that must be there**: the number is the one the same tag gives when it may be missing, and a file without the tag is
refused. -/
theorem q5_required_tags (d d' : outside.Decoder) (tag : outside.Tag) (n : Int) :
    (tags.required_u32 (α := α) d tag = .ok (n, d') ↔ tags.optional_u32 (α := α) d tag = .ok (some n, d')) ∧
    (tags.first_unsigned (α := α) d tag = .ok (n, d') ↔ tags.optional_u32 (α := α) d tag = .ok (some n, d')) := by
  have first : tags.first_unsigned (α := α) d tag = .ok (n, d') ↔ tags.optional_u32 (α := α) d tag = .ok (some n, d') := by
    unfold tags.optional_u32 tags.first_unsigned
    dsimp only
    cases h : outside.Decoder.find_tag (α := α) d tag with
    | error e => simp [Except.mapError, bind, Except.bind]
    | ok o =>
      cases o with
      | none => simp [Except.mapError, bind, Except.bind, pure, Except.pure, Rs.okOr]
      | some v => cases h : tags.unsigned_value (α := α) v <;> simp [Except.mapError, bind, Except.bind, pure, Except.pure, Rs.okOr, h]
  refine ⟨?_, first⟩
  rw [← first]
  unfold tags.required_u32
  dsimp only
  cases h : tags.first_unsigned (α := α) d tag with
  | error e => simp [Except.map, bind, Except.bind, h]
  | ok p => obtain ⟨m, e⟩ := p; simp [Except.map, bind, Except.bind, pure, Except.pure, h]

/-- **Which images are read by pieces**: an uncompressed one is read as it is; Deflate (codes 8 and 32946) with a predictor 1, 2 or 3
goes through the TIFF reader; any other coding is decoded here when it is known, and only then; else the whole file is read. The
compression and the predictor are those of the tags, 1 when there is none. -/
theorem q5_lazy_layout (d d' d'' : outside.Decoder) (bits format c p : Int) (r : Option (tiles.Layout × tiles.Reading))
    (tags' : coded.codec_tags (α := α) d = .ok ((c, p), d')) (h : lazy.lazy_layout (α := α) d bits format = .ok (r, d'')) :
    d'' = d' ∧
      (if c = 1 then ∃ l, r = some (l, .Raw)
       else if (c = 8 ∨ c = 32946) ∧ 1 ≤ p ∧ p ≤ 3 then ∃ l, r = some (l, .Decoded)
       else match coded.coded_of (α := α) c p bits format with
        | some k => ∃ l, r = some (l, .Coded k)
        | none => r = none) := by
  unfold coded.codec_tags at tags'
  dsimp only at tags'
  obtain ⟨⟨t1, d1⟩, h1, tags'⟩ := q5_bind tags'
  obtain ⟨⟨t2, d2⟩, h2, tags'⟩ := q5_bind tags'
  cases tags'
  unfold lazy.lazy_layout at h
  dsimp only at h
  rw [h1] at h
  dsimp only [bind, Except.bind] at h
  rw [h2] at h
  dsimp only at h
  generalize t1.getD 1 = c at *
  generalize t2.getD 1 = p at *
  by_cases c1 : c = 1
  · subst c1; simp only at h; cases h; simp
  rw [if_neg c1]
  by_cases c8 : c = 8 ∨ c = 32946
  · rcases c8 with rfl | rfl <;>
    · simp only at h
      split at h
      · rename_i q; cases h; simp [q]
      · rename_i q
        cases k : coded.coded_of (α := α) _ p bits format <;> simp only [k] at h <;> cases h <;> simp [q, k]
  · rw [if_neg (fun e => c8 e.1)]
    split at h
    · exact absurd (congrArg Prod.fst ‹_›) c1
    · exact absurd (.inl (congrArg Prod.fst ‹_›)) c8
    · exact absurd (.inr (congrArg Prod.fst ‹_›)) c8
    · cases k : coded.coded_of (α := α) c p bits format <;> simp only [k] at h <;> cases h <;> simp

/-! ## The list of files -/

/-- What the text says of one file: its name, without the `@` of a file one can do without. -/
def q5_name (raw : String) : String := (Rs.stripPrefix raw (Rs.pChar '@')).getD raw

/-- **The list `+grids=`**: when it is accepted, every set of grids is that of a file it names, no name of the list is empty, and every
file named without `@` is there: only a file with `@` can be left out. -/
theorem q5_load_all (text : String) (open' : String → Except Fail (GridSet α)) (sets : Array (GridSet α))
    (h : load_all text open' = .ok sets) :
    (∀ S ∈ sets, ∃ raw ∈ Rs.split text (Rs.pChar ','), open' (q5_name raw) = .ok S) ∧
      ∀ raw ∈ Rs.split text (Rs.pChar ','), raw ≠ "" ∧ q5_name raw ≠ "" ∧
        (Rs.stripPrefix raw (Rs.pChar '@') = none → ∃ S ∈ sets, open' raw = .ok S) := by
  have h : load_names text open' = .ok sets := by
    unfold load_all at h
    obtain ⟨s, hs, h⟩ := q5_bind h
    dsimp only at h
    rw [hs, ← h]
    · rw [if_pos (show ¬ (KEEP_OPEN (α := α) : Bool) = true from Bool.false_ne_true), ← Array.forIn_toList]
      generalize s.toList = l
      have : (forIn l PUnit.unit fun (a : GridSet α) (_ : PUnit) => (pure (ForInStep.yield PUnit.unit) : Except engine.CreateError _)) = .ok PUnit.unit := by
        induction l with
        | nil => rfl
        | cons a l ih => rw [List.forIn_cons]; exact ih
      rw [this]; rfl
  unfold load_names at h
  dsimp only at h
  obtain ⟨t, ht, h⟩ := q5_bind h
  cases h
  rw [← Array.forIn_toList] at ht
  have key : ∀ (l : List String) (seen : List String) (init : Array (GridSet α)),
      ((∀ S ∈ init, ∃ raw ∈ seen, open' (q5_name raw) = .ok S) ∧ ∀ raw ∈ seen, raw ≠ "" ∧ q5_name raw ≠ "" ∧
        (Rs.stripPrefix raw (Rs.pChar '@') = none → ∃ S ∈ init, open' raw = .ok S)) →
      ∀ f : String → Array (GridSet α) → Except engine.CreateError (ForInStep (Array (GridSet α))),
      (∀ raw s r, f raw s = .ok r → raw ≠ "" ∧ q5_name raw ≠ "" ∧
        ((∃ S, open' (q5_name raw) = .ok S ∧ r = .yield (s.push S)) ∨ (Rs.stripPrefix raw (Rs.pChar '@') ≠ none ∧ r = .yield s))) →
      forIn l init f = .ok sets →
      (∀ S ∈ sets, ∃ raw ∈ seen ++ l, open' (q5_name raw) = .ok S) ∧ ∀ raw ∈ seen ++ l, raw ≠ "" ∧ q5_name raw ≠ "" ∧
        (Rs.stripPrefix raw (Rs.pChar '@') = none → ∃ S ∈ sets, open' raw = .ok S) := by
    intro l
    induction l with
    | nil => intro seen init hi f _ e; cases e; simpa using hi
    | cons a l ih =>
      intro seen init hi f hf e
      rw [List.forIn_cons] at e
      obtain ⟨r, hr, e⟩ := q5_bind e
      obtain ⟨a1, a2, a3⟩ := hf a init r hr
      have := fun s hs => ih (seen ++ [a]) s hs f hf
      simp only [List.append_assoc, List.singleton_append] at this
      rcases a3 with ⟨S, hS, rfl⟩ | ⟨opt, rfl⟩
      · refine this (init.push S) ⟨?_, ?_⟩ e
        · intro T hT
          rcases Array.mem_push.mp hT with hT | rfl
          · obtain ⟨raw, m, e⟩ := hi.1 T hT; exact ⟨raw, by simp [m], e⟩
          · exact ⟨a, by simp, hS⟩
        · intro raw m
          rcases List.mem_append.mp m with m | m
          · obtain ⟨b1, b2, b3⟩ := hi.2 raw m
            exact ⟨b1, b2, fun n => by obtain ⟨T, hT, e⟩ := b3 n; exact ⟨T, by simp [hT], e⟩⟩
          · obtain rfl : raw = a := by simpa using m
            refine ⟨a1, a2, fun n => ⟨S, by simp, ?_⟩⟩
            rwa [q5_name, n] at hS
      · refine this init ⟨?_, ?_⟩ e
        · intro T hT; obtain ⟨raw, m, e⟩ := hi.1 T hT; exact ⟨raw, by simp [m], e⟩
        · intro raw m
          rcases List.mem_append.mp m with m | m
          · exact hi.2 raw m
          · obtain rfl : raw = a := by simpa using m
            exact ⟨a1, a2, fun n => absurd n opt⟩
  have := key (Rs.split text (Rs.pChar ',')).toList [] #[] ⟨by simp, by simp⟩ _ ?_ ht
  · simpa using this
  · intro raw s r e
    split at e
    · cases e
    rename_i c1
    have nm : (Option.map (fun (rest : String) => (true, rest)) (Rs.stripPrefix raw (Rs.pChar '@'))).getD (false, raw)
        = ((Rs.stripPrefix raw (Rs.pChar '@')).isSome, q5_name raw) := by
      unfold q5_name; cases Rs.stripPrefix raw (Rs.pChar '@') <;> rfl
    rw [nm] at e
    dsimp only at e
    split at e
    · cases e
    rename_i c2
    refine ⟨by simpa using c1, by simpa using c2, ?_⟩
    cases ho : open' (q5_name raw) with
    | ok S => simp only [ho] at e; cases e; exact .inl ⟨S, rfl, rfl⟩
    | error x =>
      have opt : (Rs.stripPrefix raw (Rs.pChar '@')).isSome = true → r = .yield s → Rs.stripPrefix raw (Rs.pChar '@') ≠ none ∧ r = .yield s :=
        fun a b => ⟨fun n => absurd a (by simp [n]), b⟩
      right
      cases hs : (Rs.stripPrefix raw (Rs.pChar '@')).isSome <;> cases x <;> simp only [ho, hs] at e <;> cases e
      · exact opt hs rfl
      · exact opt hs rfl

/-! ## The steps -/

/-- **A step on grids is asked for with `+grids=`, and is the one made with that list**, or the error made with it, unchanged, when
nobody asked to put missing grids off, which is the only case the model has. -/
theorem q5_deferred (params : engine.Params) (frame : engine.Frame α)
    (make : engine.Params → engine.Frame α → String → Except engine.CreateError (engine.Step α)) :
    deferred params frame make = (match engine.Params.text (α := α) params "grids" with
      | some grids => (make params frame grids).map some
      | none => .error (engine.CreateError.missing (α := α) "+grids parameter missing.")) := by
  unfold deferred required_grids
  cases h : engine.Params.text (α := α) params "grids" with
  | none => rfl
  | some g =>
    simp only [Rs.okOr, bind, Except.bind, network.grids_defer_at_creation, network.DEFER_AT_CREATION, Bool.false_and,
      network.grids_may_be_deferred, network.DEFER_GRIDS, Bool.false_eq_true, not_false_eq_true, if_true, and_false, false_and, if_false]
    cases make params frame g <;> rfl

/-- **The shifts by grids are four, no more**: the reader of steps answers "not mine" exactly for a name which is none of `hgridshift`,
`vgridshift`, `gridshift` and `xyzgridshift`; one of these without `+grids=` is an error, not a step that does nothing. -/
theorem q5_build (name : String) (params : engine.Params) (frame : engine.Frame α) :
    (build name params frame = .ok none ↔ name ∉ ["hgridshift", "vgridshift", "gridshift", "xyzgridshift"]) ∧
      (name ∈ ["hgridshift", "vgridshift", "gridshift", "xyzgridshift"] → engine.Params.text (α := α) params "grids" = none →
        build name params frame = .error (engine.CreateError.missing (α := α) "+grids parameter missing.")) := by
  have no : ∀ make, deferred params frame make ≠ .ok none := by
    intro make e
    rw [q5_deferred] at e
    split at e
    · rename_i g _
      cases h : make params frame g <;> rw [h] at e <;> cases e
    · cases e
  unfold build
  split
  · exact ⟨⟨fun e => absurd e (no _), fun e => absurd (by simp) e⟩, fun _ g => by rw [q5_deferred, g]⟩
  · exact ⟨⟨fun e => absurd e (no _), fun e => absurd (by simp) e⟩, fun _ g => by rw [q5_deferred, g]⟩
  · exact ⟨⟨fun e => absurd e (no _), fun e => absurd (by simp) e⟩, fun _ g => by rw [q5_deferred, g]⟩
  · exact ⟨⟨fun e => absurd e (no _), fun e => absurd (by simp) e⟩, fun _ g => by rw [q5_deferred, g]⟩
  · rename_i a b c d
    have n : name ∉ ["hgridshift", "vgridshift", "gridshift", "xyzgridshift"] := by simp; exact ⟨a, b, c, d⟩
    exact ⟨⟨fun _ => n, fun _ => rfl⟩, fun m => absurd m n⟩

end ProjModel.Gen.projections.gridshift.Q5Steps
