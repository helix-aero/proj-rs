import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: its small tables, choices and tests on words -/

namespace ProjModel.U2Small

open ProjModel Gen.bin.cs2cs

variable {α : Type} [Num α]

private theorem u2_starts (s p : String) : Rs.startsWith s (Rs.pStr p) = true ↔ p.toList <+: s.toList := by
  unfold Rs.startsWith Rs.pStr
  rw [← List.isPrefixOf_iff_prefix]
  split <;> simp_all

private theorem u2_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := Bool.eq_iff_iff.mpr h

/-! ## Tables -/

theorem u2_rank (kind : String) :
    rank (α := α) kind = (["geographic 2D", "geographic 3D", "geocentric", "projected", "compound"].idxOf kind : Int) := by
  unfold rank
  split
  all_goals try rfl
  rename_i h1 h2 h3 h4 h5
  rw [List.idxOf_eq_length]
  · rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h1, h2, h3, h4, h5⟩

theorem u2_is_hemisphere (byte : Int) :
    is_hemisphere (α := α) byte = true ↔ ∃ c ∈ ['N', 'n', 'E', 'e', 'S', 's', 'W', 'w'], byte = c.toNat := by
  unfold is_hemisphere
  rw [decide_eq_true_eq]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨'N', by simp, rfl⟩, ⟨'n', by simp, rfl⟩, ⟨'E', by simp, rfl⟩, ⟨'e', by simp, rfl⟩, ⟨'S', by simp, rfl⟩,
      ⟨'s', by simp, rfl⟩, ⟨'W', by simp, rfl⟩, ⟨'w', by simp, rfl⟩]
  · rintro ⟨c, hc, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem u2_keep_geographic_key (key : String) :
    keep_geographic_key (α := α) key = true ↔
      key ∈ ["ellps", "datum", "a", "b", "rf", "f", "es", "e", "R", "towgs84", "nadgrids", "pm"] ∨ "R_".toList <+: key.toList := by
  unfold keep_geographic_key
  rw [Bool.or_eq_true, u2_starts]
  refine or_congr ?_ Iff.rfl
  split <;> simp_all

theorem u2_best_modes :
    only_best_mode (α := α) none = .Unset ∧ only_best_mode (α := α) (some true) = .On ∧
      only_best_mode (α := α) (some false) = .Discard ∧ policy_of (α := α) none = .Warn ∧
      policy_of (α := α) (some true) = .Error ∧ policy_of (α := α) (some false) = .Discard := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem u2_style_for (opts : Options α) (layout : Layout α) :
    style_for (α := α) opts layout = match opts.number_fmt with
      | some f => { xy := .Number f, z := f }
      | none =>
        if Layout.is_geographic (α := α) layout = true then
          { xy := .Dms opts.dms_fract (if opts.dms_wide = true then .Fixed else .Compact)
            z := { plus := false, zero_pad := false, width := none, precision := some 3, spec := 102 } }
        else
          { xy := .Number { plus := false, zero_pad := false, width := none, precision := some 2, spec := 102 }
            z := { plus := false, zero_pad := false, width := none, precision := some 2, spec := 102 } } := by
  unfold style_for
  cases opts.number_fmt with
  | some f => rfl
  | none =>
    simp only [Id.run, fixed_fmt]
    split_ifs <;> rfl

theorem u2_layout_from_proj (name definition : String) :
    layout_from_proj (α := α) name definition =
      { layout := if name ∈ ["latlong", "longlat", "latlon", "lonlat"] then
            (if degree_units (α := α) definition = true then .DegreeLongLat else .Other)
          else if name = "geocent" ∨ name = "cart" then .Other else .Projected
        dynamic := false
        lat_first := false } := by
  unfold layout_from_proj
  by_cases h1 : name ∈ ["latlong", "longlat", "latlon", "lonlat"]
  · rw [ite_eq_left h1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl <;> cases degree_units (α := α) definition <;> rfl
  · rw [ite_eq_right h1]
    by_cases h2 : name = "geocent" ∨ name = "cart"
    · rw [ite_eq_left h2]
      rcases h2 with rfl | rfl <;> rfl
    · rw [ite_eq_right h2]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2
      have e : (match name with
        | "geocent" | "cart" => Layout.Other
        | "latlong" | "longlat" | "latlon" | "lonlat" => Layout.Other
        | _ => Layout.Projected : Layout α) = Layout.Projected := by
        split <;> simp_all
      split <;> simp_all

theorem u2_program_name (argv : Array String) :
    program_name (α := α) argv = ((argv[0]?.getD "cs2cs" |> Gen.outside.file_stem (α := α)).getD "cs2cs") := by
  unfold program_name
  have e : Rs.getO argv 0 = argv[0]? := rfl
  rw [e]
  cases argv[0]? <;> rfl

theorem u2_usage (prog : String) :
    usage (α := α) prog = RELEASE (α := α) ++ "\nusage: " ++ prog ++ " [-dDeEfIlrstvwW [args]]\n[[--area name_or_code] | [--bbox west_long,south_lat,east_long,north_lat]]\n[--authority {name}] [--3d]\n[--accuracy {accuracy}] [--only-best[=yes|=no]] [--no-ballpark]\n[--s_epoch {epoch}] [--t_epoch {epoch}]\n[+opt[=arg] ...] [+to +opt[=arg] ...] [file ...]" := by
  delta usage
  exact Eq.refl _

/-! ## Tests on the words of a definition -/

/-- A word without its leading plus signs. -/
def u2_bare (word : String) : String := Rs.trimStartMatches word (Rs.pChar '+')

theorem u2_names_datum (definition : String) :
    names_datum (α := α) definition = true ↔ ∃ w ∈ Rs.words definition,
      u2_bare w = "towgs84" ∨ u2_bare w = "nadgrids" ∨
        ∃ k ∈ ["datum=", "towgs84=", "nadgrids="], k.toList <+: (u2_bare w).toList := by
  unfold names_datum
  rw [Array.any_eq_true']
  refine exists_congr fun w => and_congr Iff.rfl ?_
  simp only [Bool.or_eq_true, u2_starts, decide_eq_true_eq, u2_bare, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left]
  generalize Rs.trimStartMatches w (Rs.pChar '+') = b
  generalize ("datum=".toList <+: b.toList) = A
  generalize ("towgs84=".toList <+: b.toList) = B
  generalize ("nadgrids=".toList <+: b.toList) = C
  generalize (b = "towgs84") = D
  generalize (b = "nadgrids") = E
  constructor
  · rintro ((((h | h) | h) | h) | h) <;> simp [h]
  · rintro (h | h | h | h | h) <;> simp [h]

theorem u2_projish (definition : String) :
    projish (α := α) definition = true ↔ explicit_proj (α := α) definition ≠ none ∨
      Rs.contains definition (Rs.pStr "init=") = true ∨ Rs.contains definition (Rs.pStr "proj=") = true := by
  unfold projish
  rw [Bool.or_eq_true, Bool.or_eq_true, or_assoc, Option.isSome_iff_ne_none]

theorem u2_iso_serves_pair (source target : String) :
    iso_serves_pair (α := α) source target = true ↔ ∀ side ∈ [source, target], projish (α := α) side = true →
      Rs.contains side (Rs.pChar '"') = false ∧ ∀ w ∈ Rs.words side, ∀ flag ∈ ["approx", "over", "lon_wrap"],
        u2_bare w ≠ flag ∧ ¬ (flag ++ "=").toList <+: (u2_bare w).toList := by
  have key : ∀ side : String, (((!((projish (α := α)) side)) || ((!(Rs.contains side (Rs.pChar '"'))) &&
      (!((#["approx", "over", "lon_wrap"] : Array String).any (fun (flag : String) => (Rs.words side).any
        (fun (token : String) => (let bare := Rs.trimStartMatches token (Rs.pChar '+');
          (decide (bare = flag)) || (Rs.startsWith bare (Rs.pStr (flag ++ "=")))))))))) = true) ↔
      (projish (α := α) side = true →
      Rs.contains side (Rs.pChar '"') = false ∧ ∀ w ∈ Rs.words side, ∀ flag ∈ ["approx", "over", "lon_wrap"],
        u2_bare w ≠ flag ∧ ¬ (flag ++ "=").toList <+: (u2_bare w).toList) := by
    intro side
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true,
      or_iff_not_imp_left, not_not]
    refine imp_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [← Bool.not_eq_true, Array.any_eq_true']
    simp only [Array.any_eq_true', Bool.or_eq_true, decide_eq_true_eq, u2_starts, u2_bare]
    constructor
    · intro h w hw flag hf
      constructor
      · intro e; exact h ⟨flag, by simpa using hf, w, hw, Or.inl e⟩
      · intro e; exact h ⟨flag, by simpa using hf, w, hw, Or.inr e⟩
    · rintro h ⟨flag, hf, w, hw, e⟩
      have := h w hw flag (by simpa using hf)
      exact e.elim this.1 this.2
  unfold iso_serves_pair
  rw [Array.all_eq_true']
  exact ⟨fun h side hs => (key side).mp (h side (by simpa using hs)), fun h side hs => (key side).mpr (h side (by simpa using hs))⟩

theorem u2_strip_flag (definition flag : String) :
    ∃ kept : List String, strip_flag (α := α) definition flag = Rs.join kept.toArray " " ∧
      List.Sublist kept (Rs.words definition).toList ∧
      ∀ w, w ∈ kept ↔ w ∈ Rs.words definition ∧ u2_bare w ≠ flag := by
  refine ⟨((Rs.words definition).filter fun w => decide (u2_bare w ≠ flag)).toList, by rw [Array.toArray_toList]; rfl, ?_, ?_⟩
  · rw [Array.toList_filter]; exact List.filter_sublist
  · intro w; simp

/-! ## Reading a point -/

theorem u2_read_axis (text : String) (start : Int) :
    read_axis (α := α) text start .Dms = dmstor_degrees (α := α) text start ∧
      read_axis (α := α) text start .Decimal = read_number (α := α) text start ∧
      read_number (α := α) text start = ((strtod_full (α := α) text start).1, (strtod_full (α := α) text start).2.1) ∧
      read_number_consumed (α := α) text start = (strtod_full (α := α) text start).2.2 := ⟨rfl, rfl, rfl, rfl⟩

theorem u2_parse_locale_f64 (text : String) :
    (∀ v : α, parse_locale_f64 (α := α) text = .ok v ↔
      strtod_full (α := α) (Rs.trim text) 0 = (v, Rs.slen (Rs.trim text), true) ∧ Num.isFinite v = true) ∧
    ∀ e, parse_locale_f64 (α := α) text = .error e → e = text := by
  unfold parse_locale_f64
  obtain ⟨value, next, consumed⟩ := strtod_full (α := α) (Rs.trim text) 0
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  constructor
  · intro v
    split_ifs with h
    · simp only [false_iff, Prod.mk.injEq, not_and]
      rintro ⟨rfl, rfl, rfl⟩ hf
      simp [hf] at h
    · simp only [not_or, not_not] at h
      simp only [Except.ok.injEq, Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨⟨rfl, h.1.2, h.1.1⟩, h.2⟩
      · rintro ⟨⟨rfl, _, _⟩, _⟩; rfl
  · intro e
    split_ifs with h
    · intro h; exact (Except.error.inj h).symm
    · intro h; cases h

theorem u2_parse_point (line : String) (text : AxisText) (order : AxisOrder) :
    let x := read_axis (α := α) line 0 text
    let y := read_axis (α := α) line x.2 text
    let z := read_number (α := α) line y.2
    let time := read_number_consumed (α := α) line z.2
    let x' := if Num.isFinite y.1 = true then x.1 else Num.infinity
    parse_point (α := α) line text order =
      { x := if order = .Reversed then y.1 else x'
        y := if order = .Reversed then x' else y.1
        z := z.1
        t := if time = true then (read_number (α := α) line z.2).1 else Num.infinity
        tail := z.2
        had_time := time
        bad := !(Num.isFinite x') || !(Num.isFinite y.1) } := by
  intro x y z time x'
  unfold parse_point
  simp only [Id.run, x', time, z, y, x]
  cases order <;> by_cases h : Num.isFinite (read_axis (α := α) line (read_axis (α := α) line 0 text).2 text).1 = true <;>
    simp [h] <;> rfl

theorem u2_zero_pad (text : String) (width : Int) (h : text.length = text.utf8ByteSize) :
    (zero_pad (α := α) text width).toList = List.replicate (width.toNat - text.length) '0' ++ text.toList ∧
      ((zero_pad (α := α) text width).length : Int) = max (text.length : Int) width := by
  have e : (zero_pad (α := α) text width).toList = List.replicate (width.toNat - text.length) '0' ++ text.toList := by
    unfold zero_pad Rs.slen
    split_ifs with hw
    · have : width.toNat - text.length = 0 := by omega
      simp [this]
    · simp [Rs.padLeft]
  refine ⟨e, ?_⟩
  rw [← String.length_toList, e]
  simp only [List.length_append, List.length_replicate, String.length_toList]
  omega

end ProjModel.U2Small
