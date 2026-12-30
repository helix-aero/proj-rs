import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.iso19111.wkt_grammar.s00

/-! # The dialect of a WKT text, the names of the grammar -/

namespace ProjModel.S5Dialect

open ProjModel Gen.iso19111

variable {α : Type} [Num α]

private theorem s5_search {β γ : Type} (a : List β) (c : β → Prop) [DecidablePred c] (v : γ) (f : β → Option γ × Unit → Id (ForInStep (Option γ × Unit)))
    (hf : ∀ x s, f x s = if c x then ForInStep.done (some v, ()) else ForInStep.yield (none, ())) :
    ((∃ x ∈ a, c x) ∧ (forIn a (none, ()) f : Id _) = (some v, ())) ∨ ((¬ ∃ x ∈ a, c x) ∧ (forIn a (none, ()) f : Id _) = (none, ())) := by
  induction a with
  | nil => right; simp; rfl
  | cons x l ih =>
    rw [List.forIn_cons, hf]
    by_cases h : c x
    · left; refine ⟨⟨x, by simp, h⟩, ?_⟩; simp only [h, ite_true]; rfl
    · simp only [h, ite_false]
      rcases ih with ⟨⟨y, hy, hc⟩, e⟩ | ⟨hn, e⟩
      · left; exact ⟨⟨y, by simp [hy], hc⟩, e⟩
      · right; refine ⟨?_, e⟩; rintro ⟨y, hy, hc⟩; rcases List.mem_cons.mp hy with rfl | hy
        · exact h hc
        · exact hn ⟨y, hy, hc⟩

private theorem s5_step {β γ : Type} (a : List β) (c : β → Prop) [DecidablePred c] (v : γ) (f : β → Option γ × Unit → Id (ForInStep (Option γ × Unit)))
    (k : Option γ × Unit → Id γ) (z : γ) (hf : ∀ x s, f x s = if c x then ForInStep.done (some v, ()) else ForInStep.yield (none, ()))
    (h : z = Id.run (forIn a.toArray (none, ()) f >>= k)) :
    ((∃ x ∈ a, c x) ∧ z = k (some v, ())) ∨ ((¬ ∃ x ∈ a, c x) ∧ z = k (none, ())) := by
  rw [List.forIn_toArray] at h
  rcases s5_search a c v f hf with ⟨h1, e⟩ | ⟨h1, e⟩ <;> rw [e] at h
  · exact Or.inl ⟨h1, h⟩
  · exact Or.inr ⟨h1, h⟩

/-- The text without the blanks before it. -/
def s5_text (input : String) : String := Rs.trimStartMatches input (Rs.pAny #[' ', '\t', '\r', '\n'])

/-- The text starts with a keyword of WKT 1. -/
def s5_Old (w : String) : Prop :=
  ∃ k ∈ ["GEOCCS", "GEOGCS", "COMPD_CS", "PROJCS", "VERT_CS", "LOCAL_CS"], wkt_import.ci_starts (α := α) w k = true

/-- A WKT 1 text has the marks of ESRI: a `GCS_` name, or neither axis nor authority in a text that is not a `LOCAL_CS`; and no rectified grid angle. -/
def s5_Esri (w : String) : Prop :=
  (Rs.contains (Rs.lower w) (Rs.pStr "geogcs[\"gcs_") = true ∨ (wkt_import.ci_starts (α := α) w "LOCAL_CS" = false
      ∧ Rs.contains (Rs.lower w) (Rs.pStr "axis[") = false ∧ Rs.contains (Rs.lower w) (Rs.pStr "authority[") = false))
    ∧ Rs.contains (Rs.lower w) (Rs.pStr "parameter[\"rectified_grid_angle") = false

/-- The first place of a keyword of WKT2:2019 is followed by `[`, or a temporal axis system of 2019 is written. -/
def s5_New (w : String) : Prop :=
  (∃ k ∈ ["GEOGCRS", "CONCATENATEDOPERATION", "USAGE", "DYNAMIC", "FRAMEEPOCH", "MODEL", "VELOCITYGRID", "ENSEMBLE", "DERIVEDPROJCRS", "BASEPROJCRS",
      "GEOGRAPHICCRS", "TRF", "VRF", "POINTMOTIONOPERATION"], ∃ pos, Rs.find (Rs.lower w) (Rs.pStr (Rs.lower k)) = some pos
        ∧ Rs.getO (Rs.bytes w) (pos + Rs.slen (Rs.lower k)) = some 91)
    ∨ ∃ n ∈ ["cs[temporaldatetime,", "cs[temporalcount,", "cs[temporalmeasure,"], Rs.contains (Rs.lower w) (Rs.pStr n) = true

/-- The text starts with a keyword of WKT2:2015, blanks, and `[`. -/
def s5_Mid (w : String) : Prop :=
  ∃ k ∈ ["GEODCRS", "GEODETICCRS", "PROJCRS", "PROJECTEDCRS", "VERTCRS", "VERTICALCRS", "COMPOUNDCRS", "BOUNDCRS", "ENGCRS", "ENGINEERINGCRS", "TIMECRS",
      "PARAMETRICCRS", "COORDINATEOPERATION", "CONVERSION", "DATUM", "ELLIPSOID", "BASEGEODCRS", "BASEGEOGCRS"], wkt_import.ci_starts (α := α) w k = true
    ∧ Rs.startsWith (Rs.trimStartMatches (Rs.sliceStr w (Rs.slen k) (Rs.slen w)) (Rs.pAny #[' ', '\t', '\r', '\n'])) (Rs.pChar '[') = true

/-- The five answers, each with the texts that get it: they exclude one another and leave no text out. -/
theorem s5_guess_dialect (input : String) :
    let w := s5_text input
    let v := wkt_import.ci_starts (α := α) w "VERTCS" = true
    let r := wkt_import.WktParser.guess_dialect (α := α) input
    (r = .Wkt1Esri ↔ v ∨ (s5_Old (α := α) w ∧ s5_Esri (α := α) w))
      ∧ (r = .Wkt1Gdal ↔ ¬ v ∧ s5_Old (α := α) w ∧ ¬ s5_Esri (α := α) w)
      ∧ (r = .Wkt2_2019 ↔ ¬ v ∧ ¬ s5_Old (α := α) w ∧ s5_New w)
      ∧ (r = .Wkt2_2015 ↔ ¬ v ∧ ¬ s5_Old (α := α) w ∧ ¬ s5_New w ∧ s5_Mid (α := α) w)
      ∧ (r = .NotWkt ↔ ¬ v ∧ ¬ s5_Old (α := α) w ∧ ¬ s5_New w ∧ ¬ s5_Mid (α := α) w) := by
  intro w v r
  have hr : r = wkt_import.guess_dialect (α := α) input := rfl
  by_cases hv : v
  · have : r = .Wkt1Esri := by
      rw [hr]; unfold wkt_import.guess_dialect; dsimp only; exact ite_eq_left hv
    simp [this, hv]
  · obtain ⟨r1, e1⟩ : ∃ r1, r1 = r := ⟨_, rfl⟩
    rw [← e1]
    have h0 := e1.trans hr
    unfold wkt_import.guess_dialect at h0
    dsimp only at h0
    rw [show Rs.trimStartMatches input (Rs.pAny #[' ', '\t', '\r', '\n']) = w from rfl] at h0
    rw [ite_eq_right hv] at h0
    clear_value w
    clear hr e1 r
    open Classical in
    rcases s5_step _ (fun k => wkt_import.ci_starts (α := α) w k = true) (if s5_Esri (α := α) w then .Wkt1Esri else .Wkt1Gdal) _ _ _ (by
      intro k s
      by_cases h : wkt_import.ci_starts (α := α) w k = true
      · rw [ite_eq_left h, ite_eq_left h]
        by_cases e : s5_Esri (α := α) w
        · rw [ite_eq_left e, ite_eq_left (by simpa [s5_Esri, and_assoc] using e)]; rfl
        · rw [ite_eq_right e, ite_eq_right (by simpa [s5_Esri, and_assoc] using e)]; rfl
      · rw [ite_eq_right h, ite_eq_right h]; rfl) h0 with ⟨old, h1⟩ | ⟨old, h1⟩
    · replace old : s5_Old (α := α) w := old
      replace h1 : r1 = (if s5_Esri (α := α) w then .Wkt1Esri else .Wkt1Gdal) := h1
      by_cases e : s5_Esri (α := α) w <;> simp [e] at h1 <;> simp [h1, hv, old, e]
    replace old : ¬ s5_Old (α := α) w := old
    open Classical in
    rcases s5_step _ (fun k => ∃ pos, Rs.find (Rs.lower w) (Rs.pStr (Rs.lower k)) = some pos
        ∧ Rs.getO (Rs.bytes w) (pos + Rs.slen (Rs.lower k)) = some 91) _ _ _ _ (by
      intro k s
      cases h : Rs.find (Rs.lower w) (Rs.pStr (Rs.lower k)) with
      | none => simp; rfl
      | some pos =>
        by_cases e : Rs.getO (Rs.bytes w) (pos + Rs.slen (Rs.lower k)) = some 91 <;> simp [e] <;> rfl) h1 with ⟨new, h2⟩ | ⟨new, h2⟩
    · have hn : s5_New w := Or.inl new
      replace h2 : r1 = .Wkt2_2019 := h2
      simp [h2, hv, old, hn]
    rcases s5_step _ (fun n => Rs.contains (Rs.lower w) (Rs.pStr n) = true) _ _ _ _ (fun n s => rfl) h2 with ⟨new', h3⟩ | ⟨new', h3⟩
    · have hn : s5_New w := Or.inr new'
      replace h3 : r1 = .Wkt2_2019 := h3
      simp [h3, hv, old, hn]
    have hn : ¬ s5_New w := fun h => h.elim new new'
    open Classical in
    rcases s5_step _ (fun k => wkt_import.ci_starts (α := α) w k = true
        ∧ Rs.startsWith (Rs.trimStartMatches (Rs.sliceStr w (Rs.slen k) (Rs.slen w)) (Rs.pAny #[' ', '\t', '\r', '\n'])) (Rs.pChar '[') = true) _ _ _ _ (by
      intro k s
      by_cases c1 : wkt_import.ci_starts (α := α) w k = true
      · by_cases c2 : Rs.startsWith (Rs.trimStartMatches (Rs.sliceStr w (Rs.slen k) (Rs.slen w)) (Rs.pAny #[' ', '\t', '\r', '\n'])) (Rs.pChar '[') = true
        · exact (ite_eq_left c1).trans ((ite_eq_left c2).trans (ite_eq_left ⟨c1, c2⟩).symm)
        · exact (ite_eq_left c1).trans ((ite_eq_right c2).trans (ite_eq_right fun h => c2 h.2).symm)
      · exact (ite_eq_right c1).trans (ite_eq_right fun h => c1 h.1).symm) h3 with ⟨mid, h4⟩ | ⟨mid, h4⟩
    · replace mid : s5_Mid (α := α) w := mid
      replace h4 : r1 = .Wkt2_2015 := h4
      simp [h4, hv, old, hn, mid]
    · replace mid : ¬ s5_Mid (α := α) w := mid
      replace h4 : r1 = .NotWkt := h4
      simp [h4, hv, old, hn, mid]

/-- A symbol of the grammar inside the table has the name written there, read by `yytnamerr`: a name without a quote in front is given as it is. Any
other number, negative or past the table, has the empty name. -/
theorem s5_tables_name (t : wkt_grammar.Tables) (size : t.yytname.size ≤ 2 ^ 64) (symbol : Int) :
    (∀ (_ : 0 ≤ symbol) (h : symbol.toNat < t.yytname.size),
        t.name (α := α) symbol = wkt_grammar.tnamerr (α := α) t.yytname[symbol.toNat]
          ∧ (t.yytname[symbol.toNat].toList.head? ≠ some '"' → t.name (α := α) symbol = t.yytname[symbol.toNat]))
      ∧ (symbol < 0 ∨ t.yytname.size ≤ symbol → t.name (α := α) symbol = "") := by
  refine ⟨fun h0 h => ?_, fun h => ?_⟩
  · have e : t.name (α := α) symbol = wkt_grammar.tnamerr (α := α) t.yytname[symbol.toNat] := by
      unfold wkt_grammar.Tables.name
      rw [ite_eq_left (by omega)]
      simp [Except.toOption, Rs.getO, h]
    refine ⟨e, fun hq => e.trans ?_⟩
    have : Rs.stripPrefix t.yytname[symbol.toNat] (Rs.pChar '"') = none := by
      unfold Rs.stripPrefix Rs.pChar Rs.pFn
      cases hl : t.yytname[symbol.toNat].toList with
      | nil => simp
      | cons c l => rw [hl] at hq; simp at hq; simp [hq]
    unfold wkt_grammar.tnamerr
    rw [this]; rfl
  · unfold wkt_grammar.Tables.name
    rcases h with h | h
    · rw [ite_eq_right (by omega)]; rfl
    · by_cases c : 0 ≤ symbol ∧ symbol ≤ 2 ^ 64 - 1
      · rw [ite_eq_left c]
        have : t.yytname.size ≤ symbol.toNat := by omega
        simp [Except.toOption, Rs.getO, this]
      · rw [ite_eq_right c]; rfl

end ProjModel.S5Dialect
