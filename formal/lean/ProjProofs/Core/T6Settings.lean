import ProjProofs.LemmasC
import ProjModel.Gen.compat
import ProjModel.Gen.context.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.geod
import ProjModel.Gen.proj.s04
import ProjModel.Gen.projections.interrupted.s00
import ProjModel.Gen.projections.models.defmodel.s00
import ProjModel.Gen.projections.models.tinshift.s00

/-! # Settings, marks and texts of the public API -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.T6Settings

open LotC

variable {α : Type} [Num α]

/-- The next double: a value that is not a number and `+inf` stay, zero gives the smallest positive double, a positive value the next bit pattern, a negative one the pattern before. -/
theorem t6_next_up_written (x : α) :
    (Num.isNan x = true → Gen.compat.next_up_written x = x) ∧
    (Num.eq x (Num.infinity : α) → Gen.compat.next_up_written x = x) ∧
    (¬ Num.isNan x = true → ¬ Num.eq x (Num.infinity : α) →
      (Num.eq x (0.0 : α) → Gen.compat.next_up_written x = Num.ofBits 1) ∧
      (¬ Num.eq x (0.0 : α) → (x > (0.0 : α) → Gen.compat.next_up_written x = Num.ofBits (Num.toBits x + 1)) ∧
        (¬ x > (0.0 : α) → Gen.compat.next_up_written x = Num.ofBits (Num.toBits x - 1)))) := by
  unfold Gen.compat.next_up_written
  simp only [id_run, id_pure]
  refine ⟨fun h => ite_eq_left (.inl h), fun h => ite_eq_left (.inr h), fun h1 h2 => ⟨fun h => ?_, fun h => ⟨fun h' => ?_, fun h' => ?_⟩⟩⟩
  · rw [ite_eq_right (by tauto), ite_eq_left h]
  · rw [ite_eq_right (by tauto), ite_eq_right h, ite_eq_left h']
  · rw [ite_eq_right (by tauto), ite_eq_right h, ite_eq_right h']

/-- Each setter of the process default changes its own setting of the default and keeps the three others. -/
theorem t6_set_default (source : Gen.context.DatabaseSource) (rules : Gen.iso19111.json.InitRules) (name : Option String)
    (change : Gen.context.Settings → Gen.context.Settings) :
    let d := Gen.context.DEFAULT (α := α)
    Gen.context.update_default (α := α) change = change d ∧
    Gen.context.Context.set_default_database (α := α) source = ⟨source, d.auxiliary, d.sqlite_vfs, d.init_rules⟩ ∧
    Gen.context.Context.set_default_init_rules (α := α) rules = ⟨d.database, d.auxiliary, d.sqlite_vfs, rules⟩ ∧
    Gen.context.Context.set_default_sqlite_vfs_name (α := α) name = ⟨d.database, d.auxiliary, name, d.init_rules⟩ := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases name <;> rfl

theorem t6_idx_set {β : Type} [Inhabited β] (a : Array β) (i j : ℕ) (v : β) (hj : j < a.size) :
    Rs.idx (Rs.setIdx a i v) j = if i = j then v else Rs.idx a j := by
  simp only [Rs.idx, Rs.setIdx, Array.getD_eq_getD_getElem?, Int.toNat_natCast, Array.getElem?_setIfInBounds]
  split <;> simp_all

/-- A parameter with the mark `b`. -/
def T6Used (i : Gen.engine.Item) (b : Bool) : Gen.engine.Item := ⟨i.key, i.value, i.text, i.visible, b⟩

theorem t6_used_same (i : Gen.engine.Item) : T6Used i i.used = i := rfl
theorem t6_mark (i : Gen.engine.Item) : Gen.engine.Item.mark_used (α := α) i = T6Used i true := rfl

/-- A parameter marked as read keeps its key, its value, its text and its visibility. After `mark_read_texts` there are as many parameters, in the same order, and one is marked exactly when it was, or when its text is in the list. -/
theorem t6_mark_read_texts (p : Gen.engine.Params) (texts : Array String) :
    let out := Gen.engine.Params.mark_read_texts (α := α) p texts
    out.items.size = p.items.size ∧ ∀ i : ℕ, i < p.items.size →
      Rs.idx out.items i = T6Used (Rs.idx p.items i) ((Rs.idx p.items i).used || texts.contains (Rs.idx p.items i).text) := by
  dsimp only
  unfold Gen.engine.Params.mark_read_texts
  dsimp only
  refine range_inv 0 (Int.ofNat p.items.size) (Int.natCast_nonneg _) p _
    (fun k s => s.items.size = p.items.size ∧ ∀ i : ℕ, i < p.items.size →
      Rs.idx s.items i = if (i : ℤ) < k then T6Used (Rs.idx p.items i) ((Rs.idx p.items i).used || texts.contains (Rs.idx p.items i).text) else Rs.idx p.items i)
    (fun s => s.items.size = p.items.size ∧ ∀ i : ℕ, i < p.items.size →
      Rs.idx s.items i = T6Used (Rs.idx p.items i) ((Rs.idx p.items i).used || texts.contains (Rs.idx p.items i).text))
    ⟨rfl, fun i _ => by rw [ite_eq_right (by omega)]⟩ (fun s hs => ⟨hs.1, fun i hi => (hs.2 i hi).trans (ite_eq_left (Int.ofNat_lt.2 hi))⟩) ?_
  rintro k s hk hn ⟨h1, h2⟩
  right
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hn : n < p.items.size := by have : (n : Int) < (p.items.size : Int) := hn; omega
  have e := h2 n hn
  rw [ite_eq_right (by omega)] at e
  rw [e]
  by_cases c : texts.contains (Rs.idx p.items n).text = true
  · rw [ite_eq_left c]
    refine ⟨_, rfl, by simpa [Rs.setIdx] using h1, fun i hi => ?_⟩
    dsimp only
    rw [t6_idx_set _ _ _ _ (by omega), t6_mark]
    by_cases q : n = i
    · subst q; rw [ite_eq_left rfl, ite_eq_left (by omega), c, Bool.or_true]
    · rw [ite_eq_right q, h2 i hi]
      by_cases r : (i : ℤ) < n
      · rw [ite_eq_left r, ite_eq_left (by omega)]
      · rw [ite_eq_right r, ite_eq_right (by omega)]
  · rw [ite_eq_right c]
    refine ⟨_, rfl, h1, fun i hi => ?_⟩
    rw [h2 i hi]
    by_cases q : n = i
    · subst q
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [Bool.not_eq_true] at c
      rw [c, Bool.or_false, t6_used_same]
    · by_cases r : (i : ℤ) < n
      · rw [ite_eq_left r, ite_eq_left (by omega)]
      · rw [ite_eq_right r, ite_eq_right (by omega)]

/-- The place of the first parameter of a key. -/
def T6First (p : Gen.engine.Params) (key : String) : Option ℕ := p.items.findIdx? (fun item => decide (item.key = key))

/-- What `read_datum_keys` marks: the first `nadgrids`, or the first `towgs84` when there is no `nadgrids`, and the first `geoidgrids`. Every other parameter is as it was, a later one of the same key included. -/
theorem t6_read_datum_keys (p : Gen.engine.Params) :
    let out := Gen.engine.Params.read_datum_keys (α := α) p
    out.items.size = p.items.size ∧ ∀ i : ℕ, i < p.items.size →
      Rs.idx out.items i = T6Used (Rs.idx p.items i)
        ((Rs.idx p.items i).used || decide ((T6First p "nadgrids").or (T6First p "towgs84") = some i ∨ T6First p "geoidgrids" = some i)) := by
  dsimp only
  unfold Gen.engine.Params.read_datum_keys
  have e : ∀ k, (p.items.findIdx? (fun (item : Gen.engine.Item) => decide (item.key = k))) = T6First p k := fun _ => rfl
  simp only [e]
  have o : ((T6First p "nadgrids").map Int.ofNat).or ((T6First p "towgs84").map Int.ofNat) = ((T6First p "nadgrids").or (T6First p "towgs84")).map Int.ofNat := by
    cases T6First p "nadgrids" <;> simp
  rw [o]
  cases (T6First p "nadgrids").or (T6First p "towgs84") <;> cases T6First p "geoidgrids" <;>
    simp only [Option.map_some, Option.map_none, id_run, id_pure, t6_mark]
  · exact ⟨by simp, fun i _ => by simp [T6Used]⟩
  · refine ⟨by simp [Rs.setIdx], fun i hi => ?_⟩
    rw [show Int.ofNat _ = ((_ : ℕ) : ℤ) from rfl, t6_idx_set _ _ _ _ hi]
    split <;> simp_all [T6Used]
  · refine ⟨by simp [Rs.setIdx], fun i hi => ?_⟩
    rw [show Int.ofNat _ = ((_ : ℕ) : ℤ) from rfl, t6_idx_set _ _ _ _ hi]
    split <;> simp_all [T6Used]
  · rename_i a b
    refine ⟨by simp [Rs.setIdx], fun i hi => ?_⟩
    rw [show Int.ofNat a = ((a : ℕ) : ℤ) from rfl, show Int.ofNat b = ((b : ℕ) : ℤ) from rfl, t6_idx_set _ _ _ _ (by simpa [Rs.setIdx] using hi)]
    by_cases hb : b = i
    · subst hb
      rw [ite_eq_left rfl, t6_idx_set _ _ _ _ hi]
      by_cases ha : a = b
      · subst ha; simp [T6Used]
      · rw [ite_eq_right ha]; simp [T6Used]
    · rw [ite_eq_right hb, t6_idx_set _ _ _ _ hi]
      by_cases ha : a = i
      · subst ha; simp [T6Used]
      · rw [ite_eq_right ha]; simp [T6Used, ha, hb]

/-- The texts of `{:?}` and `{}` are added after what is there, and never fail. -/
theorem t6_texts (g : Gen.geod.Geod α) (l : Gen.geod.Line α) (e : Gen.projections.models.defmodel.Evaluator α)
    (t : Gen.projections.models.tinshift.TinShiftFile α) (te : Gen.projections.models.tinshift.TinShiftFileError) (x : α) (f : String) :
    g.fmt f = .ok (f ++ "Geod { .. }") ∧ l.fmt f = .ok (f ++ "Line { .. }") ∧
    e.fmt f = .ok (f ++ ("Evaluator { model: " ++ Rs.quoted e.model.definition_crs ++ ", geographic: " ++ toString e.geographic ++
      ", horizontal_degree: " ++ toString e.horizontal_degree ++ ", addition: " ++ toString e.addition ++ ", .. }")) ∧
    t.fmt f = .ok (f ++ ("TinShiftFile { file_type: " ++ Rs.quoted t.tin.header.file_type ++ ", format_version: " ++
      Rs.quoted t.tin.header.format_version ++ ", .. }")) ∧
    te.fmt (α := α) f = .ok (f ++ "invalid triangulation file") ∧
    Gen.projections.interrupted.format_f64 x = (if (Num.disp x).toList.all (fun c => c.isDigit || c == '-') then Num.disp x ++ ".0" else Num.disp x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t6_cstring (text : String) : (∃ e, Gen.outside.CString.new (α := α) text = .error e) ↔ (0 : ℤ) ∈ Rs.bytes text := by
  unfold Gen.outside.CString.new
  cases h : (Rs.bytes text).findIdx? (fun b => decide (b = (0 : ℤ))) with
  | none =>
    rw [Array.findIdx?_eq_none_iff] at h
    simp only [Option.map_none, reduceCtorEq, exists_false, false_iff]
    intro m
    simpa using h 0 m
  | some i =>
    rw [Array.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨hi, h, -⟩ := h
    simp only [Option.map_some, Except.error.injEq, exists_eq', true_iff]
    have := of_decide_eq_true h
    exact this ▸ Array.getElem_mem hi

theorem t6_cstring_at (text : String) (e : Gen.outside.NulError) (h : Gen.outside.CString.new (α := α) text = .error e) :
    ∃ n : ℕ, e.at' = n ∧ (Rs.bytes text)[n]? = some 0 ∧ ∀ m < n, (Rs.bytes text)[m]? ≠ some 0 := by
  unfold Gen.outside.CString.new at h
  cases q : (Rs.bytes text).findIdx? (fun b => decide (b = (0 : ℤ))) with
  | none => rw [q] at h; cases h
  | some i =>
    rw [q] at h
    cases h
    rw [Array.findIdx?_eq_some_iff_getElem] at q
    obtain ⟨hi, q, r⟩ := q
    refine ⟨i, rfl, by rw [Array.getElem?_eq_getElem hi]; simpa using q, fun m hm => ?_⟩
    rw [Array.getElem?_eq_getElem (by omega)]
    simpa using r m hm

/-- A text is refused by `reject_nul` exactly when it holds a zero byte; the error then gives the place of the first one. -/
theorem t6_reject_nul (text : String) :
    (Gen.proj.reject_nul (α := α) text = .ok () ↔ (0 : ℤ) ∉ Rs.bytes text) ∧
    ∀ e, Gen.proj.reject_nul (α := α) text = .error e → ∃ (n : ℕ), e = .ArgumentNulError ⟨n⟩ ∧ (Rs.bytes text)[n]? = some 0 ∧
      ∀ m < n, (Rs.bytes text)[m]? ≠ some 0 := by
  unfold Gen.proj.reject_nul
  by_cases h : (0 : ℤ) ∈ Rs.bytes text
  · have c : (Rs.bytes text).contains (0 : ℤ) = true := by simpa using h
    obtain ⟨e, he⟩ := (t6_cstring (α := α) text).2 h
    obtain ⟨n, h1, h2⟩ := t6_cstring_at text e he
    rw [ite_eq_left c, he]
    refine ⟨⟨fun q => (by cases q), fun q => absurd h q⟩, fun e' q => ?_⟩
    cases q
    exact ⟨n, by rw [← h1], h2⟩
  · have c : ¬ (Rs.bytes text).contains (0 : ℤ) = true := by simpa using h
    rw [ite_eq_right c]
    exact ⟨⟨fun _ => h, fun _ => rfl⟩, fun e q => (by cases q)⟩

/-- An endpoint is refused exactly when it holds a zero byte, with the place of the first one; otherwise it is the endpoint of the builder, whose other settings are kept. -/
theorem t6_set_url_endpoint (b : Gen.proj.ProjBuilder α) (endpoint : String) :
    ((0 : ℤ) ∉ Rs.bytes endpoint → b.set_url_endpoint endpoint = .ok { b with net := { b.net with endpoint := endpoint } }) ∧
    ((0 : ℤ) ∈ Rs.bytes endpoint → ∃ n : ℕ, b.set_url_endpoint endpoint = .error (.Creation ⟨n⟩) ∧ (Rs.bytes endpoint)[n]? = some 0 ∧
      ∀ m < n, (Rs.bytes endpoint)[m]? ≠ some 0) := by
  unfold Gen.proj.ProjBuilder.set_url_endpoint
  constructor
  · intro h
    cases q : Gen.outside.CString.new (α := α) endpoint with
    | ok s => rfl
    | error e => exact absurd ((t6_cstring (α := α) endpoint).1 ⟨e, q⟩) h
  · intro h
    obtain ⟨e, he⟩ := (t6_cstring (α := α) endpoint).2 h
    obtain ⟨n, h1, h2⟩ := t6_cstring_at endpoint e he
    refine ⟨n, ?_, h2⟩
    rw [he, ← h1]; rfl

/-- The texts of the errors of the builder, and which ones have a cause: only a zero byte and a wrong UTF-8 text. -/
theorem t6_create_error (n : Gen.outside.NulError) (m f : String) (u : Gen.outside.Utf8Error) (e : Gen.proj.ProjError) :
    Gen.proj.ProjCreateError.fmt (α := α) (.ArgumentNulError n) f =
      .ok (f ++ ("A nul byte was found in the PROJ string definition or CRS argument: " ++ ("" ++ ("nul byte found in provided data at position: " ++ toString n.at')))) ∧
    Gen.proj.ProjCreateError.fmt (α := α) (.ProjError m) f = .ok (f ++ ("The underlying PROJ call failed: " ++ m)) ∧
    Gen.proj.ProjCreateError.fmt (α := α) .MetadataObjectCreation f =
      .ok (f ++ "Pipeline objects cannot be used to produce a MetadataObject. Try assigning the epoch to one of the input projections") ∧
    Gen.proj.ProjCreateError.source (α := α) (.ArgumentNulError n) = some ("" ++ ("nul byte found in provided data at position: " ++ toString n.at')) ∧
    Gen.proj.ProjCreateError.source (α := α) (.ProjError m) = none ∧ Gen.proj.ProjCreateError.source (α := α) .MetadataObjectCreation = none ∧
    ((Gen.proj.ProjError.source (α := α) e).isSome = true ↔ (∃ n, e = .Creation n) ∨ ∃ u, e = .Utf8Error u) ∧
    Gen.proj.ProjError.source (α := α) (.Creation n) = some ("" ++ ("nul byte found in provided data at position: " ++ toString n.at')) ∧
    Gen.proj.ProjError.source (α := α) (.Utf8Error u) = some ((Gen.outside.Utf8Error.fmt (α := α) u "").toOption.getD "") := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  cases e <;> simp [Gen.proj.ProjError.source]

/-- `download_file` is the download with the network settings of the builder; the caller's function gets the builder and the fraction, and without one the download is never stopped. -/
theorem t6_download_file (b : Gen.proj.ProjBuilder α) (name : String) (ttl : Gen.proj.TtlSetting) (callback : Gen.proj.ProjBuilder α → α → Bool) :
    b.download_file name ttl none = Gen.network_download.download b.net name ttl (fun _ => true) ∧
    b.download_file name ttl (some callback) = Gen.network_download.download b.net name ttl (callback b) := ⟨rfl, rfl⟩

end ProjModel.T6Settings
