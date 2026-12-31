import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # A CRS has one meaning whatever the spelling of its name -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.X5Urn

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory Gen.iso19111.json

variable {α : Type} [Num α]

private def x5_glue (c : Char) : List String → List Char
  | [] => []
  | [a] => a.toList
  | a :: b :: t => a.toList ++ c :: x5_glue c (b :: t)

private theorem x5_locate (c : Char) (a b : List Char) (ha : c ∉ a) (k : ℕ) : Rs.locate (Rs.pChar c) (a ++ c :: b) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons d a ih =>
    have hd : ¬ d = c := fun e => ha (by simp [e])
    have := ih (fun h => ha (by simp [h])) (k + 1)
    rw [List.cons_append, Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_iff_eq, hd, ite_false]
    simp only [Rs.pChar] at this
    refine this.trans ?_
    simp only [List.length_cons]; congr 2; omega

private theorem x5_locate_none (c : Char) (a : List Char) (ha : c ∉ a) (k : ℕ) : Rs.locate (Rs.pChar c) a k = none := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons d a ih =>
    have hd : ¬ d = c := fun e => ha (by simp [e])
    rw [Rs.locate]
    simp only [Rs.pChar, Rs.pFn, beq_iff_eq, hd, ite_false]
    exact ih (fun h => ha (by simp [h])) (k + 1)

private theorem x5_locate_free (f : Char → Bool) (a : List Char) (ha : ∀ c ∈ a, f c = false) (k : ℕ) : Rs.locate (Rs.pFn f) a k = none := by
  induction a generalizing k with
  | nil => simp [Rs.locate, Rs.pFn]
  | cons d a ih =>
    rw [Rs.locate]
    simp only [Rs.pFn, ha d (by simp), Bool.false_eq_true, ite_false]
    exact ih (fun c h => ha c (by simp [h])) (k + 1)

private theorem x5_split_go (c : Char) (l : List String) (ne : l ≠ []) (h : ∀ p ∈ l, c ∉ p.toList) (n : ℕ) (hn : (x5_glue c l).length ≤ n) : Rs.splitGo (Rs.pChar c) n (x5_glue c l) = l := by
  induction l generalizing n with
  | nil => exact absurd rfl ne
  | cons a t ih =>
    cases t with
    | nil =>
      cases n with
      | zero => simp [Rs.splitGo, x5_glue]
      | succ n => unfold Rs.splitGo x5_glue; rw [x5_locate_none c _ (h a (by simp))]; simp
    | cons b t =>
      have e : x5_glue c (a :: b :: t) = a.toList ++ c :: x5_glue c (b :: t) := rfl
      rw [e] at hn ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      unfold Rs.splitGo
      rw [x5_locate c _ _ (h a (by simp))]
      simp only [Nat.zero_add]
      rw [List.take_left' rfl, show a.toList ++ c :: x5_glue c (b :: t) = (a.toList ++ [c]) ++ x5_glue c (b :: t) by simp, List.drop_left' (by simp),
        ih (by simp) (fun p hp => h p (by simp [hp])) n (by simp at hn; omega), String.ofList_toList]

private theorem x5_split (c : Char) (s : String) (l : List String) (ne : l ≠ []) (h : ∀ p ∈ l, c ∉ p.toList) (hs : s.toList = x5_glue c l) : Rs.split s (Rs.pChar c) = l.toArray := by
  unfold Rs.split
  rw [hs, x5_split_go c l ne h _ (by rw [← hs, String.length_toList])]

private theorem x5_no_space (s : String) (h : ' ' ∉ s.toList) : Rs.contains s (Rs.pChar ' ') = false := by
  unfold Rs.contains; rw [x5_locate_none ' ' _ h]; rfl

/-- A piece of a name: no colon, no comma, no space, no tab. -/
def X5Piece (s : String) : Prop := ':' ∉ s.toList ∧ ',' ∉ s.toList ∧ ' ' ∉ s.toList ∧ '\t' ∉ s.toList

/-- The database gives `crs` for the code `code` of `authority` (found in at most a thousand nested calls). -/
def X5Has (db : DatabaseContext α) (authority code : String) (crs : Crs α) : Prop :=
  ∀ n, 1000 ≤ n → (Gen.crs.ignf_definition.deep (α := α) n ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system (AuthorityFactory.create db authority) code = .ok crs

private theorem x5_part (db : DatabaseContext α) (authority version code : String) (crs : Crs α) (has : X5Has db authority code crs) (n : ℕ) (hn : 1000 ≤ n) :
    (Gen.crs.ignf_definition.deep (α := α) (n + 1) ()).part1.iso19111_json_crs_from_urn_part db "crs" authority version code = .ok crs := by
  show crs_from_urn_part.once (Gen.crs.ignf_definition.deep (α := α) n) db "crs" authority version code = _
  unfold crs_from_urn_part.once
  simp only [has n hn, ne_eq, not_true_eq_false, ite_false]
  rfl

private theorem x5_seven (db : DatabaseContext α) (text a b c kind authority version code : String) (ha : Rs.eqIgnoreCase a "urn" = true) (hk : (if kind = "CRS" then "crs" else kind) = "crs")
    (start : Rs.startsWith text (Rs.pStr "urn:ogc:def:crs,") = false) (space : Rs.contains text (Rs.pChar ' ') = false) (cut : Rs.split text (Rs.pChar ':') = #[a, b, c, kind, authority, version, code])
    (crs : Crs α) (has : X5Has db authority code crs) (n : ℕ) (hn : 1000 ≤ n) : crs_from_urn.once (Gen.crs.ignf_definition.deep (α := α) (n + 1)) text db = .ok (some crs) := by
  unfold crs_from_urn.once
  simp only [start, space, cut, Bool.false_eq_true, ite_false]
  simp only [show Int.ofNat (#[a, b, c, kind, authority, version, code]).size = 7 from rfl, show Rs.idx #[a, b, c, kind, authority, version, code] 0 = a from rfl,
    show Rs.idx #[a, b, c, kind, authority, version, code] 3 = kind from rfl, show Rs.idx #[a, b, c, kind, authority, version, code] 4 = authority from rfl,
    show Rs.idx #[a, b, c, kind, authority, version, code] 5 = version from rfl, show Rs.idx #[a, b, c, kind, authority, version, code] 6 = code from rfl, ha, and_self, ite_true, hk, x5_part db authority version code crs has n hn]
  rfl

private theorem x5_six (db : DatabaseContext α) (text a b c d e code : String) (start : Rs.startsWith text (Rs.pStr "urn:ogc:def:crs,") = false) (space : Rs.contains text (Rs.pChar ' ') = false)
    (cut : Rs.split text (Rs.pChar ':') = #["urn", b, c, d, e, code]) (authority : String) (crs : Crs α)
    (form : (c ≠ "def" ∧ c = "crs" ∧ d = authority) ∨ (c = "def" ∧ d = "crs" ∧ e = authority)) (has : X5Has db authority code crs) (n : ℕ) (hn : 1000 ≤ n) :
    crs_from_urn.once (Gen.crs.ignf_definition.deep (α := α) (n + 1)) text db = .ok (some crs) := by
  unfold crs_from_urn.once
  simp only [start, space, cut, Bool.false_eq_true, ite_false]
  simp only [show ¬ Int.ofNat (#["urn", b, c, d, e, code]).size = 7 from by simp, show Int.ofNat (#["urn", b, c, d, e, code]).size = 6 from rfl, show Rs.idx #["urn", b, c, d, e, code] 0 = "urn" from rfl,
    show Rs.idx #["urn", b, c, d, e, code] 2 = c from rfl, show Rs.idx #["urn", b, c, d, e, code] 3 = d from rfl, show Rs.idx #["urn", b, c, d, e, code] 4 = e from rfl,
    show Rs.idx #["urn", b, c, d, e, code] 5 = code from rfl, false_and, ite_false, true_and]
  rcases form with ⟨h1, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [ne_eq, h1, not_false_eq_true, ite_true, x5_part db d e code crs has n hn]; rfl
  · simp only [ne_eq, not_true_eq_false, ite_false, ite_true, x5_part db e "" code crs has n hn]; rfl

/-- One CRS, five spellings: where the database has the code under this authority, AUTHORITY:CODE, the URN of the OGC with
any version or none, in small or in capital letters, and the two older URN give the same CRS, the one of the database. -/
theorem x5_spellings (db : DatabaseContext α) (authority version code : String) (ha : X5Piece authority) (hv : X5Piece version) (hc : X5Piece code) (crs : Crs α) (has : X5Has db authority code crs) :
    crs_from_authority_code (authority ++ ":" ++ code) db = .ok (some crs) ∧
    crs_from_urn ("urn:ogc:def:crs:" ++ authority ++ ":" ++ version ++ ":" ++ code) db = .ok (some crs) ∧
    crs_from_urn ("URN:OGC:DEF:CRS:" ++ authority ++ ":" ++ version ++ ":" ++ code) db = .ok (some crs) ∧
    crs_from_urn ("urn:opengis:crs:" ++ authority ++ ":" ++ version ++ ":" ++ code) db = .ok (some crs) ∧
    crs_from_urn ("urn:x-ogc:def:crs:" ++ authority ++ ":" ++ code) db = .ok (some crs) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨v1, v2, v3, v4⟩ := hv
  obtain ⟨c1, c2, c3, c4⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show crs_from_authority_code.once (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) _ db = _
    have cut := x5_split ':' (authority ++ ":" ++ code) [authority, code] (by simp) (by simp [a1, c1]) (by simp [x5_glue])
    have space : Rs.contains (authority ++ ":" ++ code) (Rs.pAny #[' ', '\t']) = false := by
      unfold Rs.contains
      rw [show Rs.pAny #[' ', '\t'] = Rs.pFn #[' ', '\t'].contains from rfl, x5_locate_free _ _ (fun c hc => ?_)]
      · rfl
      · simp only [String.toList_append, List.mem_append] at hc
        have : c ≠ ' ' ∧ c ≠ '\t' := by
          rcases hc with (hc | hc) | hc
          · exact ⟨fun e => a3 (e ▸ hc), fun e => a4 (e ▸ hc)⟩
          · rw [show ":".toList = [':'] from rfl, List.mem_singleton] at hc; subst hc; decide
          · exact ⟨fun e => c3 (e ▸ hc), fun e => c4 (e ▸ hc)⟩
        simp [this.1, this.2]
    unfold crs_from_authority_code.once
    simp only [space, cut, Bool.false_eq_true, ite_false, show Int.ofNat ([authority, code].toArray).size = 2 from rfl, show Rs.idx [authority, code].toArray 0 = authority from rfl,
      show Rs.idx [authority, code].toArray 1 = code from rfl, ite_true, has Rs.loopFuel (by unfold Rs.loopFuel; omega)]
    rfl
  · exact x5_seven db _ "urn" "ogc" "def" "crs" authority version code (by decide) (by decide) (by simp [Rs.startsWith, Rs.pStr])
      (x5_no_space _ (by simp [a3, v3, c3])) (x5_split ':' _ ["urn", "ogc", "def", "crs", authority, version, code] (by simp) (by simp [a1, v1, c1]) (by simp [x5_glue])) crs has 999999 (by omega)
  · exact x5_seven db _ "URN" "OGC" "DEF" "CRS" authority version code (by decide) (by decide) (by simp [Rs.startsWith, Rs.pStr])
      (x5_no_space _ (by simp [a3, v3, c3])) (x5_split ':' _ ["URN", "OGC", "DEF", "CRS", authority, version, code] (by simp) (by simp [a1, v1, c1]) (by simp [x5_glue])) crs has 999999 (by omega)
  · exact x5_six db _ "opengis" "opengis" "crs" authority version code (by simp [Rs.startsWith, Rs.pStr])
      (x5_no_space _ (by simp [a3, v3, c3])) (x5_split ':' _ ["urn", "opengis", "crs", authority, version, code] (by simp) (by simp [a1, v1, c1]) (by simp [x5_glue])) authority crs (.inl ⟨by decide, rfl, rfl⟩) has 999999 (by omega)
  · exact x5_six db _ "x-ogc" "x-ogc" "def" "crs" authority code (by simp [Rs.startsWith, Rs.pStr])
      (x5_no_space _ (by simp [a3, c3])) (x5_split ':' _ ["urn", "x-ogc", "def", "crs", authority, code] (by simp) (by simp [a1, c1]) (by simp [x5_glue])) authority crs (.inr ⟨rfl, rfl, rfl⟩) has 999999 (by omega)

/-- The URN of two components is the compound of the two CRS of the database, in this order, under their two names joined
by " + ". -/
theorem x5_urn_compound (db : DatabaseContext α) (a1 v1 c1 a2 v2 c2 : String) (h : ∀ s ∈ [a1, v1, c1, a2, v2, c2], X5Piece s) (first second : Crs α)
    (has1 : X5Has db a1 c1 first) (has2 : X5Has db a2 c2 second) (named : Crs.name (α := α) first ≠ "") :
    crs_from_urn ("urn:ogc:def:crs,crs:" ++ a1 ++ ":" ++ v1 ++ ":" ++ c1 ++ ",crs:" ++ a2 ++ ":" ++ v2 ++ ":" ++ c2) db =
      (CompoundCRS.of_text (α := α) (Crs.name (α := α) first ++ " + " ++ Crs.name (α := α) second) #[first, second]).map fun compound => some (.Compound compound) := by
  have cut := x5_split ',' ("urn:ogc:def:crs,crs:" ++ a1 ++ ":" ++ v1 ++ ":" ++ c1 ++ ",crs:" ++ a2 ++ ":" ++ v2 ++ ":" ++ c2)
    ["urn:ogc:def:crs", "crs:" ++ a1 ++ ":" ++ v1 ++ ":" ++ c1, "crs:" ++ a2 ++ ":" ++ v2 ++ ":" ++ c2] (by simp)
    (by
      have := fun s hs => (h s hs).2.1
      simp at this
      simp [this]) (by simp [x5_glue])
  have part : ∀ a v c, X5Piece a → X5Piece v → X5Piece c → Rs.split ("crs:" ++ a ++ ":" ++ v ++ ":" ++ c) (Rs.pChar ':') = #["crs", a, v, c] := fun a v c ha hv hc =>
    x5_split ':' _ ["crs", a, v, c] (by simp) (by simp [ha.1, hv.1, hc.1]) (by simp [x5_glue])
  have p1 := part a1 v1 c1 (h _ (by simp)) (h _ (by simp)) (h _ (by simp))
  have p2 := part a2 v2 c2 (h _ (by simp)) (h _ (by simp)) (h _ (by simp))
  show crs_from_urn.once (Gen.crs.ignf_definition.deep (α := α) (999999 + 1)) _ db = _
  unfold crs_from_urn.once
  rw [ite_eq_left (by simp [Rs.startsWith, Rs.pStr])]
  have inner : ∀ text, (Gen.crs.ignf_definition.deep (α := α) (999999 + 1) ()).part1.iso19111_json_crs_from_urn_combination text db = crs_from_urn_combination.once (Gen.crs.ignf_definition.deep (α := α) 999999) text db := fun _ => rfl
  rw [inner]
  unfold crs_from_urn_combination.once
  rw [cut]
  have e1 : Rs.idx ["urn:ogc:def:crs", "crs:" ++ a1 ++ ":" ++ v1 ++ ":" ++ c1, "crs:" ++ a2 ++ ":" ++ v2 ++ ":" ++ c2].toArray 0 = "urn:ogc:def:crs" := rfl
  have three : ¬ Int.ofNat (["urn:ogc:def:crs", "crs:" ++ a1 ++ ":" ++ v1 ++ ":" ++ c1, "crs:" ++ a2 ++ ":" ++ v2 ++ ":" ++ c2].toArray).size = 4 := by simp
  have slice : Rs.slice ["urn:ogc:def:crs", "crs:" ++ a1 ++ ":" ++ v1 ++ ":" ++ c1, "crs:" ++ a2 ++ ":" ++ v2 ++ ":" ++ c2].toArray 1 (Int.ofNat (["urn:ogc:def:crs", "crs:" ++ a1 ++ ":" ++ v1 ++ ":" ++ c1, "crs:" ++ a2 ++ ":" ++ v2 ++ ":" ++ c2].toArray).size) =
      #["crs:" ++ a1 ++ ":" ++ v1 ++ ":" ++ c1, "crs:" ++ a2 ++ ":" ++ v2 ++ ":" ++ c2] := by simp [Rs.slice]
  have h1 := has1 999999 (by omega)
  have h2 := has2 999999 (by omega)
  have n0 : (Crs.name (α := α) first).isEmpty = false := by simpa using named
  simp only [three, false_and, ite_false, slice]
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, p1, p2, show ∀ a v c, Int.ofNat (#["crs", a, v, c] : Array String).size = 4 from fun _ _ _ => rfl, show ∀ a v c, Rs.idx (#["crs", a, v, c] : Array String) 0 = "crs" from fun _ _ _ => rfl,
    show ∀ a v c, Rs.idx (#["crs", a, v, c] : Array String) 1 = a from fun _ _ _ => rfl, show ∀ a v c, Rs.idx (#["crs", a, v, c] : Array String) 3 = c from fun _ _ _ => rfl, ne_eq, not_true_eq_false, ite_false, h1, h2, bind, Except.bind, pure, Except.pure,
    show "".isEmpty = true from rfl, String.empty_append, n0, Bool.false_eq_true, not_false_eq_true, ite_true]
  rw [show ((#[] : Array (Crs α)).push first).push second = #[first, second] from rfl]
  cases CompoundCRS.of_text (α := α) (Crs.name (α := α) first ++ " + " ++ Crs.name (α := α) second) #[first, second] <;> rfl

/-- The kinds of objects, other than a CRS, that a URN of the OGC can name here. -/
def X5Kinds : List String := ["datum", "ensemble", "meridian", "ellipsoid", "coordinateOperation", "coordinateMetadata"]

/-- The database gives `object` for this kind, authority and code (found in at most a thousand nested calls). -/
def X5HasObject (db : DatabaseContext α) (kind authority code : String) (object : UserObject α) : Prop :=
  ∀ n, 1000 ≤ n → typed_object.once (Gen.crs.ignf_definition.deep (α := α) n) (AuthorityFactory.create db authority) kind code = .ok object

/-- The URN of a datum, an ensemble, a prime meridian, an ellipsoid, an operation or a coordinate metadata gives the object
of the database under this authority and code, whatever the version; a URN of any other kind is left to the CRS reader. -/
theorem x5_urn_object (db : DatabaseContext α) (kind authority version code : String) (hk : X5Piece kind) (ha : X5Piece authority)
    (hv : X5Piece version) (hc : X5Piece code) :
    (∀ object, kind ∈ X5Kinds → X5HasObject db kind authority code object →
      object_from_urn ("urn:ogc:def:" ++ kind ++ ":" ++ authority ++ ":" ++ version ++ ":" ++ code) db = .ok (some object)) ∧
    (kind ∉ X5Kinds → object_from_urn ("urn:ogc:def:" ++ kind ++ ":" ++ authority ++ ":" ++ version ++ ":" ++ code) db = .ok none) := by
  have cut := x5_split ':' ("urn:ogc:def:" ++ kind ++ ":" ++ authority ++ ":" ++ version ++ ":" ++ code)
    ["urn", "ogc", "def", kind, authority, version, code] (by simp) (by simp [hk.1, ha.1, hv.1, hc.1]) (by simp [x5_glue])
  have space : Rs.contains ("urn:ogc:def:" ++ kind ++ ":" ++ authority ++ ":" ++ version ++ ":" ++ code) (Rs.pChar ' ') = false :=
    x5_no_space _ (by simp [hk.2.2.1, ha.2.2.1, hv.2.2.1, hc.2.2.1])
  have comma : ',' ∉ ("urn:ogc:def:" ++ kind ++ ":" ++ authority ++ ":" ++ version ++ ":" ++ code).toList := by
    simp [hk.2.1, ha.2.1, hv.2.1, hc.2.1]
  have start : Rs.startsWith ("urn:ogc:def:" ++ kind ++ ":" ++ authority ++ ":" ++ version ++ ":" ++ code)
      (Rs.pStr "urn:ogc:def:coordinateOperation,") = false := by
    by_contra h
    rw [Bool.not_eq_false] at h
    apply comma
    unfold Rs.startsWith Rs.pStr at h
    split at h
    · rename_i p
      exact (List.isPrefixOf_iff_prefix.1 p).subset (by decide)
    · cases h
  have size : Int.ofNat (["urn", "ogc", "def", kind, authority, version, code].toArray).size = 7 := rfl
  have e0 : Rs.idx ["urn", "ogc", "def", kind, authority, version, code].toArray 0 = "urn" := rfl
  have e1 : Rs.idx ["urn", "ogc", "def", kind, authority, version, code].toArray 1 = "ogc" := rfl
  have e3 : Rs.idx ["urn", "ogc", "def", kind, authority, version, code].toArray 3 = kind := rfl
  have e4 : Rs.idx ["urn", "ogc", "def", kind, authority, version, code].toArray 4 = authority := rfl
  have e5 : Rs.idx ["urn", "ogc", "def", kind, authority, version, code].toArray 5 = version := rfl
  have e6 : Rs.idx ["urn", "ogc", "def", kind, authority, version, code].toArray 6 = code := rfl
  have u : Rs.eqIgnoreCase "urn" "urn" = true := by decide
  constructor
  · intro object mem has
    show object_from_urn.once (Gen.crs.ignf_definition.deep (α := α) (999999 + 1)) _ db = _
    have inner : ∀ f k c, (Gen.crs.ignf_definition.deep (α := α) (999999 + 1) ()).part1.iso19111_json_typed_object f k c =
      typed_object.once (Gen.crs.ignf_definition.deep (α := α) 999999) f k c := fun _ _ _ => rfl
    have read : read_urn_object (α := α) db authority version (fun factory =>
        (Gen.crs.ignf_definition.deep (α := α) (999999 + 1) ()).part1.iso19111_json_typed_object factory kind code) = .ok object := by
      unfold read_urn_object read_urn_object.once
      simp only [inner, has 999999 (by omega)]
      rfl
    unfold object_from_urn.once
    simp only [start, space, cut, size, e0, e1, e3, e4, e5, e6, u, read, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, or_self]
    simp only [X5Kinds, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro mem
    show object_from_urn.once (Gen.crs.ignf_definition.deep (α := α) (999999 + 1)) _ db = _
    unfold object_from_urn.once
    simp only [start, space, cut, size, e0, e1, e3, u, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, or_self]
    simp only [X5Kinds, List.mem_cons, List.not_mem_nil, or_false, not_or] at mem
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mem
    split
    · exact absurd rfl m1
    · exact absurd rfl m2
    · exact absurd rfl m3
    · exact absurd rfl m4
    · exact absurd rfl m5
    · exact absurd rfl m6
    · rfl

end ProjModel.X5Urn
