import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: the words of a definition -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Words

open Gen.bin.cs2cs LotC

variable {α : Type} [Num α]

/-- A word without the signs `+` at its front. -/
def u1_bare (word : String) : String := Rs.trimStartMatches word (Rs.pChar '+')

/-- What the first word that starts with `key`, signs `+` aside, has after it. -/
def u1_value (definition key : String) : Option String := (Rs.words definition).toList.findSome? fun word => Rs.stripPrefix (u1_bare word) (Rs.pStr key)

/-- A name: not empty, letters without accent, digits and `_` only. -/
def u1_name (s : String) : Prop := s ≠ "" ∧ ∀ c ∈ s.toList, Rs.isAlnum (Rs.cp c) = true ∨ c = '_'

theorem u1_name_iff (s : String) : ¬ ((s.isEmpty = true) ∨ ¬ ((Rs.chars s).all (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_')))) = true) ↔ u1_name s := by
  unfold u1_name Rs.chars
  simp only [not_or, not_not, Array.all_eq_true', Bool.or_eq_true, decide_eq_true_eq, String.isEmpty_iff, List.mem_toArray]

theorem u1_one (n : ℕ) : Int.ofNat n = 1 ↔ n = 1 := ⟨fun h => Int.ofNat.inj h, fun h => by rw [h]; rfl⟩

theorem u1_loop {β γ : Type} (l : List β) (f : β → Option γ) (F : β → Option γ × Unit → Id (ForInStep (Option γ × Unit)))
    (h : ∀ b s, F b s = (match f b with | some r => ForInStep.done (some r, ()) | none => ForInStep.yield (none, ()))) :
    forIn l ((none, ()) : Option γ × Unit) F = ((l.findSome? f, ()) : Option γ × Unit) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.findSome?_cons, h]
    cases f a with
    | none => exact ih
    | some r => rfl

/-- The projection of a PROJ string: what follows the first `proj=` that is not empty, in small letters; nothing when no word gives one. -/
theorem u1_explicit_proj (definition : String) : explicit_proj (α := α) definition =
    (Rs.words definition).toList.findSome? fun word => (Rs.stripPrefix (u1_bare word) (Rs.pStr "proj=")).bind fun value => if value = "" then none else some (Rs.lower value) := by
  unfold explicit_proj
  rw [← Array.forIn_toList, u1_loop _ (fun word => (Rs.stripPrefix (u1_bare word) (Rs.pStr "proj=")).bind fun value => if value = "" then none else some (some (Rs.lower value)))]
  · generalize (Rs.words definition).toList = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.findSome?_cons, List.findSome?_cons]
      cases Rs.stripPrefix (u1_bare a) (Rs.pStr "proj=") with
      | none => exact ih
      | some v =>
        dsimp only [Option.bind]
        by_cases h : v = ""
        · rw [ite_eq_left h, ite_eq_left h]; exact ih
        · rw [ite_eq_right h, ite_eq_right h]; rfl
  · intro b s
    unfold u1_bare
    dsimp only
    cases Rs.stripPrefix (Rs.trimStartMatches b (Rs.pChar '+')) (Rs.pStr "proj=") with
    | none => rfl
    | some v =>
      dsimp only [Option.bind]
      by_cases h : v = ""
      · subst h; rfl
      · rw [ite_eq_left (by simpa using h), ite_eq_right h]; rfl

/-- Angles are in degrees when no word says `units=`, or when the first one says deg, degree, degrees or d, whatever the case; a later `units=` is not read. -/
theorem u1_degree_units (definition : String) : degree_units (α := α) definition = true ↔
    ∀ unit, u1_value definition "units=" = some unit → Rs.lower unit ∈ ["deg", "degree", "degrees", "d"] := by
  have key : degree_units (α := α) definition = (match u1_value definition "units=" with
      | some unit => decide (Rs.lower unit ∈ ["deg", "degree", "degrees", "d"])
      | none => true) := by
    unfold degree_units u1_value
    rw [← Array.forIn_toList, u1_loop _ (fun word => (Rs.stripPrefix (u1_bare word) (Rs.pStr "units=")).map fun unit => decide (Rs.lower unit ∈ ["deg", "degree", "degrees", "d"]))]
    · generalize (Rs.words definition).toList = l
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.findSome?_cons, List.findSome?_cons]
        cases Rs.stripPrefix (u1_bare a) (Rs.pStr "units=") with
        | none => exact ih
        | some v => rfl
    · intro b s
      unfold u1_bare
      dsimp only
      cases Rs.stripPrefix (Rs.trimStartMatches b (Rs.pChar '+')) (Rs.pStr "units=") with
      | none => rfl
      | some v =>
        dsimp only [Option.map]
        congr 4
        split <;> simp_all
  rw [key]
  cases u1_value definition "units=" <;> simp

/-- What `init=` names: `epsg:` or `EPSG:` then a 64-bit integer up to the first `+` or `:`, written back without its zeros at the front; or `IGNF:` then any text up to the first `+` or `:`. -/
def u1_init_code (rest : String) : Option (String × String) :=
  match (Rs.stripPrefix rest (Rs.pStr "epsg:")).or (Rs.stripPrefix rest (Rs.pStr "EPSG:")) with
  | some code => (Rs.getO (Rs.split code (Rs.pAny #['+', ':'])) 0).bind fun digits => (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) digits).toOption.map fun n => ("EPSG", toString n)
  | none => (Rs.stripPrefix rest (Rs.pStr "IGNF:")).bind fun code => (Rs.getO (Rs.split code (Rs.pAny #['+', ':'])) 0).map fun piece => ("IGNF", piece)

/-- The registry and the code of a definition are those of its first word `init=`, whatever comes after it: when this word names no known registry, or no integer for EPSG, there are none. -/
theorem u1_init_authority (definition : String) : init_authority (α := α) definition = (u1_value definition "init=").bind u1_init_code := by
  unfold init_authority u1_value
  simp only [u1_bare]
  rw [← Array.forIn_toList]
  dsimp only [bind, Option.bind]
  generalize (Rs.words definition).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.findSome?_cons]
    dsimp only [bind, Option.bind]
    cases Rs.stripPrefix (Rs.trimStartMatches a (Rs.pChar '+')) (Rs.pStr "init=") with
    | none => exact ih
    | some rest =>
      dsimp only
      unfold u1_init_code
      cases (Rs.stripPrefix rest (Rs.pStr "epsg:")).or (Rs.stripPrefix rest (Rs.pStr "EPSG:")) with
      | some code =>
        dsimp only
        cases Rs.getO (Rs.split code (Rs.pAny #['+', ':'])) 0 with
        | none => rfl
        | some d => dsimp only [Option.bind]; cases (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) d).toOption <;> rfl
      | none =>
        dsimp only
        cases Rs.stripPrefix rest (Rs.pStr "IGNF:") with
        | none => rfl
        | some code => dsimp only [Option.bind]; cases Rs.getO (Rs.split code (Rs.pAny #['+', ':'])) 0 <;> rfl

/-- Some word of the definition, signs `+` aside, satisfies `P`. -/
def u1_has (definition : String) (P : String → Prop) : Prop := ∃ word ∈ (Rs.words definition).toList, P (u1_bare word)

theorem u1_starts (s : String) (l : String) : Rs.startsWith s (Rs.pStr l) = true ↔ l.toList <+: s.toList := by
  unfold Rs.startsWith Rs.pStr
  rw [← List.isPrefixOf_iff_prefix]
  cases l.toList.isPrefixOf s.toList <;> simp

/-- A definition has a height when a word is one of the five keys of heights, alone or before a value; a flag is there when a word is this flag exactly; angles are in grads when a word is one of the four units of grads. The signs `+` at the front do not count, and case does. -/
theorem u1_has_words (definition flag : String) :
    (has_height (α := α) definition = true ↔ u1_has definition fun word => ∃ key ∈ ["geoidgrids", "geoid", "vunits", "vto_meter", "vgridshift"], word = key ∨ (key ++ "=").toList <+: word.toList) ∧
    (has_flag (α := α) definition flag = true ↔ u1_has definition fun word => word = flag) ∧
    (grad_units (α := α) definition = true ↔ u1_has definition fun word => word ∈ ["units=grad", "units=grads", "units=gon", "units=g"]) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold has_height u1_has u1_bare
    rw [Array.any_eq_true']
    simp only [Array.mem_toList_iff, u1_starts, Array.any_eq_true', Bool.or_eq_true, decide_eq_true_eq]
    simp
  · unfold has_flag u1_has u1_bare
    rw [Array.any_eq_true']
    simp
  · unfold grad_units u1_has u1_bare
    rw [Array.any_eq_true']
    simp only [Array.mem_toList_iff]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    split <;> simp_all

/-- The words that give an ellipsoid. -/
def u1_ellipsoid_word (word : String) : Bool :=
  ["ellps=", "datum=", "a=", "b=", "rf=", "f=", "es=", "e=", "R="].any fun key => Rs.startsWith (u1_bare word) (Rs.pStr key)

/-- The step `+proj=geoc` keeps the words that give the ellipsoid, all of them, in their order and nothing else, each with a sign `+` at its front. -/
theorem u1_geoc_definition (definition : String) : geoc_definition (α := α) definition =
    " ".intercalate ("+proj=geoc" :: ((Rs.words definition).toList.filter u1_ellipsoid_word).map fun word => if Rs.startsWith word (Rs.pChar '+') then word else "+" ++ word) := by
  unfold geoc_definition
  dsimp only
  rw [← Array.forIn_toList]
  generalize (Rs.words definition).toList = l
  have loop : ∀ (l : List String) (init : Array String) (F : String → Array String → Id (ForInStep (Array String))),
      (∀ w s, F w s = ForInStep.yield (if u1_ellipsoid_word w then s.push (if Rs.startsWith w (Rs.pChar '+') then w else "+" ++ w) else s)) →
      (forIn l init F : Id (Array String)) = init ++ ((l.filter u1_ellipsoid_word).map fun word => if Rs.startsWith word (Rs.pChar '+') then word else "+" ++ word).toArray := by
    intro l init F h
    induction l generalizing init with
    | nil => simp
    | cons a l ih =>
      rw [List.forIn_cons, h]
      refine (ih _).trans ?_
      by_cases q : u1_ellipsoid_word a = true
      · rw [ite_eq_left q, List.filter_cons_of_pos q]; simp
      · rw [ite_eq_right q, List.filter_cons_of_neg q]
  show Rs.join (Id.run (forIn l #["+proj=geoc"] _)) " " = _
  rw [loop]
  · unfold Rs.join; simp
  · intro w s
    have e : (((((((((Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "ellps=")) || (Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "datum="))) || (Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "a="))) || (Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "b="))) || (Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "rf="))) || (Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "f="))) || (Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "es="))) || (Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "e="))) || (Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "R="))) = u1_ellipsoid_word w := by
      unfold u1_ellipsoid_word u1_bare
      simp [Bool.or_assoc]
    rw [e]
    split_ifs <;> rfl

/-- `registry:code` is read from a text of one word with no `proj=` in it: what comes before the first `+` must be two names with a colon between them, and these are the answer. A vertical part after the `+` is dropped without a word. -/
theorem u1_first_auth (text auth code : String) : first_auth (α := α) text = some (auth, code) ↔
    (Rs.words (Rs.trim text)).size = 1 ∧ Rs.contains (Rs.trim text) (Rs.pStr "proj=") = false ∧
      (∃ piece, Rs.getO (Rs.split (Rs.trim text) (Rs.pChar '+')) 0 = some piece ∧ Rs.splitOnce (Rs.trim piece) (Rs.pChar ':') = some (auth, code)) ∧ u1_name auth ∧ u1_name code := by
  unfold first_auth
  dsimp only
  have empty : (Rs.words (Rs.trim text)).size = 1 → (Rs.trim text).isEmpty = false := by
    intro h
    by_contra c
    have : Rs.trim text = "" := by simpa using c
    rw [this] at h
    revert h; decide +kernel
  by_cases h : (((Rs.trim text).isEmpty = true) ∨ ((Rs.contains (Rs.trim text) (Rs.pStr "proj=")) = true)) ∨ ((Int.ofNat (Rs.words (Rs.trim text)).size) ≠ (1 : Int))
  · rw [ite_eq_left h]
    constructor
    · intro q; exact absurd q.symm (Option.some_ne_none _)
    · rintro ⟨a, b, -⟩
      rcases h with (h | h) | h
      · rw [empty a] at h; cases h
      · rw [b] at h; cases h
      · exact absurd (by rw [a]; rfl) h
  rw [ite_eq_right h]
  push Not at h
  have h1 : (Rs.words (Rs.trim text)).size = 1 := (u1_one _).1 h.2
  have h2 : Rs.contains (Rs.trim text) (Rs.pStr "proj=") = false := by have := h.1.2; simpa using this
  dsimp only [bind, Option.bind]
  cases Rs.getO (Rs.split (Rs.trim text) (Rs.pChar '+')) 0 with
  | none => simp
  | some piece =>
    dsimp only
    cases hs : Rs.splitOnce (Rs.trim piece) (Rs.pChar ':') with
    | none => simp [hs]
    | some p =>
      obtain ⟨a, c⟩ := p
      dsimp only
      have na := u1_name_iff a
      have nc := u1_name_iff c
      by_cases q : u1_name a ∧ u1_name c
      · have r := na.2 q.1; have r' := nc.2 q.2
        rw [ite_eq_right (by rw [or_assoc]; exact not_or.2 ⟨r, r'⟩)]
        constructor
        · intro e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ⟨h1, h2, ⟨piece, rfl, hs⟩, q⟩
        · rintro ⟨-, -, ⟨x, e1, e2⟩, -⟩; obtain rfl := Option.some.inj e1; rw [hs] at e2; exact e2
      · have r := not_and_or.1 q
        rw [← na, ← nc, not_not, not_not] at r
        rw [ite_eq_left (by rw [or_assoc]; exact r)]
        constructor
        · intro e; exact absurd e.symm (Option.some_ne_none _)
        · rintro ⟨-, -, ⟨x, e1, e2⟩, q'⟩; obtain rfl := Option.some.inj e1; rw [hs] at e2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2); exact absurd q' q

/-- `horizontal+vertical`: a text of one word with no `proj=`, cut at its only `+`, whose left part gives a registry and a code and whose right part is not empty. The answer is the left part. -/
theorem u1_compound_notation (text horizontal : String) : compound_notation (α := α) text = some horizontal ↔
    (Rs.words (Rs.trim text)).size = 1 ∧ Rs.contains (Rs.trim text) (Rs.pStr "proj=") = false ∧
      ∃ vertical, Rs.splitOnce (Rs.trim text) (Rs.pChar '+') = some (horizontal, vertical) ∧ vertical ≠ "" ∧ Rs.contains vertical (Rs.pChar '+') = false ∧
        (first_auth (α := α) horizontal).isSome = true := by
  unfold compound_notation
  dsimp only
  by_cases h : ((Rs.contains (Rs.trim text) (Rs.pStr "proj=")) = true) ∨ ((Int.ofNat (Rs.words (Rs.trim text)).size) ≠ (1 : Int))
  · rw [ite_eq_left h]
    constructor
    · intro q; exact absurd q.symm (Option.some_ne_none _)
    · rintro ⟨a, b, -⟩
      rcases h with h | h
      · rw [b] at h; cases h
      · exact absurd (by rw [a]; rfl) h
  rw [ite_eq_right h]
  push Not at h
  have h1 : (Rs.words (Rs.trim text)).size = 1 := (u1_one _).1 h.2
  have h2 : Rs.contains (Rs.trim text) (Rs.pStr "proj=") = false := by have := h.1; simpa using this
  dsimp only [bind, Option.bind]
  cases Rs.splitOnce (Rs.trim text) (Rs.pChar '+') with
  | none => simp
  | some p =>
    obtain ⟨a, v⟩ := p
    dsimp only
    by_cases q : (v.isEmpty = true) ∨ ((Rs.contains v (Rs.pChar '+')) = true)
    · rw [ite_eq_left q]
      constructor
      · intro e; exact absurd e.symm (Option.some_ne_none _)
      · rintro ⟨-, -, x, e, e1, e2, -⟩
        cases e
        rcases q with q | q
        · exact absurd (by simpa using q) e1
        · rw [e2] at q; cases q
    · rw [ite_eq_right q]
      push Not at q
      cases hf : first_auth (α := α) a with
      | none =>
        constructor
        · intro e; exact absurd e.symm (Option.some_ne_none _)
        · rintro ⟨-, -, x, e, -, -, e3⟩; cases e; rw [hf] at e3; cases e3
      | some r =>
        constructor
        · intro e; obtain rfl := Option.some.inj e
          exact ⟨h1, h2, v, rfl, by simpa using q.1, by simpa using q.2, by rw [hf]; rfl⟩
        · rintro ⟨-, -, x, e, -⟩; cases e; rfl

/-- A text is a code of EPSG exactly when, spaces around it aside, it is `epsg` in any case, a colon, then numbers in digits with one `+` between two of them. -/
theorem u1_epsg_token (text : String) : epsg_token (α := α) text = true ↔ ∃ auth code, Rs.splitOnce (Rs.trim text) (Rs.pChar ':') = some (auth, code) ∧
    Rs.lower auth = "epsg" ∧ ∀ part ∈ (Rs.split code (Rs.pChar '+')).toList, part ≠ "" ∧ ∀ c ∈ part.toList, Rs.isDigit (Rs.cp c) = true := by
  unfold epsg_token
  dsimp only
  cases Rs.splitOnce (Rs.trim text) (Rs.pChar ':') with
  | none => simp
  | some p =>
    obtain ⟨a, c⟩ := p
    have e : (∀ part ∈ (Rs.split c (Rs.pChar '+')).toList, part ≠ "" ∧ ∀ c ∈ part.toList, Rs.isDigit (Rs.cp c) = true) → c ≠ "" := by
      rintro h rfl
      exact (h "" (by decide +kernel)).1 rfl
    have l : Rs.lower "EPSG" = "epsg" := by decide +kernel
    simp only [id_run, id_pure, Rs.eqIgnoreCase, Rs.chars, l, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.all_eq_true', String.isEmpty_eq_false_iff, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨a, c, ⟨rfl, rfl⟩, h1, by simpa using h3⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h1, h3⟩
      exact ⟨⟨h1, e h3⟩, by simpa using h3⟩

/-- `+init=IGNF:code`, with or without the sign and with the registry in any case, becomes `IGNF:code` when the code is a name; any other text comes back as it was. -/
theorem u1_init_side_as_code (text : String) :
    (∀ rest auth code, (Rs.stripPrefix (Rs.trim text) (Rs.pStr "+init=")).or (Rs.stripPrefix (Rs.trim text) (Rs.pStr "init=")) = some rest → Rs.splitOnce rest (Rs.pChar ':') = some (auth, code) →
      Rs.upper auth = "IGNF" → u1_name code → init_side_as_code (α := α) text = "IGNF:" ++ code) ∧
    ((¬ ∃ rest auth code, (Rs.stripPrefix (Rs.trim text) (Rs.pStr "+init=")).or (Rs.stripPrefix (Rs.trim text) (Rs.pStr "init=")) = some rest ∧ Rs.splitOnce rest (Rs.pChar ':') = some (auth, code) ∧
      Rs.upper auth = "IGNF" ∧ u1_name code) → init_side_as_code (α := α) text = text) := by
  unfold init_side_as_code
  dsimp only
  cases (Rs.stripPrefix (Rs.trim text) (Rs.pStr "+init=")).or (Rs.stripPrefix (Rs.trim text) (Rs.pStr "init=")) with
  | none => exact ⟨fun _ _ _ h => (by cases h), fun _ => rfl⟩
  | some rest =>
    dsimp only
    cases hs : Rs.splitOnce rest (Rs.pChar ':') with
    | none => exact ⟨fun _ _ _ h h' => (by cases h; rw [hs] at h'; cases h'), fun _ => rfl⟩
    | some p =>
      obtain ⟨a, c⟩ := p
      dsimp only
      have n := u1_name_iff c
      have g : ((Rs.upper a = "IGNF" ∧ ¬ (c.isEmpty = true)) ∧ ((Rs.chars c).all (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_')))) = true) ↔ (Rs.upper a = "IGNF" ∧ u1_name c) := by
        rw [← n, not_or, not_not, and_assoc]
      constructor
      · intro r x y h h' h1 h2
        cases h; rw [hs] at h'; cases h'
        rw [ite_eq_left (g.2 ⟨h1, h2⟩), h1]; rfl
      · intro h
        rw [ite_eq_right (fun q => h ⟨rest, a, c, rfl, hs, g.1 q⟩)]; rfl

end ProjModel.U1Words
