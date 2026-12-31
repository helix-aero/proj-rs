import ProjProofs.Iso.ModelConvmethod

/-! # `iso19111::parammap`: the method tables and their three look-ups -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ProjProofs.BuildIso
open ProjModel ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.parammap

/-- The three method tables in look-up order: the projections of PROJ, its other methods, and the EPSG methods PROJ has no projection for. -/
noncomputable def table : List MethodMap := (PROJECTION_METHODS (α := ℝ) ++ OTHER_METHODS (α := ℝ) ++ UNKNOWN_TO_PROJ_METHODS (α := ℝ)).toList

/-- A name as the index stores it: no case, no separators. -/
noncomputable def canon (s : String) : String := canonical_name (α := ℝ) s

private noncomputable def step (f : MethodMap → Option String) (idx : Array (String × MethodMap)) (m : MethodMap) : Array (String × MethodMap) :=
  match f m with
  | some n => if ¬ Rs.mapHas idx (canonical_name (α := ℝ) n) then Rs.mapPut none idx (canonical_name (α := ℝ) n) m else idx
  | none => idx

private theorem index_eq (f : MethodMap → Option String) : index_by (α := ℝ) f = table.foldl (step f) #[] := by
  unfold index_by table
  generalize (PROJECTION_METHODS (α := ℝ) ++ OTHER_METHODS (α := ℝ) ++ UNKNOWN_TO_PROJ_METHODS (α := ℝ)) = A
  simp only [Id.run]
  rw [← Array.forIn_toList]
  have h : ∀ (l : List MethodMap) (init : Array (String × MethodMap)),
      (forIn (m := Id) l init fun m idx =>
        match f m with
        | some n => if ¬ Rs.mapHas idx (canonical_name (α := ℝ) n) then
              pure (ForInStep.yield (Rs.mapPut none idx (canonical_name (α := ℝ) n) m))
            else pure (ForInStep.yield idx)
        | _ => pure (ForInStep.yield idx)) = l.foldl (step f) init := by
    intro l
    induction l with
    | nil => intro i; rfl
    | cons a l ih =>
      intro i
      rw [List.forIn_cons, List.foldl_cons, ← ih]
      unfold step
      cases f a with
      | none => rfl
      | some n =>
        by_cases c : Rs.mapHas i (canonical_name (α := ℝ) n) = true
        · simp only [c, not_true, if_false]; rfl
        · simp only [c, Bool.false_eq_true, not_false_eq_true, if_true]; rfl
  show (forIn (m := Id) A.toList #[] _ >>= pure) = _
  rw [bind_pure]
  exact h _ _

private theorem lookup (f : MethodMap → Option String) (k : String) (l : List MethodMap) (idx : Array (String × MethodMap)) :
    Rs.mapGet (l.foldl (step f) idx) k =
      (Rs.mapGet idx k).or (l.find? fun m => (f m).map canon == some k) := by
  induction l generalizing idx with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.find?_cons]
    unfold step
    cases hf : f a with
    | none => simp
    | some n =>
      by_cases c : Rs.mapHas idx (canonical_name (α := ℝ) n) = true
      · simp only [c, not_true, if_false, Option.map_some]
        by_cases e : canon n = k
        · have : (Rs.mapGet idx k).isSome := by
            have c' := c
            unfold Rs.mapHas at c'
            unfold Rs.mapGet
            rw [Option.isSome_map, Array.find?_isSome]
            simpa [← e, canon] using Array.any_eq_true'.mp c'
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
          simp [hv]
        · have : (some (canon n) == some k) = false := by simpa using e
          simp [this]
      · simp only [c, Bool.false_eq_true, not_false_eq_true, if_true, Option.map_some]
        have put : Rs.mapPut none idx (canonical_name (α := ℝ) n) a = idx.push (canon n, a) := by
          unfold Rs.mapPut; simp only [c, Bool.false_eq_true, if_false]; rfl
        rw [put]
        unfold Rs.mapGet
        rw [Array.find?_push]
        cases h : Array.find? (fun x => x.1 == k) idx with
        | some v => simp
        | none =>
          by_cases e : canon n = k
          · have : (some (canon n) == some k) = true := by simpa using e
            simp [e, this]
          · have : (some (canon n) == some k) = false := by simpa using e
            simp [e, this]

attribute [local irreducible] table canon canonical_name index_by

private theorem found (f : MethodMap → Option String) (k : String) :
    Rs.mapGet (index_by (α := ℝ) f) k = table.find? fun m => (f m).map canon == some k := by
  rw [index_eq, lookup]
  have e : Rs.mapGet (#[] : Array (String × MethodMap)) k = none := rfl
  rw [e, Option.none_or]

private theorem wrapped (f : MethodMap → Option String) (name : String) :
    (Id.run do
      let INDEX : Option (Array (String × MethodMap)) := none
      return Rs.mapGet (INDEX.getD ((fun (_ : Unit) => index_by (α := ℝ) f) ())) (canonical_name (α := ℝ) name)) =
    table.find? fun m => (f m).map canon == some (canon name) := by
  show Rs.mapGet (index_by (α := ℝ) f) (canonical_name (α := ℝ) name) = _
  have e : canonical_name (α := ℝ) name = canon name := by unfold canon; rfl
  rw [e]
  exact found _ _

theorem method_by_name_first (name : String) :
    method_by_name (α := ℝ) name = table.find? fun m => (some m.wkt2_name).map canon == some (canon name) := by
  delta method_by_name
  exact wrapped (fun m => some m.wkt2_name) name

/-- The same for the WKT1 (GDAL) name; methods without one are never returned. -/
theorem method_by_wkt1_name_first (name : String) :
    method_by_wkt1_name (α := ℝ) name = table.find? fun m => m.wkt1_name.map canon == some (canon name) := by
  delta method_by_wkt1_name
  exact wrapped (fun m => m.wkt1_name) name

/-- Code 0 finds nothing; any other code finds the first method of the three tables that carries it. -/
theorem method_by_code_first (code : ℤ) :
    method_by_code (α := ℝ) code = if code = 0 then none else table.find? fun m => decide (m.epsg_code = code) := by
  have gen : ∀ A : Array MethodMap, (Id.run do
      if code = (0 : Int) then
        return none
      return A.find? (fun (method : MethodMap) => decide (method.epsg_code = code))) =
      if code = 0 then none else A.toList.find? fun m => decide (m.epsg_code = code) := by
    intro A
    by_cases h : code = 0 <;> simp [h, Array.find?_toList]
  unfold table
  delta method_by_code
  exact gen _

/-- What a PROJ export reads from a method: its `+proj` words and, per parameter, name, code and `+` keyword. -/
noncomputable def shape (m : MethodMap) : Option String × Option String × List (String × ℤ × Option String) :=
  (m.proj_name, m.proj_aux, m.params.toList.map fun p => (p.wkt2_name, p.epsg_code, p.proj_name))

private theorem codes_ok : (table.all fun m => m.epsg_code == 0 ||
    (table.find? fun n => decide (n.epsg_code = m.epsg_code)).map shape == some (shape m)) = true := by
  unfold table shape; rfl

/-- A method looked up by its own non-zero code comes back with the same PROJ words and the same parameter names,
codes and keywords, in the same order. Units are not compared. -/
theorem method_by_own_code (m : MethodMap) (h : m ∈ table) (c : m.epsg_code ≠ 0) :
    ∃ n, method_by_code (α := ℝ) m.epsg_code = some n ∧ n.epsg_code = m.epsg_code ∧ shape n = shape m := by
  have a := List.all_eq_true.mp codes_ok m h
  rw [method_by_code_first, if_neg c]
  have c' : (m.epsg_code == 0) = false := by simpa using c
  rw [c', Bool.false_or, beq_iff_eq, Option.map_eq_some_iff] at a
  obtain ⟨n, hn, hs⟩ := a
  have d := List.find?_some hn
  exact ⟨n, hn, by simpa using d, hs⟩

private def kept (ch : Char) : Bool :=
  !(decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-') ∨ (ch = '/') ∨ (ch = '{') ∨ (ch = '}') ∨ (ch = '(') ∨ (ch = ')') ∨
    (ch = '.') ∨ (ch = '&') ∨ (ch = ',')))

private def key (s : String) : List Char := (s.toList.filter kept).flatMap fun ch => [Rs.lowerU ch]

private theorem canon_beq (a b : String) : (canon a == canon b) = (key a == key b) := by
  have h : ∀ s, canon s = String.ofList (key s) := fun s => by
    unfold canon canonical_name key kept Rs.chars
    simp only [Array.toList_flatMap, Array.toList_filter]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, h, h, String.ofList_inj]

private theorem names_ok : (table.all fun m =>
    m.wkt2_name == "Equidistant Conic" || m.wkt2_name == "Change of Vertical Unit" ||
    (table.find? fun n => canon n.wkt2_name == canon m.wkt2_name).map shape == some (shape m)) = true := by
  simp only [canon_beq]
  unfold table shape key kept; decide +kernel

/-- The same by name. `Equidistant Conic` and `Change of Vertical Unit` are the two names that stand for two different
methods, and are left out. -/
theorem method_by_own_name (m : MethodMap) (h : m ∈ table) (h1 : m.wkt2_name ≠ "Equidistant Conic")
    (h2 : m.wkt2_name ≠ "Change of Vertical Unit") :
    ∃ n, method_by_name (α := ℝ) m.wkt2_name = some n ∧ shape n = shape m := by
  have a := List.all_eq_true.mp names_ok m h
  have c1 : (m.wkt2_name == "Equidistant Conic") = false := by simpa using h1
  have c2 : (m.wkt2_name == "Change of Vertical Unit") = false := by simpa using h2
  rw [c1, c2, Bool.false_or, Bool.false_or, beq_iff_eq, Option.map_eq_some_iff] at a
  obtain ⟨n, hn, hs⟩ := a
  refine ⟨n, ?_, hs⟩
  rw [method_by_name_first]
  simpa only [Option.map_some, Option.some_beq_some] using hn

end ProjProofs.BuildIso
