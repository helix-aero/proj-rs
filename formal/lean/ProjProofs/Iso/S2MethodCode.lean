import ProjProofs.Core.M6Chunks
import ProjModel.Gen.iso19111.parammap.s01

/-! # The code of a method from its name -/

set_option linter.unusedSectionVars false

namespace ProjModel.S2MethodCode

open ProjModel Gen.iso19111 M6Chunks

variable {α : Type} [Num α]

private theorem s2fold (l : List (String × String)) (m : Array (String × String)) (k : String) :
    Rs.mapGet (l.foldl (fun m x => Rs.mapPut none m x.1 x.2) m) k = ((l.reverse.find? (·.1 == k)).map (·.2)).or (Rs.mapGet m k) := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, get_put, List.reverse_cons, List.find?_append]
    cases l.reverse.find? (·.1 == k) with
    | some y => simp
    | none =>
      by_cases h : k = x.1
      · simp [h]
      · simp [h, Ne.symm h]

private theorem s2loop (canon : String → String) (l : List parammap.MethodMap) (m : Array (String × String)) (k : String)
    (f : parammap.MethodMap → Array (String × String) → Id (ForInStep (Array (String × String))))
    (hf : ∀ x m, f x m = .yield (if x.epsg_code ≠ 0 ∧ ¬ Rs.mapHas m (canon x.wkt2_name) = true then
      Rs.mapPut none m (canon x.wkt2_name) (toString x.epsg_code) else m)) :
    Rs.mapGet (Id.run (forIn l m f)) k =
      (Rs.mapGet m k).or ((l.find? fun x => decide (x.epsg_code ≠ 0) && decide (canon x.wkt2_name = k)).map fun x => toString x.epsg_code) := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    rw [List.forIn_cons, hf]
    refine (ih _).trans ?_
    by_cases c : x.epsg_code = 0
    · simp [c]
    · by_cases d : Rs.mapHas m (canon x.wkt2_name) = true
      · rw [ite_eq_right (by simp [d])]
        by_cases e : canon x.wkt2_name = k
        · rw [e, has_iff] at d
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 d
          simp [hv]
        · simp [c, e]
      · rw [ite_eq_left ⟨c, d⟩, get_put]
        by_cases e : canon x.wkt2_name = k
        · subst e
          have n : Rs.mapGet m (canon x.wkt2_name) = none := by
            rw [has_iff] at d; simpa using d
          simp [c, n]
        · simp [c, e, Ne.symm e]

private theorem s2core (canon : String → String) (grid : Array (String × String)) (methods : Array parammap.MethodMap) (name : String) :
    (Id.run do
      let CODES : (Option (Array (String × String))) := none
      let codes := (CODES.getD ((fun (_ : Unit) => (Id.run do
              let mut codes := (grid.map (fun ((name'1, code) : (String × String)) => (canon name'1, code))).foldl (fun m x => Rs.mapPut none m x.1 x.2) #[]
              for method in methods do
                if method.epsg_code ≠ (0 : Int) then
                  let t'3 := canon method.wkt2_name
                  if ¬ Rs.mapHas codes t'3 then
                    codes := Rs.mapPut none codes t'3 (toString method.epsg_code)
              return codes)) ()))
      return (Option.map (fun (x__ : String) => x__) (Rs.mapGet codes (canon ((Rs.stripSuffix name (Rs.pStr " (3D)")).getD name)))).getD "" : String) =
      match grid.toList.reverse.find? (fun row => canon row.1 = canon ((Rs.stripSuffix name (Rs.pStr " (3D)")).getD name)) with
      | some row => row.2
      | none =>
        match methods.find? (fun method => method.epsg_code ≠ 0 ∧ canon method.wkt2_name = canon ((Rs.stripSuffix name (Rs.pStr " (3D)")).getD name)) with
        | some method => toString method.epsg_code
        | none => "" := by
  generalize canon ((Rs.stripSuffix name (Rs.pStr " (3D)")).getD name) = key
  have loop := fun m => s2loop canon methods.toList m key (fun method r => if method.epsg_code ≠ 0 then
    if ¬ Rs.mapHas r (canon method.wkt2_name) = true then pure (.yield (Rs.mapPut none r (canon method.wkt2_name) (toString method.epsg_code)))
    else pure (.yield r) else pure (.yield r)) (by
      intro x m
      by_cases c : x.epsg_code = 0 <;> by_cases d : Rs.mapHas m (canon x.wkt2_name) = true <;> simp [c, d])
  simp only [Option.getD_none, Option.map_id', LotC.id_pure, LotC.id_run, ← Array.forIn_toList] at loop ⊢
  refine (congrArg (Option.getD · "") (loop _)).trans ?_
  rw [← Array.foldl_toList, s2fold, Array.toList_map, ← List.map_reverse, List.find?_map]
  rw [show ((fun x : String × String => x.1 == key) ∘ fun x : String × String => (canon x.1, x.2)) = fun row => decide (canon row.1 = key) from
    funext fun row => by simp [Function.comp, beq_eq_decide]]
  cases grid.toList.reverse.find? fun row => decide (canon row.1 = key) with
  | some row => simp
  | none =>
    rw [← Array.find?_toList]
    simp only [Bool.decide_and]
    cases methods.toList.find? fun x => decide (x.epsg_code ≠ 0) && decide (canon x.wkt2_name = key) with
    | some method => simp [Rs.mapGet]
    | none => simp [Rs.mapGet]

/-- The name a method is looked for under: without a final ` (3D)`, in its canonical form. -/
def S2Key (α : Type) [Num α] (name : String) : String := parammap.canonical_name (α := α) ((Rs.stripSuffix name (Rs.pStr " (3D)")).getD name)

section
attribute [local irreducible] parammap.GRID_METHOD_NAME_CODES parammap.PROJECTION_METHODS parammap.OTHER_METHODS parammap.canonical_name

/-- The code of a method by its name, for every name: that of the last row of the grid methods with the same canonical name; without one,
that of the first projection, then the first other method, with this canonical name and a code that is not 0; without one, the empty text. -/
theorem s2_method_code_by_name (name : String) :
    parammap.method_code_by_name (α := α) name =
      match (parammap.GRID_METHOD_NAME_CODES (α := α)).toList.reverse.find? (fun row => parammap.canonical_name (α := α) row.1 = S2Key α name) with
      | some row => row.2
      | none =>
        match (parammap.PROJECTION_METHODS (α := α) ++ parammap.OTHER_METHODS (α := α)).find? (fun method =>
            method.epsg_code ≠ 0 ∧ parammap.canonical_name (α := α) method.wkt2_name = S2Key α name) with
        | some method => toString method.epsg_code
        | none => "" := by
  unfold S2Key
  exact s2core (parammap.canonical_name (α := α)) (parammap.GRID_METHOD_NAME_CODES (α := α))
    (parammap.PROJECTION_METHODS (α := α) ++ parammap.OTHER_METHODS (α := α)) name

end

private theorem s2text (n : ℤ) : (toString n : String) ≠ "" := by
  cases n with
  | ofNat n => exact Nat.repr_ne_empty
  | negSucc n =>
    intro h
    have := congrArg String.length (show "-" ++ (n + 1).repr = "" from h)
    simp at this

/-- No code is given exactly when no row of the tables with a code has this name. -/
theorem s2_method_code_none (name : String) :
    parammap.method_code_by_name (α := α) name = "" ↔
      (∀ row ∈ parammap.GRID_METHOD_NAME_CODES (α := α), parammap.canonical_name (α := α) row.1 ≠ S2Key α name) ∧
      ∀ method ∈ parammap.PROJECTION_METHODS (α := α) ++ parammap.OTHER_METHODS (α := α), method.epsg_code ≠ 0 →
        parammap.canonical_name (α := α) method.wkt2_name ≠ S2Key α name := by
  have filled : ∀ row ∈ parammap.GRID_METHOD_NAME_CODES (α := α), row.2 ≠ "" := by
    unfold parammap.GRID_METHOD_NAME_CODES
    simp
  rw [s2_method_code_by_name]
  generalize parammap.GRID_METHOD_NAME_CODES (α := α) = grid at filled ⊢
  generalize parammap.PROJECTION_METHODS (α := α) ++ parammap.OTHER_METHODS (α := α) = methods
  cases hg : grid.toList.reverse.find? fun row => decide (parammap.canonical_name (α := α) row.1 = S2Key α name) with
  | some row =>
    have m : row ∈ grid := by simpa using List.mem_of_find?_eq_some hg
    have k : parammap.canonical_name (α := α) row.1 = S2Key α name := by simpa using List.find?_some hg
    exact ⟨fun h => absurd h (filled row m), fun h => absurd k (h.1 row m)⟩
  | none =>
    have g : ∀ row ∈ grid, parammap.canonical_name (α := α) row.1 ≠ S2Key α name := fun row m => by
      simpa using List.find?_eq_none.1 hg row (by simpa using m)
    cases hm : methods.find? fun method => decide (method.epsg_code ≠ 0 ∧ parammap.canonical_name (α := α) method.wkt2_name = S2Key α name) with
    | some method =>
      have m := Array.mem_of_find?_eq_some hm
      have k : method.epsg_code ≠ 0 ∧ parammap.canonical_name (α := α) method.wkt2_name = S2Key α name := by
        simpa using Array.find?_some hm
      exact ⟨fun h => absurd h (s2text _), fun h => absurd k.2 (h.2 method m k.1)⟩
    | none =>
      refine ⟨fun _ => ⟨g, fun method m c e => ?_⟩, fun _ => rfl⟩
      have := Array.find?_eq_none.1 hm method m
      exact this (decide_eq_true ⟨c, e⟩)

end ProjModel.S2MethodCode
