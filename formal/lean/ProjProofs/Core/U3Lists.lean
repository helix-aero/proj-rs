import ProjProofs.LemmasC
import ProjModel.Gen.bin.lists

/-! # The lists that `proj -l` and `geod -l` print -/

set_option linter.unusedSectionVars false

namespace ProjModel.U3Lists

open LotC

variable {α : Type} [Num α]

theorem u3_lists_lines {β : Type} (a : Array β) (line : β → String) (f : β → String → Id (ForInStep String)) (hf : ∀ b s, f b s = .yield (s ++ line b)) :
    Id.run (forIn a "" f) = String.join (a.toList.map line) := by
  have g : ∀ (l : List β) (s : String), Id.run (forIn l s f) = s ++ String.join (l.map line) := by
    intro l
    induction l with
    | nil => intro s; apply String.toList_inj.mp; simp [String.join]
    | cons b l ih =>
      intro s
      rw [List.forIn_cons, hf]
      show Id.run (forIn l (s ++ line b) f) = _
      rw [ih]
      apply String.toList_inj.mp
      simp [String.toList_join]
  rw [← Array.forIn_toList, g]
  apply String.toList_inj.mp; simp

/-- The line of an ellipsoid: its name on 9 columns to the right, then the two radii on 16 columns to the left, then its text whole. -/
def u3_ellipsoid_line (entry : Gen.listing.EllipsoidEntry) : String :=
  Rs.padLeft 9 ' ' entry.id' ++ " " ++ Rs.padRight 16 ' ' entry.major ++ " " ++ Rs.padRight 16 ' ' entry.ell ++ " " ++ entry.name ++ "\n"

/-- One line for each ellipsoid of the table, in the order of the table, and nothing else. -/
theorem u3_ellipsoids :
    Gen.bin.lists.ellipsoids (α := α) = String.join ((Gen.listing.ELLIPSOIDS (α := α)).toList.map u3_ellipsoid_line) := by
  unfold Gen.bin.lists.ellipsoids
  dsimp only [id_pure, id_run]
  exact u3_lists_lines _ u3_ellipsoid_line _ (fun b s => rfl)

/-- The line of a unit: its short name on 12 columns to the right, its factor with 15 digits on 20 columns to the left, then its name whole. -/
def u3_unit_line (unit : Gen.listing.LinearUnit α) : String :=
  Rs.padLeft 12 ' ' unit.short_name ++ " " ++ Rs.padRight 20 ' ' ((Gen.bin.dms.format_number (α := α) "%.15g" unit.conv_factor).getD "") ++ " " ++ unit.name ++ "\n"

/-- One line for each linear unit of the database, in its order; an empty text when the database cannot be read. -/
theorem u3_units :
    (∀ units, Gen.listing.linear_units (α := α) = some units → Gen.bin.lists.units (α := α) = String.join (units.toList.map u3_unit_line)) ∧
    (Gen.listing.linear_units (α := α) = none → Gen.bin.lists.units (α := α) = "") := by
  unfold Gen.bin.lists.units
  dsimp only [id_pure, id_run]
  constructor
  · intro units h
    rw [h]
    exact u3_lists_lines _ u3_unit_line _ (fun b s => rfl)
  · intro h
    rw [h]
    rfl

/-- No column is cut: a name longer than its column is written whole. -/
theorem u3_columns (n : Nat) (s : String) :
    (Rs.padLeft n ' ' s).toList = List.replicate (n - s.length) ' ' ++ s.toList ∧ (Rs.padRight n ' ' s).toList = s.toList ++ List.replicate (n - s.length) ' ' := by
  unfold Rs.padLeft Rs.padRight
  simp

end ProjModel.U3Lists
