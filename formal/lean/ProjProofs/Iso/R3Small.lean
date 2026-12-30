import ProjProofs.Reals
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.alternatives_index.s01
import ProjModel.Gen.iso19111.compound.s10
import ProjModel.Gen.iso19111.wkt.s02
import ProjModel.Gen.iso19111.wkt_import.s04

/-! # Small questions: an empty box, a grid at hand, the unit of the angles, a height added to a map -/

namespace ProjModel.R3Small

open ProjModel Gen.iso19111 Gen.iso19111.model

/-- A box is empty exactly when no point is in it, its sides included. -/
theorem r3_is_empty (b : alternatives.Bounds ℝ) : alternatives_index.is_empty b = true ↔
    ∀ x y : ℝ, ¬ ((b.min_x ≤ x ∧ x ≤ b.max_x) ∧ (b.min_y ≤ y ∧ y ≤ b.max_y)) := by
  unfold alternatives_index.is_empty
  rw [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
  constructor
  · rintro (h | h) x y ⟨⟨a, b⟩, c, d⟩
    · exact h (le_trans a b)
    · exact h (le_trans c d)
  · intro h
    by_contra k
    rw [not_or, not_not, not_not] at k
    exact h _ _ ⟨⟨le_refl _, k.1⟩, le_refl _, k.2⟩

/-- An operation has a known grid exactly when its list of grids can be made and one of them is available; a failure of the database counts
as no grid. -/
theorem r3_has_known_grid (d : factory.DatabaseContext ℝ) (o : CoordinateOperation ℝ) : compound.has_known_grid d o = true ↔
    ∃ l, o.grids_needed d .KnownAvailable = .ok l ∧ ∃ g ∈ l, g.info.available = true := by
  unfold compound.has_known_grid
  cases o.grids_needed d .KnownAvailable with
  | error e => simp [Except.toOption]
  | ok l =>
    simp only [Except.toOption, Option.map_some, Option.getD_some, Except.ok.injEq, exists_eq_left']
    exact Array.any_eq_true'

/-- A projected CRS of two axes gets a height in the unit of its first axis and the base given; its conversion is kept. One that does not have
two axes is unchanged, its base included. -/
theorem r3_promote_on (c : ProjectedCRS ℝ) (b : GeographicCRS ℝ) :
    (c.coordinate_system.axes.size ≠ 2 → c.promote_to_3d_on b = c)
      ∧ (∀ x y, c.coordinate_system.axes = #[x, y] →
          (c.promote_to_3d_on b).coordinate_system.axes = #[x, y, Axis.new "Ellipsoidal height" "h" "up" x.unit]
            ∧ (c.promote_to_3d_on b).base = .Geographic b ∧ (c.promote_to_3d_on b).conversion = c.conversion) := by
  unfold ProjectedCRS.promote_to_3d_on ProjectedCRS.promote_with_base
  constructor
  · intro h
    have : Int.ofNat c.coordinate_system.axes.size ≠ 2 := fun e => h (Int.ofNat.inj e)
    simp only [this, ne_eq, not_false_iff, ite_true]; rfl
  · intro x y h
    have two : ¬ Int.ofNat c.coordinate_system.axes.size ≠ 2 := by rw [h]; simp
    have first : (Rs.idx c.coordinate_system.axes 0).unit = x.unit := by rw [h]; rfl
    dsimp only
    rw [ite_eq_right two]
    refine ⟨?_, rfl, rfl⟩
    change c.coordinate_system.axes.push (Axis.new "Ellipsoidal height" "h" "up" (Rs.idx c.coordinate_system.axes 0).unit) = _
    rw [first, h]; rfl

/-- The nodes where a unit is looked for, in this order, and the kind each one gives. -/
def r3_units (k : UnitKind) : List (String × UnitKind) :=
  [("LENGTHUNIT", .Linear), ("ANGLEUNIT", .Angular), ("SCALEUNIT", .Scale), ("TIMEUNIT", .Time), ("PARAMETRICUNIT", .Parametric), ("UNIT", k),
    ("LINUNIT", .Linear)]

open wkt_import in
private theorem r3_units_loop (n : WktNode) (p : WktParser ℝ) (l : List (String × UnitKind))
    (f : String × UnitKind → Option (Option (UnitOfMeasure ℝ) × WktParser ℝ) × WktParser ℝ →
      Except FactoryError (ForInStep (Option (Option (UnitOfMeasure ℝ) × WktParser ℝ) × WktParser ℝ)))
    (hn : ∀ w, n.child (α := ℝ) #[w.1] = none → f w (none, p) = .ok (.yield (none, p)))
    (hs : ∀ w c, n.child (α := ℝ) #[w.1] = some c → f w (none, p) = (p.build_unit c w.2 >>= fun x => pure (.done (some (some x.1, x.2), x.2))))
    (r) (h : forIn l (none, p) f = .ok r) :
    (r = (none, p) ∧ ∀ w ∈ l, n.child (α := ℝ) #[w.1] = none)
      ∨ ∃ a w b c u q, l = a ++ w :: b ∧ (∀ x ∈ a, n.child (α := ℝ) #[x.1] = none) ∧ n.child (α := ℝ) #[w.1] = some c
          ∧ p.build_unit c w.2 = .ok (u, q) ∧ r = (some (some u, q), q) := by
  induction l with
  | nil => cases h; exact Or.inl ⟨rfl, by simp⟩
  | cons w l ih =>
    rw [List.forIn_cons] at h
    cases e : n.child (α := ℝ) #[w.1] with
    | none =>
      rw [hn w e] at h
      rcases ih h with ⟨h1, h2⟩ | ⟨a, w', b, c, u, q, rfl, h2, h3⟩
      · exact Or.inl ⟨h1, by simpa [e] using h2⟩
      · exact Or.inr ⟨w :: a, w', b, c, u, q, rfl, by simpa [e] using h2, h3⟩
    | some c =>
      rw [hs w c e] at h
      cases v : p.build_unit c w.2 with
      | error x => rw [v] at h; cases h
      | ok x => rw [v] at h; cases h; exact Or.inr ⟨[], w, l, c, x.1, x.2, rfl, by simp, e, v, rfl⟩

open wkt_import in
/-- Every accepted answer of `unit_in`: no unit and the reader unchanged, when none of the seven nodes is there; else the unit of the first of
them in the order of the list, not of the text, read with the kind of its keyword. -/
theorem r3_unit_in (p q : WktParser ℝ) (n : WktNode) (k : UnitKind) (u : Option (UnitOfMeasure ℝ)) (h : p.unit_in n k = .ok (u, q)) :
    (u = none ∧ q = p ∧ ∀ w ∈ r3_units k, n.child (α := ℝ) #[w.1] = none)
      ∨ ∃ a w b c v, r3_units k = a ++ w :: b ∧ (∀ x ∈ a, n.child (α := ℝ) #[x.1] = none) ∧ n.child (α := ℝ) #[w.1] = some c
          ∧ p.build_unit c w.2 = .ok (v, q) ∧ u = some v := by
  unfold WktParser.unit_in at h
  dsimp only at h
  rw [← Array.forIn_toList] at h
  generalize hr : (forIn (List.cons _ _) _ _ : Except FactoryError (Option (Option (UnitOfMeasure ℝ) × WktParser ℝ) × WktParser ℝ)) = r at h
  cases r with
  | error e => cases h
  | ok r =>
    have key := r3_units_loop n p (r3_units k) _ (fun w e => by simp only [e]; rfl) (fun w c e => by simp only [e]) r hr
    rcases key with ⟨rfl, h1⟩ | ⟨a, w, b, c, v, q', h1, h2, h3, h4, rfl⟩
    · cases h; exact Or.inl ⟨rfl, rfl, h1⟩
    · cases h; exact Or.inr ⟨a, w, b, c, v, h1, h2, h3, h4, rfl⟩

end ProjModel.R3Small
