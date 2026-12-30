import ProjProofs.Reals
import ProjModel.Gen.iso19111.compound.s04
import ProjModel.Gen.iso19111.geodetic_ops.s04
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.identify.s00

/-! # Names of operations: how they are built, inverted and recognised -/

namespace ProjModel.M8Names

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

/-! ## Search of a text in a text -/

theorem locate_some (p : List Char) (s : List Char) (k : ℕ) :
    (Rs.locate (fun s => if p.isPrefixOf s then some p.length else none) s k).isSome = true ↔ p <:+: s := by
  induction s generalizing k with
  | nil =>
    unfold Rs.locate
    by_cases h : p.isPrefixOf [] = true
    · simp only [h, ite_true, Option.isSome_some, true_iff]
      exact (List.isPrefixOf_iff_prefix.1 h).isInfix
    · simp only [h, Bool.false_eq_true, ite_false, Option.isSome_none, false_iff]
      intro g
      rw [List.infix_nil] at g; subst g; simp at h
  | cons c t ih =>
    unfold Rs.locate
    by_cases h : p.isPrefixOf (c :: t) = true
    · simp only [h, ite_true, Option.isSome_some, true_iff]
      exact (List.isPrefixOf_iff_prefix.1 h).isInfix
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [ih, List.infix_cons_iff]
      constructor
      · exact Or.inr
      · rintro (g | g)
        · exact absurd (List.isPrefixOf_iff_prefix.2 g) h
        · exact g

theorem contains_iff (s p : String) : Rs.contains s (Rs.pStr p) = true ↔ p.toList <:+: s.toList :=
  locate_some p.toList s.toList 0

theorem startsWith_iff (s p : String) : Rs.startsWith s (Rs.pStr p) = true ↔ p.toList <+: s.toList := by
  unfold Rs.startsWith Rs.pStr
  rw [← List.isPrefixOf_iff_prefix]
  split <;> simp_all

theorem stripPrefix_append (p s : String) : Rs.stripPrefix (p ++ s) (Rs.pStr p) = some s := by
  unfold Rs.stripPrefix Rs.pStr
  have h : p.toList.isPrefixOf (p ++ s).toList = true := by
    rw [List.isPrefixOf_iff_prefix, String.toList_append]; exact List.prefix_append _ _
  rw [ite_eq_left h]
  simp only [Option.map_some, String.toList_append, ← String.length_toList, List.drop_left, String.ofList_toList]

theorem stripPrefix_none (p s : String) (h : ¬ p.toList <+: s.toList) : Rs.stripPrefix s (Rs.pStr p) = none := by
  unfold Rs.stripPrefix Rs.pStr
  rw [ite_eq_right (by rw [List.isPrefixOf_iff_prefix]; exact h)]; rfl

/-! ## The names of the null and ballpark operations -/

/-- A null offset is a single operation: a name that joins several with `" + "` is not one. -/
theorem m8_is_null_offset (o : CoordinateOperation α) :
    compound.is_null_offset o = true ↔
      "Null geographic offset".toList <+: o.name.toList ∧ ¬ " + ".toList <:+: o.name.toList := by
  unfold compound.is_null_offset
  rw [Bool.and_eq_true, startsWith_iff, Bool.not_eq_true', ← Bool.not_eq_true, contains_iff]; rfl

/-- `is_null_transformation`: the name of one operation (no `" + "`) that starts with one of the four prefixes. -/
theorem m8_is_null_transformation (n : String) :
    select.is_null_transformation (α := α) n = true ↔ ¬ " + ".toList <:+: n.toList ∧
      ("Ballpark geocentric translation".toList <+: n.toList ∨ "Ballpark geographic offset".toList <+: n.toList
        ∨ "Null geographic offset".toList <+: n.toList ∨ "Null geocentric translation".toList <+: n.toList) := by
  have e : select.is_null_transformation (α := α) n = if Rs.contains n (Rs.pStr " + ") = true then false else
      (Rs.startsWith n (Rs.pStr "Ballpark geocentric translation") || (Rs.startsWith n (Rs.pStr "Ballpark geographic offset")
        || (Rs.startsWith n (Rs.pStr "Null geographic offset") || (Rs.startsWith n (Rs.pStr "Null geocentric translation") || false)))) := by
    unfold select.is_null_transformation
    by_cases h : Rs.contains n (Rs.pStr " + ") = true
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; simp only [List.any_toArray, List.any_cons, List.any_nil]; rfl
  rw [e, ← contains_iff, ← startsWith_iff, ← startsWith_iff, ← startsWith_iff, ← startsWith_iff]
  generalize Rs.contains n _ = a
  generalize Rs.startsWith n (Rs.pStr "Ballpark geocentric translation") = b
  generalize Rs.startsWith n (Rs.pStr "Ballpark geographic offset") = c
  generalize Rs.startsWith n (Rs.pStr "Null geographic offset") = d
  generalize Rs.startsWith n (Rs.pStr "Null geocentric translation") = f
  revert a b c d f; decide

/-- Every null geographic offset is a null transformation for the selection. -/
theorem m8_null_offset_is_null (o : CoordinateOperation α) (h : compound.is_null_offset o = true) :
    select.is_null_transformation (α := α) o.name = true := by
  rw [m8_is_null_offset] at h; rw [m8_is_null_transformation]; exact ⟨h.2, Or.inr (Or.inr (Or.inl h.1))⟩

/-- A vertical ballpark made up without height correction is a ballpark vertical transformation. -/
theorem m8_synthesized_ballpark (o : CoordinateOperation α) (h : compound.is_synthesized_ballpark o = true) :
    compound.is_ballpark_vertical o = true := by
  unfold compound.is_synthesized_ballpark at h
  unfold compound.is_ballpark_vertical
  rw [contains_iff] at *
  refine List.IsInfix.trans ?_ h
  change "ballpark vertical transformation".toList <:+: _
  exact ⟨['('], ", without ellipsoid height to vertical height correction)".toList, by decide⟩

/-! ## The two modules build the same names -/

theorem geog_qualifier (g : GeographicCRS α) :
    (geodetic_ops.qualifier (.Geographic g) = if Int.ofNat g.coordinate_system.axes.size = 2 then " (geog2D)" else " (geog3D)")
      ∧ (geodetic_ops.qualifier (.Geodetic (.Geographic g)) = if Int.ofNat g.coordinate_system.axes.size = 2 then " (geog2D)" else " (geog3D)")
      ∧ (compound.qualifier (.Geographic g) = if Int.ofNat g.coordinate_system.axes.size = 2 then " (geog2D)" else " (geog3D)")
      ∧ (compound.qualifier (.Geodetic (.Geographic g)) = if Int.ofNat g.coordinate_system.axes.size = 2 then " (geog2D)" else " (geog3D)") := by
  unfold geodetic_ops.qualifier compound.qualifier geodetic_ops.geographic_axes factory.geographic_of
    EllipsoidalCS.axes' GeographicCRS.coordinate_system'
  by_cases h : Int.ofNat g.coordinate_system.axes.size = 2
  · simp only [Option.map_some, h, ite_true]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Option.map_some, h, ite_false, Bool.false_eq_true]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- `compound` and `geodetic_ops` qualify a CRS in the same words. -/
theorem m8_qualifier (c : Crs α) : compound.qualifier c = geodetic_ops.qualifier c := by
  cases c with
  | Geographic g => rw [(geog_qualifier g).1, (geog_qualifier g).2.2.1]
  | Geodetic g =>
    cases g with
    | Geographic g => rw [(geog_qualifier g).2.1, (geog_qualifier g).2.2.2]
    | _ => rfl
  | _ => rfl

/-- The qualifier is one of four texts. -/
theorem m8_qualifier_values (c : Crs α) :
    geodetic_ops.qualifier c ∈ ["", " (geog2D)", " (geog3D)", " (geocentric)"] := by
  have key (g : GeographicCRS α) (r : String) (h : r = if Int.ofNat g.coordinate_system.axes.size = 2 then " (geog2D)" else " (geog3D)") :
      r ∈ ["", " (geog2D)", " (geog3D)", " (geocentric)"] := by
    rw [h]; split_ifs <;> decide
  cases c with
  | Geographic g => exact key g _ (geog_qualifier g).1
  | Geodetic g =>
    cases g with
    | Geographic g => exact key g _ (geog_qualifier g).2.1
    | Geocentric g => exact (by decide : " (geocentric)" ∈ ["", " (geog2D)", " (geog3D)", " (geocentric)"])
    | Spherical g => exact (by decide : "" ∈ ["", " (geog2D)", " (geog3D)", " (geocentric)"])
  | _ => exact (by decide : "" ∈ ["", " (geog2D)", " (geog3D)", " (geocentric)"])

/-- `op_name` and `build_op_name` give the same text. -/
theorem m8_op_name (p : String) (s t : Crs α) : compound.op_name p s t = geodetic_ops.build_op_name p s t := by
  unfold compound.op_name geodetic_ops.build_op_name
  simp only [m8_qualifier]

/-- Two CRS with different names: the operation is `X from A to B`, without any qualifier. -/
theorem m8_build_op_name (p : String) (s t : Crs α) (h : s.name ≠ t.name) :
    geodetic_ops.build_op_name p s t = p ++ " from " ++ s.name ++ " to " ++ t.name := by
  unfold geodetic_ops.build_op_name
  simp only [h, ite_false]
  simp [Id.run, pure]

/-- Same name and same type on both sides: nothing distinguishes them, and no qualifier is written. -/
theorem m8_build_op_name_same (p : String) (s t : Crs α) (h : s.name = t.name)
    (q : geodetic_ops.qualifier s = geodetic_ops.qualifier t) :
    geodetic_ops.build_op_name p s t = p ++ " from " ++ s.name ++ " to " ++ t.name := by
  unfold geodetic_ops.build_op_name
  simp only [h, q, ite_true]
  simp [Id.run, pure]

/-- `prefixed_inverse_name` of one operation puts `Inverse of ` in front, and the second time takes it off again:
the name comes back. -/
theorem m8_prefixed_inverse_twice (n : String) (h : ¬ " + ".toList <:+: n.toList) (g : ¬ "Inverse of ".toList <+: n.toList)
    (k : ¬ " + ".toList <:+: ("Inverse of " ++ n).toList) (q : ¬ ['\''] <+: n.toList) :
    geodetic_ops.prefixed_inverse_name (α := α) n = "Inverse of " ++ n
      ∧ geodetic_ops.prefixed_inverse_name (α := α) (geodetic_ops.prefixed_inverse_name (α := α) n) = n := by
  have a : geodetic_ops.prefixed_inverse_name (α := α) n = "Inverse of " ++ n := by
    unfold geodetic_ops.prefixed_inverse_name
    rw [ite_eq_right (by rw [contains_iff]; exact h), stripPrefix_none _ _ g]
  refine ⟨a, ?_⟩
  rw [a]
  unfold geodetic_ops.prefixed_inverse_name
  rw [ite_eq_right (by rw [contains_iff]; exact k), stripPrefix_append]
  have : Rs.stripPrefix n (Rs.pChar '\'') = none := by
    unfold Rs.stripPrefix Rs.pChar Rs.pFn
    cases e : n.toList with
    | nil => rfl
    | cons c t =>
      have : (c == '\'') = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact q (by rw [e]; exact ⟨t, rfl⟩)
      simp [this]
  simp [this]

/-- A name made of several operations is quoted, so that `Inverse of` covers the whole of it. -/
theorem m8_prefixed_inverse_joined (n : String) (h : " + ".toList <:+: n.toList) :
    geodetic_ops.prefixed_inverse_name (α := α) n = "Inverse of '" ++ n ++ "'" := by
  unfold geodetic_ops.prefixed_inverse_name
  rw [ite_eq_left ((contains_iff _ _).2 h)]

/-- Inverting the name of a joined operation twice does not give the name back: the quotes pile up. The branch that takes
the quotes off is not reached, since the quoted name still contains `" + "`. -/
theorem m8_prefixed_inverse_joined_twice (n : String) (h : " + ".toList <:+: n.toList) :
    geodetic_ops.prefixed_inverse_name (α := α) (geodetic_ops.prefixed_inverse_name (α := α) n)
      = "Inverse of '" ++ ("Inverse of '" ++ n ++ "'") ++ "'" := by
  rw [m8_prefixed_inverse_joined n h, m8_prefixed_inverse_joined]
  rw [String.toList_append, String.toList_append]
  exact (h.trans (List.suffix_append _ _).isInfix).trans (List.prefix_append _ _).isInfix

/-! ## Order between two candidates by their names -/

theorem pair_symm (a b : Bool) : (match (b, a) with | (true, false) => some true | (false, true) => some false | _ => none : Option Bool)
    = (match (a, b) with | (true, false) => some true | (false, true) => some false | _ => none : Option Bool).map (!·) := by
  cases a <;> cases b <;> rfl

/-- `ballpark_similarity` asked the other way round gives the opposite answer, and none when there was none. -/
theorem m8_ballpark_similarity (a b : String) :
    select.ballpark_similarity (α := α) b a = (select.ballpark_similarity (α := α) a b).map (!·) := by
  unfold select.ballpark_similarity
  simp only []
  generalize (do let t ← Rs.find a _; _ : Option (String × String)) = x
  generalize (do let t ← Rs.find b _; _ : Option (String × String)) = y
  rcases x with _ | ⟨x1, x2⟩ <;> rcases y with _ | ⟨y1, y2⟩
  · rfl
  · rfl
  · rfl
  · exact pair_symm _ _

/-- `ntf_preference` has something to say of two names exactly when it has of the two names swapped. -/
theorem m8_ntf_preference (a b : String) :
    select.ntf_preference (α := α) a b = none ↔ select.ntf_preference (α := α) b a = none := by
  unfold select.ntf_preference
  simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil]
  split_ifs <;> simp_all [Id.run]

theorem m8_prefer (a b : Bool) :
    identify.prefer (α := α) b a = (identify.prefer (α := α) a b).swap ∧ identify.prefer (α := α) a a = .eq := by
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

/-- A name says nothing when it is empty, `unknown` or `unnamed`, in any case of the letters. -/
theorem m8_insignificant (n m : String) (h : Rs.lower n = Rs.lower m) (e : n ≠ "") (e' : m ≠ "") :
    identify.insignificant (α := α) n = identify.insignificant (α := α) m := by
  unfold identify.insignificant Rs.eqIgnoreCase
  have a : n.isEmpty = false := by simpa using e
  have b : m.isEmpty = false := by simpa using e'
  rw [a, b, h]

/-- `endpoint_url`: only an address of the PROJ CDN is moved to the other server, with exactly one `/` between. -/
theorem m8_endpoint_url (e r : String) (h : e ≠ "") :
    select.endpoint_url (α := α) e ("https://cdn.proj.org/" ++ r) =
        (if Rs.endsWith e (Rs.pChar '/') = true then e ++ r else e ++ "/" ++ r)
      ∧ (∀ u, select.endpoint_url (α := α) "" u = u)
      ∧ (∀ u, ¬ "https://cdn.proj.org/".toList <+: u.toList → select.endpoint_url (α := α) e u = u) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold select.endpoint_url
    simp only [stripPrefix_append]
    have a : e.isEmpty = false := by simpa using h
    rw [ite_eq_left (by simp [a])]
  · intro u
    unfold select.endpoint_url
    simp only []
    cases Rs.stripPrefix u (Rs.pStr "https://cdn.proj.org/") <;> simp
  · intro u g
    unfold select.endpoint_url
    simp only [stripPrefix_none _ _ g]

/-- A PROJ string that is not a pipeline counts for one step. -/
theorem m8_proj_steps (t : String) (h : ¬ "+proj=pipeline".toList <:+: t.toList) :
    select.proj_steps (α := α) t = 1 := by
  unfold select.proj_steps
  rw [← contains_iff] at h
  simp only [h]; rfl

/-- `selection` and `compound` count the steps of an operation in the same way: those of a concatenation, else one. -/
theorem m8_step_count (o : CoordinateOperation α) :
    select.step_count o = compound.get_step_count o ∧ 0 ≤ select.step_count o := by
  cases o with
  | Concatenated c => exact ⟨rfl, Int.natCast_nonneg _⟩
  | Conversion c => exact ⟨rfl, (by decide : (0 : ℤ) ≤ 1)⟩
  | Transformation c => exact ⟨rfl, (by decide : (0 : ℤ) ≤ 1)⟩

end ProjModel.M8Names
