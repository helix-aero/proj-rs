import ProjProofs.Reals
import ProjProofs.Iso.ModelNormalize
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

/-- `Inverse of '` in front, a quote at the end, and between them a text without `' + `. -/
def m8_quoted (n : String) : Option String :=
  ((Rs.stripPrefix n (Rs.pStr "Inverse of '")).bind fun rest => Rs.stripSuffix rest (Rs.pChar '\'')).filter fun inner => !Rs.contains inner (Rs.pStr "' + ")

private theorem m8_prefixed (n : String) : geodetic_ops.prefixed_inverse_name (α := α) n = match m8_quoted n with
    | some forward => forward
    | _ => if " + ".toList <:+: n.toList then "Inverse of '" ++ n ++ "'" else match Rs.stripPrefix n (Rs.pStr "Inverse of ") with
      | some forward => forward
      | _ => "Inverse of " ++ n := by
  unfold geodetic_ops.prefixed_inverse_name m8_quoted
  simp only [contains_iff]
  generalize Option.filter _ _ = o
  cases o with
  | some f => rfl
  | none =>
    dsimp only
    split_ifs
    · rfl
    · cases Rs.stripPrefix n (Rs.pStr "Inverse of ") <;> rfl

private theorem m8_not_quoted (n : String) (h : ¬ "Inverse of '".toList <+: n.toList) : m8_quoted n = none := by
  unfold m8_quoted; rw [stripPrefix_none _ _ h]; rfl

/-- `prefixed_inverse_name` of one operation puts `Inverse of ` in front, and the second time takes it off again:
the name comes back. -/
theorem m8_prefixed_inverse_twice (n : String) (h : ¬ " + ".toList <:+: n.toList) (g : ¬ "Inverse of ".toList <+: n.toList)
    (k : ¬ " + ".toList <:+: ("Inverse of " ++ n).toList) (q : ¬ ['\''] <+: n.toList) :
    geodetic_ops.prefixed_inverse_name (α := α) n = "Inverse of " ++ n
      ∧ geodetic_ops.prefixed_inverse_name (α := α) (geodetic_ops.prefixed_inverse_name (α := α) n) = n := by
  have a : geodetic_ops.prefixed_inverse_name (α := α) n = "Inverse of " ++ n := by
    rw [m8_prefixed, m8_not_quoted _ (fun c => g (List.IsPrefix.trans (by decide) c))]
    dsimp only
    rw [if_neg h, stripPrefix_none _ _ g]
  refine ⟨a, ?_⟩
  rw [a, m8_prefixed, m8_not_quoted]
  · dsimp only
    rw [if_neg k, stripPrefix_append]
  · rw [String.toList_append, show "Inverse of '".toList = "Inverse of ".toList ++ ['\''] by decide]
    exact fun c => q ((List.prefix_append_right_inj _).1 c)

/-- A name made of several operations is quoted, so that `Inverse of` covers the whole of it, unless it is itself the quoted name of an inverse. -/
theorem m8_prefixed_inverse_joined (n : String) (h : " + ".toList <:+: n.toList) (g : m8_quoted n = none) :
    geodetic_ops.prefixed_inverse_name (α := α) n = "Inverse of '" ++ n ++ "'" := by
  rw [m8_prefixed, g]
  dsimp only
  rw [if_pos h]

/-- Inverting the name of a joined operation twice gives the name back, whatever quotes it has, when none of them is followed by `" + "`. -/
theorem m8_prefixed_inverse_joined_twice (n : String) (h : " + ".toList <:+: n.toList) (g : m8_quoted n = none) (q : ¬ "' + ".toList <:+: n.toList) :
    geodetic_ops.prefixed_inverse_name (α := α) (geodetic_ops.prefixed_inverse_name (α := α) n) = n := by
  have e : m8_quoted ("Inverse of '" ++ n ++ "'") = some n := by
    unfold m8_quoted
    rw [String.append_assoc, stripPrefix_append, Option.bind_some]
    have s : Rs.stripSuffix (n ++ "'") (Rs.pChar '\'') = some n := by
      have : Rs.pChar '\'' = Rs.pStr "'" := by
        funext l; cases l with
        | nil => rfl
        | cons c l =>
          by_cases e : c = '\''
          · subst e; simp [Rs.pChar, Rs.pFn, Rs.pStr]; rfl
          · simp [Rs.pChar, Rs.pFn, Rs.pStr, e, Ne.symm e]
      rw [this]; exact Gen.iso19111.normalize.stripSuffix_append n "'"
    rw [s]
    have c : Rs.contains n (Rs.pStr "' + ") = false := by rw [Bool.eq_false_iff, ne_eq, contains_iff]; exact q
    simp [Option.filter, c]
  rw [m8_prefixed_inverse_joined n h g, m8_prefixed, e]

/-! ## Order between two candidates by their names -/

private theorem m8_split_once (s q a b : String) (h : Rs.splitOnce s (Rs.pStr q) = some (a, b)) : s = a ++ q ++ b := by
  have locate : ∀ (q s : List Char) (k i n : Nat), Rs.locate (fun s => if q.isPrefixOf s then some q.length else none) s k = some (i, n) →
      k ≤ i ∧ n = q.length ∧ s = s.take (i - k) ++ q ++ s.drop (i - k + n) := by
    intro q s
    induction s with
    | nil =>
      intro k i n h
      unfold Rs.locate at h
      by_cases c : q.isPrefixOf ([] : List Char) = true
      · simp only [c, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have : q = [] := by simpa using List.isPrefixOf_iff_prefix.1 c
        subst this
        simp
      · simp [c] at h
    | cons a t ih =>
      intro k i n h
      unfold Rs.locate at h
      by_cases c : q.isPrefixOf (a :: t) = true
      · simp only [c, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 c
        refine ⟨le_rfl, rfl, ?_⟩
        rw [Nat.sub_self, List.take_zero, List.nil_append, Nat.zero_add, ← hr, List.drop_left]
      · simp only [c, Bool.false_eq_true, ite_false] at h
        obtain ⟨h1, h2, h3⟩ := ih (k + 1) i n h
        refine ⟨by omega, h2, ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
        have e1 : k + 1 + d - k = d + 1 := by omega
        have e2 : k + 1 + d - (k + 1) = d := by omega
        rw [e2] at h3
        rw [e1, List.take_succ_cons, show d + 1 + n = (d + n) + 1 by omega, List.drop_succ_cons, List.cons_append, List.cons_append, ← h3]
  unfold Rs.splitOnce Rs.pStr at h
  obtain ⟨⟨i, n⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨-, -, h3⟩ := locate q.toList s.toList 0 i n h1
  simp only [Prod.mk.injEq] at h2
  apply String.toList_injective
  rw [← h2.1, ← h2.2]
  simpa using h3

/-- The two CRS of a ballpark offset are those its name says, `... Ballpark geographic offset from X to Y`, with nothing or ` + ` after them. -/
theorem m8_ballpark_ends (n x y : String) (h : select.ballpark_ends (α := α) n = some (x, y)) :
    ∃ before, n = before ++ "Ballpark geographic offset" ++ " from " ++ x ++ " to " ++ y ∨
      ∃ rest, n = before ++ "Ballpark geographic offset" ++ " from " ++ x ++ " to " ++ y ++ " + " ++ rest := by
  unfold select.ballpark_ends at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨before, offset⟩, h1, tail, h2, ⟨from', after⟩, h3, h4⟩ := h
  have e1 : n = before ++ "Ballpark geographic offset" ++ offset := m8_split_once _ _ _ _ h1
  have e2 : offset = " from " ++ tail := by
    by_cases p : " from ".toList <+: offset.toList
    · obtain ⟨r, hr⟩ := p
      have : offset = " from " ++ String.ofList r := by apply String.toList_injective; simpa using hr.symm
      rw [this, stripPrefix_append] at h2
      rw [this, Option.some.inj h2]
    · rw [stripPrefix_none _ _ p] at h2; cases h2
  have e3 : tail = from' ++ " to " ++ after := m8_split_once _ _ _ _ h3
  refine ⟨before, ?_⟩
  cases h5 : Rs.splitOnce after (Rs.pStr " + ") with
  | none =>
    rw [h5] at h4
    simp only [Option.map_none, Option.getD_none, Option.some.injEq, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    left; rw [e1, e2, e3]; simp only [String.append_assoc]
  | some p =>
    obtain ⟨last, rest⟩ := p
    rw [h5] at h4
    simp only [Option.map_some, Option.getD_some, Option.some.injEq, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    right; refine ⟨rest, ?_⟩
    rw [e1, e2, e3, m8_split_once _ _ _ _ h5]; simp only [String.append_assoc]

/-- An offset is unlike when neither name starts with the other; a name without an offset is not. -/
theorem m8_is_unlike_ballpark (n : String) :
    select.is_unlike_ballpark (α := α) n = true ↔
      ∃ source target, select.ballpark_ends (α := α) n = some (source, target) ∧ Rs.startsWith source (Rs.pStr target) = false ∧ Rs.startsWith target (Rs.pStr source) = false := by
  unfold select.is_unlike_ballpark
  rcases select.ballpark_ends (α := α) n with _ | ⟨x, y⟩
  · simp
  · simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true', Option.some.injEq, Prod.mk.injEq]
    constructor
    · exact fun h => ⟨x, y, ⟨rfl, rfl⟩, h.1, h.2⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h1, h2⟩; exact ⟨h1, h2⟩

/-- The second choice of an NTF transformation is a name with the variant (2) and not the variant (1), of one of the two pairs. -/
theorem m8_is_second_ntf_choice (n : String) :
    select.is_second_ntf_choice (α := α) n = true ↔
      ("NTF (Paris) to NTF (2)".toList <:+: n.toList ∧ ¬ "NTF (Paris) to NTF (1)".toList <:+: n.toList) ∨
      ("NTF (Paris) to ETRS89-FRA [RGF93 v1] (2)".toList <:+: n.toList ∧ ¬ "NTF (Paris) to ETRS89-FRA [RGF93 v1] (1)".toList <:+: n.toList) := by
  unfold select.is_second_ntf_choice
  simp only [List.any_toArray, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, contains_iff]

/-- The way through the ETRS89 ensemble: between two national realizations, by the two transformations of the ensemble and not by ETRF2000. -/
theorem m8_crosses_etrs89_ensemble (c : select.Characteristics α) :
    select.crosses_etrs89_ensemble (α := α) c = true ↔ c.etrs_pair = true ∧ c.uses_etrs89_generic = true ∧ c.uses_etrf2000 = false := by
  unfold select.crosses_etrs89_ensemble
  simp [and_assoc]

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

/-- The steps of a concatenation, and one for any other operation. PROJ holds an operation made of its strings as a single one: it counts for one, whatever
steps the crate keeps in it. -/
theorem m8_step_count (o : CoordinateOperation α) :
    select.step_count o = (match o with
        | .Concatenated c => if c.proj_based.isNone = true then (c.steps.size : ℤ) else 1
        | _ => 1) ∧ 0 ≤ select.step_count o := by
  cases o with
  | Concatenated c =>
    unfold select.step_count
    dsimp only
    split_ifs
    · exact ⟨rfl, Int.natCast_nonneg _⟩
    · exact ⟨rfl, (by decide : (0 : ℤ) ≤ 1)⟩
  | Conversion c => exact ⟨rfl, (by decide : (0 : ℤ) ≤ 1)⟩
  | Transformation c => exact ⟨rfl, (by decide : (0 : ℤ) ≤ 1)⟩

end ProjModel.M8Names
