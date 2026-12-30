import ProjProofs.LemmasA
import ProjProofs.Iso.TxWktNode
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.iso19111.wkt_import.s01
import ProjModel.Gen.iso19111.parammap.s01

/-! # What the reader of WKT looks for in a node, a name or a table -/

namespace ProjModel.Q2WktSmall

open ProjModel Gen.iso19111 Gen.iso19111.wkt_import LotA

variable {α : Type} [Num α]

private theorem q2_ci (a b : String) : ci_eq (α := α) a b = true ↔ Rs.lower a = Rs.lower b := by
  simp [ci_eq, Rs.eqIgnoreCase]

private theorem q2_ite_pred {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {a b : β} (h : P a) (k : P b) :
    P (if c then a else b) := by split <;> assumption

private theorem q2_ite {β : Type} {P c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x)
    (h1 : c → a = x → P) (h2 : ¬ c → b = x → P) : P := by
  by_cases k : c
  · exact h1 k ((ite_eq_left k).symm.trans h)
  · exact h2 k ((ite_eq_right k).symm.trans h)

private theorem q2_bind {β γ : Type} {G : Prop} (P : β → Prop) {x : Id β} {f : β → Id γ} {r : γ} (h : (x >>= f) = r) (hx : P x)
    (k : ∀ s, P s → f s = r → G) : G := k x hx h

/-! ## Search in a text -/

private theorem q2_locate (q : List Char) (s : List Char) (k i n : Nat)
    (h : Rs.locate (fun s => if q.isPrefixOf s then some q.length else none) s k = some (i, n)) :
    k ≤ i ∧ n = q.length ∧ s = s.take (i - k) ++ q ++ s.drop (i - k + n) := by
  induction s generalizing k with
  | nil =>
    unfold Rs.locate at h
    by_cases c : q.isPrefixOf ([] : List Char) = true
    · simp only [c, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : q = [] := by simpa using List.isPrefixOf_iff_prefix.1 c
      subst this
      simp
    · simp [c] at h
  | cons a t ih =>
    unfold Rs.locate at h
    by_cases c : q.isPrefixOf (a :: t) = true
    · simp only [c, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 c
      refine ⟨le_rfl, rfl, ?_⟩
      rw [Nat.sub_self, List.take_zero, List.nil_append, Nat.zero_add, ← hr, List.drop_left]
    · simp only [c, Bool.false_eq_true, ite_false] at h
      obtain ⟨h1, h2, h3⟩ := ih (k + 1) h
      refine ⟨by omega, h2, ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      have e1 : k + 1 + d - k = d + 1 := by omega
      have e2 : k + 1 + d - (k + 1) = d := by omega
      rw [e2] at h3
      rw [e1, List.take_succ_cons, show d + 1 + n = (d + n) + 1 by omega, List.drop_succ_cons, List.cons_append, List.cons_append, ← h3]

private theorem q2_split_once (s q a b : String) (h : Rs.splitOnce s (Rs.pStr q) = some (a, b)) : s = a ++ q ++ b := by
  unfold Rs.splitOnce Rs.pStr at h
  obtain ⟨⟨i, n⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨-, -, h3⟩ := q2_locate q.toList s.toList 0 i n h1
  simp only [Prod.mk.injEq] at h2
  apply String.toList_injective
  rw [← h2.1, ← h2.2]
  simpa using h3

/-- The two epochs of a motion of points are those its name says, `... from epoch S to epoch T`: a name of another form gives
none. -/
theorem q2_point_motion_epochs (name : String) (s t : α) (h : point_motion_epochs name = some (s, t)) :
    ∃ a b c, name = a ++ " from epoch " ++ b ++ " to epoch " ++ c ∧ (Rs.parseF (Rs.trim b) : Except Unit α) = .ok s ∧
      (Rs.parseF (Rs.trim c) : Except Unit α) = .ok t := by
  unfold point_motion_epochs at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, r⟩, h1, ⟨b, c⟩, h2, x, h3, y, h4, h5⟩ := h
  have g : ∀ (u : Except Unit α) z, u.toOption = some z → u = .ok z := by
    intro u z k
    cases u with
    | error e => cases k
    | ok v => cases k; rfl
  simp only [Option.some.injEq, Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  refine ⟨a, b, c, ?_, g _ _ h3, g _ _ h4⟩
  have h2 : r = b ++ " to epoch " ++ c := q2_split_once _ _ _ _ h2
  rw [q2_split_once _ _ _ _ h1, h2]
  simp only [String.append_assoc]

/-! ## The tables -/

/-- The prime meridians written in degrees, minutes and seconds: minutes and seconds are below sixty and the angle is one of the
Earth, so that the seconds are not lost in the sum and the sign is the one of the degrees. -/
theorem q2_dms_prime_meridian (name : String) (d : Int) (m s : ℝ) (h : dms_prime_meridian name = some (d, m, s)) :
    d ≠ 0 ∧ |d| < 180 ∧ 0 ≤ m ∧ m < 60 ∧ 0 ≤ s ∧ s < 60 := by
  unfold dms_prime_meridian at h
  obtain ⟨⟨n, d', m', s'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  have := Array.mem_of_find?_eq_some h1
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  simp only [List.mem_toArray, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ |
    ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ |
    ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ <;> norm_num

/-- A method of WKT 1 is given a code of EPSG and the name of a method; the two agree with the table of the methods. A name that
is not in the list gives neither. -/
theorem q2_wkt1_method (name : String) :
    wkt1_method (α := α) name = ("", "") ∨ ∃ m ∈ parammap.PROJECTION_METHODS (α := α),
      wkt1_method (α := α) name = (m.wkt2_name, toString m.epsg_code) := by
  have t : ∀ q ∈ [("Transverse Mercator", "9807"), ("Transverse Mercator (South Orientated)", "9808"), ("Lambert Conic Conformal (1SP)", "9801"),
      ("Lambert Conic Conformal (2SP)", "9802"), ("Albers Equal Area", "9822"), ("Mercator (variant A)", "9804"), ("Mercator (variant B)", "9805"),
      ("Polar Stereographic (variant A)", "9810"), ("Oblique Stereographic", "9809"), ("Hotine Oblique Mercator (variant A)", "9812"),
      ("Hotine Oblique Mercator (variant B)", "9815"), ("Krovak", "9819"), ("Cassini-Soldner", "9806"), ("Equidistant Cylindrical", "1028")],
      ∃ m ∈ parammap.PROJECTION_METHODS (α := α), q = (m.wkt2_name, toString m.epsg_code) := by
    unfold parammap.PROJECTION_METHODS
    decide +kernel
  unfold wkt1_method
  repeat' first
    | refine q2_ite_pred (P := fun r => r = ("", "") ∨ ∃ m ∈ parammap.PROJECTION_METHODS (α := α), r = (m.wkt2_name, toString m.epsg_code)) ?_ ?_
    | exact .inl rfl
    | exact .inr (t _ (by simp))

/-- A parameter of WKT 1 is given the code and the kind of unit of a parameter of the table of the methods, and its name too,
but for the azimuth, whose name is the older one of EPSG. -/
theorem q2_wkt1_parameter (name n c : String) (u : model.UnitKind) (h : wkt1_parameter (α := α) name = some (n, c, u)) :
    ∃ m ∈ parammap.PROJECTION_METHODS (α := α), ∃ p ∈ m.params, c = toString p.epsg_code ∧ u = p.unit ∧ (n = p.wkt2_name ∨ n = "Azimuth of initial line") := by
  have t : ∀ q ∈ [("Latitude of natural origin", "8801", model.UnitKind.Angular), ("Longitude of natural origin", "8802", model.UnitKind.Angular),
      ("Scale factor at natural origin", "8805", model.UnitKind.Scale), ("False easting", "8806", model.UnitKind.Linear),
      ("False northing", "8807", model.UnitKind.Linear), ("Latitude of 1st standard parallel", "8823", model.UnitKind.Angular),
      ("Latitude of 2nd standard parallel", "8824", model.UnitKind.Angular), ("Azimuth of initial line", "8813", model.UnitKind.Angular),
      ("Angle from Rectified to Skew Grid", "8814", model.UnitKind.Angular)],
      ∃ m ∈ parammap.PROJECTION_METHODS (α := α), ∃ p ∈ m.params, q.2.1 = toString p.epsg_code ∧ q.2.2 = p.unit ∧ (q.1 = p.wkt2_name ∨ q.1 = "Azimuth of initial line") := by
    unfold parammap.PROJECTION_METHODS
    decide +kernel
  have g : ∀ q, wkt1_parameter (α := α) name = some q →
      ∃ m ∈ parammap.PROJECTION_METHODS (α := α), ∃ p ∈ m.params, q.2.1 = toString p.epsg_code ∧ q.2.2 = p.unit ∧ (q.1 = p.wkt2_name ∨ q.1 = "Azimuth of initial line") := by
    intro q
    unfold wkt1_parameter
    dsimp only
    repeat' first
      | refine q2_ite_pred (P := fun r => r = some q → ∃ m ∈ parammap.PROJECTION_METHODS (α := α), ∃ p ∈ m.params,
          q.2.1 = toString p.epsg_code ∧ q.2.2 = p.unit ∧ (q.1 = p.wkt2_name ∨ q.1 = "Azimuth of initial line")) ?_ ?_
      | (intro k; cases k; done)
      | (intro k; simp only [Option.some.injEq] at k; subst k; exact t _ (by simp))
  exact g _ h

/-! ## The name of a geoid in a LAS file -/

private theorem q2_take_mem (l : List Char) (n : Nat) (f : List Char) (h : Rs.takeBytes l n = some f) : ∀ c ∈ f, c ∈ l := by
  induction l generalizing n f with
  | nil =>
    cases n with
    | zero => cases h; simp
    | succ n => cases h
  | cons a l ih =>
    cases n with
    | zero => cases h; simp
    | succ n =>
      simp only [Rs.takeBytes] at h
      split at h
      · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp
        · exact List.mem_cons_of_mem _ (ih _ _ hg c hc)
      · cases h

private theorem q2_slice_mem (s : String) (lo hi : Int) (c : Char) (h : c ∈ (Rs.sliceStr s lo hi).toList) : c ∈ s.toList := by
  unfold Rs.sliceStr Rs.getStr at h
  split at h
  · simp at h
  · cases h1 : Rs.takeBytes s.toList hi.toNat with
    | none => rw [h1] at h; simp at h
    | some f =>
      cases h2 : Rs.takeBytes s.toList lo.toNat with
      | none => rw [h1, h2] at h; simp at h
      | some g =>
        rw [h1, h2] at h
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some, String.toList_ofList] at h
        exact q2_take_mem _ _ _ h1 c (List.mem_of_mem_drop h)

private theorem q2_locate_any (cs : Array Char) (s : List Char) (k : Nat) :
    match Rs.locate (Rs.pAny cs) s k with
    | none => ∀ c ∈ s, c ∉ cs
    | some (i, _) => ∃ j, i = k + j ∧ ∀ c ∈ s.take j, c ∉ cs := by
  induction s generalizing k with
  | nil => simp [Rs.locate, Rs.pAny, Rs.pFn]
  | cons a t ih =>
    by_cases h : a ∈ cs
    · simp only [Rs.locate, Rs.pAny, Rs.pFn, h, Array.contains_eq_mem, decide_true, ite_true]
      exact ⟨0, rfl, by simp⟩
    · simp only [Rs.locate, Rs.pAny, Rs.pFn, h, Array.contains_eq_mem, decide_false, Bool.false_eq_true, ite_false]
      have := ih (k + 1)
      simp only [Rs.pAny] at this
      split at this
      · next e => intro c hc; rcases List.mem_cons.mp hc with rfl | hc
                  · exact h
                  · exact this c hc
      · next i n e =>
        obtain ⟨j, h1, h2⟩ := this
        refine ⟨j + 1, by omega, ?_⟩
        intro c hc
        rw [List.take_succ_cons] at hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact h
        · exact h2 c hc

private theorem q2_until (rest : String) : ' ' ∉ (Rs.sliceStr rest 0 ((Rs.find rest (Rs.pAny #[' ', '('])).getD (Rs.slen rest))).toList := by
  intro hc
  have l := q2_locate_any #[' ', '('] rest.toList 0
  cases e : Rs.locate (Rs.pAny #[' ', '(']) rest.toList 0 with
  | none =>
    rw [e] at l
    exact l ' ' (q2_slice_mem _ _ _ _ hc) (by simp)
  | some q =>
    obtain ⟨i, n⟩ := q
    rw [e] at l
    obtain ⟨j, h1, h2⟩ := l
    rw [Nat.zero_add] at h1
    subst h1
    have f : (Rs.find rest (Rs.pAny #[' ', '('])).getD (Rs.slen rest) = (Rs.bytesOf (rest.toList.take i) : Int) := by
      unfold Rs.find; rw [e]; rfl
    have s := TxWktNode.takeBytes_append (rest.toList.take i) (rest.toList.drop i)
    rw [List.take_append_drop] at s
    have z : Rs.takeBytes rest.toList 0 = some [] := by cases rest.toList <;> rfl
    rw [f] at hc
    unfold Rs.sliceStr Rs.getStr at hc
    rw [ite_eq_right (by simp)] at hc
    rw [Int.toNat_natCast, s, Int.toNat_zero, z] at hc
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some, String.toList_ofList, List.length_nil, List.drop_zero] at hc
    exact h2 ' ' hc (by simp)

/-- The name of the geoid read in the name of a vertical CRS of a LAS file never holds a space. -/
theorem q2_las_geoid_name (name g : String) (geographic : Option String) (h : las_geoid_name (α := α) name geographic = some g) :
    ' ' ∉ g.toList := by
  have key : ∀ (r : Option String), las_geoid_name (α := α) name geographic = r → ∀ x, r = some x → ' ' ∉ x.toList := by
    intro r h
    unfold las_geoid_name at h
    refine q2_bind (fun s : Option (Option String) × Unit => s.1 = none ∨ ∃ o, s.1 = some o ∧ ∀ x, o = some x → ' ' ∉ x.toList) h
      (array_inv_id _ _ (fun s : Option (Option String) × Unit => s.1 = none)
        (fun s : Option (Option String) × Unit => ∃ o, s.1 = some o ∧ ∀ x, o = some x → ' ' ∉ x.toList) ?_ ?_ (none, ()) rfl) ?_
    rotate_left 2
    · rintro ⟨l0, u⟩ l h
      rcases l with l | ⟨o, l, k⟩ <;> dsimp only at l
      · subst l
        dsimp only at h
        refine q2_ite h (fun _ h => q2_ite h (fun _ h => ?_) (fun _ h => ?_)) (fun _ h => ?_)
        all_goals
          rintro x rfl
          cases h
        · intro hc
          rw [String.toList_append, List.mem_append] at hc
          rcases hc with hc | hc
          · exact absurd hc (by decide)
          · have := q2_slice_mem _ _ _ _ hc
            simp at this
        · intro hc
          simp at hc
      · subst l
        cases h
        exact k
    · intro p s s' _ e
      dsimp only at e
      split at e
      · cases e
      · cases e; rfl
    · intro p s s' _ e
      dsimp only at e
      split at e
      · next rest _ =>
        cases e
        refine ⟨_, rfl, ?_⟩
        rintro x ⟨⟩
        exact q2_until rest
      · cases e
  exact key _ h g rfl

/-! ## Nodes -/

/-- Two axes have the directions asked when there are exactly two and their second children say these directions, in this order,
whatever the capitals. -/
theorem q2_axes_are (n : WktNode) (f s : String) : axes_are (α := α) n f s = true ↔
    ∃ a b x y, WktNode.children_named (α := α) n "AXIS" = #[a, b] ∧ a.children[1]? = some x ∧ b.children[1]? = some y ∧
      Rs.lower x.value = Rs.lower f ∧ Rs.lower y.value = Rs.lower s := by
  unfold axes_are
  dsimp only
  generalize WktNode.children_named (α := α) n "AXIS" = l
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h1 : l.size = 2 := by have := of_decide_eq_true h1; simp only [Int.ofNat_eq_natCast] at this; omega
    obtain ⟨a, b, rfl⟩ : ∃ a b, l = #[a, b] := by
      obtain ⟨l⟩ := l
      match l, h1 with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    refine ⟨a, b, ?_⟩
    simp only [Rs.getO, Int.toNat_zero, Int.toNat_one, List.getElem?_toArray, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some] at h2
    cases ha : a.children[1]? with
    | none => rw [ha] at h2; simp at h2
    | some x =>
      cases hb : b.children[1]? with
      | none => rw [ha, hb] at h2; simp at h2
      | some y =>
        rw [ha, hb] at h2
        simp only [Option.map_some, q2_ci] at h2
        split at h2
        · next k => exact ⟨x, y, rfl, rfl, rfl, k.1, k.2⟩
        · cases h2
  · rintro ⟨a, b, x, y, rfl, ha, hb, h1, h2⟩
    simp only [Rs.getO, Int.toNat_zero, Int.toNat_one, List.getElem?_toArray, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, ha, hb,
      Option.map_some, q2_ci, h1, h2, and_self, ite_true]
    rfl

/-- A node has the latitude of a centre when one of its `PARAMETER` children has this name first. -/
theorem q2_has_center_latitude (n : WktNode) : has_center_latitude (α := α) n = true ↔
    ∃ c ∈ n.children, Rs.lower c.value = Rs.lower "PARAMETER" ∧ ∃ x, c.children[0]? = some x ∧
      Rs.lower (strip_quotes (α := α) x) = Rs.lower "center_latitude" := by
  unfold has_center_latitude
  rw [Array.any_eq_true']
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [Bool.and_eq_true, q2_ci]
  refine and_congr_right fun _ => ?_
  simp only [Rs.getO, Int.toNat_zero]
  cases c.children[0]? with
  | none => simp
  | some x => simp [q2_ci]

/-- The grids of a vertical datum are the second child of its `EXTENSION`, when it has two and the first is `PROJ4_GRIDS`. -/
theorem q2_proj4_grids_of (n : WktNode) (g : String) (h : proj4_grids_of (α := α) n = some g) :
    ∃ e k v, WktNode.child (α := α) n #["EXTENSION"] = some e ∧ e.children = #[k, v] ∧
      Rs.lower (strip_quotes (α := α) k) = Rs.lower "PROJ4_GRIDS" ∧ g = strip_quotes (α := α) v := by
  unfold proj4_grids_of at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, h⟩ := h
  split at h
  · next k =>
    obtain ⟨k1, k2⟩ := k
    have k1 : e.children.size = 2 := by simp only [Int.ofNat_eq_natCast] at k1; omega
    obtain ⟨a, b, hl⟩ : ∃ a b, e.children = #[a, b] := by
      generalize e.children = l at k1
      obtain ⟨l⟩ := l
      match l, k1 with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [hl] at k2 h
    cases h
    exact ⟨e, a, b, he, hl, (q2_ci _ _).mp k2, rfl⟩
  · cases h

/-- A node is taken for the pseudo Mercator of the web only without a `CONVERSION`, and either by one of its two names of ESRI or
by an extension of PROJ which says the sphere of radius 6378137, the origin at zero and no shift of datum. -/
theorem q2_web_mercator_node (n : WktNode) (p : Props α) (h : is_web_mercator_node (α := α) n p = true) :
    WktNode.child (α := α) n #["CONVERSION"] = none ∧
    (Rs.lower p.name = Rs.lower "WGS_84_Pseudo_Mercator" ∨ Rs.lower p.name = Rs.lower "WGS_1984_Web_Mercator" ∨
      ∃ e k v, WktNode.child (α := α) n #["EXTENSION"] = some e ∧ e.children = #[k, v] ∧ Rs.lower (strip_quotes (α := α) k) = Rs.lower "PROJ4" ∧
        ∀ w ∈ ["+proj=merc", "+a=6378137", "+b=6378137", "+lon_0=0", "+x_0=0", "+y_0=0", "+nadgrids=@null"],
          Rs.contains (strip_quotes (α := α) v) (Rs.pStr w) = true) := by
  unfold is_web_mercator_node at h
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, q2_ci, q2_ci, Option.isNone_iff_eq_none] at h
  refine ⟨h.1, ?_⟩
  rcases h.2 with (h | h) | h
  · right; right
    cases hp : WktNode.child (α := α) n #["PROJECTION"] with
    | none => rw [hp] at h; simp at h
    | some q =>
      rw [hp] at h
      simp only [Option.map_some, Option.getD_some] at h
      unfold has_web_merc_proj4 at h
      simp only [Id.run, pure] at h
      split at h
      · split at h
        · cases h
        · split at h
          · next e he =>
            split at h
            · cases h
            · next k1 =>
              have k1 : e.children.size = 2 := not_not.mp k1
              obtain ⟨a, b, hl⟩ : ∃ a b, e.children = #[a, b] := by
                generalize e.children = l at k1
                obtain ⟨l⟩ := l
                match l, k1 with
                | [a, b], _ => exact ⟨a, b, rfl⟩
              rw [hl] at h
              split at h
              · cases h
              · next k2 =>
                refine ⟨e, a, b, he, hl, (q2_ci _ _).mp (not_not.mp k2), ?_⟩
                simp only [Bool.and_eq_true, Array.all_eq_true'] at h
                intro w hw
                exact h.1.1.1 w (by simpa using hw)
          · cases h
      · cases h
  · exact .inl h
  · exact .inr (.inl h)

end ProjModel.Q2WktSmall
