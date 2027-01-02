import ProjProofs.LemmasA
import ProjModel.Gen.crs.s15

/-! # The reader of WKT: what each object read is made of -/

namespace ProjModel.Q2Build

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import LotA

variable {α : Type} [Num α]

private theorem q2_bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

private theorem q2_okOr {ε β : Type} {x : Option β} {e : ε} {b : β} (h : Rs.okOr x e = .ok b) : x = some b := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

private theorem q2_map_ok {ε β γ : Type} {x : Except ε β} {f : β → γ} {c : γ} (h : Except.map f x = .ok c) : ∃ b, x = .ok b ∧ f b = c := by
  cases x with
  | error e => cases h
  | ok b => cases h; exact ⟨b, rfl, rfl⟩

private theorem q2_ite {β : Type} {P c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x)
    (h1 : c → a = x → P) (h2 : ¬ c → b = x → P) : P := by
  by_cases k : c
  · exact h1 k ((ite_eq_left k).symm.trans h)
  · exact h2 k ((ite_eq_right k).symm.trans h)


private theorem q2_bind {β γ : Type} {G : Prop} (P : β → Prop) {x : Id β} {f : β → Id γ} {r : γ} (h : (x >>= f) = r) (hx : P x)
    (k : ∀ s, P s → f s = r → G) : G := k x hx h

/-- The CRS that the parameters of a WKT 1 text take from an extension of PROJ is one that the extension says: a child
`EXTENSION["PROJ4", text]` whose text starts with `proj=`. -/
theorem q2_conversion_from_proj4 (n : WktNode) (c : Conversion α)
    (h : WktParser.conversion_from_proj4_extension (α := α) n = .ok (some c)) :
    ∃ e k v, WktNode.child (α := α) n #["EXTENSION"] = some e ∧ e.children = #[k, v] ∧ ci_eq (α := α) (strip_quotes (α := α) k) "PROJ4" = true ∧
      (Rs.startsWith (strip_quotes (α := α) v) (Rs.pStr "+proj=") = true ∨ Rs.startsWith (strip_quotes (α := α) v) (Rs.pStr "proj=") = true) := by
  unfold WktParser.conversion_from_proj4_extension at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.conversion_from_proj4_extension.once at h
  split at h
  · next e he =>
    refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
    push Not at k
    have k1 : e.children.size = 2 := by have := k.1; simp only [Int.ofNat_eq_natCast] at this; omega
    obtain ⟨a, b, hl⟩ : ∃ a b, e.children = #[a, b] := by
      generalize e.children = l at k1
      obtain ⟨l⟩ := l
      match l, k1 with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [hl] at k h
    refine q2_ite h (fun _ h => by cases h) (fun k2 _ => ⟨e, a, b, he, hl, k.2, ?_⟩)
    by_contra k3
    push Not at k3
    exact k2 ⟨k3.1, k3.2⟩
  · cases h

/-- A geographic CRS is derived from an extension of PROJ only when it starts as a rotated pole does. -/
theorem q2_derived_from_extension (t : String) (c : Crs α) (h : derived_geographic_from_extension (α := α) t = some c) :
    ∃ s ∈ ["+proj=ob_tran +o_proj=longlat", "+proj=ob_tran +o_proj=lonlat", "+proj=ob_tran +o_proj=latlong", "+proj=ob_tran +o_proj=latlon"],
      Rs.startsWith t (Rs.pStr s) = true := by
  unfold derived_geographic_from_extension at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold derived_geographic_from_extension.once at h
  refine q2_ite h (fun _ h => by cases h) (fun k _ => ?_)
  rw [not_not, Array.any_eq_true'] at k
  obtain ⟨s, hs, k⟩ := k
  exact ⟨s, by simpa using hs, k⟩

/-- Coordinates with their epoch are read from a node that holds a CRS, and an epoch of exactly one child when there is one. -/
theorem q2_coordinate_metadata (p q : WktParser α) (n : WktNode) (o : WktObject α)
    (h : WktParser.build_coordinate_metadata (α := α) p n = .ok (o, q)) :
    (∃ m, o = .CoordinateMetadata m) ∧ (∃ c ∈ n.children, ci_eq (α := α) c.value "EPOCH" = false) ∧
      ∀ e, WktNode.child (α := α) n #["EPOCH"] = some e → e.children.size = 1 := by
  unfold WktParser.build_coordinate_metadata at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.build_coordinate_metadata.once at h
  extract_lets at h
  split at h
  swap
  · cases h
  next c hc =>
  have c1 := Array.find?_some hc
  refine ⟨?_, ⟨c, Array.mem_of_find?_eq_some hc, by simpa using c1⟩, ?_⟩
  all_goals
    obtain ⟨⟨a, p1⟩, -, h⟩ := q2_bind_ok h
    dsimp only at h
    split at h
    swap
    · cases h
  · have fin : ∀ (r : Except FactoryError (coordinate_metadata.CoordinateMetadata α)),
        (r >>= fun m => (.ok (WktObject.CoordinateMetadata m, p1) : Except FactoryError _)) = .ok (o, q) → ∃ m, o = .CoordinateMetadata m := by
      intro r h
      obtain ⟨m, -, h⟩ := q2_bind_ok h
      cases h; exact ⟨m, rfl⟩
    split at h
    · refine q2_ite h (fun _ h => by cases h) (fun _ h => ?_)
      obtain ⟨z, -, h⟩ := q2_bind_ok h
      split at h <;> exact fin _ h
    · split at h <;> exact fin _ h
  · intro e he
    simp only [he] at h
    refine q2_ite h (fun _ h => by cases h) (fun k _ => ?_)
    simp only [Int.ofNat_eq_natCast] at k; omega

/-- **A compound CRS**: the object read is a CRS; it is a compound one of at least two components, or the node is the `COMPD_CS` of WKT 1, whose height above the ellipsoid may make it one CRS. The reader goes back to
the geographic CRS it knew before the node. -/
theorem q2_build_compound (p q : WktParser α) (n : WktNode) (o : WktObject α) (h : WktParser.build_compound (α := α) p n = .ok (o, q)) :
    (∃ c, o = .Crs c ∧ (ci_eq (α := α) n.value "COMPD_CS" = true ∨ ∃ d, c = .Compound d ∧ 2 ≤ d.components.size)) ∧
      ∃ x p1, WktParser.build_properties (α := α) p n = .ok (x, p1) ∧ q.compound_geographic = p1.compound_geographic ∧
        q.compound_geographic_name = p1.compound_geographic_name := by
  unfold WktParser.build_compound at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.build_compound.once at h
  obtain ⟨⟨x, p1⟩, h1, h⟩ := q2_bind_ok h
  dsimp only at h
  obtain ⟨⟨p2, comps⟩, -, h⟩ := q2_bind_ok h
  dsimp only at h
  refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
  have k : 2 ≤ comps.size := by simp only [Int.ofNat_eq_natCast] at k; omega
  have fin : ∀ c, (∃ c', c = Crs.Compound c' ∧ 2 ≤ c'.components.size) →
      (Except.ok (WktObject.Crs c, ({ p2 with compound_geographic_name := p1.compound_geographic_name, compound_geographic := p1.compound_geographic } : WktParser α)) :
        Except FactoryError _) = .ok (o, q) → (∃ c, o = .Crs c ∧ (ci_eq (α := α) n.value "COMPD_CS" = true ∨ ∃ d, c = .Compound d ∧ 2 ≤ d.components.size)) ∧
      ∃ x p1, WktParser.build_properties (α := α) p n = .ok (x, p1) ∧ q.compound_geographic = p1.compound_geographic ∧
        q.compound_geographic_name = p1.compound_geographic_name := by
    intro c hc e
    cases e
    exact ⟨⟨c, rfl, .inr hc⟩, x, p1, h1, rfl, rfl⟩
  have rest : ∀ r : Except FactoryError (WktObject α × WktParser α), r = .ok (o, q) →
      (r = (if Int.ofNat (comps.filter (fun (crs : Crs α) => Crs.is_horizontal (α := α) crs)).size > (1 : Int) then
        .ok (WktObject.Crs (Crs.Compound { identified := Props.identified (α := α) x, components := comps }),
          ({ p2 with compound_geographic_name := p1.compound_geographic_name, compound_geographic := p1.compound_geographic } : WktParser α))
      else CompoundCRS.create (α := α) x.name comps >>= fun c => .ok (WktObject.Crs (Crs.Compound { c with identified := Props.identified (α := α) x }),
          ({ p2 with compound_geographic_name := p1.compound_geographic_name, compound_geographic := p1.compound_geographic } : WktParser α)))) →
      (∃ c, o = .Crs c ∧ (ci_eq (α := α) n.value "COMPD_CS" = true ∨ ∃ d, c = .Compound d ∧ 2 ≤ d.components.size)) ∧
      ∃ x p1, WktParser.build_properties (α := α) p n = .ok (x, p1) ∧ q.compound_geographic = p1.compound_geographic ∧
        q.compound_geographic_name = p1.compound_geographic_name := by
    intro r e e2
    rw [e2] at e
    refine q2_ite e (fun _ e => fin _ ⟨_, rfl, k⟩ e) (fun _ e => ?_)
    obtain ⟨c, hc, e⟩ := q2_bind_ok e
    refine fin _ ⟨_, rfl, ?_⟩ e
    unfold CompoundCRS.create at hc
    refine q2_ite hc (fun _ e => by cases e) (fun _ e => q2_ite e (fun _ e => by cases e) (fun _ e => q2_ite e (fun _ e => by cases e) (fun _ e => ?_)))
    cases e
    exact k
  refine q2_ite h (fun hc h => ?_) (fun _ h => q2_ite h (fun _ h => by cases h) fun _ h => rest _ h rfl)
  obtain ⟨r, -, h⟩ := q2_bind_ok h
  cases r with
  | some c => cases h; exact ⟨⟨c, rfl, .inl hc⟩, x, p1, h1, rfl, rfl⟩
  | none => exact q2_ite h (fun _ h => by cases h) fun _ h => rest _ h rfl

end ProjModel.Q2Build
