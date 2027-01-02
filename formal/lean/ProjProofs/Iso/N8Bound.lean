import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.bound_export.s05
import ProjModel.Gen.iso19111.bound_import.s04
import ProjModel.Gen.iso19111.proj_crs.s02
import ProjModel.Gen.iso19111.proj_crs.s05
import ProjModel.Gen.iso19111.json_read.s02
import ProjModel.Gen.iso19111.json_read.s03

/-! # Bound and compound CRS as PROJ strings, `+towgs84`, the CRS of a PROJ string -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8Bound

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

/-- At most one way to the hub is written. -/
def OneWay (x : projstring.ProjExtras α) : Prop :=
  (x.geoid_grid = none ∨ x.nadgrids = none) ∧ (x.geoid_grid = none ∨ x.towgs84 = none) ∧ (x.nadgrids = none ∨ x.towgs84 = none)

/-- The transformation of a bound CRS, when it is one. -/
def asTransformation : CoordinateOperation α → Option (Transformation α)
  | .Transformation t => some t
  | _ => none

/-- What is said of an answer. -/
def Written (e : projstring.ProjExtras α → Except FactoryError String) (hub : Crs α) (t : Option (Transformation α)) (s : String) : Prop :=
  ∃ x : projstring.ProjExtras α, e x = .ok s ∧ OneWay x ∧
    ∀ v, x.towgs84 = some v → bound.hub_is_wgs84 hub = true ∧ ∃ t', t = some t' ∧ t'.towgs84_strict = .ok (some v)

/-- The end of `export_bound`: the list for `+towgs84` when there are no grids. -/
def last (e : projstring.ProjExtras α → Except FactoryError String) (hub : Crs α) (t : Option (Transformation α))
    (x : projstring.ProjExtras α) : Except FactoryError String :=
  if ((x.geoid_grid.isNone = true) ∧ (x.nadgrids.isNone = true)) ∧ bound.hub_is_wgs84 hub = true then
    match t with
    | some t' => t'.towgs84_strict >>= fun v => e { x with towgs84 := v }
    | none => e { x with towgs84 := none }
  else e x

def tail (e : projstring.ProjExtras α → Except FactoryError String) (hub : Crs α) (t : Option (Transformation α))
    (names : Array (String × String)) (x : projstring.ProjExtras α) : Except FactoryError String :=
  if x.geoid_grid.isNone = true then
    last e hub t { x with nadgrids := Option.map (fun g => bound_export.renamed (α := α) g names) (bound_export.horizontal_grids hub t) }
  else last e hub t x

theorem last_written (e : projstring.ProjExtras α → Except FactoryError String) (hub : Crs α) (t : Option (Transformation α))
    (x : projstring.ProjExtras α) (s : String) (h1 : x.geoid_grid = none ∨ x.nadgrids = none) (h2 : x.towgs84 = none)
    (h : last e hub t x = .ok s) : Written e hub t s := by
  unfold last at h
  rcases ite_eq_iff.1 h with ⟨g, h⟩ | ⟨g, h⟩
  · obtain ⟨⟨g1, g2⟩, g3⟩ := g
    rw [Option.isNone_iff_eq_none] at g1 g2
    cases t with
    | none => exact ⟨_, h, ⟨h1, Or.inl g1, Or.inl g2⟩, fun v hv => by cases hv⟩
    | some t =>
      obtain ⟨v, h3, h⟩ := LotC.bind_eq_ok h
      exact ⟨_, h, ⟨h1, Or.inl g1, Or.inl g2⟩, fun w hw => ⟨g3, t, rfl, by rw [h3]; exact congrArg _ hw⟩⟩
  · exact ⟨x, h, ⟨h1, Or.inr h2, Or.inr h2⟩, fun v hv => by rw [h2] at hv; cases hv⟩

theorem tail_written (e : projstring.ProjExtras α → Except FactoryError String) (hub : Crs α) (t : Option (Transformation α))
    (names : Array (String × String)) (x : projstring.ProjExtras α) (s : String) (h1 : x.nadgrids = none) (h2 : x.towgs84 = none)
    (h : tail e hub t names x = .ok s) : Written e hub t s := by
  unfold tail at h
  rcases ite_eq_iff.1 h with ⟨g, h⟩ | ⟨g, h⟩
  · refine last_written e hub t _ s ?_ ?_ h
    · exact Or.inl (by simpa using g)
    · exact h2
  · exact last_written e hub t x s (Or.inr h1) h2 h

/-- Every answer of `export_bound` is the PROJ string of the source CRS with extra parameters: at most one among a geoid grid,
horizontal grids and a list for `+towgs84`; this list only when the hub is WGS 84, and always the one of the transformation. -/
theorem n8_export_bound (r : Unit → bound_export.export_bound.Cycle α) (b : BoundCRS α) (g : Option (GeographicCRS α))
    (db : Option (factory.DatabaseContext α)) (s : String) (h : bound_export.export_bound.once r b g db = .ok s) :
    ∃ x : projstring.ProjExtras α, (r ()).iso19111_model_Crs_export_with b.source_crs x = .ok s ∧ OneWay x ∧
      ∀ v, x.towgs84 = some v → bound.hub_is_wgs84 b.target_crs = true ∧
        ∃ t, asTransformation b.transformation' = some t ∧ t.towgs84_strict = .ok (some v) := by
  change Written ((r ()).iso19111_model_Crs_export_with b.source_crs) b.target_crs (asTransformation b.transformation') s
  have key : ∀ (src hub : Crs α) (tr : CoordinateOperation α) (names : Array (String × String)),
      (match (src, asTransformation tr) with
        | (.Vertical _, some t) =>
          match t.height_to_geographic_3d_filename with
          | some grid =>
            if Rs.eqIgnoreCase hub.name "WGS 84" = true then
              tail ((r ()).iso19111_model_Crs_export_with src) hub (asTransformation tr) names { (default : projstring.ProjExtras α) with geoid_grid := some grid, geoid_crs := "WGS84" }
            else if (Option.map (fun (geographic : GeographicCRS α) => Rs.eqIgnoreCase hub.name geographic.name) g).getD false = true then
              tail ((r ()).iso19111_model_Crs_export_with src) hub (asTransformation tr) names { (default : projstring.ProjExtras α) with geoid_grid := some grid, geoid_crs := "horizontal_crs" }
            else tail ((r ()).iso19111_model_Crs_export_with src) hub (asTransformation tr) names default
          | _ => tail ((r ()).iso19111_model_Crs_export_with src) hub (asTransformation tr) names default
        | _ => tail ((r ()).iso19111_model_Crs_export_with src) hub (asTransformation tr) names default) = .ok s →
      Written ((r ()).iso19111_model_Crs_export_with src) hub (asTransformation tr) s := by
    intro src hub tr names h
    split at h
    · split at h
      · split at h
        · exact tail_written _ _ _ _ _ _ rfl rfl h
        · split at h
          · exact tail_written _ _ _ _ _ _ rfl rfl h
          · exact tail_written _ _ _ _ _ _ rfl rfl h
      · exact tail_written _ _ _ _ _ _ rfl rfl h
    · exact tail_written _ _ _ _ _ _ rfl rfl h
  unfold bound_export.export_bound.once at h
  cases db with
  | none => exact key _ _ _ #[] h
  | some db =>
    obtain ⟨n, _, h⟩ := LotC.bind_eq_ok h
    exact key _ _ _ _ h

/-- Every answer of `export_compound`: one text for each component in the same order, each without its end, joined by spaces,
then the end once. -/
theorem n8_export_compound (r : Unit → bound_export.export_bound.Cycle α) (c : CompoundCRS α)
    (db : Option (factory.DatabaseContext α)) (s : String) (h : bound_export.export_compound.once r c db = .ok s) :
    ∃ parts : Array String, s = Rs.join parts " " ++ bound_export.TAIL (α := α) ∧ parts.size = c.components'.size ∧
      ∀ i (hi : i < c.components'.size) (hj : i < parts.size), ∃ text, parts[i] = (Rs.stripSuffix text (Rs.pStr (bound_export.TAIL (α := α)))).getD text ∧
        ((∃ b, c.components'[i] = .Bound b ∧
            (r ()).iso19111_bound_export_export_bound b ((Rs.getO c.components' 0).bind bound.extract_geographic) db = .ok text) ∨
          (r ()).iso19111_model_Crs_export_to_proj_string c.components'[i] = .ok text) := by
  unfold bound_export.export_compound.once at h
  obtain ⟨parts, h1, h⟩ := LotC.bind_eq_ok h
  cases h
  refine ⟨parts, rfl, ?_⟩
  let P (n : ℕ) (parts : Array String) : Prop := parts.size = n ∧
      ∀ i (hi : i < c.components'.size) (hj : i < parts.size), ∃ text, parts[i] = (Rs.stripSuffix text (Rs.pStr (bound_export.TAIL (α := α)))).getD text ∧
        ((∃ b, c.components'[i] = .Bound b ∧
            (r ()).iso19111_bound_export_export_bound b ((Rs.getO c.components' 0).bind bound.extract_geographic) db = .ok text) ∨
          (r ()).iso19111_model_Crs_export_to_proj_string c.components'[i] = .ok text)
  refine LotC.array_inv_e _ _ _ _ P (P c.components'.size) ⟨rfl, fun _ _ hj => absurd hj (by simp)⟩ (fun _ h => h) ?_ h1
  intro i hi s t ⟨hs, hp⟩ ht
  have more : ∀ text, ((∃ b, c.components'[i] = .Bound b ∧
            (r ()).iso19111_bound_export_export_bound b ((Rs.getO c.components' 0).bind bound.extract_geographic) db = .ok text) ∨
          (r ()).iso19111_model_Crs_export_to_proj_string c.components'[i] = .ok text) →
        P (i + 1) (s.push ((Rs.stripSuffix text (Rs.pStr (bound_export.TAIL (α := α)))).getD text)) := by
    intro text h
    refine ⟨by simp [hs], fun k hk hj => ?_⟩
    rw [Array.getElem_push]
    split
    · next q => exact hp k hk q
    · next q =>
      have : k = i := by simp only [Array.size_push] at hj; omega
      subst this
      exact ⟨text, rfl, h⟩
  simp only [] at ht
  split at ht
  · next b hb =>
    obtain ⟨text, h3, ht⟩ := LotC.bind_eq_ok ht
    cases ht
    exact more text (Or.inl ⟨b, hb, h3⟩)
  · obtain ⟨text, h3, ht⟩ := LotC.bind_eq_ok ht
    cases ht
    exact more text (Or.inr h3)

/-- A grid is renamed to the name written beside its own first place in the list, or keeps its name when it is not in it. -/
theorem n8_renamed (grid : String) (l : Array (String × String)) :
    (grid, bound_export.renamed (α := α) grid l) ∈ l ∨ (bound_export.renamed (α := α) grid l = grid ∧ ∀ p ∈ l, p.1 ≠ grid) := by
  unfold bound_export.renamed
  cases h : l.find? (fun ((from', _) : (String × String)) => decide (from' = grid)) with
  | none =>
    refine Or.inr ⟨rfl, ?_⟩
    simpa using h
  | some p =>
    have h1 := Array.mem_of_find?_eq_some h
    have h2 := Array.find?_some h
    simp only [decide_eq_true_eq] at h2
    subst h2
    exact Or.inl h1

/-- Horizontal grids are written only for a hub named WGS 84 and a transformation that has such a file. -/
theorem n8_horizontal_grids (hub : Crs α) (t : Option (Transformation α)) (g : String) :
    bound_export.horizontal_grids hub t = some g ↔ Rs.eqIgnoreCase hub.name "WGS 84" = true ∧ ∃ x, t = some x ∧ x.nadgrids_filename = some g := by
  unfold bound_export.horizontal_grids
  cases Rs.eqIgnoreCase hub.name "WGS 84" <;> cases t <;> simp

/-- `parse_towgs84` without a database gives one number for each piece between commas, in the order of the text, and answers
only when each piece without the spaces around it is a number. -/
theorem n8_parse_towgs84 (text : String) (v : Array α) (h : bound_import.parse_towgs84 text none = .ok v) :
    v.size = (Rs.split text (Rs.pChar ',')).size ∧
      ∀ i (hi : i < (Rs.split text (Rs.pChar ',')).size) (hj : i < v.size),
        (Rs.parseF (Rs.trim (Rs.split text (Rs.pChar ','))[i]) : Except Unit α) = .ok v[i] := by
  unfold bound_import.parse_towgs84 at h
  obtain ⟨w, h1, h⟩ := LotC.bind_eq_ok h
  simp only [LotC.except_pure] at h
  cases h
  generalize Rs.split text (Rs.pChar ',') = l at h1 ⊢
  let P (n : ℕ) (v : Array α) : Prop := v.size = n ∧ ∀ i (hi : i < l.size) (hj : i < v.size), (Rs.parseF (Rs.trim l[i]) : Except Unit α) = .ok v[i]
  refine LotC.array_inv_e _ _ _ _ P (P l.size) ⟨rfl, fun _ _ hj => absurd hj (by simp)⟩ (fun _ h => h) ?_ h1
  intro i hi s t ⟨hs, hp⟩ ht
  obtain ⟨x, h3, ht⟩ := LotC.bind_eq_ok ht
  cases ht
  refine ⟨by simp [hs], fun k hk hj => ?_⟩
  rw [Array.getElem_push]
  split
  · next q => exact hp k hk q
  · next q =>
    have : k = i := by simp only [Array.size_push] at hj; omega
    subst this
    revert h3
    cases (Rs.parseF (Rs.trim l[k]) : Except Unit α) <;> intro h3 <;> cases h3
    rfl

/-- What `named_datum` can answer. -/
def Named (f : GeodeticReferenceFrame α) (tokens : Array (String × String)) (title : Option String) (r : GeodeticReferenceFrame α) : Prop :=
  r = f ∨ ∃ n, r = { f with identified := Identified.named n } ∧
    (title = some n ∨ title = none ∧ (n = f.name ++ " using nadgrids=" ++ projstring.token (α := α) tokens "nadgrids" ∨
      projstring.token (α := α) tokens "nadgrids" = "" ∧ n = f.name ++ " using towgs84=" ++ projstring.token (α := α) tokens "towgs84"))

/-- `named_datum` changes nothing but the identification: the ellipsoid, the meridian and the rest stay. The new name is the
title, or the old name with the grids, or without grids the old name with the text of `+towgs84`. -/
theorem n8_named_datum (f : GeodeticReferenceFrame α) (tokens : Array (String × String)) (title : Option String) :
    Named f tokens title (proj_crs.named_datum f tokens title) := by
  unfold proj_crs.named_datum
  dsimp only
  split
  · exact Or.inl rfl
  · cases title with
    | some t => exact Or.inr ⟨t, rfl, Or.inl rfl⟩
    | none =>
      dsimp only
      split
      · exact Or.inr ⟨_, rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      · next g =>
        split
        · exact Or.inr ⟨_, rfl, Or.inr ⟨rfl, Or.inr ⟨by simpa using g, rfl⟩⟩⟩
        · exact Or.inl rfl

/-- `remove_inverse_of` keeps the number of identifiers, their order and their codes: only the authority and the name can change. -/
theorem n8_remove_inverse_of (i : Identified α) :
    (json_read.remove_inverse_of i).identifiers.size = i.identifiers.size ∧
      ∀ k : ℕ, k < i.identifiers.size → (Rs.idx (json_read.remove_inverse_of i).identifiers k).code = (Rs.idx i.identifiers k).code := by
  let P (j : Identified α) : Prop := j.identifiers.size = i.identifiers.size ∧
      ∀ k : ℕ, k < i.identifiers.size → (Rs.idx j.identifiers k).code = (Rs.idx i.identifiers k).code
  change P _
  have loop : ∀ j, P j → P (Id.run (forIn (Rs.rangeI 0 (Int.ofNat j.identifiers.size)) j fun k j =>
      match (Rs.stripPrefix (Rs.idx j.identifiers k).code_space (Rs.pStr "INVERSE(")).bind (fun (code_space : String) => Rs.stripSuffix code_space (Rs.pChar ')')) with
      | some code_space => pure (ForInStep.yield { j with identifiers := Rs.setIdx j.identifiers k { (Rs.idx j.identifiers k) with code_space := code_space } })
      | _ => pure (ForInStep.yield j))) := by
    intro j hj
    refine LotC.range_inv 0 _ (by simp) _ _ (fun _ => P) P hj (fun _ h => h) ?_
    intro k s h1 h2 hs
    split
    · refine Or.inr ⟨_, rfl, by simpa using hs.1, fun m hm => ?_⟩
      have e := hs.2 m hm
      have b : k.toNat < s.identifiers.size := by
        have := hs.1
        have := hj.1
        simp only [Int.ofNat_eq_natCast] at h2
        omega
      simp only []
      rw [LotC.idx_setIdx _ _ _ _ h1 (by omega) b]
      split
      · next q => subst q; exact e
      · exact e
    · exact Or.inr ⟨_, rfl, hs⟩
  unfold json_read.remove_inverse_of
  dsimp only
  split
  · next nm _ => exact loop { i with name := nm } ⟨rfl, fun _ _ => rfl⟩
  · exact loop i ⟨rfl, fun _ _ => rfl⟩

end ProjModel.N8Bound
