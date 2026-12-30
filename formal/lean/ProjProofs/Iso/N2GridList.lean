import ProjProofs.LemmasC
import ProjProofs.Iso.M8Grids
import ProjModel.Gen.iso19111.select.s08
import ProjModel.Gen.iso19111.model.s09
import ProjModel.Gen.iso19111.suggest.s17

/-! # `iso19111::select`: the grids that an operation needs, and the CRS that stands for a source -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.select

open LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.factory

variable {α : Type} [Num α]

/-- The name that the registry gives to a grid in PROJ, or its own name when it gives none. -/
def proj_name (db : DatabaseContext α) (o : String) : String :=
  match db.proj_grid_alternative o with
  | .ok (some (p, _)) => p
  | _ => o

private theorem distinct (l : Array GridDescription) (h : l.toList.Pairwise fun a b => a.short_name ≠ b.short_name) :
    (l.map GridDescription.short_name).toList.Nodup := by
  rw [Array.toList_map]
  exact List.pairwise_map.mpr h

/-- **The grids an operation needs**: each one described is a file of the operation, and none is described twice. -/
theorem n2_grids_needed_with (o : CoordinateOperation α) (db : DatabaseContext α) (k : GridAvailabilityUse) (e : String)
    (l : Array GridDescription) (h : o.grids_needed_with db k e = .ok l) :
    (∀ g ∈ l, g.short_name ∈ collect_file_parameters o #[]) ∧ (l.map GridDescription.short_name).toList.Nodup := by
  unfold CoordinateOperation.grids_needed_with at h
  have k := M8Grids.m8_grid_descriptions db _ _ _ _ h
  exact ⟨k.1, distinct l k.2⟩

/-- **The grids that count in the sort**: each one described is a file of the operation, under its PROJ name when PROJ names are asked for and
the registry has one; none is described twice. -/
theorem n2_sort_grids (o : CoordinateOperation α) (db : DatabaseContext α) (k : GridAvailabilityUse) (n : AlternativeGridNames) :
    (∀ g ∈ sort_grids o db k n, ∃ f ∈ collect_file_parameters o #[],
        g.short_name = if n = .Proj then proj_name db f else f) ∧
      ((sort_grids o db k n).map GridDescription.short_name).toList.Nodup := by
  have out : ∀ ns : Array String, (∀ g ∈ (grid_descriptions db ns k "").toOption.getD default, g.short_name ∈ ns) ∧
      (((grid_descriptions db ns k "").toOption.getD default).map GridDescription.short_name).toList.Nodup := by
    intro ns
    cases h : grid_descriptions db ns k "" with
    | error x => exact ⟨fun g hg => absurd hg (Array.not_mem_empty g), distinct #[] List.Pairwise.nil⟩
    | ok l =>
      have k := M8Grids.m8_grid_descriptions db _ _ _ _ h
      exact ⟨k.1, distinct l k.2⟩
  unfold sort_grids
  dsimp -zeta only [Id.run, pure, bind]
  extract_lets -underBinder e0 L L' J L2
  split
  · rename_i hn
    have key : L2.size = L.size ∧ ∀ i : ℤ, 0 ≤ i → i < L.size → Rs.idx L2 i = proj_name db (Rs.idx L i) := by
      let I : ℤ → Array String → Prop := fun k a => a.size = L.size ∧ ∀ i : ℤ, 0 ≤ i → i < L.size →
        Rs.idx a i = if i < k then proj_name db (Rs.idx L i) else Rs.idx L i
      have fin : I (Int.ofNat L.size) L2 := by
        refine range_inv 0 (Int.ofNat L.size) (Int.natCast_nonneg _) L _ I (I (Int.ofNat L.size)) ⟨rfl, fun i h0 _ => ?_⟩ (fun _ h => h) ?_
        · rw [ite_eq_right (by omega)]
        · rintro k a k0 k1 ⟨h1, h2⟩
          have k1 : k < (L.size : ℤ) := k1
          have hk : Rs.idx a k = Rs.idx L k := by rw [h2 k k0 k1, ite_eq_right (by omega)]
          have next : ∀ b : Array String, b.size = L.size → (∀ i : ℤ, 0 ≤ i → i < L.size →
              Rs.idx b i = if i = k then proj_name db (Rs.idx L k) else Rs.idx a i) → I (k + 1) b := by
            refine fun b hb g => ⟨hb, fun i i0 i1 => ?_⟩
            rw [g i i0 i1]
            by_cases q : i = k
            · subst q; rw [ite_eq_left rfl, ite_eq_left (by omega)]
            · rw [ite_eq_right q, h2 i i0 i1]
              by_cases z : i < k
              · rw [ite_eq_left z, ite_eq_left (by omega)]
              · rw [ite_eq_right z, ite_eq_right (by omega)]
          dsimp only
          split
          · rename_i p x e
            refine Or.inr ⟨_, rfl, next _ (by simp [h1]) fun i i0 i1 => ?_⟩
            rw [idx_setIdx _ _ _ _ k0 i0 (by omega)]
            have : proj_name db (Rs.idx L k) = p := by rw [← hk]; unfold proj_name; rw [e]
            by_cases q : i = k
            · rw [ite_eq_left q, ite_eq_left q.symm, this]
            · rw [ite_eq_right q, ite_eq_right (Ne.symm q)]
          · rename_i e
            refine Or.inr ⟨_, rfl, next _ h1 fun i i0 i1 => ?_⟩
            by_cases q : i = k
            · subst q
              rw [ite_eq_left rfl, hk]
              rw [hk] at e
              unfold proj_name
              split
              · rename_i p x e'
                exact absurd e' (e p x)
              · rfl
            · rw [ite_eq_right q]
      exact ⟨fin.1, fun i i0 i1 => (fin.2 i i0 i1).trans (ite_eq_left i1)⟩
    refine ⟨fun g hg => ?_, (out L2).2⟩
    obtain ⟨i, hi, e⟩ := Array.mem_iff_getElem.mp ((out L2).1 g hg)
    have hi' : i < L.size := by rw [← key.1]; exact hi
    refine ⟨L[i], Array.getElem_mem _, ?_⟩
    rw [← e]
    have k := key.2 i (by omega) (by exact_mod_cast hi')
    rw [idx_eq _ _ (by simpa using hi), idx_eq _ _ (by simpa using hi')] at k
    exact k
  · rename_i hn
    refine ⟨fun g hg => ⟨g.short_name, (out L).1 g hg, rfl⟩, (out L).2⟩

end ProjModel.Gen.iso19111.select

namespace ProjModel.Gen.iso19111.suggest

open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- **What stands for a source CRS**: the order of its axes exactly when it has a geographic CRS; else the operation from a geocentric CRS to
longitude and latitude, or the one from its base CRS to itself. -/
theorem n2_source_kind (s : Crs α) (k : SourceKind α) (h : source_kind s = .ok (some k)) :
    (∃ g o, factory.geographic_of s = some g ∧ axis_order g = .ok o ∧ k = .Geographic o) ∨
    factory.geographic_of s = none ∧ ∃ db, factory.DatabaseContext.create (α := α) = .ok db ∧
      ((∃ c o, s = .Geodetic (.Geocentric c) ∧ select.geocentric_to_lon_lat s db = .ok o ∧ k = .Geocentric o) ∨
        ∃ b o, select.reference_base s = some b ∧ select.geodetic_to_crs b s db = .ok (some o) ∧ k = .Projected o) := by
  unfold source_kind at h
  split at h
  · rename_i g hg
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases h
    exact Or.inl ⟨g, o, hg, ho, rfl⟩
  · rename_i hg
    have hg : factory.geographic_of s = none := Option.eq_none_iff_forall_ne_some.mpr hg
    obtain ⟨db, hdb, h⟩ := bind_eq_ok h
    refine Or.inr ⟨hg, db, hdb, ?_⟩
    dsimp only at h
    split at h
    · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp (Except.ok.inj h)
      refine Or.inl ⟨_, o, rfl, ?_, rfl⟩
      revert ho
      cases select.geocentric_to_lon_lat _ db with
      | ok v => intro e; cases e; rfl
      | error v => intro e; cases e
    · split at h
      · rename_i b hb
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp (Except.ok.inj h)
        refine Or.inr ⟨b, o, hb, ?_, rfl⟩
        revert ho
        cases select.geodetic_to_crs b s db with
        | ok v => intro e; exact congrArg _ e
        | error v => intro e; cases e
      · cases h

end ProjModel.Gen.iso19111.suggest
