import ProjProofs.Reals
import ProjModel.Gen.info.s12

/-! # `info`: what is said of a grid and of an init file -/

namespace ProjModel.N5Info

open ProjModel Gen.info

variable {α : Type} [Num α]

/-- The value of a parameter is the one written after `key=` in a word of the section, with or without a `+` before it. -/
theorem n5_parameter (section' key v : String) (h : parameter (α := α) section' key = some v) :
    ∃ item ∈ Rs.words section', Rs.splitOnce ((Rs.stripPrefix item (Rs.pChar '+')).getD item) (Rs.pChar '=') = some (key, v) := by
  unfold parameter at h
  rw [Array.findSome?_eq_some_iff] at h
  obtain ⟨a, item, b, e, h, -⟩ := h
  refine ⟨item, by rw [e]; simp, ?_⟩
  cases k : Rs.splitOnce ((Rs.stripPrefix item (Rs.pChar '+')).getD item) (Rs.pChar '=') with
  | none => simp [k, bind, Option.bind] at h
  | some p =>
    obtain ⟨n, w⟩ := p
    simp only [k, bind, Option.bind, decide_eq_true_eq] at h
    split at h
    · next q => cases h; rw [← q]
    · cases h

/-- An init file is described under the name asked for, with the path it was found at, whether or not it has metadata. -/
theorem n5_file_init_info (name path : String) :
    (file_init_info (α := α) name path).name = name ∧ (file_init_info (α := α) name path).filename = some path := by
  unfold file_init_info
  simp only [Id.run, pure]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- What is said of an init file is under the name asked for. -/
theorem n5_init_info (name : String) (i : InitInfo) (h : init_info (α := α) name = some i) : i.name = name := by
  unfold init_info at h
  simp only [Id.run, pure] at h
  repeat' split at h
  all_goals cases h
  all_goals first
    | exact (n5_file_init_info (α := α) _ _).1
    | rfl

/-- A name longer than 64 bytes names no init file. -/
theorem n5_init_info_long (name : String) (h : 64 < Rs.slen name) : init_info (α := α) name = none := by
  unfold init_info
  simp only [Id.run, pure, Int.not_le.2 h, ite_false]
  split
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

/-- A grid file is described by its first grid (the main one), under the name asked for; one without a grid is not described. -/
theorem n5_describe_grid (name format : String) (grids : Array (Gen.projections.gridshift.public'.Grid α)) :
    ((describe_grid name format grids).isSome = true ↔ grids.size ≠ 0) ∧
    ∀ i, describe_grid name format grids = some i → i.gridname = name ∧ i.format = format ∧
      ∃ g, Rs.getO grids 0 = some g ∧ i.n_lon = g.width ∧ i.n_lat = g.height ∧
        i.lower_left.lon = g.extent.west ∧ i.lower_left.lat = g.extent.south ∧
        i.upper_right.lon = g.extent.east ∧ i.upper_right.lat = g.extent.north := by
  unfold describe_grid
  by_cases z : grids.size = 0
  · simp [Rs.getO, z, bind, Option.bind]
  · have h1 : 0 < grids.size := by omega
    have e : Rs.getO grids 0 = some grids[0] := by simp [Rs.getO, h1]
    rw [e]
    refine ⟨by simp [bind, Option.bind, z], ?_⟩
    intro i h
    cases h
    exact ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A grid, vertical or horizontal, is described under the name asked for. -/
theorem n5_grid_info (name : String) (i : GridFileInfo α) (h : grid_info name = some i) : i.gridname = name := by
  unfold grid_info at h
  simp only [bind, Option.bind] at h
  repeat' split at h
  all_goals try cases h
  all_goals exact ((n5_describe_grid _ _ _).2 _ (by assumption)).1

end ProjModel.N5Info
