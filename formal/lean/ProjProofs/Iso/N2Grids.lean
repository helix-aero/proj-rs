import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s08

/-! # The grids of a transformation: their names in PROJ, and whether the registry knows them -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.model

open LotC

variable {α : Type} [Num α]

/-- The file names a parameter lists, one between two commas. -/
def files (p : Parameter α) : List String :=
  match p.value with
  | .Filename text => (Rs.split text (Rs.pChar ',')).toList
  | _ => []

/-- What makes a grid known: a package, an address with an open licence, or the file at hand. -/
def GridKnown (db : factory.DatabaseContext α) (name : String) : Prop :=
  ∃ d, factory.DatabaseContext.grid_lookup db name .KnownAvailable = .ok d ∧
    ((!d.info.package_name.isEmpty || (!d.info.url.isEmpty && d.info.open_license)) || d.info.available) = true

/-- **`grids_known` says yes exactly when the transformation names a grid file and the registry knows every one it names**, a failure of
the registry aside. -/
theorem n2_grids_known (t : Transformation α) (db : factory.DatabaseContext α) (b : Bool) (h : t.grids_known db = .ok b) :
    b = true ↔ (t.parameters.toList.flatMap files ≠ [] ∧ ∀ n ∈ t.parameters.toList.flatMap files, GridKnown db n) := by
  unfold Transformation.grids_known at h
  obtain ⟨names, hn, h⟩ := bind_eq_ok h
  have e : names.toList = t.parameters.toList.flatMap files := by
    rw [← Array.forIn_toList] at hn
    refine list_inv_e t.parameters.toList #[] names _ (fun i s => s.toList = (t.parameters.toList.take i).flatMap files)
      (fun s => s.toList = t.parameters.toList.flatMap files) rfl (fun s hs => by rwa [List.take_length] at hs) ?_ hn
    intro i hi s x hs hx
    have grow : (t.parameters.toList.take (i + 1)).flatMap files = s.toList ++ files t.parameters.toList[i] := by
      rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, hs]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    generalize t.parameters.toList[i] = p at hx grow
    unfold files Parameter.value' at *
    cases v : p.value with
    | Filename text =>
      simp only [v] at hx grow
      cases hx
      exact (Array.toList_append ..).trans grow.symm
    | _ =>
      simp only [v] at hx grow
      cases hx
      exact (grow.trans (List.append_nil _)).symm
  by_cases n : names.isEmpty = true
  · have h : (if names.isEmpty = true then pure false else _) = Except.ok b := h
    rw [ite_eq_left n] at h
    cases h
    have : names = #[] := by simpa using n
    rw [← e, this]
    simp
  · have h : (if names.isEmpty = true then pure false else _) = Except.ok b := h
    rw [ite_eq_right n] at h
    obtain ⟨k, hk, h⟩ := bind_eq_ok h
    cases h
    rw [← Array.forIn_toList] at hk
    rw [← e]
    have ne : names.toList ≠ [] := by simpa using n
    refine Iff.trans ?_ (and_iff_right ne).symm
    refine list_inv_e names.toList true b _ (fun i s => s = true ↔ ∀ n ∈ names.toList.take i, GridKnown db n)
      (fun s => s = true ↔ ∀ n ∈ names.toList, GridKnown db n) (by simp) (fun s hs => by rwa [List.take_length] at hs) ?_ hk
    intro i hi s x hs hx
    obtain ⟨d, hd, hx⟩ := bind_eq_ok hx
    cases hx
    have g : GridKnown db names.toList[i] ↔
        ((!d.info.package_name.isEmpty || (!d.info.url.isEmpty && d.info.open_license)) || d.info.available) = true := by
      constructor
      · rintro ⟨d', h1, h2⟩
        rw [hd] at h1; cases h1; exact h2
      · exact fun h => ⟨d, hd, h⟩
    dsimp only
    rw [Bool.and_eq_true, hs, ← g, List.take_succ_eq_append_getElem hi]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩ n (hn | rfl)
      · exact h1 n hn
      · exact h2
    · exact fun h => ⟨fun n hn => h n (Or.inl hn), h _ (Or.inr rfl)⟩

/-- What a parameter keeps when its grid takes its name in PROJ: all but the file name, which is unchanged or is the one the registry
gives for it. -/
def Renamed (db : factory.DatabaseContext α) (p q : Parameter α) : Prop :=
  q = p ∨ ∃ n m, p.value = .Filename n ∧ factory.DatabaseContext.proj_grid_name db n = .ok (some m) ∧ q = { p with value := .Filename m }

/-- **`with_proj_grid_names` changes the file names and nothing else**: same transformation, same parameters in the same order. -/
theorem n2_with_proj_grid_names (t u : Transformation α) (db : factory.DatabaseContext α) (h : t.with_proj_grid_names db = .ok u) :
    ∃ l, u = { t with parameters := l } ∧ l.size = t.parameters.size ∧
      ∀ i (h1 : i < l.size) (h2 : i < t.parameters.size), Renamed db t.parameters[i] l[i] := by
  unfold Transformation.with_proj_grid_names at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases h
  let P : ℤ → Transformation α → Prop := fun k x => ∃ l, x = { t with parameters := l } ∧ l.size = t.parameters.size ∧
      ∀ i (h1 : i < l.size) (h2 : i < t.parameters.size), ((i : ℤ) < k → Renamed db t.parameters[i] l[i]) ∧
        (k ≤ (i : ℤ) → l[i] = t.parameters[i])
  refine range_inv_e 0 (Int.ofNat t.parameters.size) (Int.natCast_nonneg _) t u _ P (fun u => ∃ l, u = { t with parameters := l } ∧ l.size = t.parameters.size ∧
      ∀ i (h1 : i < l.size) (h2 : i < t.parameters.size), Renamed db t.parameters[i] l[i]) ?_ ?_ ?_ hv
  · exact ⟨t.parameters, by cases t; rfl, rfl, fun i h1 h2 => ⟨fun h => by omega, fun _ => rfl⟩⟩
  · rintro x ⟨l, e, z, h⟩
    exact ⟨l, e, z, fun i h1 h2 => (h i h1 h2).1 (by simpa using h2)⟩
  · rintro k x y k0 k1 ⟨l, rfl, z, h⟩ hy
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le k0
    have n1 : n < t.parameters.size := by simpa using k1
    have n2 : n < l.size := by omega
    have same : l[n] = t.parameters[n] := (h n n2 n1).2 (le_refl _)
    have at' : Rs.idx l (n : ℤ) = l[n] := by rw [idx_eq _ _ (by simpa using n2)]; simp
    have keep : P ((n : ℤ) + 1) { t with parameters := l } := by
      refine ⟨l, rfl, z, fun i h1 h2 => ⟨fun hi => ?_, fun hi => (h i h1 h2).2 (by omega)⟩⟩
      by_cases q : i = n
      · subst q; exact Or.inl same
      · exact (h i h1 h2).1 (by omega)
    dsimp only at hy
    rw [at'] at hy
    cases w : l[n].value with
    | Filename name =>
      rw [w] at hy
      obtain ⟨o, ho, hy⟩ := bind_eq_ok hy
      cases o with
      | none => cases hy; exact keep
      | some m =>
        cases hy
        refine ⟨Rs.setIdx l n { l[n] with value := .Filename m }, rfl, by simpa [Rs.setIdx] using z, fun i h1 h2 => ?_⟩
        have i1 : i < l.size := by omega
        have g : (Rs.setIdx l n { l[n] with value := .Filename m })[i] = if n = i then { l[n] with value := .Filename m } else l[i] := by
          simp [Rs.setIdx, Array.getElem_setIfInBounds, i1]
        rw [g]
        by_cases q : n = i
        · subst q
          rw [ite_eq_left rfl]
          exact ⟨fun _ => Or.inr ⟨name, m, by rw [← same]; exact w, ho, by rw [same]⟩, fun hi => by omega⟩
        · rw [ite_eq_right q]
          exact ⟨fun hi => (h i i1 h2).1 (by omega), fun hi => (h i i1 h2).2 (by omega)⟩
    | _ => rw [w] at hy; cases hy; exact keep

end ProjModel.Gen.iso19111.model
