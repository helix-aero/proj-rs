import ProjProofs.LemmasC
import ProjProofs.Core.TxNames
import ProjModel.Gen.dms
import ProjModel.Gen.proj.s04
import ProjModel.Gen.proj.s05

/-! # `dms`, `names`, `ProjBuilder`: formats, scopes and refusals

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Formats

open LotC

variable {α : Type} [Num α]

/-- A format of angles never asks for more than 8 decimals: more is refused by `new`, and changes nothing in `set`; the default has 3. -/
theorem q4_dms_format (f : Gen.dms.DmsFormat) (d : Int) (w : Gen.dms.DmsWidth) (hf : f.decimals' (α := α) ≤ 8) :
    ((∃ g, Gen.dms.DmsFormat.new (α := α) d w = some g) ↔ d ≤ 8) ∧
      (∀ g, Gen.dms.DmsFormat.new (α := α) d w = some g → g.decimals' (α := α) = d ∧ g.width' (α := α) = w) ∧
      (f.set (α := α) d w).decimals' (α := α) ≤ 8 ∧ (8 < d → f.set (α := α) d w = f) ∧ (d ≤ 8 → f.set (α := α) d w = ⟨d, w⟩) ∧
      (Gen.dms.DmsFormat.default' (α := α)).decimals' (α := α) ≤ 8 := by
  unfold Gen.dms.DmsFormat.set Gen.dms.DmsFormat.new Gen.dms.DmsFormat.decimals' at *
  by_cases h : d < 9
  · simp only [h, decide_true, ite_true, id_run, id_pure]
    refine ⟨⟨fun _ => by omega, fun _ => ⟨_, rfl⟩⟩, fun g hg => by cases hg; exact ⟨rfl, rfl⟩, by omega, fun q => by omega, fun _ => trivial, (show (3 : Int) ≤ 8 by decide)⟩
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, id_run, id_pure]
    refine ⟨⟨fun ⟨_, q⟩ => (nomatch q), fun q => by omega⟩, fun g hg => (nomatch hg), hf, fun _ => trivial, fun q => by omega, (show (3 : Int) ≤ 8 by decide)⟩

/-- A name made without a name space is its own full name; made in the name space of another name, it is written after that name and its separator, as many
times as there are name spaces. -/
theorem q4_names (n p a b sep sep' : String) :
    (Gen.names.LocalName.new (α := α) n none).to_fully_qualified_name (α := α) = Gen.names.LocalName.new (α := α) n none ∧
      ((Gen.names.LocalName.new (α := α) a (some (Gen.names.NameSpace.new (α := α) (Gen.names.LocalName.new (α := α) p none) sep))).to_fully_qualified_name (α := α)).name = p ++ sep ++ a ∧
      ((Gen.names.LocalName.new (α := α) b (some (Gen.names.NameSpace.new (α := α) (Gen.names.LocalName.new (α := α) a (some (Gen.names.NameSpace.new (α := α)
        (Gen.names.LocalName.new (α := α) p none) sep))) sep'))).to_fully_qualified_name (α := α)).name = p ++ sep ++ a ++ sep' ++ b := by
  refine ⟨TxNames.once_global _ _ rfl, ?_, ?_⟩
  · exact TxNames.tx_full_name_joins (α := α) (Gen.names.LocalName.new (α := α) p none) rfl [(sep, a)] (by show 1 < 1000000; omega)
  · exact TxNames.tx_full_name_joins (α := α) (Gen.names.LocalName.new (α := α) p none) rfl [(sep, a), (sep', b)] (by show 2 < 1000000; omega)

/-- Asking whether a file must be downloaded fails only when the network is off, and always then. -/
theorem q4_is_download_needed (b : Gen.proj.ProjBuilder α) (name : String) (ttl : Gen.proj.TtlSetting) :
    (b.net.enabled = false → b.is_download_needed name ttl = .error .Network) ∧
      (∀ e, b.is_download_needed name ttl = .error e → e = .Network ∧ b.net.enabled = false) := by
  constructor
  · intro h
    unfold Gen.proj.ProjBuilder.is_download_needed Gen.network_download.is_download_needed
    rw [h]; rfl
  · intro e h
    unfold Gen.proj.ProjBuilder.is_download_needed Gen.network_download.is_download_needed at h
    cases hn : b.net.enabled with
    | false => rw [hn] at h; cases h; exact ⟨rfl, rfl⟩
    | true =>
      exfalso
      simp only [hn, not_true_eq_false, ite_false] at h
      repeat' split at h
      all_goals cases h

/-- Making the directory of the user fails in one way only: the path. -/
theorem q4_create_user_directory (b : Gen.proj.ProjBuilder α) (e : Gen.proj.ProjError) (h : b.create_user_directory = .error e) : e = .Path := by
  unfold Gen.proj.ProjBuilder.create_user_directory at h
  dsimp only at h
  cases hc : Gen.network.create_directory_all (α := α) b.net (Gen.network.GridContext.cache_directory (α := α) b.net) with
  | error _ => rw [hc] at h; cases h; rfl
  | ok _ => rw [hc] at h; cases h

end ProjModel.Q4Formats
