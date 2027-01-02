import ProjProofs.LemmasC
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.datadir.s01
import ProjModel.Gen.api.transformer
import ProjModel.Gen.engine.s03

/-! # `engine`, `datadir`, `api::transformer`: whole numbers, errors, the search path in one text, the builder

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6EngineText

open LotC

variable {α : Type} [Num α]

/-- A key that is not there has no whole number, and this is no error; a text with anything but digits in it (a sign, a
dot, a space) is refused. -/
theorem m6_integer (p : Gen.engine.Params) (key : String) :
    (Gen.engine.Params.text (α := α) p key = none → Gen.engine.Params.integer (α := α) p key = .ok none) ∧
    (∀ t, Gen.engine.Params.text (α := α) p key = some t → ((Rs.bytes t).all fun b => Rs.isDigit b) = false →
      Gen.engine.Params.integer (α := α) p key = .error (.IllegalValue (Gen.engine.leak_key (α := α) key))) := by
  constructor
  · intro h; unfold Gen.engine.Params.integer; rw [h]; rfl
  · intro t h hd; unfold Gen.engine.Params.integer; rw [h]; simp only [hd]; rfl

/-- Each failure of a point has its own sentence, put after what the text already held. -/
theorem m6_transform_error (e e' : Gen.engine.TransformError) :
    (∃ s, s ≠ "" ∧ ∀ f, Gen.engine.TransformError.fmt (α := α) e f = .ok (f ++ s)) ∧
      (Gen.engine.TransformError.fmt (α := α) e "" = Gen.engine.TransformError.fmt (α := α) e' "" → e = e') := by
  constructor
  · cases e <;> exact ⟨_, by decide, fun f => rfl⟩
  · intro h
    have h := Except.ok.inj h
    revert h
    cases e <;> cases e' <;> first | (intro; rfl) | (intro h; exact absurd h (by decide))

/-- The keys and the pairs told of a definition are of the same visible words, in the same order. -/
theorem m6_keys_entries (p : Gen.engine.Params) :
    Gen.engine.Params.keys (α := α) p = (Gen.engine.Params.entries (α := α) p).map Prod.fst ∧
      Gen.engine.Params.pairs (α := α) p = Gen.engine.Params.entries (α := α) p := by
  refine ⟨?_, rfl⟩
  unfold Gen.engine.Params.keys Gen.engine.Params.entries
  simp [Function.comp_def]

/-- With search paths set by the caller, the text of the search path is made of them alone, the empty ones left out. -/
theorem m6_searchpath (l : Gen.datadir.Lookup) (h : l.search_paths.isEmpty = false) :
    Gen.datadir.Lookup.searchpath (α := α) l = Rs.join (l.search_paths.filter fun e => !e.isEmpty) ":" := by
  unfold Gen.datadir.Lookup.searchpath
  simp only [id_run, id_pure, h]
  simp [Gen.datadir.LIST_SEPARATOR]

/-- The area and the rule of the best operation given to a builder are kept, and the order they are given in does not matter. -/
theorem m6_builder_settings (b : Gen.api.transformer.TransformerBuilder α) (a : Gen.api.crs.BBox α) (o : Gen.api.transformer.OnlyBest) :
    (b.area_of_interest a).area = some a ∧ (b.only_best' o).only_best = o ∧ (b.only_best' o).area = b.area ∧
      (b.area_of_interest a).only_best' o = (b.only_best' o).area_of_interest a :=
  ⟨rfl, rfl, rfl, rfl⟩

end ProjModel.M6EngineText
