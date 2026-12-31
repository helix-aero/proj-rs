import Mathlib.Tactic
import ProjModel.Gen.projections.models.json

namespace ProjModel.Gen.projections.models.json

variable {α : Type} [Num α]

/-- The first byte of a letter in UTF-8 gives the number of its bytes. -/
theorem z1_sequence_len (c : Char) (b : UInt8) (l : List UInt8) (h : String.utf8EncodeChar c = b :: l) :
    sequence_len (α := α) (b.toNat : ℤ) = (b :: l).length := by
  have top : c.val.toNat < 1114112 := by
    rcases c.valid with h | ⟨_, h⟩
    · exact lt_trans h (by norm_num)
    · exact h
  unfold String.utf8EncodeChar at h
  unfold sequence_len
  dsimp only at h ⊢
  split_ifs at h with h1 h2 h3 <;>
    (obtain ⟨rfl, rfl⟩ := List.cons.inj h
     simp only [UInt8.toNat_ofNat', List.length_cons, List.length_nil]
     generalize c.val.toNat = v at *
     repeat' split_ifs
     all_goals first | rfl | omega)

end ProjModel.Gen.projections.models.json
