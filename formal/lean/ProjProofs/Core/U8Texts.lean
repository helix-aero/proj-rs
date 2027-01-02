import ProjProofs.LemmasC
import ProjModel.Gen.proj.s01
import ProjModel.Gen.network.s00

/-! # Texts that tell one failure from another -/

set_option maxRecDepth 20000

namespace ProjModel.U8Texts

open ProjModel LotC

variable {α : Type} [Num α]

private theorem u8_after (a s t : String) (h : a ++ s = a ++ t) : s = t := by
  have h := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at h
  exact String.toList_inj.mp (List.append_cancel_left h)

private theorem u8_first (a b s t : String) (h : a ++ s = b ++ t) (ha : a.toList ≠ []) (hb : b.toList ≠ []) : a.toList.head? = b.toList.head? := by
  have h := congrArg (fun s => s.toList.head?) h
  simp only [String.toList_append] at h
  rwa [List.head?_append_of_ne_nil _ ha, List.head?_append_of_ne_nil _ hb] at h

/-- The text of an error of creation says which one it is: two errors have the same text exactly when they are the same error, of the same kind with
the same message, or the zero byte at the same place. No error of this kind fails to be written. -/
theorem u8_create_error (e d : Gen.proj.ProjCreateError) (before : String) :
    (∃ text, e.fmt (α := α) before = .ok (before ++ text)) ∧ (e.fmt (α := α) before = d.fmt (α := α) before ↔ e = d) := by
  have nul : ∀ n : Gen.outside.NulError, Gen.proj.ProjCreateError.fmt (α := α) (.ArgumentNulError n) before =
      .ok (before ++ ("A nul byte was found in the PROJ string definition or CRS argument: " ++
        ("" ++ ("nul byte found in provided data at position: " ++ toString n.at')))) := fun _ => rfl
  have call : ∀ m, Gen.proj.ProjCreateError.fmt (α := α) (.ProjError m) before = .ok (before ++ ("The underlying PROJ call failed: " ++ m)) := fun _ => rfl
  have data : Gen.proj.ProjCreateError.fmt (α := α) .MetadataObjectCreation before = .ok (before ++
      ("Pipeline objects cannot be used to produce a MetadataObject. Try assigning the epoch to one of the input projections" ++ "")) := by
    rw [String.append_empty]; rfl
  refine ⟨?_, ⟨fun h => ?_, fun h => h ▸ rfl⟩⟩
  · cases e with
    | ArgumentNulError n => exact ⟨_, nul n⟩
    | ProjError m => exact ⟨_, call m⟩
    | MetadataObjectCreation => exact ⟨_, data⟩
  · cases e <;> cases d
    all_goals
      simp only [nul, call, data, Except.ok.injEq] at h
      try replace h := u8_after _ _ _ h
    · replace h := u8_after _ _ _ (u8_after _ _ _ (u8_after _ _ _ h))
      rename_i a b
      obtain ⟨x⟩ := a
      obtain ⟨y⟩ := b
      have : x = y := Int.repr_inj.1 h
      rw [this]
    · exact absurd (u8_first _ _ _ _ h (by decide) (by decide)) (by decide)
    · exact absurd (u8_first _ _ _ _ h (by decide) (by decide)) (by decide)
    · exact absurd (u8_first _ _ _ _ h (by decide) (by decide)) (by decide)
    · rw [u8_after _ _ _ h]
    · exact absurd (u8_first _ _ _ _ h (by decide) (by decide)) (by decide)
    · exact absurd (u8_first _ _ _ _ h (by decide) (by decide)) (by decide)
    · exact absurd (u8_first _ _ _ _ h (by decide) (by decide)) (by decide)
    · rfl

end ProjModel.U8Texts
