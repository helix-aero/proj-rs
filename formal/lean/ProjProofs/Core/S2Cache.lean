import ProjProofs.Core.N3Info
import ProjModel.Gen.network_cache.s01

/-! # `network_cache` and `proj_info`: the clock, the changes made whole, the parameters of a text -/

set_option linter.unusedSectionVars false

namespace ProjModel.S2Cache

open ProjModel LotC

variable {α : Type} [Num α]

/-- The time in seconds is always one of 64 bits, and it is the one of the clock for every date the 64 bits can hold. -/
theorem s2_unix_now :
    -(2 ^ 63) ≤ Gen.network_cache.unix_now (α := α) ∧ Gen.network_cache.unix_now (α := α) < 2 ^ 63 ∧
      (-(2 ^ 63) ≤ Gen.outside.unix_seconds (α := α) → Gen.outside.unix_seconds (α := α) < 2 ^ 63 →
        Gen.network_cache.unix_now (α := α) = Gen.outside.unix_seconds (α := α)) := by
  unfold Gen.network_cache.unix_now Rs.wrapI
  generalize Gen.outside.unix_seconds (α := α) = s
  simp only [show (64 : ℕ) - 1 = 63 from rfl]
  norm_num
  split <;> omega

/-- The two writes of the cache are each made whole: the only thing done is to give the one change, a chunk of this file at this place or the
properties of this file, to what undoes it if a part of it fails. -/
theorem s2_insert_whole (c : Gen.network_cache.DiskChunkCache α) (url : String) (index : ℤ) (data : Array ℤ) (most : Option ℤ)
    (props : Gen.network_cache.FileProperties) :
    c.insert_chunk url index data most = c.whole (fun _ => c.store_chunk url index data most) ∧
      c.insert_properties url props = c.whole (fun _ => c.replace_properties url props) := ⟨rfl, rfl⟩

/-- The parameters of a text start with its words, in their order, without their `+` and without `type=crs`; they always tell the shape of the
Earth or say `no_defs`. A text without a datum is never refused, and only `ellps=GRS80` may be added to it, when it has neither. -/
theorem s2_raw_parameters (text : String) :
    (∀ t, Gen.proj_info.raw_parameters (α := α) text = .ok t → ∃ more, t = Rs.join (Gen.proj_info.bare_tokens (α := α) text ++ more) " " ∧
      (Gen.proj_info.has_no_defs (α := α) (Gen.proj_info.bare_tokens (α := α) text ++ more) = true ∨
        Gen.proj_info.has_shape (α := α) (Gen.proj_info.bare_tokens (α := α) text ++ more) = true)) ∧
    (∀ x ∈ Gen.proj_info.bare_tokens (α := α) text, x ≠ "type=crs" ∧ ∃ w ∈ Rs.words text, x = (Rs.stripPrefix w (Rs.pChar '+')).getD w) ∧
    ((∀ x ∈ Gen.proj_info.bare_tokens (α := α) text, Rs.stripPrefix x (Rs.pStr "datum=") = none) →
      Gen.proj_info.raw_parameters (α := α) text = .ok (Rs.join
        (if Gen.proj_info.has_no_defs (α := α) (Gen.proj_info.bare_tokens (α := α) text) = true ∨
            Gen.proj_info.has_shape (α := α) (Gen.proj_info.bare_tokens (α := α) text) = true
          then Gen.proj_info.bare_tokens (α := α) text else (Gen.proj_info.bare_tokens (α := α) text).push "ellps=GRS80") " ")) := by
  refine ⟨fun t h => N3Info.n3_raw_tokens _ t h, fun x h => ?_, fun h => ?_⟩
  · unfold Gen.proj_info.bare_tokens at h
    obtain ⟨h1, h2⟩ := Array.mem_filter.1 h
    obtain ⟨w, hw, e⟩ := Array.mem_map.1 h1
    exact ⟨of_decide_eq_true h2, w, hw, e.symm⟩
  · unfold Gen.proj_info.raw_parameters
    generalize Gen.proj_info.bare_tokens (α := α) text = items at h ⊢
    have d : Gen.proj_info.apply_datum (α := α) items = .ok items := by
      unfold Gen.proj_info.apply_datum
      dsimp only
      rw [Array.findSome?_eq_none_iff.2 h]
      rfl
    unfold Gen.proj_info.raw_tokens
    dsimp only
    rw [d, except_bind_ok]
    by_cases a : Gen.proj_info.has_no_defs (α := α) items = true <;> by_cases b : Gen.proj_info.has_shape (α := α) items = true <;>
      simp [a, b, except_pure]

end ProjModel.S2Cache
