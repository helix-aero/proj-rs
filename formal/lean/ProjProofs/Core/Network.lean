import ProjProofs.LemmasC
import ProjModel.Gen.network_cache.s00
import ProjModel.Gen.network_cache.s01
import ProjModel.Gen.network_chunks.s00

/-! # `network_chunks` and `network_cache`: the chunks in memory -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.network_chunks

open LotC

/-- `trim` keeps the memory of the chunks under `CACHE_MAX_BYTES`, and touches nothing under it. -/
theorem ChunkCache.trim_spec (c : ChunkCache) :
    (ChunkCache.trim (α := ℝ) c).bytes ≤ CACHE_MAX_BYTES (α := ℝ) ∧ (c.bytes ≤ CACHE_MAX_BYTES (α := ℝ) → ChunkCache.trim (α := ℝ) c = c) ∧
      (ChunkCache.trim (α := ℝ) c).properties = c.properties := by
  unfold ChunkCache.trim
  simp only [id_run, id_pure]
  split_ifs with h
  · exact ⟨by simp [CACHE_MAX_BYTES], fun g => by omega, rfl⟩
  · exact ⟨by omega, fun _ => rfl, rfl⟩

theorem mapGet_del (m : Array (String × (Array (Int × Array Int)))) (k k' : String) :
    Rs.mapGet (Rs.mapDel m k) k' = if k' = k then none else Rs.mapGet m k' := by
  obtain ⟨l⟩ := m
  unfold Rs.mapGet Rs.mapDel
  simp only [List.filter_toArray', List.size_toArray, List.find?_toArray]
  induction l with
  | nil => simp
  | cons e l ih =>
    by_cases h1 : e.1 = k <;> by_cases h2 : e.1 = k' <;> by_cases h3 : k' = k <;> simp_all [List.filter_cons, List.find?_cons]

/-- A file that changed on the server is forgotten whole, and no other file is. -/
theorem ChunkCache.forget_spec (c : ChunkCache) (url other : String) (index : ℤ) :
    ChunkCache.get (α := ℝ) (ChunkCache.forget_chunks (α := ℝ) c url) url index = none ∧
      (other ≠ url → ChunkCache.get (α := ℝ) (ChunkCache.forget_chunks (α := ℝ) c url) other index = ChunkCache.get (α := ℝ) c other index) := by
  have e : (ChunkCache.forget_chunks (α := ℝ) c url).chunks = Rs.mapDel c.chunks url := by
    unfold ChunkCache.forget_chunks
    simp only [id_run, id_pure]
    split <;> rfl
  unfold ChunkCache.get
  rw [e, mapGet_del, mapGet_del]
  refine ⟨by simp, fun h => by rw [if_neg h]⟩

end ProjModel.Gen.network_chunks

namespace ProjModel.Gen.network_cache

/-- A copy on disk never expires with a null or negative time to live; else it does from its age on, and stays so. -/
theorem expired_spec (p : FileProperties) (ttl now : ℤ) (h0 : -(2 ^ 63) ≤ p.last_checked + ttl) (h1 : p.last_checked + ttl ≤ 2 ^ 63 - 1) :
    expired (α := ℝ) p ttl now = true ↔ 0 < ttl ∧ ttl < now - p.last_checked := by
  have e : Rs.imax (-(2 ^ 63)) (Rs.imin (2 ^ 63 - 1) (p.last_checked + ttl)) = p.last_checked + ttl := by
    unfold Rs.imax Rs.imin; rw [min_eq_right h1, max_eq_right h0]
  simp only [expired, e, Bool.and_eq_true, decide_eq_true_eq]
  omega

end ProjModel.Gen.network_cache
