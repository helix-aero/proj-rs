import ProjProofs.LemmasC
import ProjModel.Gen.coord
import ProjModel.Gen.log_channel
import ProjModel.Gen.tmerc.s02
import ProjModel.Gen.crs.s01
import ProjModel.Gen.network_chunks.s02
import ProjModel.Gen.simd.s02
import ProjModel.Gen.tmerc.s03

/-! # Small answers: a finite point, a pair of texts, the message channel, the vector lanes, the chunks in memory -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.S7Small

open LotC

variable {α : Type} [Num α]

/-- A geographic point is finite exactly when its longitude and its latitude are, in the order they are written or in the other. -/
theorem s7_geographic_finite (lon lat : α) :
    (Gen.coord.Geographic.is_finite (α := α) ⟨lon, lat⟩ = true ↔ Num.isFinite lon = true ∧ Num.isFinite lat = true) ∧
      Gen.coord.Geographic.is_finite (α := α) ⟨lon, lat⟩ = Gen.coord.Geographic.is_finite (α := α) ⟨lat, lon⟩ := by
  unfold Gen.coord.Geographic.is_finite
  exact ⟨by rw [Bool.and_eq_true], Bool.and_comm _ _⟩

/-- A sink is known by its owner and its function. On a thread where nothing set the channel there is no sink, and the sink that a replacement gives back is that one. A call made with
the channel silent answers what the call answers without a sink, and the sink of before comes back after it. -/
theorem s7_log_channel (owner other : Int) (write write' : Int → String → Unit) (sink : Option Gen.log_channel.LogSink) {T : Type} [Inhabited T]
    (body : Unit → T) (quiet : Option Gen.log_channel.LogSink → T) :
    (Gen.log_channel.LogSink.new (α := α) owner write).owner' (α := α) = owner ∧
      (Gen.log_channel.LogSink.new (α := α) owner write = Gen.log_channel.LogSink.new (α := α) other write' ↔ owner = other ∧ write = write') ∧
      Gen.log_channel.log_sink (α := α) = none ∧ Gen.log_channel.replace_log_sink (α := α) sink = Gen.log_channel.log_sink (α := α) ∧
      Gen.log_channel.muted (α := α) body = body () ∧ Gen.log_channel.muted_written (α := α) quiet = (quiet none, Gen.log_channel.log_sink (α := α)) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  unfold Gen.log_channel.LogSink.new
  exact ⟨fun h => by injection h with a b; exact ⟨a, b⟩, fun h => by rw [h.1, h.2]⟩

/-- The processor has vector lanes exactly when its path has another name than `scalar`. Without lanes `tmerc` takes its portable batch, with them it fills each row with the point kernel. -/
theorem s7_has_lanes (t : Gen.tmerc.Tmerc α) (lon lat east north : Array α) :
    (Gen.simd.has_lanes (α := α) = false ↔ Gen.simd.batch_path (α := α) = "scalar") ∧
      (Gen.simd.batch_path (α := α) = "scalar" →
        t.forward_batch (α := α) lon lat east north = t.forward_batch_portable (α := α) lon lat east north) ∧
      (Gen.simd.batch_path (α := α) ≠ "scalar" →
        t.forward_batch (α := α) lon lat east north = Id.run (forIn (Rs.rangeI 0 (Int.ofNat lon.size)) (east, north) fun k s =>
          let q := Gen.tmerc.batch.Forward.point (α := α) (Gen.tmerc.batch.Forward.mk t) (Rs.idx lon k) (Rs.idx lat k)
          pure (ForInStep.yield (Rs.setIdx s.1 k q.1, Rs.setIdx s.2 k q.2)))) := by
  have key : Gen.simd.has_lanes (α := α) = false ↔ Gen.simd.batch_path (α := α) = "scalar" := by
    unfold Gen.simd.has_lanes
    simp
  refine ⟨key, fun h => ?_, fun h => ?_⟩
  · unfold Gen.tmerc.Tmerc.forward_batch
    rw [key.2 h]
    rfl
  · have : Gen.simd.has_lanes (α := α) = true := by
      cases e : Gen.simd.has_lanes (α := α)
      · exact absurd (key.1 e) h
      · rfl
    unfold Gen.tmerc.Tmerc.forward_batch
    rw [this]
    rfl

/-- The chunks a remote file works with are those of its callbacks, so two files opened with the same callbacks share them; as long as the version there is the one of the file, or none
is there, a chunk asked for is the one in this memory and the file does not change. -/
theorem s7_remote_cache (file other : Gen.network_chunks.RemoteFile α) (index : Int) :
    file.cache (α := α) = file.callbacks.chunks ∧
      (file.callbacks = other.callbacks → file.cache (α := α) = other.cache (α := α)) ∧
      ((∀ known, Rs.mapGet (file.cache (α := α)).properties file.url = some known → file.version = some known) →
        file.cached (α := α) index = .ok ((file.cache (α := α)).get (α := α) file.url index, file)) := by
  refine ⟨rfl, fun h => by unfold Gen.network_chunks.RemoteFile.cache; rw [h], fun h => ?_⟩
  change ∀ known, Rs.mapGet file.callbacks.chunks.properties file.url = some known → _ at h
  unfold Gen.network_chunks.RemoteFile.cached Gen.network_chunks.RemoteFile.cache
  simp only [Except.toOption, Option.getD_some]
  cases e : Rs.mapGet file.callbacks.chunks.properties file.url with
  | none => simp only [Option.map_id']; rfl
  | some known => simp only [h known e, ne_eq, not_true_eq_false, ite_false, Option.map_id']; rfl

end ProjModel.S7Small
