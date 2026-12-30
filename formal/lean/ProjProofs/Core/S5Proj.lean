import ProjProofs.Core.M6NetContext
import ProjModel.Gen.proj.s05
import ProjModel.Gen.network_download.s03
import ProjModel.Gen.root
import ProjModel.Gen.grid_info.s01

/-! # The public objects of `proj`, the grid records, the file put in place of another -/

namespace ProjModel.S5Proj

open ProjModel Gen.proj

variable {α : Type} [Num α]

/-- An area given as west, south, east, north keeps each side under its own name, though it is stored as north, south, east, west. -/
theorem s5_area_new (w s e n : α) :
    (Area.new w s e n).west = w ∧ (Area.new w s e n).south = s ∧ (Area.new w s e n).east = e ∧ (Area.new w s e n).north = n
      ∧ ∀ a : Area α, Area.new a.west a.south a.east a.north = a := ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- The one rounding to 24 bits of `as f32`, and nothing else. -/
theorem s5_narrow (v : α) : narrow_f32 v = Num.toF32 v := rfl

/-- A transform gives back the `over` flag, the address and the state of the network it holds; the address is never an error, and changing one of the
three leaves the two others. -/
theorem s5_proj_settings (p : Proj α) (o : ForceOver) (e : String) (n : Bool) :
    ({ p with «over» := o } : Proj α).force_over = o ∧ ({ p with «over» := o } : Proj α).get_url_endpoint = p.get_url_endpoint
      ∧ ({ p with «over» := o } : Proj α).network_enabled = p.network_enabled
      ∧ ({ p with net := { p.net with endpoint := e, enabled := n } } : Proj α).get_url_endpoint = .ok e
      ∧ ({ p with net := { p.net with endpoint := e, enabled := n } } : Proj α).network_enabled = n
      ∧ ({ p with net := { p.net with endpoint := e, enabled := n } } : Proj α).force_over = p.force_over := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A new builder, the default one too, has no search path, no directory of its own, no callback, no certificates, and is not hermetic; it always has an
address to download from, and `PROJ_NETWORK`, when it is set and not empty, says alone whether its network is on. -/
theorem s5_builder_new :
    ProjBuilder.default' (α := α) = ProjBuilder.new ∧ (ProjBuilder.new (α := α)).net.search_paths = #[] ∧ (ProjBuilder.new (α := α)).net.cache_dir = none
      ∧ (ProjBuilder.new (α := α)).net.hermetic = false ∧ (ProjBuilder.new (α := α)).net.callbacks.isNone ∧ (ProjBuilder.new (α := α)).net.ca_bundle = none
      ∧ (ProjBuilder.new (α := α)).net.endpoint ≠ ""
      ∧ ∀ v, Gen.network.nonempty_env (α := α) "PROJ_NETWORK" = some v → (ProjBuilder.new (α := α)).net.enabled = Gen.network.truthy (α := α) v := by
  have h := M6NetContext.m6_load_keeps (α := α) #[] none
  dsimp only at h
  refine ⟨rfl, h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, M6NetContext.m6_load_endpoint (α := α) #[] none, M6NetContext.m6_load_network (α := α) #[] none⟩
  show (Gen.network.GridContext.load_with (α := α) #[] none).callbacks.isNone = true
  rw [h.2.2.2.1]; rfl

/-- What `within` gives is what the body gives, whatever the builder: the model does not keep the context that the thread has during the body. -/
theorem s5_builder_within {T : Type} [Inhabited T] (b : ProjBuilder α) (body : Unit → T) : b.within body = body () := rfl

/-- A zero in a text and a text that is not UTF-8 become two different errors, each with its cause. -/
theorem s5_error_from (n n' : Gen.outside.NulError) (u u' : Gen.outside.Utf8Error) :
    ProjError.from_NulError (α := α) n = .Creation n ∧ ProjError.from_Utf8Error (α := α) u = .Utf8Error u
      ∧ (ProjError.from_NulError (α := α) n = ProjError.from_NulError (α := α) n' ↔ n = n')
      ∧ (ProjError.from_Utf8Error (α := α) u = ProjError.from_Utf8Error (α := α) u' ↔ u = u')
      ∧ ProjError.from_NulError (α := α) n ≠ ProjError.from_Utf8Error (α := α) u :=
  ⟨rfl, rfl, ⟨ProjError.Creation.inj, fun h => h ▸ rfl⟩, ⟨ProjError.Utf8Error.inj, fun h => h ▸ rfl⟩, fun h => by cases h⟩

/-- The connection to the embedded database is never an error in the model, whose database is always there. -/
theorem s5_embedded_proj_db : Gen.root.embedded_proj_db (α := α) = .ok Gen.outside.embedded := rfl

/-- The answer is that of the rename, whatever the removal before it answers, with an application's file functions or without. What the removal does to
the files is outside of the model. -/
theorem s5_put_in_place (ctx : Gen.network.GridContext α) (temporary target : String) :
    Gen.network_download.put_in_place ctx temporary target = Gen.network.rename_file ctx temporary target := by
  unfold Gen.network_download.put_in_place
  split <;> rfl

/-! ## The grid records -/

/-- The records behind the lock are those of the cache, and the ticket is the number of invalidations seen: a ticket taken before another invalidation is
not the one of after. -/
theorem s5_cache_reads (c : Gen.grid_info.GridInfoCache) (n : Int) :
    c.lock (α := α) = c.entries ∧ c.ticket (α := α) = ⟨c.invalidations⟩
      ∧ (({ c with invalidations := n } : Gen.grid_info.GridInfoCache).ticket (α := α) = c.ticket (α := α) ↔ n = c.invalidations) :=
  ⟨rfl, rfl, ⟨Gen.grid_info.LookupTicket.mk.inj, fun h => h ▸ rfl⟩⟩

/-- The model keeps the two flags of a thread at their first value: neither is up, and `with_network_off` and `with_records_untouched` give what their
body gives. -/
theorem s5_thread_flags {T : Type} [Inhabited T] (body : Unit → T) :
    Gen.grid_info.network_suspended (α := α) = false ∧ Gen.grid_info.records_untouched (α := α) = false
      ∧ Gen.grid_info.with_network_off (α := α) body = body () ∧ Gen.grid_info.with_records_untouched (α := α) body = body () := ⟨rfl, rfl, rfl, rfl⟩

end ProjModel.S5Proj
