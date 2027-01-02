# TLA+ models

Models of the parts of proj-rs that keep state between calls or share it between threads or
processes, checked with TLC. `./check.sh` runs everything (under 3 minutes, two TLC at a time);
`./check.sh ChunkCache` runs one model. It needs java and tla2tools 1.7.4, in
`~/.cache/helix-tla/tla2tools-1.7.4.jar` or `$TLA_JAR`.

A model proves its protocol within its bounds, not the Rust. It says what the code must keep; the
functions it depends on are listed below.

## How a model is checked

- `<Name>.cfg` has one boolean constant per protection, all `TRUE`: every property must hold.
- `<Name>.pannes`: protections the code has. `CONSTANT | property | what is removed`. Each one is set
  to `FALSE` alone, and TLC must violate exactly that property.
- `<Name>.defects`: protections the code does **not** have, as constants `Fix_*`.
  `CONSTANT | property | where | what happens`. Checked in the same way: the violation is the defect.
- `code as it is`: every `Fix_*` at `FALSE`. The properties that no `.defects` line names must hold.
- A protection that nothing breaks, or a property that nothing violates, is an error.

When a defect is fixed in the Rust, rename its constant without `Fix_` and move its line to `.pannes`.

## Models

| Model | Rust | Properties | Bounds |
|---|---|---|---|
| `ChunkCache` | `network_chunks.rs`: `read_at`, `first_chunk`, `is_cut`, `fetch`, `observe`, `read_whole`; `gridshift/mod.rs`: `read_grid` | no bytes of another version unless `changed` is set; cached chunks are of the version of the properties; a file read whole has one version | 2 files on 1 url, 3 chunks, 3 versions |
| `DiskCache` | `network_cache.rs`: `DiskChunkCache`; `network_chunks.rs`: `load_from_disk`, `store_on_disk`, `properties_to_disk` | LRU list well formed; one row per (url, offset); size bound; invalidated rows last; rows of the version of the properties; no foreign chunk read | 2 processes, 3 keys on 2 urls, 2 rows, 2 versions, 1 crash |
| `TileCache` | `gridshift/tiles.rs`: `Samples::get`, `passes`, `LazyIfd::load`, `Resident::admit` | a point whose tiles can be read is answered, with all of them; eviction order without duplicate or lost tile; budget | 2 threads, 3 tiles, budget 2, 3 passes |
| `Reload` | `gridshift/mod.rs`: `GridSets`, `with_reloads`; `tiles.rs`: `passes_watch`, `load` | an answer uses one version; a change does not make a point fail; every point ends (liveness) | 2 threads, 2 tiles, 2 versions back and forth, 2 reloads |
| `SearchCache` | `iso19111/search_cache.rs`; `factory.rs`: `query`, `lock`, `lock_for_write`, `write_batch`, `SearchScope` | a query sees the writes that returned before it; an idle cache is empty | 2 readers, 2 queries each, 1 writer, 2 writes |
| `ConnLocks` | `projdb.rs`: `with_db`, `Session`, `take_spare`, `give_back`, `shared_read_only`; `factory.rs`: `lock`, `lock_for_write`, `flush_statements` | no deadlock; a connection serves one read at a time; spares only in a session | 2 threads, 2 contexts, 3 nested reads |
| `Download` | `network_download.rs`: `is_download_needed`, `download`, `write_download`, `put_in_place`; `network_cache.rs`: `forget_download`, `set_download_properties`; `projsync.rs`: `is_download_needed`, `download` | installed file whole, of one version, never lost; a current record describes the file | 2 processes, 2 pieces, 2 versions, 1 crash |
| `GridRecords` | `grid_info.rs`; `factory.rs`: `grid_lookup`; `network_download.rs`: `download`; `bin/support/serve.rs`: `download_grid` | a lookup after a download finds the grid | 2 threads, 2 lookups each, 1 download |
| `Alternatives` | `iso19111/alternatives.rs`: `transform`, `save_state`, `restore_state`; `proj_iso.rs`: `has_inverse` | one warning per transformer; one answer per point, whatever came before; no point refused that a candidate serves | 2 threads, 2 points each, 1 probe, 4 candidates |
| `GpuFailure` | `gpu/device.rs`: `Link::failed`, `session`, `send`, `receive`, `Drop for Session`; `gpu/array.rs`: `convert_array_gpu_in` | points come from the session's own dispatch; a slot has one user; no pooled slot in flight | 2 threads, 2 sessions each, 3 slots |
| `ServeCache` | `bin/support/serve.rs`: `State::transformer`, `download_grid` | a request after a download uses its grid | 2 threads, 2 requests each, 2 downloads |

A change in a function of the second column makes the model stale until it is read again: check that
each action still has its lock, its order and its test. `sources.tsv` holds the second column with a
print of the code that was read, and `sources.py --check`, in the CI, refuses a function that has
changed since. Once the model is read again, corrected and passed by TLC, `sources.py --read MODEL`
notes the new code. It proves that the code is the one noted, not that somebody read it: say in the
pull request what you compared. A function called by these and not listed is not watched.

`ConnLocks` also states a rule of the code: the body of a `with_db` never uses a `DatabaseContext`.
The connection of a thread is behind a `Mutex` that is not re-entrant, and `HELD` protects `with_db`
only. All the bodies of today are plain SQL.

`SearchCache` shows that the `clear` of `lock_for_write`, before the write, is not needed for its
properties: the one after the write and the generation are enough.

## Not modelled

| Code | Reason |
|---|---|
| `Deferred::resolve` (`gridshift/mod.rs`) | `OnceLock` keeps the first grid loaded; with `once`, a failure noted while another thread loads the grid only fails the points that run before `loaded` is set |
| request doubling, `MAX_CHUNKS`, handles (`network_chunks.rs`) | state of one `RemoteFile`, behind its `Mutex`: sequential arithmetic, for tests |
| `projdb_pages.rs`, `projdb_exe.rs` | read-only data, `OnceLock` only |
| `network_builtin.rs` | a table under one `Mutex`, unique ids; a handle belongs to one `RemoteFile` |
| `defmodel_grids.rs`, `public.rs` | `OnceLock` wrappers over `TileCache`; the grids of `public.rs` never look at `has_changed`, so there is no protocol to check |
| `PipelineStack` (`engine.rs`), `log_channel.rs`, `datadir.rs` | one lock held for the whole operation, thread-local, or `OnceLock` |
| `LocalFile` (`grid_file.rs`) | a file on disk is not watched, as in PROJ |
| GPU buffer mapping (`remap`, `map_async`) | the contract of wgpu, one slot owned by one session |
| C API (`capi/`) | a `PJ` and its context belong to one thread |
