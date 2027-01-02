import ProjModel.Gen.projections.gridshift.public'.s06
import ProjModel.Gen.projections.gridshift.tiles.s05
import ProjProofs.LemmasC

/-! # The samples of a grid read by chunk: what is held, what is closed, and the texts of a grid -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ProjModel.T7Tiles

open ProjModel Gen.projections.gridshift

variable {α : Type} [Num α]

private theorem t7_checked (lo hi x v : ℤ) : Rs.checkedI lo hi x = some v ↔ x = v ∧ lo ≤ x ∧ x ≤ hi := by
  unfold Rs.checkedI
  split
  · next h => simp [h]
  · next h => simp; intro _ h1; by_contra h2; exact h ⟨h1, by omega⟩

/-- A sample of an image held in memory: for a real pixel and a real image, the value at the place of the sample, and none exactly when that place is past the end; the reader that
multiplies with care and the one the rest of the model uses give the same. An image that is not read is infinite everywhere. -/
theorem t7_samples_flat (values : Array α) (x y sample width spp : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ sample) (hw : 0 ≤ width) (hp : 1 ≤ spp)
    (hv : (values.size : ℤ) ≤ 2 ^ 64) :
    (tiles.Samples.Flat values).get_written x y sample width spp = values[((y * width + x) * spp + sample).toNat]? ∧
      (tiles.Samples.Flat values).get_written x y sample width spp = (tiles.Samples.Flat values).get x y sample width spp ∧
      ((tiles.Samples.Flat values).get_written x y sample width spp = none ↔ (values.size : ℤ) ≤ (y * width + x) * spp + sample) ∧
      (tiles.Samples.Undecoded (α := α)).get_written x y sample width spp = some Num.infinity ∧
      (tiles.Samples.Undecoded (α := α)).get x y sample width spp = some Num.infinity := by
  have a1 : 0 ≤ y * width := mul_nonneg hy hw
  have a2 : y * width + x ≤ (y * width + x) * spp := le_mul_of_one_le_right (by omega) hp
  have key : (tiles.Samples.Flat values).get_written x y sample width spp = values[((y * width + x) * spp + sample).toNat]? := by
    unfold tiles.Samples.get_written
    by_cases big : (y * width + x) * spp + sample ≤ 2 ^ 64 - 1
    · have c1 : Rs.checkedI 0 (2 ^ 64 - 1) (y * width) = some (y * width) := (t7_checked ..).2 ⟨rfl, a1, by omega⟩
      have c2 : Rs.checkedI 0 (2 ^ 64 - 1) (y * width + x) = some (y * width + x) := (t7_checked ..).2 ⟨rfl, by omega, by omega⟩
      have c3 : Rs.checkedI 0 (2 ^ 64 - 1) ((y * width + x) * spp) = some ((y * width + x) * spp) := (t7_checked ..).2 ⟨rfl, by omega, by omega⟩
      have c4 : Rs.checkedI 0 (2 ^ 64 - 1) ((y * width + x) * spp + sample) = some ((y * width + x) * spp + sample) :=
        (t7_checked ..).2 ⟨rfl, by omega, big⟩
      simp only [c1, c2, c3, c4, Option.bind_eq_bind, Option.bind_some]
      rfl
    · have none' : values[((y * width + x) * spp + sample).toNat]? = none := Array.getElem?_eq_none (by omega)
      rw [none']
      dsimp only
      simp only [Option.bind_eq_bind, Option.bind_eq_none_iff]
      intro a h1 b h2 c h3 d h4
      rw [t7_checked] at h1 h2 h3 h4
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      obtain ⟨rfl, -⟩ := h3
      exact absurd h4.2.2 big
  refine ⟨key, ?_, ?_, rfl, rfl⟩
  · rw [key]; rfl
  · rw [key, Array.getElem?_eq_none_iff]; omega

/-- A sample of an image read by chunk is given exactly when the chunk that holds it is in memory and long enough: it is the value at its place in that chunk. A chunk that is not held
gives none. When what is held is what a read of the file gives, a sample given is the one the model reads, and the two readers agree on every sample of a chunk held. -/
theorem t7_samples_lazy (lazy : tiles.LazyIfd α) (x y sample width spp : ℤ) :
    (∀ v, (tiles.Samples.Lazy lazy).get_written x y sample width spp = some v ↔ ∃ (chunk inside : ℤ) (held : Array α),
        tiles.Geometry.locate (α := α) lazy.geo x y sample = some (chunk, inside) ∧ lazy.tiles[chunk.toNat]? = some (some held) ∧ held[inside.toNat]? = some v) ∧
      ∀ (chunk inside : ℤ) (held : Array α), tiles.Geometry.locate (α := α) lazy.geo x y sample = some (chunk, inside) →
        lazy.tiles[chunk.toNat]? = some (some held) → lazy.load chunk = .ok held →
        (tiles.Samples.Lazy lazy).get_written x y sample width spp = (tiles.Samples.Lazy lazy).get x y sample width spp := by
  have key : (tiles.Samples.Lazy lazy).get_written x y sample width spp =
      (tiles.Geometry.locate (α := α) lazy.geo x y sample).bind fun p => (lazy.tiles[p.1.toNat]?).bind fun t => t.bind fun held => held[p.2.toNat]? := by
    unfold tiles.Samples.get_written
    dsimp only
    cases tiles.Geometry.locate (α := α) lazy.geo x y sample with
    | none => rfl
    | some p =>
      obtain ⟨chunk, inside⟩ := p
      show ((lazy.tiles[chunk.toNat]?).bind _) = (lazy.tiles[chunk.toNat]?).bind _
      cases lazy.tiles[chunk.toNat]? with
      | none => rfl
      | some t => cases t <;> rfl
  constructor
  · intro v
    rw [key]
    simp only [Option.bind_eq_some_iff, Prod.exists]
    constructor
    · rintro ⟨c, i, h1, t, h2, held, h3, h4⟩
      exact ⟨c, i, held, h1, by rw [h2, h3], h4⟩
    · rintro ⟨c, i, held, h1, h2, h4⟩
      exact ⟨c, i, h1, some held, h2, held, rfl, h4⟩
  · intro chunk inside held h1 h2 h3
    rw [key]
    unfold tiles.Samples.get
    dsimp only
    rw [h1]
    simp only [Option.bind_eq_bind, Option.bind_some, h2, h3, Except.toOption]
    rfl

/-- On a thread where no point is under way: noting a chunk that is missing and keeping one that was read each make a list of that one entry, nothing is found among the chunks kept, and
entering a point puts aside two empty lists and leaves two empty lists to the point; the end of the point gives back the two lists that its guard holds, whatever they are. -/
theorem t7_point_lists (lazy : tiles.LazyIfd α) (chunk : ℤ) (values : Array α) (outer : tiles.Outer α) :
    tiles.note_missing lazy chunk = #[(lazy, chunk)] ∧ tiles.keep lazy chunk values = #[(lazy, chunk, values)] ∧ tiles.kept lazy chunk = none ∧
      tiles.Outer.enter (α := α) = (⟨#[], #[]⟩, ⟨#[], #[]⟩) ∧ outer.drop = (outer.f0, outer.f1) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  unfold tiles.kept tiles.KEPT
  simp
  rfl

private theorem t7_range16 : Rs.rangeI 0 16 = ((0 : ℤ) :: (Rs.rangeI 1 16).toList).toArray := by
  rw [LotC.rangeI_cons 0 16 (by norm_num)]
  simp

/-- A point under which no chunk is found missing is run once: its answer, or its error, comes out as it is, and no file is reported as changed. Both are the functions that the rest of the
model uses. -/
theorem t7_with_tiles {T : Type} [Inhabited T] (body : Unit → Except Gen.engine.TransformError T) :
    tiles.with_tiles_written (α := α) body = body () ∧ tiles.with_tiles_written (α := α) body = tiles.with_tiles (α := α) body ∧
      tiles.with_tiles_watch_written (α := α) body = (body (), false) ∧ tiles.with_tiles_watch_written (α := α) body = tiles.with_tiles_watch (α := α) body := by
  have h1 : tiles.with_tiles_written (α := α) body = body () := by
    unfold tiles.with_tiles_written tiles.passes tiles.MAX_PASSES tiles.take_missing
    rw [t7_range16]
    rw [List.forIn_toArray, List.forIn_cons]
    cases h : body () <;> rfl
  have h2 : tiles.with_tiles_watch_written (α := α) body = (body (), false) := by
    unfold tiles.with_tiles_watch_written tiles.passes_watch tiles.MAX_PASSES tiles.take_missing
    rw [t7_range16, List.forIn_toArray, List.forIn_cons]
    rfl
  exact ⟨h1, h1, h2, h2⟩

/-- Closing the file of an image drops its handle and keeps the rest of a local file; a remote one also forgets how much it read ahead. -/
theorem t7_release (lazy : tiles.LazyIfd α) :
    (∀ f, lazy.file = .Local f → lazy.release = .Local { f with handle := none }) ∧
      (∀ f, lazy.file = .Remote f → lazy.release = .Remote { f with handle := none, blocks := 1, last_downloaded := none }) := by
  have h : lazy.release = lazy.file.release := rfl
  rw [h]
  constructor
  · intro f e; rw [e]; rfl
  · intro f e
    rw [e]
    unfold Gen.grid_file.GridFile.release Gen.network_chunks.RemoteFile.release
    dsimp only
    cases f.handle <;> rfl

/-- The files that a grid set closes are those of its images read by chunk, one for each, in the order of the grids; an image in memory has none. -/
theorem t7_release_files (set : GridSet α) :
    set.release_files.toList = set.nodes.toList.filterMap fun node => match node.samples with
      | .Lazy lazy => some lazy.release
      | _ => none := by
  have : ∀ (l : List (Node α)) (out : Array (Gen.grid_file.GridFile α)),
      (Id.run (forIn l out fun node out => match node.samples with
        | tiles.Samples.Lazy lazy => (pure (ForInStep.yield (out.push lazy.release)) : Id _)
        | _ => pure (ForInStep.yield out))).toList = out.toList ++ l.filterMap fun node => match node.samples with
          | .Lazy lazy => some lazy.release
          | _ => none := by
    intro l
    induction l with
    | nil => intro out; simp
    | cons node l ih =>
      intro out
      rw [List.forIn_cons, List.filterMap_cons]
      cases h : node.samples with
      | Lazy lazy => exact (ih _).trans (by simp)
      | Flat v => exact ih out
      | Undecoded => exact ih out
  have := this set.nodes.toList #[]
  rw [Array.forIn_toList] at this
  rw [List.nil_append] at this
  rw [← this]
  unfold GridSet.release_files
  dsimp only
  rw [bind_pure]
  rfl

/-- The work done while files stay open runs with the flag set and its answer is given as it is; the flag is then put back at what it was, not set. -/
theorem t7_keep_open {T : Type} [Inhabited T] (body : Bool → T) :
    with_files_kept_open_written (α := α) body = (body true, false) ∧
      (with_files_kept_open_written (α := α) body).1 = with_files_kept_open (α := α) (fun _ => body true) := ⟨rfl, rfl⟩

/-- The texts of a grid set and of a grid for a programmer, added to what is written before; they never fail. The null grid is 3 by 3. -/
theorem t7_debug (o : public'.Opened α) (g : public'.Grid α) (before : String) :
    o.fmt before = .ok (before ++ "GridSet { name: " ++ Rs.quoted o.name ++ ", format: " ++ Rs.quoted o.format ++ " }") ∧
      g.fmt before = .ok (before ++ "Grid { width: " ++ toString g.width ++ ", height: " ++ toString g.height ++ ", null: " ++ toString g.node.isNone ++ " }") ∧
      (g.node = none → g.fmt before = .ok (before ++ "Grid { width: 3, height: 3, null: true }")) := by
  have h : g.fmt before = .ok (before ++ "Grid { width: " ++ toString g.width ++ ", height: " ++ toString g.height ++ ", null: " ++ toString g.node.isNone ++ " }") := by
    show Except.ok _ = Except.ok _
    simp only [String.append_assoc]
    rfl
  refine ⟨?_, h, fun e => ?_⟩
  · show Except.ok _ = Except.ok _
    simp only [String.append_assoc]
  · rw [h]
    have w : g.width = 3 := by unfold public'.Grid.width public'.Grid.node'; rw [e]; rfl
    have h : g.height = 3 := by unfold public'.Grid.height public'.Grid.node'; rw [e]; rfl
    rw [w, h, e]
    simp only [String.append_assoc]
    rfl

end ProjModel.T7Tiles
