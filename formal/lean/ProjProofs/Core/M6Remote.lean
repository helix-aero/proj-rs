import ProjProofs.LemmasC
import ProjModel.Gen.network_chunks.s02
import ProjModel.Gen.network_chunks.s05

/-! # `network_chunks`: a remote file seen again

Over any `Num`: no real number is involved. The replies of the server are not in the model: a statement here holds for
every reply. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6Remote

open Gen.network_chunks LotC

variable {α : Type} [Num α]

/-- The size told by a reply. -/
def told (f : RemoteFile α) (h : Gen.network.NetworkHandle) : Option Int :=
  ((Gen.network.Callbacks.imp' (α := α) f.callbacks).header h "Content-Range").bind (Gen.network.content_range_total (α := α))

/-- What a reply says of the version. -/
def seen (f : RemoteFile α) (h : Gen.network.NetworkHandle) (n : Int) : Validators :=
  { size := n, last_modified := ((Gen.network.Callbacks.imp' (α := α) f.callbacks).header h "Last-Modified").getD default,
    etag := ((Gen.network.Callbacks.imp' (α := α) f.callbacks).header h "ETag").getD default }

/-- A reply that does not tell the size changes nothing; one that does gives the file its size and its version, and the
file is said to have changed exactly when it had another version before, or was already said to have. -/
theorem m6_observe (f : RemoteFile α) (h : Gen.network.NetworkHandle) :
    (told f h = none → RemoteFile.observe f h = f) ∧
    (∀ n, told f h = some n → (RemoteFile.observe f h).total = some n ∧ (RemoteFile.observe f h).version = some (seen f h n) ∧
      ((RemoteFile.observe f h).changed = true ↔ f.changed = true ∨ (f.version.isSome = true ∧ f.version ≠ some (seen f h n)))) := by
  constructor
  · intro ht
    unfold told at ht
    unfold RemoteFile.observe
    simp only [ht, id_run, id_pure]
  · intro n ht
    unfold told at ht
    unfold RemoteFile.observe
    simp only [ht, id_run, id_pure, ite_true, ite_self]
    by_cases c : f.version = some (seen f h n)
    · have c' := c
      unfold seen at c'
      rw [ite_eq_left c']
      exact ⟨rfl, rfl, by simp [c]⟩
    · have c' := c
      unfold seen at c'
      rw [ite_eq_right c']
      by_cases d : f.version.isSome = true
      · rw [ite_eq_left d]
        exact ⟨rfl, rfl, fun _ => .inr ⟨d, c⟩, fun _ => rfl⟩
      · rw [ite_eq_right d]
        exact ⟨rfl, rfl, fun k => .inl k, fun k => k.elim id (fun k => absurd k.1 d)⟩

/-- A file read as a whole is never empty, has exactly the size that was told, and is no longer than allowed. -/
theorem m6_read_whole_once (f g : RemoteFile α) (m : Int) (b : Array Int) (h : RemoteFile.read_whole_once f m = (some b, g)) :
    b ≠ #[] ∧ ∃ n, n ≤ m ∧ len_u64 (α := α) b = n ∧ 0 ≤ n := by
  unfold RemoteFile.read_whole_once at h
  simp only [id_run, id_pure] at h
  have fin : ∀ (d : Array Int) (n q : Int) (k : RemoteFile α), ((some d, k) : Option (Array Int) × RemoteFile α) = (some b, g) →
      ((!d.isEmpty) && (decide (len_u64 (α := α) d = n))) = true → ¬ n > m →
      (if 0 ≤ n ∧ n ≤ (2 ^ 64 - 1) then Except.ok n else Except.error ()).toOption = some q →
      b ≠ #[] ∧ ∃ n, n ≤ m ∧ len_u64 (α := α) b = n ∧ 0 ≤ n := by
    intro d n q k h c hm hr
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at c
    refine ⟨by rintro rfl; exact absurd c.1 (by decide), n, not_lt.1 hm, c.2, ?_⟩
    by_contra hn
    rw [ite_eq_right (fun h => hn h.1)] at hr
    cases hr
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (apply fin
       exact h
       assumption
       assumption
       assumption)

/-- What a file tells of itself: its size, whether it has changed, its address. -/
theorem m6_accessors (f : RemoteFile α) : RemoteFile.size f = f.total ∧ RemoteFile.has_changed f = f.changed ∧ RemoteFile.url' f = f.url :=
  ⟨rfl, rfl, rfl⟩

/-- A file whose version is already known when it is opened has the size of that version, and has not changed. -/
theorem m6_new (url : String) (c : Gen.network.Callbacks α) (v : Validators) (h : Rs.mapGet c.chunks.properties url = some v) :
    (RemoteFile.new url c).total = some v.size ∧ (RemoteFile.new url c).version = some v ∧ (RemoteFile.new url c).changed = false ∧
      (RemoteFile.new url c).url = url ∧ (RemoteFile.new url c).handle = none := by
  have e : RemoteFile.new url c = {
      url := url, callbacks := c, handle := none, total := some v.size, version := some v, changed := false,
      disk := Gen.network.GridContext.chunk_cache (α := α) (Gen.network.context (α := α)), short_replies := 0, blocks := 1, last_downloaded := none } := by
    unfold RemoteFile.new
    simp only [id_run, id_pure, Except.toOption, Option.getD_some, h, Option.map_some, Option.isNone_some, Bool.false_eq_true, ite_false]
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end ProjModel.M6Remote
