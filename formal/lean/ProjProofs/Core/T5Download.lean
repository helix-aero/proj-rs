import ProjProofs.LemmasC
import ProjModel.Gen.network_download.s03

/-! # A whole file downloaded: its pieces, its record, and when it is there -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.T5Download

open ProjModel LotC Gen.network_download Gen.outside

variable {α : Type} [Num α]

private theorem t5_bind {T U ε : Type} (x : Except ε T) (k : T → Except ε U) (r : U) : (x >>= k) = .ok r ↔ ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => simp [except_bind_error]
  | ok a => simp [except_bind_ok]

private theorem t5_okOr {T ε : Type} (x : Option T) (e : ε) (v : T) : Rs.okOr x e = .ok v ↔ x = some v := by
  cases x <;> simp [Rs.okOr]

private theorem t5_size (n : ℕ) (h : n < 2 ^ 64) :
    (if 0 ≤ (Int.ofNat n) ∧ (Int.ofNat n) ≤ (2 ^ 64 - 1) then Except.ok (Int.ofNat n) else Except.error () : Except Unit ℤ) = .ok (n : ℤ) := by
  have : (0 : ℤ) ≤ Int.ofNat n ∧ Int.ofNat n ≤ (2 ^ 64 - 1) := ⟨by simp, by simp; omega⟩
  rw [ite_eq_left this]; rfl

/-- A piece of under `2^64` bytes is written after the others, whole, and its size is the answer, when the file can be written; else nothing is
written and the failure is the one of a path. -/
theorem t5_write_piece (out : Sink) (bytes : Array ℤ) (h : bytes.size < 2 ^ 64) :
    write_piece (α := α) out bytes =
      if out.open' = true then .ok ((bytes.size : ℤ), { out with bytes := out.bytes ++ bytes }) else .error .Path := by
  unfold write_piece Sink.write_all
  dsimp only
  by_cases o : out.open' = true
  · rw [ite_eq_left o, ite_eq_right (not_not.2 o), t5_size _ h]
    rfl
  · rw [ite_eq_right o, ite_eq_left o]
    rfl

/-- The pieces after the first one: each was asked at the place where the ones before end, for the size of a piece or what is left, is exactly as long
as asked, and the caller agreed to go on after it. -/
def T5Pieces (total chunk : ℤ) (report : α → Bool) (read : ℤ → ℤ → Option (Array ℤ)) : ℤ → List (Array ℤ) → ℤ → Prop
  | start, [], stop => start = stop
  | start, p :: l, stop => start < total ∧ read start (min chunk (total - start)) = some p ∧ (p.size : ℤ) = min chunk (total - start) ∧
      report (fraction (α := α) (start + p.size) total) = true ∧ T5Pieces total chunk report read (start + p.size) l stop

private theorem t5_pieces_snoc (total chunk : ℤ) (report : α → Bool) (read : ℤ → ℤ → Option (Array ℤ)) (p : Array ℤ) :
    ∀ (l : List (Array ℤ)) (start stop : ℤ), T5Pieces total chunk report read start l stop → stop < total →
      read stop (min chunk (total - stop)) = some p → (p.size : ℤ) = min chunk (total - stop) →
      report (fraction (α := α) (stop + p.size) total) = true → T5Pieces total chunk report read start (l ++ [p]) (stop + p.size) := by
  intro l
  induction l with
  | nil => intro start stop h h1 h2 h3 h4; cases h; exact ⟨h1, h2, h3, h4, rfl⟩
  | cons a l ih => intro start stop h h1 h2 h3 h4; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih _ _ h.2.2.2.2 h1 h2 h3 h4⟩

private theorem t5_rounds (x c : ℤ) (hx : 0 < x) (hc : 0 < c) : ((x - min c x + c - 1) / c).toNat < ((x + c - 1) / c).toNat := by
  have pos : 1 ≤ (x + c - 1) / c := by rw [Int.le_ediv_iff_mul_le hc]; omega
  by_cases h : c ≤ x
  · rw [min_eq_left h]
    have : (x + c - 1) / c = (x - c + c - 1) / c + 1 := by
      rw [show x + c - 1 = (x - c + c - 1) + 1 * c by ring, Int.add_mul_ediv_right _ _ hc.ne']
    omega
  · rw [min_eq_right (by omega)]
    have : (x - x + c - 1) / c = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    omega

/-- A download that ends well, of a file of up to 999999 pieces: the file told a size and gave a first piece, and what is written is what was there,
the first piece, then the others one after the other, up to the last byte of the file, none missing and none twice. -/
theorem t5_copy_pieces (out r : Sink) (total chunk : ℤ) (first : Array ℤ) (report : α → Bool) (read : ℤ → ℤ → Option (Array ℤ))
    (pos : 0 < chunk) (many : total ≤ 999999 * chunk) (small : first.size < 2 ^ 64)
    (h : copy_pieces (α := α) out total first chunk report read = .ok r) :
    total ≠ 0 ∧ first ≠ #[] ∧ ∃ l stop, T5Pieces total chunk report read first.size l stop ∧ total ≤ stop ∧
      ((first.size : ℤ) ≤ total → stop = total) ∧ r = { out with bytes := out.bytes ++ first ++ (l.toArray).flatten } ∧ out.open' = true := by
  unfold copy_pieces at h
  dsimp only at h
  by_cases z : total = 0 ∨ first.isEmpty = true
  · rw [ite_eq_left z] at h; cases h
  rw [ite_eq_right z] at h
  rw [not_or] at z
  refine ⟨z.1, by simpa using z.2, ?_⟩
  rw [t5_write_piece out first small] at h
  by_cases o : out.open' = true
  swap
  · rw [ite_eq_right o] at h; cases h
  rw [ite_eq_left o] at h
  obtain ⟨w, hw, h'⟩ := (t5_bind _ _ _).1 h
  clear h
  cases hw
  obtain ⟨s, loop, e⟩ := (t5_bind _ _ _).1 h'
  clear h'
  cases e
  have fpos : 0 < first.size := by
    have := z.2; rcases Nat.eq_zero_or_pos first.size with q | q
    · exact absurd (by simp [Array.isEmpty, q]) this
    · exact q
  let P : Sink × ℤ → Prop := fun s => ∃ l, T5Pieces total chunk report read first.size l s.2 ∧ (first.size : ℤ) ≤ s.2 ∧
    ((first.size : ℤ) ≤ total → s.2 ≤ total) ∧ s.1 = { out with bytes := out.bytes ++ first ++ (l.toArray).flatten }
  have asked : ∀ (p : Array ℤ) (n : ℤ), ((if 0 ≤ (Int.ofNat p.size) ∧ (Int.ofNat p.size) ≤ (2 ^ 64 - 1) then Except.ok (Int.ofNat p.size) else
      Except.error () : Except Unit ℤ).toOption = some n) → (p.size : ℤ) = n ∧ p.size < 2 ^ 64 := by
    intro p n k
    split at k
    · rename_i b
      exact ⟨Option.some.inj k, by have := b.2; simp at this; omega⟩
    · cases k
  have res := while_inv_e Rs.loopFuel (({ out with bytes := out.bytes ++ first } : Sink), (first.size : ℤ)) s _ P (fun s => P s ∧ ¬ s.2 < total) (fun s => ((total - s.2 + chunk - 1) / chunk).toNat)
    (show P _ from ⟨[], rfl, le_rfl, fun k => k, by simp⟩)
    (by
      have : (total - (first.size : ℤ) + chunk - 1) / chunk < 1000000 := by rw [Int.ediv_lt_iff_lt_mul pos]; omega
      change ((total - (first.size : ℤ) + chunk - 1) / chunk).toNat < 1000000
      omega) ?_ loop
  · obtain ⟨⟨l, h1, h2, h3, h4⟩, h5⟩ := res
    exact ⟨l, s.2, h1, by omega, fun k => le_antisymm (h3 k) (by omega), h4, o⟩
  · intro i s t ⟨l, h1, h2, h3, h4⟩ hf
    by_cases lt : s.2 < total
    · rw [ite_eq_right (not_not.2 lt)] at hf
      obtain ⟨p, hp, hf⟩ := (t5_bind _ _ _).1 hf
      obtain ⟨rd, sz⟩ := Option.filter_eq_some_iff.1 ((t5_okOr _ _ _).1 hp)
      obtain ⟨e1, e2⟩ := asked p _ (of_decide_eq_true sz)
      have oo : s.1.open' = true := by rw [h4]; exact o
      rw [t5_write_piece _ p e2, ite_eq_left oo, except_bind_ok] at hf
      dsimp only at hf
      have m1 : Rs.imin chunk (total - s.2) = min chunk (total - s.2) := rfl
      rw [m1] at rd e1
      by_cases go : report (fraction (α := α) (s.2 + p.size) total) = true
      · rw [ite_eq_right (not_not.2 go)] at hf
        cases hf
        refine ⟨⟨l ++ [p], t5_pieces_snoc total chunk report read p l _ _ h1 lt rd e1 go, by dsimp only; omega, fun _ => ?_, ?_⟩, ?_⟩
        · dsimp only; rw [e1]; have := min_le_right chunk (total - s.2); omega
        · dsimp only; rw [h4]
          refine congrArg (fun b => ({ out with bytes := b } : Sink)) (Array.toList_inj.1 ?_)
          simp
        · dsimp only
          have := t5_rounds (total - s.2) chunk (by omega) pos
          rw [show total - (s.2 + (p.size : ℤ)) + chunk - 1 = total - s.2 - min chunk (total - s.2) + chunk - 1 by rw [e1]; ring]
          exact this
      · rw [ite_eq_left go] at hf; cases hf
    · rw [ite_eq_left lt] at hf
      cases hf
      exact ⟨⟨l, h1, h2, h3, h4⟩, lt⟩

/-- The bytes of a file downloaded whole. When the first piece is the start of a content and each answer is the part of it that was asked, the file
written is this content, byte for byte, after what it had. -/
theorem t5_copy_content (out r : Sink) (chunk : ℤ) (first content : Array ℤ) (report : α → Bool) (read : ℤ → ℤ → Option (Array ℤ))
    (pos : 0 < chunk) (big : (content.size : ℤ) < 2 ^ 64) (many : (content.size : ℤ) ≤ 999999 * chunk)
    (start : first = content.extract 0 first.size)
    (honest : ∀ at' n p, 0 ≤ at' → read at' n = some p → p = content.extract at'.toNat (at'.toNat + p.size))
    (h : copy_pieces (α := α) out content.size first chunk report read = .ok r) :
    r = { out with bytes := out.bytes ++ content } := by
  have few : first.size ≤ content.size := by
    have := congrArg Array.size start; simp at this; omega
  obtain ⟨_, _, l, stop, h1, _, h3, h4, _⟩ := t5_copy_pieces out r content.size chunk first report read pos many (by omega) h
  have h3 := h3 (by omega)
  subst h3
  have go : ∀ (l : List (Array ℤ)) (n : ℕ), n ≤ content.size → T5Pieces content.size chunk report read n l content.size →
      l.toArray.flatten = content.extract n content.size := by
    intro l
    induction l with
    | nil =>
      intro n _ h
      have h : (n : ℤ) = content.size := h
      have : n = content.size := by exact_mod_cast h
      subst this; simp
    | cons p l ih =>
      intro n hn h
      obtain ⟨lt, rd, sz, _, rest⟩ := h
      have a := honest n _ p (by omega) rd
      have fits : n + p.size ≤ content.size := by
        have := min_le_right chunk ((content.size : ℤ) - n); omega
      have b := ih (n + p.size) fits (by exact_mod_cast rest)
      have c : (p :: l).toArray.flatten = p ++ l.toArray.flatten := by simp
      rw [c, b]
      simp only [Int.toNat_natCast] at a
      clear rd sz rest b
      generalize p.size = q at a fits ⊢
      rw [a, Array.extract_append_extract]
      congr 1 <;> omega
  have g := go l first.size few h1
  rw [h4, g, Array.append_assoc]
  have whole : first ++ content.extract first.size content.size = content := by
    clear g h4 h1 go h
    generalize first.size = q at start few ⊢
    rw [start, Array.extract_append_extract]
    simp [few]
  rw [whole]

/-! ## The record -/

/-- The bytes the server gives for a place and a size. -/
def t5_read (imp : Gen.network.NetworkCallbacks α) (handle : Gen.network.NetworkHandle) (at' n : ℤ) : Option (Array ℤ) :=
  (imp.read_range handle at' (usize_of (α := α) n)).toOption

/-- A download that ends well, and its record: exactly when the headers tell the size of the file and all its pieces could be written from this first
one. The record has this size, the time of the check, and the date and the tag of the reply, empty when there are none. -/
theorem t5_fetch (imp : Gen.network.NetworkCallbacks α) (opened : Gen.network.OpenReply) (out r : Sink) (chunk checked : ℤ) (report : α → Bool)
    (p : Gen.network_cache.FileProperties) :
    fetch imp opened out chunk checked report = .ok (p, r) ↔
      (imp.header opened.handle "Content-Range").bind (Gen.network.content_range_total (α := α)) = some p.size ∧ p.last_checked = checked ∧
      p.last_modified = (imp.header opened.handle "Last-Modified").getD "" ∧ p.etag = (imp.header opened.handle "ETag").getD "" ∧
      copy_pieces (α := α) out p.size opened.data chunk report (t5_read imp opened.handle) = .ok r := by
  have same : ∀ name : String, (Option.map (fun now => ((imp.header opened.handle name).getD default).isEmpty ||
      decide (now = (imp.header opened.handle name).getD default)) (imp.header opened.handle name)).getD true = true := by
    intro name
    cases imp.header opened.handle name <;> simp
  unfold fetch
  dsimp only
  rw [t5_bind]
  constructor
  · rintro ⟨total, h1, h⟩
    obtain ⟨r', h2, h⟩ := (t5_bind _ _ _).1 h
    cases h
    refine ⟨(t5_okOr _ _ _).1 h1, rfl, rfl, rfl, (congrArg (copy_pieces (α := α) out total opened.data chunk report) ?_).trans h2⟩
    funext a n
    unfold t5_read
    cases imp.read_range opened.handle a (usize_of (α := α) n) with
    | error e => rfl
    | ok piece => exact (ite_eq_left ⟨same _, same _⟩).symm
  · obtain ⟨size, time, date, tag⟩ := p
    rintro ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    subst h2 h3 h4
    refine ⟨size, (t5_okOr _ _ _).2 h1, (t5_bind _ _ _).2 ⟨r,
      (congrArg (copy_pieces (α := α) out size opened.data chunk report) ?_).trans h5, rfl⟩⟩
    funext a n
    unfold t5_read
    cases imp.read_range opened.handle a (usize_of (α := α) n) with
    | error e => rfl
    | ok piece => exact ite_eq_left ⟨same _, same _⟩

/-- A whole download ends well exactly when the network may be used, the server opens the address at its first byte for one piece, and the download from
this reply ends well; the time of its record is the one of the clock. Without the network, or when the address does not open, the failure is the one
of the network. -/
theorem t5_write_download (ctx : Gen.network.GridContext α) (url : String) (out r : Sink) (report : α → Bool) (p : Gen.network_cache.FileProperties) :
    (write_download ctx url out report = .ok (p, r) ↔ ∃ callbacks opened, ctx.reading_callbacks = some callbacks ∧
      callbacks.imp.open' url 0 (usize_of (α := α) (chunk_size (α := α))) = .ok opened ∧
      fetch callbacks.imp opened out (chunk_size (α := α)) (Gen.network_cache.unix_now (α := α)) report = .ok (p, r)) ∧
    (ctx.reading_callbacks = none → write_download ctx url out report = .error .Network) ∧
    (∀ callbacks e, ctx.reading_callbacks = some callbacks → callbacks.imp.open' url 0 (usize_of (α := α) (chunk_size (α := α))) = .error e →
      write_download ctx url out report = .error .Network) := by
  have last : ∀ x : Except Gen.proj.ProjError (Gen.network_cache.FileProperties × Sink),
      ((do
        let mut out := out
        match x with
        | .ok (_, t) => out := t
        | .error _ => pure ()
        let a ← Except.map (fun x => x.1) x
        return (a, out) : Except Gen.proj.ProjError (Gen.network_cache.FileProperties × Sink))) = x := by
    intro x
    cases x <;> rfl
  refine ⟨?_, fun h => ?_, fun callbacks e h h' => ?_⟩
  · unfold write_download
    dsimp only
    constructor
    · intro h
      obtain ⟨callbacks, h1, k⟩ := (t5_bind _ _ _).1 h
      obtain ⟨opened, h2, k'⟩ := (t5_bind _ _ _).1 k
      refine ⟨callbacks, opened, (t5_okOr _ _ _).1 h1, ?_, (last _).symm.trans k'⟩
      change Except.mapError _ (callbacks.imp.open' url 0 _) = _ at h2
      cases q : callbacks.imp.open' url 0 (usize_of (α := α) (chunk_size (α := α))) with
      | error e => rw [q] at h2; cases h2
      | ok v => rw [q] at h2; cases h2; rfl
    · rintro ⟨callbacks, opened, h1, h2, h3⟩
      refine (t5_bind _ _ _).2 ⟨callbacks, (t5_okOr _ _ _).2 h1, (t5_bind _ _ _).2 ⟨opened, ?_, (last _).trans h3⟩⟩
      change Except.mapError _ (callbacks.imp.open' url 0 _) = _
      rw [h2]; rfl
  · unfold write_download
    dsimp only
    rw [h]; rfl
  · unfold write_download
    dsimp only
    rw [h]
    change (Except.mapError _ (callbacks.imp.open' url 0 _) >>= _) = _
    rw [h']; rfl

/-- The file a download writes. When the server holds this content, its first reply is the start of it and each other reply is the part that was asked,
a download that ends well writes the content, byte for byte, in a file that was empty. -/
theorem t5_fetch_content (imp : Gen.network.NetworkCallbacks α) (opened : Gen.network.OpenReply) (r : Sink) (chunk checked : ℤ) (report : α → Bool)
    (p : Gen.network_cache.FileProperties) (content : Array ℤ) (pos : 0 < chunk) (big : (content.size : ℤ) < 2 ^ 64)
    (many : (content.size : ℤ) ≤ 999999 * chunk) (told : p.size = content.size) (start : opened.data = content.extract 0 opened.data.size)
    (honest : ∀ at' n b, 0 ≤ at' → imp.read_range opened.handle at' n = .ok b → b = content.extract at'.toNat (at'.toNat + b.size))
    (h : fetch imp opened ⟨#[], true⟩ chunk checked report = .ok (p, r)) : r.bytes = content := by
  obtain ⟨_, _, _, _, h⟩ := (t5_fetch imp opened ⟨#[], true⟩ r chunk checked report p).1 h
  rw [told] at h
  have := t5_copy_content ⟨#[], true⟩ r chunk opened.data content report _ pos big many start (fun at' n b h0 hb => ?_) h
  · rw [this]; simp
  · unfold t5_read at hb
    cases q : imp.read_range opened.handle at' (usize_of (α := α) n) with
    | error e => rw [q] at hb; cases hb
    | ok v => rw [q] at hb; cases hb; exact honest _ _ _ h0 q

/-- When the base of the records does not open, a download that was needed never says that it went well: a file is there with no record. The
download ends well exactly when none is needed. With or without a base, the refusal to say whether one is needed is its own refusal. -/
theorem t5_download (ctx : Gen.network.GridContext α) (name : String) (ttl : Gen.proj.TtlSetting) (report : α → Bool) :
    (open_cache (α := α) ctx = none → (download ctx name ttl report = .ok () ↔ is_download_needed ctx name ttl = .ok false)) ∧
    (∀ e, is_download_needed ctx name ttl = .error e → download ctx name ttl report = .error e) := by
  refine ⟨fun hb => ?_, fun e h => ?_⟩
  · unfold download
    dsimp only
    rw [hb]
    constructor
    · intro h
      obtain ⟨needed, h1, k1⟩ := (t5_bind _ _ _).1 h
      cases needed with
      | false => exact h1
      | true =>
        exfalso
        dsimp only at k1
        rw [ite_eq_right (not_not.2 rfl)] at k1
        obtain ⟨_, _, k2⟩ := (t5_bind _ _ _).1 k1
        obtain ⟨_, _, k3⟩ := (t5_bind _ _ _).1 k2
        obtain ⟨_, _, k4⟩ := (t5_bind _ _ _).1 k3
        obtain ⟨_, _, k5⟩ := (t5_bind _ _ _).1 k4
        clear h k1 k2 k3 k4
        repeat' split at k5
        all_goals cases k5
    · intro h
      rw [h]; rfl
  · unfold download
    rw [h]; rfl

/-- The order of a download that is needed, once the directory and the temporary file could be made. When the pieces could not all be written, its failure
is the one of the writing, and nothing was put under the name of the file. When they were, the file is put in its place; a refusal of that is the
failure of a path; and only then comes the record, which fails here because the base does not open. -/
theorem t5_download_order (ctx : Gen.network.GridContext α) (name file directory : String) (ttl : Gen.proj.TtlSetting) (report : α → Bool) (out : Sink)
    (hb : open_cache (α := α) ctx = none) (h1 : is_download_needed ctx name ttl = .ok true)
    (h2 : Gen.network.cache_file_name (α := α) (Gen.network.build_url (α := α) ctx name) = some file)
    (h3 : ctx.writable_directory = some directory) (h4 : Gen.network.create_directory_all (α := α) ctx directory = .ok ())
    (h5 : ∀ temporary, Gen.network.create_for_write (α := α) ctx temporary = .ok out) :
    (∀ e, write_download ctx (Gen.network.build_url (α := α) ctx name) out report = .error e → download ctx name ttl report = .error e) ∧
    (∀ w, write_download ctx (Gen.network.build_url (α := α) ctx name) out report = .ok w →
      (∀ e, (∀ temporary, put_in_place (α := α) ctx temporary (Rs.pathJoin directory file) = .error e) → download ctx name ttl report = .error .Path) ∧
      ((∀ temporary, put_in_place (α := α) ctx temporary (Rs.pathJoin directory file) = .ok ()) → download ctx name ttl report = .error .Network)) := by
  refine ⟨fun e h => ?_, fun w h => ⟨fun e h' => ?_, fun h' => ?_⟩⟩
  all_goals
    unfold download
    dsimp only
    rw [h1, h2, h3, hb]
  · simp only [Rs.okOr, except_bind_ok, h4, h5, Except.mapError, h]
    rfl
  · obtain ⟨p, r⟩ := w
    simp only [Rs.okOr, except_bind_ok, h4, h5, Except.mapError, h, h']
    rfl
  · obtain ⟨p, r⟩ := w
    simp only [Rs.okOr, except_bind_ok, h4, h5, Except.mapError, h, h']
    rfl

end ProjModel.T5Download
