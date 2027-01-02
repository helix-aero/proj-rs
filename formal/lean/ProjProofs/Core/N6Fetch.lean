import ProjProofs.LemmasC
import ProjModel.Gen.network_chunks.s02
import ProjModel.Gen.network_chunks.s05

/-! # `network_chunks`: what one request gives

Over any `Num`. The server is not in the model: the statement holds for every reply. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6Fetch

open Gen.network_chunks LotC

variable {α : Type} [Num α]

theorem observe_keeps (f : RemoteFile α) (h : Gen.network.NetworkHandle) :
    (f.observe h).blocks = f.blocks ∧ (f.observe h).short_replies = f.short_replies ∧ (f.observe h).url = f.url ∧
      (f.total.isSome = true → (f.observe h).total.isSome = true) := by
  unfold RemoteFile.observe
  simp only [id_run, id_pure, ite_true, ite_self]
  split
  · split
    · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, id⟩

/-- What a reply that was kept is: whole, or cut at the end of a chunk; the file's size is known. -/
def Kept (s g : RemoteFile α) (start : Int) (d : Array Int) : Prop :=
  g.blocks = s.blocks ∧ g.short_replies = 0 ∧ g.total.isSome = true ∧
    g.last_downloaded = some (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (start + len_u64 (α := α) d))) ∧
    ∀ n, s.total = some n → n - start ≤ d.size ∨ s.blocks * 16384 ≤ d.size ∨ (d ≠ #[] ∧ d.size % 16384 = 0)

theorem len_le (d : Array Int) : len_u64 (α := α) d ≤ d.size ∨ (2 ^ 64 - 1 : Int) ≤ d.size := by
  unfold len_u64
  split
  · left; exact le_refl _
  · next h => right; have : 0 ≤ Int.ofNat d.size := Int.natCast_nonneg _; rw [not_and] at h; have := h this; simp only [Int.ofNat_eq_natCast] at this; omega

set_option maxHeartbeats 1000000 in
/-- Chunks asked of a server: 1 to 64 of them. Nothing is given only when the chunks start past the end of the file; else
the size of the file is known, and what is given goes to the end of the file, or is as long as asked, or is one or more
whole chunks. -/
theorem n6_fetch (f g : RemoteFile α) (low high : Int) (d : Array Int) (h0 : 0 ≤ low) (h1 : low ≤ 2 ^ 40)
    (h : f.fetch low high = .ok (d, g)) : 1 ≤ g.blocks ∧ g.blocks ≤ 64 ∧
      ((d = #[] ∧ ∃ n, f.total = some n ∧ n ≤ low * 16384) ∨
       (g.short_replies = 0 ∧ g.total.isSome = true ∧
         ∀ n, f.total = some n → n - low * 16384 ≤ d.size ∨ g.blocks * 16384 ≤ d.size ∨ (d ≠ #[] ∧ d.size % 16384 = 0))) := by
  unfold RemoteFile.fetch at h
  extract_lets s1 chunk start needed c0 t4 j4 j3 j2 fa fb at h
  have hc : chunk = 16384 := by show chunk_bytes (α := α) = 16384; rfl
  have hs : start = low * 16384 := by simp only [start, hc, Rs.imax, Rs.imin]; omega
  have q4 : ∀ s : RemoteFile α, 1 ≤ s.blocks → s.blocks ≤ 64 → j4 () s = .ok (d, g) →
      (d = #[] ∧ g = s ∧ ∃ n, s.total = some n ∧ n ≤ start) ∨ Kept s g start d := by
    intro s hb1 hb2 h
    unfold j4 at h
    beta_reduce at h
    extract_lets high' stop size k at h
    have hst : stop = (low + s.blocks) * 16384 := by simp only [stop, high', hc, Rs.imax, Rs.imin]; omega
    split at h
    · next c =>
      left
      cases h
      refine ⟨rfl, rfl, ?_⟩
      rcases c with c | c
      · cases ht : g.total with
        | none => rw [ht] at c; cases c
        | some n => rw [ht] at c; exact ⟨n, rfl, by simpa using c⟩
      · omega
    · next c =>
      right
      rw [not_or] at c
      have qk : ∀ (s' : RemoteFile α) (t : Gen.network.NetworkHandle × Array Int), s'.blocks = s.blocks → s'.total = s.total →
          k () s' t = .ok (d, g) → Kept s g start d := by
        intro s' t e1 e2 h
        unfold k at h
        obtain ⟨hd, data⟩ := t
        beta_reduce at h
        dsimp (config := { zeta := false }) only at h
        extract_lets dat first m cut sr1 sr2 at h
        have qm : ∀ (u : RemoteFile α) (x : Array Int), u.blocks = s.blocks → u.total = s.total →
            (∀ n, s.total = some n → n - start ≤ x.size ∨ s.blocks * 16384 ≤ x.size ∨ (x ≠ #[] ∧ x.size % 16384 = 0)) →
            m () u x = .ok (d, g) → Kept s g start d := by
          intro u x f1 f2 f3 h
          unfold m at h
          beta_reduce at h
          extract_lets v w tot fin1 fin2 rel at h
          obtain ⟨o1, o2, o3, o4⟩ := observe_keeps v hd
          have qf : (w.total.isSome = true) → fin2 () w = .ok (d, g) → Kept s g start d := by
            intro ht h
            unfold fin2 at h
            beta_reduce at h
            split at h
            · next c => obtain ⟨c, _⟩ := c; rw [Option.isNone_iff_eq_none] at c; rw [c] at ht; cases ht
            · cases h
              exact ⟨o1.trans f1, o2, ht, rfl, f3⟩
          clear_value fin2
          split at h
          · cases h
          · next c =>
            apply qf _ h
            rw [not_and_or] at c
            rcases c with c | c
            · apply o4
              show u.total.isSome = true
              rw [f2, ← e2]
              revert c; show ¬ s'.total.isNone = true → _
              cases s'.total <;> simp
            · revert c; cases w.total <;> simp
        clear_value m
        split at h
        · next total ht =>
          extract_lets wanted at h
          split at h
          · split at h
            · cases h
            · next c' =>
              refine qm _ _ e1 e2 ?_ h
              intro n _
              right; right
              refine ⟨by simpa using c', ?_⟩
              simp only [cut, Rs.slice, Array.size_extract, CHUNK_SIZE]
              rw [Int.tmod_eq_emod_of_nonneg (show (0 : Int) ≤ Int.ofNat dat.size from Int.natCast_nonneg _)]
              simp only [Int.ofNat_eq_natCast]
              omega
          · next c' =>
            refine qm _ _ e1 e2 ?_ h
            intro n hn
            have : n = total := by rw [e2, hn] at ht; exact Option.some.inj ht
            subst this
            simp only [wanted, Rs.imin, Rs.imax] at c'
            rcases len_le (α := α) dat with l | l <;> omega
        · next ht =>
          refine qm _ _ e1 e2 ?_ h
          intro n hn
          exact absurd (e2.trans hn) (ht n)
      clear_value k
      split at h
      · obtain ⟨a, _, h⟩ := bind_eq_ok h
        refine qk _ _ ?_ ?_ h <;> rfl
      · obtain ⟨a, _, h⟩ := bind_eq_ok h
        refine qk _ _ ?_ ?_ h <;> rfl
  have q3 : ∀ s : RemoteFile α, 1 ≤ s.blocks → s.total = f.total → j3 () s = .ok (d, g) → 1 ≤ g.blocks ∧ g.blocks ≤ 64 ∧
      ((d = #[] ∧ ∃ n, f.total = some n ∧ n ≤ low * 16384) ∨
       (g.short_replies = 0 ∧ g.total.isSome = true ∧
         ∀ n, f.total = some n → n - low * 16384 ≤ d.size ∨ g.blocks * 16384 ≤ d.size ∨ (d ≠ #[] ∧ d.size % 16384 = 0))) := by
    intro s hb ht h
    have fin : ∀ s : RemoteFile α, 1 ≤ s.blocks → s.blocks ≤ 64 → s.total = f.total → j4 () s = .ok (d, g) → 1 ≤ g.blocks ∧ g.blocks ≤ 64 ∧
      ((d = #[] ∧ ∃ n, f.total = some n ∧ n ≤ low * 16384) ∨
       (g.short_replies = 0 ∧ g.total.isSome = true ∧
         ∀ n, f.total = some n → n - low * 16384 ≤ d.size ∨ g.blocks * 16384 ≤ d.size ∨ (d ≠ #[] ∧ d.size % 16384 = 0))) := by
      intro s a1 a2 a3 h
      rcases q4 s a1 a2 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3, _, e4⟩
      · subst e2; rw [← a3, ← hs]; exact ⟨a1, a2, .inl ⟨e1, e3⟩⟩
      · rw [← a3, ← hs, e1]; exact ⟨a1, a2, .inr ⟨e2, e3, e4⟩⟩
    clear_value j4
    unfold j3 at h
    beta_reduce at h
    split at h
    · refine fin _ ?_ ?_ ?_ h
      · show (1 : Int) ≤ 64; omega
      · show (64 : Int) ≤ 64; omega
      · exact ht
    · next c => exact fin _ hb (not_lt.1 c) ht h
  have q2 : ∀ s : RemoteFile α, s.total = f.total → j2 () s = .ok (d, g) → 1 ≤ g.blocks ∧ g.blocks ≤ 64 ∧
      ((d = #[] ∧ ∃ n, f.total = some n ∧ n ≤ low * 16384) ∨
       (g.short_replies = 0 ∧ g.total.isSome = true ∧
         ∀ n, f.total = some n → n - low * 16384 ≤ d.size ∨ g.blocks * 16384 ≤ d.size ∨ (d ≠ #[] ∧ d.size % 16384 = 0))) := by
    intro s ht h
    clear_value j3
    unfold j2 at h
    beta_reduce at h
    extract_lets v at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    have hv : 1 ≤ v.blocks := by
      show 1 ≤ Rs.imax s.blocks needed
      simp only [needed, Rs.imax, Rs.imin]; omega
    have inv : (r.1.blocks = v.blocks ∧ r.1.total = f.total) ∧ ∀ k, r.2 = some k → 1 ≤ k := by
      refine range_inv_e 1 (Rs.imin v.blocks (MAX_CHUNKS (α := α))) (le_min hv (by show (1 : ℤ) ≤ 64; norm_num)) (v, c0) r _ (fun _ s => (s.1.blocks = v.blocks ∧ s.1.total = f.total) ∧ ∀ k, s.2 = some k → 1 ≤ k)
        (fun s => (s.1.blocks = v.blocks ∧ s.1.total = f.total) ∧ ∀ k, s.2 = some k → 1 ≤ k) ⟨⟨rfl, ht⟩, fun k hk => by cases hk⟩ (fun _ h => h) ?_ hr
      intro i s' t' i1 i2 hp h
      dsimp only at h
      split at h
      · cases h; exact ⟨hp.1, fun k hk => by cases hk; exact i1⟩
      · cases h; exact hp
    dsimp only at h
    split at h
    · next step hk =>
      refine q3 _ ?_ ?_ h
      · exact inv.2 _ hk
      · exact inv.1.2
    · refine q3 _ ?_ ?_ h
      · show 1 ≤ r.1.blocks; rw [inv.1.1]; exact hv
      · exact inv.1.2
  clear_value j2
  split at h
  · split at h
    · refine q2 _ ?_ h; rfl
    · refine q2 _ ?_ h; rfl
  · refine q2 _ ?_ h; rfl

end ProjModel.N6Fetch
