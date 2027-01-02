import ProjProofs.LemmasC
import ProjModel.Gen.proj_iso.s17

/-! # `proj_iso`: a batch over alternatives treats each point on its own -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.proj_iso

open LotC

/-- What a batch must leave at one place: a point already failed is untouched; else it holds the result of `map`, or
keeps its coordinate and records the error of `map`. -/
def Treated (self : IsoPipeline ℝ) (way : Gen.proj.Direction) (c c' : Option (Gen.engine.Coord ℝ))
    (f f' : Option (Option Gen.engine.TransformError)) : Prop :=
  match f, c with
  | some none, some x =>
    match self.map x way with
    | .ok out => c' = some out ∧ f' = some none
    | .error e => c' = some x ∧ f' = some (some e)
  | _, _ => c' = c ∧ f' = f

/-- With several alternatives, every place below both lengths is treated as a single `map` of its point, the others are
left as they were, and no length changes: no failed point gets a value, and no error is dropped. -/
theorem map_batch_alternatives (self : IsoPipeline ℝ) (a : Gen.iso19111.alternatives.Alternatives ℝ)
    (hr : self.route = .Alternatives a) (coords : Array (Gen.engine.Coord ℝ)) (way : Gen.proj.Direction)
    (failed : Array (Option Gen.engine.TransformError)) :
    let r := self.map_batch coords way failed
    r.1.size = coords.size ∧ r.2.size = failed.size ∧
      ∀ k : ℕ, (k < min coords.size failed.size → Treated self way coords[k]? r.1[k]? failed[k]? r.2[k]?) ∧
        (min coords.size failed.size ≤ k → r.1[k]? = coords[k]? ∧ r.2[k]? = failed[k]?) := by
  intro r
  have hm : (0 : ℤ) ≤ ((min coords.size failed.size : ℕ) : ℤ) := by positivity
  have hmin : Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size) = ((min coords.size failed.size : ℕ) : ℤ) := by
    show min (coords.size : ℤ) (failed.size : ℤ) = _
    omega
  let P : ℤ → Array (Gen.engine.Coord ℝ) × Array (Option Gen.engine.TransformError) → Prop := fun i s =>
    s.1.size = coords.size ∧ s.2.size = failed.size ∧
      ∀ k : ℕ, ((k : ℤ) < i → Treated self way coords[k]? s.1[k]? failed[k]? s.2[k]?) ∧
        (i ≤ (k : ℤ) → s.1[k]? = coords[k]? ∧ s.2[k]? = failed[k]?)
  have key : P ((min coords.size failed.size : ℕ) : ℤ) r := by
    show P _ (self.map_batch coords way failed)
    unfold IsoPipeline.map_batch
    rw [hr]
    simp only [id_run, id_pure, id_bind, hmin]
    refine range_inv 0 _ hm (coords, failed) _ P (P ((min coords.size failed.size : ℕ) : ℤ)) ?_ (fun s h => h) ?_
    · exact ⟨rfl, rfl, fun k => ⟨fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩⟩
    intro i s i0 im ⟨s1, s2, inv⟩
    right
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le i0
    have nc : n < coords.size := by omega
    have nf : n < failed.size := by omega
    have here := (inv n).2 le_rfl
    have c1 : n < s.1.size := by omega
    have c2 : n < s.2.size := by omega
    have eidx1 : Rs.idx s.1 (n : ℤ) = coords[n] := by
      rw [idx_eq _ _ (by simpa using c1)]
      have := here.1
      rw [Array.getElem?_eq_getElem c1, Array.getElem?_eq_getElem nc] at this
      simpa using this
    have eidx2 : Rs.idx s.2 (n : ℤ) = failed[n] := by
      rw [idx_eq _ _ (by simpa using c2)]
      have := here.2
      rw [Array.getElem?_eq_getElem c2, Array.getElem?_eq_getElem nf] at this
      simpa using this
    have step : ∀ t : Array (Gen.engine.Coord ℝ) × Array (Option Gen.engine.TransformError),
        t.1.size = s.1.size → t.2.size = s.2.size →
        (∀ k, k ≠ n → t.1[k]? = s.1[k]? ∧ t.2[k]? = s.2[k]?) →
        Treated self way coords[n]? t.1[n]? failed[n]? t.2[n]? → P ((n : ℤ) + 1) t := by
      intro t t1 t2 other this_one
      refine ⟨t1.trans s1, t2.trans s2, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
      · by_cases e : k = n
        · rw [e]; exact this_one
        · rw [(other k e).1, (other k e).2]
          exact (inv k).1 (by omega)
      · have e : k ≠ n := by omega
        rw [(other k e).1, (other k e).2]
        exact (inv k).2 (by omega)
    rw [eidx1, eidx2]
    have e1 : coords[n]? = some coords[n] := Array.getElem?_eq_getElem nc
    have e2 : failed[n]? = some failed[n] := Array.getElem?_eq_getElem nf
    have o1 : s.1[n]? = some coords[n] := here.1.trans e1
    have o2 : s.2[n]? = some failed[n] := here.2.trans e2
    cases hf : failed[n] with
    | some err =>
      refine ⟨s, rfl, step s rfl rfl (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
      rw [e1, e2, o1, o2, hf]
      exact ⟨rfl, rfl⟩
    | none =>
      cases hm' : self.map coords[n] way with
      | ok out =>
        refine ⟨(Rs.setIdx s.1 (n : ℤ) out, s.2), rfl, step _ (by simp [Rs.setIdx]) rfl (fun k hk => ?_) ?_⟩
        · exact ⟨by simp [Rs.setIdx, Array.getElem?_setIfInBounds, Ne.symm hk], rfl⟩
        · rw [e1, e2, hf]
          unfold Treated
          simp only [hm']
          exact ⟨by simp [Rs.setIdx, c1], o2.trans (by rw [hf])⟩
      | error err =>
        refine ⟨(s.1, Rs.setIdx s.2 (n : ℤ) (some err)), rfl, step _ rfl (by simp [Rs.setIdx]) (fun k hk => ?_) ?_⟩
        · exact ⟨rfl, by simp [Rs.setIdx, Array.getElem?_setIfInBounds, Ne.symm hk]⟩
        · rw [e1, e2, hf]
          unfold Treated
          simp only [hm']
          exact ⟨o1, by simp [Rs.setIdx, c2]⟩
  obtain ⟨h1, h2, h3⟩ := key
  refine ⟨h1, h2, fun k => ⟨fun hk => (h3 k).1 (by exact_mod_cast hk), fun hk => (h3 k).2 (by exact_mod_cast hk)⟩⟩

end ProjModel.Gen.proj_iso
