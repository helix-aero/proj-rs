import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.geotiff.ifd.s06

/-! # What is read around the samples of a GeoTIFF grid: types of samples, repeated tags, scale and offset -/

namespace ProjModel.Gen.projections.gridshift.geotiff.GrMeta

open ProjModel ProjModel.Gen.projections ProjModel.Gen.projections.gridshift.geotiff

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false

variable {α : Type} [Num α]

theorem except_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-! ## A tag given once per band -/

theorem all_same {β : Type} (get : β → Except Unit Int) (n : Int) (l : List β) :
    (forIn l PUnit.unit (fun item (_ : PUnit) => do
        let t ← Except.mapError (fun (_ : Unit) => ()) (get item)
        if t ≠ n then throw ()
        pure (ForInStep.yield PUnit.unit)) : Except Unit PUnit) = .ok PUnit.unit ↔ ∀ v ∈ l, get v = .ok n := by
  induction l with
  | nil => simp; rfl
  | cons a l ih =>
    rw [List.forIn_cons]
    cases h : get a with
    | error e =>
      constructor
      · intro c; cases c
      · intro c; have := c a (by simp); rw [h] at this; cases this
    | ok t =>
      by_cases c : t = n
      · subst c
        rw [List.forall_mem_cons, ← ih]
        constructor
        · intro e; exact ⟨h, by simpa [Except.mapError, bind, Except.bind, pure, Except.pure] using e⟩
        · intro e; simpa [Except.mapError, bind, Except.bind, pure, Except.pure] using e.2
      · constructor
        · intro e; simp [Except.mapError, bind, Except.bind, pure, Except.pure, c, throw, throwThe, MonadExceptOf.throw] at e
        · intro e; have := e a (by simp); rw [h] at this; cases this; exact absurd rfl c

/-- **A tag repeated for each band is accepted only when all its numbers are the same**; an empty list is refused. -/
theorem unsigned_value_list (items : Array (outside.Value α)) (n : Int) :
    tags.unsigned_value (.List items) = .ok n ↔ 0 < items.size ∧ ∀ v ∈ items, outside.Value.into_u32 (α := α) v = .ok n := by
  unfold tags.unsigned_value
  dsimp only
  obtain ⟨l⟩ := items
  cases l with
  | nil => constructor
           · intro h; cases h
           · intro h; exact absurd h.1 (by simp)
  | cons a l =>
    have first : Rs.okOr (Rs.getO (⟨a :: l⟩ : Array (outside.Value α)) 0) () = .ok a := rfl
    have rest : (Rs.slice (⟨a :: l⟩ : Array (outside.Value α)) 1 (Int.ofNat (a :: l).length)).toList = l := by
      simp [Rs.slice]
    rw [first]
    have key : ∀ k : Int → outside.Value α → PUnit → Except Unit (ForInStep PUnit), (Except.mapError (fun (_ : Unit) => ()) (outside.Value.into_u32 (α := α) a) >>= fun t => do
          forIn (Rs.slice (⟨a :: l⟩ : Array (outside.Value α)) 1 (Int.ofNat (a :: l).length)) PUnit.unit (k t)
          (pure t : Except Unit Int)) = .ok n ↔
        outside.Value.into_u32 (α := α) a = .ok n ∧ forIn l PUnit.unit (k n) = .ok PUnit.unit := by
      intro k
      have flat : ∀ g : outside.Value α → PUnit → Except Unit (ForInStep PUnit),
          forIn (Rs.slice (⟨a :: l⟩ : Array (outside.Value α)) 1 (Int.ofNat (a :: l).length)) PUnit.unit g =
            forIn l PUnit.unit g := fun g => by rw [← Array.forIn_toList, rest]
      cases h : outside.Value.into_u32 (α := α) a with
      | error e => constructor
                   · intro c; cases c
                   · intro c; cases c.1
      | ok t =>
        change (forIn (Rs.slice (⟨a :: l⟩ : Array (outside.Value α)) 1 (Int.ofNat (a :: l).length)) PUnit.unit (k t) >>=
          fun _ => pure t) = _ ↔ _
        rw [flat]
        constructor
        · intro c
          obtain ⟨u, hu, c⟩ := except_bind (x := forIn l PUnit.unit (k t)) c
          cases c; exact ⟨rfl, hu⟩
        · rintro ⟨c, d⟩
          cases c
          change (forIn l PUnit.unit (k n) >>= fun _ => pure n) = _
          rw [d]; rfl
    refine (key _).trans ?_
    rw [show (∀ v ∈ (⟨a :: l⟩ : Array (outside.Value α)), outside.Value.into_u32 (α := α) v = .ok n) ↔
      ∀ v ∈ a :: l, outside.Value.into_u32 (α := α) v = .ok n by simp, List.forall_mem_cons]
    constructor
    · rintro ⟨h, r⟩
      exact ⟨by simp, h, (all_same _ n l).1 r⟩
    · rintro ⟨_, h, r⟩
      exact ⟨h, (all_same _ n l).2 r⟩

/-! ## The types of samples -/

/-- **The reader of samples knows exactly the types an image may have**: with bytes to read, it answers for the types
`supported_sample` accepts, when the bytes are whole samples, and refuses everything else. -/
theorem raw_samples_accepts (bytes : Array Int) (format bits : Int) (order : tiff_codec.ByteOrder) (b0 : 0 ≤ bits)
    (ne : 0 < bytes.size) : (∃ out, samples.raw_samples (α := α) bytes format bits order = .ok out) ↔
      ifd.supported_sample (α := α) format bits = true ∧ bits / 8 ∣ (bytes.size : Int) := by
  have q0 : Int.tdiv bits 8 = bits / 8 := Int.tdiv_eq_ediv_of_nonneg b0
  have run : ∀ (f : Int → Array α → Except Unit (ForInStep (Array α))) (l : List Int) (o : Array α),
      (∀ i o, ∃ o', f i o = .ok (.yield o')) → ∃ out, (forIn l o f >>= fun s => pure s) = .ok out := by
    intro f l
    induction l with
    | nil => intro o _; exact ⟨o, rfl⟩
    | cons a l ih =>
      intro o h
      obtain ⟨o', ho'⟩ := h a o
      obtain ⟨out, ho⟩ := ih o' h
      exact ⟨out, by rw [List.forIn_cons, ho']; exact ho⟩
  have dvd : Int.tmod (Int.ofNat bytes.size) (bits / 8) = 0 ↔ bits / 8 ∣ (bytes.size : Int) := by
    rw [show Int.ofNat bytes.size = (bytes.size : Int) from rfl, Int.tmod_eq_emod_of_nonneg (by omega)]
    exact ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩
  unfold samples.raw_samples
  dsimp only
  rw [q0]
  constructor
  · rintro ⟨out, h⟩
    split at h
    · cases h
    rename_i c
    simp only [not_or, not_not] at c
    have d := dvd.1 c.2
    refine ⟨?_, d⟩
    obtain ⟨o, e, _⟩ := except_bind h
    clear h
    have more : 0 < Int.tdiv (Int.ofNat bytes.size) (bits / 8) := by
      rw [show Int.ofNat bytes.size = (bytes.size : Int) from rfl, Int.tdiv_eq_ediv_of_nonneg (by omega)]
      exact Int.ediv_pos_of_pos_of_dvd (by omega) (by omega) d
    rw [← Array.forIn_toList] at e
    obtain ⟨a, l, hl⟩ : ∃ a l, (Rs.rangeI 0 (Int.tdiv (Int.ofNat bytes.size) (bits / 8))).toList = a :: l := by
      cases hr : (Rs.rangeI 0 (Int.tdiv (Int.ofNat bytes.size) (bits / 8))).toList with
      | nil =>
        have := congrArg List.length hr
        simp [Rs.rangeI] at this
        simp at more
        omega
      | cons a l => exact ⟨a, l, rfl⟩
    rw [hl, List.forIn_cons] at e
    obtain ⟨r, hr, _⟩ := except_bind e
    clear e
    split at hr
    all_goals first
      | (rename_i he; cases he; rfl)
      | cases hr
  · rintro ⟨h, d⟩
    unfold ifd.supported_sample at h
    split at h
    all_goals first
      | exact absurd h (by decide)
      | (rename_i he
         cases he
         rw [if_neg (fun c => c.elim (by decide) (fun c => c (dvd.2 d))), ← Array.forIn_toList]
         exact run _ _ _ fun i o => ⟨_, rfl⟩)

/-! ## Running a program step by step -/

def W {β : Type} (x : Id β) (Q : β → Prop) : Prop := Q (Id.run x)

theorem W.pure {β : Type} {Q : β → Prop} {a : β} (h : Q a) : W (Pure.pure a) Q := h

theorem W.bind {β γ : Type} {x : Id β} {k : β → Id γ} (R : β → Prop) {Q : γ → Prop} (h : W x R)
    (hk : ∀ b, R b → W (k b) Q) : W (x >>= k) Q := hk _ h

theorem W.ite {β : Type} {c : Prop} [Decidable c] {a b : Id β} {Q : β → Prop} (ha : c → W a Q) (hb : ¬ c → W b Q) :
    W (if c then a else b) Q := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

/-- What a step of a loop leaves: `I` to go on, `D` to stop. -/
def Step {σ : Type} (I D : σ → Prop) : ForInStep σ → Prop
  | .yield s => I s
  | .done s => D s

theorem W.loop {σ : Type} (n : Nat) (f : Nat → σ → Id (ForInStep σ)) (I D : σ → Prop) (init : σ) (h0 : I init)
    (step : ∀ k s, I s → W (f k s) (Step I D)) : W (forIn [0:n] init f) (fun s => I s ∨ D s) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = l
  induction l generalizing init with
  | nil => exact Or.inl h0
  | cons a l ih =>
    rw [List.forIn_cons]
    have := step a init h0
    refine W.bind (Step I D) this (fun r hr => ?_)
    cases r with
    | done s => exact Or.inr hr
    | yield s => exact ih s hr

/-! ## Scale and offset -/

/-- **Scale and offset go together**: either none is given, or there is one of each for every band. -/
theorem parse_gdal_sizes (text : String) (spp : Int) (s0 : 0 ≤ spp) :
    ((gdal.parse_gdal (α := α) text spp).scale.size = 0 ∧ (gdal.parse_gdal (α := α) text spp).offset.size = 0) ∨
    (((gdal.parse_gdal (α := α) text spp).scale.size : Int) = spp ∧
      ((gdal.parse_gdal (α := α) text spp).offset.size : Int) = spp) := by
  unfold gdal.parse_gdal
  change W _ (fun f : gdal.GdalFields α => (f.scale.size = 0 ∧ f.offset.size = 0) ∨
    ((f.scale.size : Int) = spp ∧ (f.offset.size : Int) = spp))
  generalize Rs.loopFuel = fuel
  dsimp only
  let J : Array ((Int × String) × String) × Array α × Array α × String → Prop := fun s =>
    (s.2.1.size = 0 ∧ s.2.2.1.size = 0) ∨ ((s.2.1.size : Int) = spp ∧ (s.2.2.1.size : Int) = spp)
  refine W.bind _ (W.loop fuel _ J J _ (Or.inl ⟨rfl, rfl⟩) ?_) (fun s h => W.pure (h.elim id id))
  intro k s h
  have new : ∀ x : α, ((Rs.slice s.2.1 0 spp ++ Array.replicate (spp.toNat - s.2.1.size) x).size : Int) = spp := by
    intro x
    simp only [Rs.slice, Array.size_append, Array.size_extract, Array.size_replicate]
    omega
  have new' : ∀ x : α, ((Rs.slice s.2.2.1 0 spp ++ Array.replicate (spp.toNat - s.2.2.1.size) x).size : Int) = spp := by
    intro x
    simp only [Rs.slice, Array.size_append, Array.size_extract, Array.size_replicate]
    omega
  have set : ∀ (a : Array α) i v, (Rs.setIdx a i v).size = a.size := fun a i v => Array.size_setIfInBounds
  repeat' split
  all_goals refine W.pure ?_
  all_goals simp only [Step, J, set, new, new', and_self, or_true]
  all_goals exact h

/-! ## An image accepted -/

theorem ok_of_if {ε β : Type} {c : Prop} [Decidable c] {e : ε} {x : Except ε β} {b : β}
    (h : (if c then throw e else x) = .ok b) : ¬ c ∧ x = .ok b := by
  split at h
  · cases h
  · exact ⟨‹_›, h⟩

theorem in_range {ε : Type} {f : Unit → ε} {lo hi x y : Int}
    (h : Except.mapError f (Except.mapError (fun (_ : Unit) => ())
      (if lo ≤ x ∧ x ≤ hi then Except.ok x else Except.error ())) = .ok y) : y = x ∧ lo ≤ x ∧ x ≤ hi := by
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

def Post {ε β : Type} (Q : β → Prop) (x : Except ε β) : Prop := ∀ b, x = .ok b → Q b

theorem Post.bind {ε β γ : Type} {Q : γ → Prop} {x : Except ε β} {k : β → Except ε γ}
    (h : ∀ b, x = .ok b → Post Q (k b)) : Post Q (x >>= k) := fun c e => by
  obtain ⟨b, hb, e⟩ := except_bind e
  exact h b hb c e

theorem Post.throw {ε β : Type} {Q : β → Prop} {e : ε} : Post Q (throw e : Except ε β) := fun _ h => by cases h

theorem Post.throw_bind {ε β γ : Type} {Q : γ → Prop} {e : ε} {k : β → Except ε γ} :
    Post Q ((MonadExcept.throw e : Except ε β) >>= k) := fun _ h => by cases h

theorem Post.ite {ε β : Type} {Q : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (hx : c → Post Q x)
    (hy : ¬ c → Post Q y) : Post Q (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem Post.pure {ε β : Type} {Q : β → Prop} {b : β} (h : Q b) : Post Q (pure b : Except ε β) := fun _ e => by
  cases e; exact h

theorem fields_sizes (text : Option String) (spp : Int) (s0 : 0 ≤ spp) :
    let f := (Option.map (fun value => gdal.parse_gdal (α := α) value spp) text).getD
      ({ meta' := #[], scale := #[], offset := #[] } : gdal.GdalFields α)
    (f.scale.size = 0 ∧ f.offset.size = 0) ∨ ((f.scale.size : Int) = spp ∧ (f.offset.size : Int) = spp) := by
  cases text with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some t => exact parse_gdal_sizes t spp s0

/-- **An image is accepted with real sides, a band at least, and one scale and offset per band or none at all.** -/
theorem read_ifd_sizes (decoder d : outside.Decoder) (mode : ifd.Mode α) (raw : RawIfd α)
    (h : ifd.read_ifd decoder mode = .ok (raw, d)) :
    raw.width ≠ 0 ∧ raw.height ≠ 0 ∧ raw.width ≤ 2 ^ 31 - 1 ∧ raw.height ≤ 2 ^ 31 - 1 ∧ 1 ≤ raw.spp ∧
      ((raw.scale.size = 0 ∧ raw.offset.size = 0) ∨
        ((raw.scale.size : Int) = raw.spp ∧ (raw.offset.size : Int) = raw.spp)) := by
  unfold ifd.read_ifd at h
  obtain ⟨⟨wu, hu⟩, _, h⟩ := except_bind h
  dsimp only at h
  obtain ⟨c1, h⟩ := ok_of_if h
  obtain ⟨w, hw, h⟩ := except_bind h
  obtain ⟨hh, hhh, h⟩ := except_bind h
  obtain ⟨⟨spu, _⟩, _, h⟩ := except_bind h
  dsimp only at h
  obtain ⟨c2, h⟩ := ok_of_if h
  obtain ⟨spp, hspp, h⟩ := except_bind h
  obtain ⟨e1, w1⟩ := in_range hw
  obtain ⟨e2, h1⟩ := in_range hhh
  obtain ⟨e3, s1⟩ := in_range hspp
  rw [not_or] at c1
  have fin := fun t => fields_sizes (α := α) t spp (by omega)
  refine (?_ : Post (fun r : RawIfd α × outside.Decoder => r.1.width ≠ 0 ∧ r.1.height ≠ 0 ∧ r.1.width ≤ 2 ^ 31 - 1 ∧
    r.1.height ≤ 2 ^ 31 - 1 ∧ 1 ≤ r.1.spp ∧ ((r.1.scale.size = 0 ∧ r.1.offset.size = 0) ∨
      ((r.1.scale.size : Int) = r.1.spp ∧ (r.1.offset.size : Int) = r.1.spp))) _) _ h
  clear h
  clear * - c1 c2 w1 h1 s1 fin e1 e2 e3
  repeat first
    | exact Post.throw
    | exact Post.throw_bind
    | exact Post.pure ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, fin _⟩
    | refine Post.ite (fun _ => ?_) (fun _ => ?_)
    | refine Post.bind fun _ _ => ?_
    | split

end ProjModel.Gen.projections.gridshift.geotiff.GrMeta
