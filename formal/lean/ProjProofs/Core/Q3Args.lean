import ProjModel.Gen.projinfo
import Mathlib.Tactic

/-! # The command line of `projinfo` -/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.Q3Args

open ProjModel Gen.projinfo

variable {α : Type} [Num α]

private def Q3Ens {ε β : Type} (x : Except ε β) (P : β → Prop) : Prop := ∀ r, x = .ok r → P r

section ens
variable {ε β γ : Type}

private theorem q3e_bind {x : Except ε β} {k : β → Except ε γ} {P : β → Prop} {Q : γ → Prop} (h : Q3Ens x P)
    (hk : ∀ a, P a → Q3Ens (k a) Q) : Q3Ens (x >>= k) Q := by
  intro r e
  cases x with
  | error _ => cases e
  | ok a => exact hk a (h a rfl) r e

private theorem q3e_any {x : Except ε β} {k : β → Except ε γ} {Q : γ → Prop} (hk : ∀ a, Q3Ens (k a) Q) :
    Q3Ens (x >>= k) Q := q3e_bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => hk a

private theorem q3e_pure {a : β} {Q : β → Prop} (h : Q a) : Q3Ens (Pure.pure a : Except ε β) Q := by
  intro r e; cases e; exact h

private theorem q3e_throw {e : ε} {Q : β → Prop} : Q3Ens (throw e : Except ε β) Q := by
  intro r e; cases e

private theorem q3e_yield {I : β → Prop} {a : β} (h : I a) :
    Q3Ens (Pure.pure (ForInStep.yield a) : Except ε (ForInStep β)) fun r => I r.value := by
  intro r e; cases e; exact h

private theorem q3e_done {I : β → Prop} {a : β} (h : I a) :
    Q3Ens (Pure.pure (ForInStep.done a) : Except ε (ForInStep β)) fun r => I r.value := by
  intro r e; cases e; exact h

private theorem q3e_throw_bind {e : ε} {k : β → Except ε γ} {Q : γ → Prop} : Q3Ens ((throw e : Except ε β) >>= k) Q := by
  intro r e; cases e

private theorem q3e_ite {c : Prop} [Decidable c] {a b : Except ε β} {Q : β → Prop} (ha : c → Q3Ens a Q) (hb : ¬c → Q3Ens b Q) :
    Q3Ens (if c then a else b) Q := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

private theorem q3e_list {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  induction l generalizing s with
  | nil => exact q3e_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine q3e_bind (step i s h0) ?_
    rintro (b | b) hb
    · exact q3e_pure hb
    · exact ih b hb

private theorem q3e_array {ι σ : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  rw [← Array.forIn_toList]
  exact q3e_list l.toList f I s h0 step

private theorem q3e_range {σ : Type} (l : Std.Legacy.Range) (f : Nat → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact q3e_list _ f I s h0 step

end ens

local notation "Dial" => Gen.projinfo.Dialect

private def Q3Seen (proj wkt2015 wkt wkt1 wkt1_esri json saw all sql : Bool) (code source target : Option String) (pos : Array String) : Prop :=
  (saw = false → (proj || wkt2015 || wkt || wkt1 || wkt1_esri || json || sql || all) = false) ∧
  (all = true → (proj && wkt2015 && wkt && wkt1 && wkt1_esri && json && sql) = true) ∧
  code = pos[0]? ∧ pos.size ≤ source.isSome.toNat + target.isSome.toNat

/-- What is known of the state of the reader after some arguments. -/
private def q3Inv : (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Option String × Option String × Option String × Bool ×
    Bool × Bool × Bool × Bool × Option ObjectKind × Option String × Array String × Option String × Option String × Option SpatialTest ×
    Option Gen.iso19111.factory.CrsExtentUse × Option Gen.iso19111.factory.GridAvailabilityUse × Option α × Option α × Option α × Bool ×
    Gen.iso19111.factory.AlternativeGridNames × Bool × Bool × Option (String × String) × Bool × Bool × Array String × Int) → Prop :=
  fun (_, _, _, proj, wkt2015, wkt, wkt1, wkt1_esri, json, saw, code, source, target, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, all, sql, pos, _) => Q3Seen proj wkt2015 wkt wkt1 wkt1_esri json saw all sql code source target pos

private theorem q3_inv_iff (help version quiet proj wkt2015 wkt wkt1 wkt1_esri json saw) (code source target : Option String) (single summary
    searchpaths remote dump kind list auth area bbox spatial extent grid) (acc se te : Option α) (hide alt p3 norm out all sql pos index) :
    q3Inv (help, version, quiet, proj, wkt2015, wkt, wkt1, wkt1_esri, json, saw, code, source, target, single, summary, searchpaths, remote, dump,
      kind, list, auth, area, bbox, spatial, extent, grid, acc, se, te, hide, alt, p3, norm, out, all, sql, pos, index) ↔
    Q3Seen proj wkt2015 wkt wkt1 wkt1_esri json saw all sql code source target pos := Iff.rfl

attribute [local irreducible] q3Inv

private theorem q3_seen_source {b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool} {code source target : Option String} {pos : Array String} {a : String}
    (h : Q3Seen b1 b2 b3 b4 b5 b6 b7 b8 b9 code source target pos) : Q3Seen b1 b2 b3 b4 b5 b6 b7 b8 b9 code (some a) target pos := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, h4.trans ?_⟩
  cases source <;> simp

private theorem q3_seen_target {b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool} {code source target : Option String} {pos : Array String} {a : String}
    (h : Q3Seen b1 b2 b3 b4 b5 b6 b7 b8 b9 code source target pos) : Q3Seen b1 b2 b3 b4 b5 b6 b7 b8 b9 code source (some a) pos := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, h4.trans ?_⟩
  cases target <;> simp

private theorem q3_some_of {x : Option String} (h : ¬x.isNone = true) : x.isSome = true := by
  cases x <;> simp at h ⊢

private theorem q3_seen_push {b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool} {code source target code' source' target' : Option String} {pos : Array String}
    {a : String} (h : Q3Seen b1 b2 b3 b4 b5 b6 b7 b8 b9 code source target pos)
    (hs : (source = none ∧ source' = some a ∧ target' = target) ∨ (target = none ∧ target' = some a ∧ source' = source))
    (hc : (code = none ∧ code' = some a) ∨ (code.isSome ∧ code' = code)) :
    Q3Seen b1 b2 b3 b4 b5 b6 b7 b8 b9 code' source' target' (pos.push a) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · rcases hc with ⟨rfl, rfl⟩ | ⟨hc, rfl⟩
    · have : pos.size = 0 := by simpa using h3.symm
      obtain rfl := Array.eq_empty_of_size_eq_zero this
      rfl
    · rw [h3] at hc
      have : 0 < pos.size := by simpa using hc
      rw [h3, Array.getElem?_push_lt this]; simp [this]
  · rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp at h4 ⊢ <;> omega

/-- What a command line that is read gives. -/
def q3Read (o : Options α) : Prop :=
    o.dialects.toList.Sublist [.Proj, .Wkt2_2015, .Wkt2_2019, .Wkt1Gdal, .Wkt1Esri, .ProjJson, .Sql] ∧
    (o.format_given = false → o.dialects = #[.Proj, .Wkt2_2019] ∧ o.all = false) ∧
    (o.all = true → o.dialects = #[.Proj, .Wkt2_2015, .Wkt2_2019, .Wkt1Gdal, .Wkt1Esri, .ProjJson, .Sql]) ∧
    (o.dialects = #[] → o.help = true ∨ o.version = true) ∧
    0 ≤ o.positional ∧ o.positional ≤ 2 ∧ (o.code.isSome ↔ 1 ≤ o.positional) ∧
    (o.code.isSome → o.source.isSome ∨ o.target.isSome) ∧ (o.positional = 2 → o.source.isSome ∧ o.target.isSome)

set_option maxHeartbeats 1000000 in
/-- What a command line that is read gives. The dialects are in the fixed order of the output, each one once. Without `-o` they are PROJ and
WKT2:2019; with `-o all`, all of them. There are at most two words that are not options; the first one is the code, and two of them fill both
the source and the target. -/
theorem q3_options_parse (args : Array String) (o : Options α) (h : Options.parse args = .ok o) :
    q3Read o := by
  revert o
  change Q3Ens (Options.parse (α := α) args) _
  unfold Options.parse
  refine q3e_bind (q3e_range _ _ q3Inv _ ?_ ?_) ?_
  · refine (q3_inv_iff ..).2 ?_
    simp [Q3Seen]
  · rintro i ⟨help, version, quiet, proj, wkt2015, wkt, wkt1, wkt1_esri, json, saw, code, source, target, single, summary,
      searchpaths, remote, dump, kind, list, auth, area, bbox, spatial, extent, grid, acc, se, te, hide, alt, p3, norm, out, all, sql, pos, index⟩ hs
    replace hs := (q3_inv_iff ..).1 hs
    dsimp only
    repeat' first
      | with_reducible exact q3e_throw
      | with_reducible refine q3e_ite (fun _ => ?_) (fun _ => ?_)
      | (with_reducible refine q3e_yield ((q3_inv_iff ..).2 ?_))
      | (with_reducible refine q3e_done ((q3_inv_iff ..).2 ?_))
      | with_reducible refine q3e_any (x := Rs.okOr _ _) ?_
      | with_reducible refine q3e_any (x := Except.mapError _ _) ?_
      | with_reducible refine q3e_any (x := classify_kind _) ?_
      | with_reducible exact q3e_throw_bind
      | with_reducible exact hs
      | with_reducible intro _
      | dsimp only
      | split
    · with_reducible exact q3_seen_source hs
    · with_reducible exact q3_seen_target hs
    rotate_left
    · rename_i h1 h2
      exact q3_seen_push hs (.inl ⟨Option.isNone_iff_eq_none.1 h1, rfl, rfl⟩) (.inl ⟨Option.isNone_iff_eq_none.1 h2, rfl⟩)
    · rename_i h1 h2
      exact q3_seen_push hs (.inl ⟨Option.isNone_iff_eq_none.1 h1, rfl, rfl⟩) (.inr ⟨q3_some_of h2, rfl⟩)
    · rename_i h1 h2
      exact q3_seen_push hs (.inr ⟨Option.isNone_iff_eq_none.1 h1, rfl, rfl⟩) (.inl ⟨Option.isNone_iff_eq_none.1 h2, rfl⟩)
    · rename_i h1 h2
      exact q3_seen_push hs (.inr ⟨Option.isNone_iff_eq_none.1 h1, rfl, rfl⟩) (.inr ⟨q3_some_of h2, rfl⟩)
    with_reducible refine q3e_bind (P := fun (r : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) => r.2.2.2.2.2.2.1 = true →
      (r.1 && r.2.1 && r.2.2.1 && r.2.2.2.1 && r.2.2.2.2.1 && r.2.2.2.2.2.1 && r.2.2.2.2.2.2.2) = true) ?_ ?_
    · with_reducible refine q3e_array _ _ _ _ ?_ ?_
      · exact hs.2.1
      rintro i ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ hr
      dsimp only at hr ⊢
      refine q3e_ite (fun _ => q3e_pure (by simp [ForInStep.value])) (fun _ => q3e_any fun a => ?_)
      split <;> refine q3e_pure (fun h => ?_) <;> have := hr h <;> simp_all [ForInStep.value]
    · rintro ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ hr
      with_reducible refine q3e_yield ((q3_inv_iff ..).2 ?_)
      exact ⟨by simp, hr, hs.2.2.1, hs.2.2.2⟩
  · rintro ⟨help, version, quiet, proj, wkt2015, wkt, wkt1, wkt1_esri, json, saw, code, source, target, single, summary,
      searchpaths, remote, dump, kind, list, auth, area, bbox, spatial, extent, grid, acc, se, te, hide, alt, p3, norm, out, all, sql, pos, index⟩ hs
    replace hs := (q3_inv_iff ..).1 hs
    obtain ⟨h1, h2, h3, h4⟩ := hs
    have p0 : (0 : Int) ≤ Int.ofNat pos.size := Int.natCast_nonneg _
    have p1 : Int.ofNat pos.size ≤ 2 := by
      have := Bool.toNat_le source.isSome
      have := Bool.toNat_le target.isSome
      simp only [Int.ofNat_eq_natCast]
      omega
    have p2 : code.isSome = true ↔ 1 ≤ Int.ofNat pos.size := by
      rw [h3]
      simp only [Int.ofNat_eq_natCast, isSome_getElem?]
      omega
    have p3' : code.isSome = true → source.isSome = true ∨ target.isSome = true := by
      intro h
      rw [p2] at h
      simp only [Int.ofNat_eq_natCast] at h
      cases hs : source.isSome <;> cases ht : target.isSome <;> simp [hs, ht] at h4 ⊢
      simp [h4] at h
    have p4 : Int.ofNat pos.size = 2 → source.isSome = true ∧ target.isSome = true := by
      intro h
      simp only [Int.ofNat_eq_natCast] at h
      cases hs : source.isSome <;> cases ht : target.isSome <;> simp [hs, ht] at h4 ⊢ <;> first | omega | simp [h4] at h
    clear h3 h4
    have key : ∀ (d : Array Dialect) (g l : Bool), d.toList.Sublist [.Proj, .Wkt2_2015, .Wkt2_2019, .Wkt1Gdal, .Wkt1Esri, .ProjJson, .Sql] →
        (g = false → d = #[.Proj, .Wkt2_2019] ∧ l = false) →
        (l = true → d = #[.Proj, .Wkt2_2015, .Wkt2_2019, .Wkt1Gdal, .Wkt1Esri, .ProjJson, .Sql]) →
        (d = #[] → help = true ∨ version = true) →
        q3Read
          (⟨help, version, quiet, single, summary, searchpaths, remote, dump, g, d, code, source, target, Int.ofNat pos.size, kind, list,
            auth, area, bbox, spatial, extent, grid, acc, se, te, hide, alt, p3, norm, out, l⟩ : Options α) :=
      fun d g l a e b c => ⟨a, e, b, c, p0, p1, p2, p3', p4⟩
    cases saw
    · obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ : ((((((proj = false ∧ wkt2015 = false) ∧ wkt = false) ∧ wkt1 = false) ∧
        wkt1_esri = false) ∧ json = false) ∧ sql = false) ∧ all = false := by simpa using h1 rfl
      exact q3e_pure (key _ _ _ (by decide) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h Bool.false_ne_true) (fun h => absurd h (by decide)))
    · clear h1
      dsimp only
      repeat' first
        | with_reducible refine q3e_ite (fun _ => ?_) (fun _ => ?_)
        | with_reducible exact q3e_throw_bind
        | with_reducible refine q3e_pure (key _ _ _ (by decide) (fun h => absurd h (by decide)) ?_ ?_)
      all_goals first
        | exact fun h => absurd h (by decide)
        | (rename_i h; exact fun _ => by_contra fun k => h ⟨⟨⟨rfl, rfl⟩, fun a => k (.inl a)⟩, fun a => k (.inr a)⟩)
        | exact fun _ => rfl
        | (intro h
           have := h2 h
           simp only [Bool.and_eq_true] at this
           obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := this
           contradiction)

end ProjModel.Q3Args
