import ProjProofs.Iso.N2BoundOps

/-! # `iso19111::compound`: from a horizontal CRS with a height to a geographic one -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.compound

open LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.factory ProjModel.Gen.iso19111.bound_ops

variable {α : Type} [Num α]

private def Post {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ b, x = .ok b → P b

private theorem post_bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {f : β → Except ε γ}
    (h : ∀ a, x = .ok a → Post P (f a)) : Post P (x >>= f) := fun b e => by
  obtain ⟨a, ha, e⟩ := bind_eq_ok e
  exact h a ha b e

private theorem post_pure {ε β : Type} {P : β → Prop} {a : β} (h : P a) : Post P (pure a : Except ε β) := fun b e => by
  cases e; exact h

private theorem post_ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β}
    (hx : c → Post P x) (hy : ¬c → Post P y) : Post P (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

private theorem post_loop {ε β ι : Type} {G : β → Prop} {l : Array ι} {init : Array β} {f : ι → Array β → Except ε (ForInStep (Array β))}
    (h0 : ∀ x ∈ init, G x) (h : ∀ a ∈ l, ∀ s : Array β, (∀ x ∈ s, G x) → Post (fun b => ∀ x ∈ b.value, G x) (f a s)) :
    Post (fun r => ∀ x ∈ r, G x) (forIn l init f) := fun r e => by
  rw [← Array.forIn_toList] at e
  replace h : ∀ a ∈ l.toList, ∀ s : Array β, (∀ x ∈ s, G x) → Post (fun b => ∀ x ∈ b.value, G x) (f a s) :=
    fun a ha => h a (Array.mem_toList_iff.mp ha)
  generalize l.toList = l at h e
  induction l generalizing init with
  | nil => cases e; exact h0
  | cons a l ih =>
    rw [List.forIn_cons] at e
    obtain ⟨b, hb, e⟩ := bind_eq_ok e
    have k := h a List.mem_cons_self init h0 b hb
    cases b with
    | done s => cases e; exact k
    | yield s => exact ih k (fun a ha => h a (List.mem_cons_of_mem _ ha)) e

private theorem mem_add {β : Type} {G : β → Prop} {s : Array β} {o : Option β} (h : ∀ x ∈ s, G x) (k : ∀ x, o = some x → G x) :
    ∀ x ∈ s ++ o.toArray, G x := fun x hx => by
  rcases Array.mem_append.mp hx with hx | hx
  · exact h x hx
  · cases o with
    | none => exact absurd hx (Array.not_mem_empty x)
    | some y => simp at hx; exact hx ▸ k y rfl

private theorem post_inv {ε ι σ : Type} {P : σ → Prop} {l : Array ι} {init : σ} {f : ι → σ → Except ε (ForInStep σ)}
    (h0 : P init) (h : ∀ a ∈ l, ∀ s, P s → Post (fun b => P b.value) (f a s)) : Post P (forIn l init f) := fun r e => by
  rw [← Array.forIn_toList] at e
  replace h : ∀ a ∈ l.toList, ∀ s, P s → Post (fun b => P b.value) (f a s) := fun a ha => h a (Array.mem_toList_iff.mp ha)
  generalize l.toList = l at h e
  induction l generalizing init with
  | nil => cases e; exact h0
  | cons a l ih =>
    rw [List.forIn_cons] at e
    obtain ⟨b, hb, e⟩ := bind_eq_ok e
    have k := h a List.mem_cons_self init h0 b hb
    cases b with
    | done s => cases e; exact k
    | yield s => exact ih k (fun a ha => h a (List.mem_cons_of_mem _ ha)) e

private theorem mem_push {β : Type} {G : β → Prop} {s : Array β} {o : β} (h : ∀ x ∈ s, G x) (k : G o) : ∀ y ∈ s.push o, G y := by
  intro y hy
  rcases Array.mem_push.mp hy with hy | e
  · exact h _ hy
  · rw [e]; exact k

private theorem nothing {β : Type} {G : β → Prop} : ∀ x ∈ (#[] : Array β), G x := fun x m => absurd m (Array.not_mem_empty x)

private theorem get_mem {β : Type} {m : Array (String × β)} {k : String} {v : β} (h : Rs.mapGet m k = some v) : ∃ e ∈ m, e.2 = v := by
  obtain ⟨e, q, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e, Array.mem_of_find?_eq_some q, rfl⟩

private theorem put_mem {β : Type} {m : Array (String × β)} {k : String} {v : β} {P : β → Prop} (h : ∀ e ∈ m, P e.2) (hv : P v) :
    ∀ e ∈ Rs.mapPut (some Rs.cmpS) m k v, P e.2 := by
  intro e he
  unfold Rs.mapPut at he
  split at he
  · obtain ⟨d, hd, rfl⟩ := Array.mem_map.mp he
    split
    · exact hv
    · exact h _ hd
  · unfold Rs.insertAt at he
    simp only [Array.mem_append] at he
    rcases he with (he | he) | he
    · exact h _ (by have := Array.mem_toList_iff.mpr he
                    rw [Array.toList_takeWhile] at this
                    exact Array.mem_toList_iff.mp ((List.takeWhile_sublist _).mem this))
    · have : e = (k, v) := by simpa using he
      rw [this]; exact hv
    · rw [Array.mem_extract_iff_getElem] at he
      obtain ⟨i, hi, rfl⟩ := he
      exact h _ (Array.getElem_mem _)

/-- A candidate between the height part of the source and a geographic CRS. -/
def Height (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (v : Crs α) (g : GeographicCRS α)
    (o : CoordinateOperation α) : Prop :=
  ∃ vc t x l, v.extract_vertical_crs = some vc ∧ (r ()).part0.iso19111_compound_vertical_to_geog_candidates f v vc t g x = .ok l ∧ o ∈ l

/-- Where an operation from a horizontal CRS with a height to a geographic CRS may come from. -/
inductive WithHeight (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (x : CoordinateOperationContext α)
    (s t h v : Crs α) (g : GeographicCRS α) : CoordinateOperation α → Prop
  | horizontal {o} : Cand r f x h t o → WithHeight r f x s t h v g o
  | between {o m a b} : Cand r f x s m a → Cand r f x m t b → a.has_ballpark_transformation = false →
      b.has_ballpark_transformation = false → Joined r x #[a, b] o → WithHeight r f x s t h v g o
  | grid {o i i' d legs a b k} : (r ()).part0.iso19111_compound_interpolation_legs f h t i d x = .ok legs → a ∈ legs.1 → b ∈ legs.2 →
      Height r f v g k → (r ()).part0.iso19111_compound_horiz_vertical_horiz_checked s t a k b (.Geographic i') x = some o →
      WithHeight r f x s t h v g o
  | both {o a k} : Cand r f x h t a → Height r f v g k → (r ()).part0.iso19111_compound_combine s t a k x = some o →
      WithHeight r f x s t h v g o

/-- **From a horizontal CRS and a height to a geographic CRS, every operation has a known origin**: the horizontal one alone; two
operations that meet at a CRS between, neither of them a ballpark; a height operation run between the two legs that lead to its own CRS
and back; or a horizontal and a height operation combined. -/
theorem n2_compound_horizontal_vertical (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (s t h v : Crs α)
    (g d : GeographicCRS α) (x : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (e : compound_horizontal_vertical.once r f s t h v g d x = .ok l) : ∀ o ∈ l, WithHeight r f x s t h v g o := by
  revert l
  change Post _ _
  unfold compound_horizontal_vertical.once
  extract_lets -underBinder db ignore
  refine post_bind fun horiz hh => ?_
  extract_lets -underBinder horiz' all_grids res0 last
  have last_ok : ∀ u (l v' : Array (CoordinateOperation α)), (∀ o ∈ v', Height r f v g o) → (∀ o ∈ l, WithHeight r f x s t h v g o) →
      Post (fun l => ∀ o ∈ l, WithHeight r f x s t h v g o) (last u l v') := by
    intro u l v' hv hl
    dsimp -zeta only [last]
    refine post_ite (fun _ => post_pure fun o ho => .horizontal ⟨_, hh, ho⟩) (fun _ => ?_)
    let Legs : Array (CoordinateOperation α) × Array (CoordinateOperation α) → Prop := fun p =>
      ∃ i, (r ()).part0.iso19111_compound_interpolation_legs f h t i d x = .ok p
    extract_lets -underBinder t2 same cache no
    refine post_bind fun st hst => ?_
    have k : (∀ o ∈ st.1, WithHeight r f x s t h v g o) ∧ ∀ e ∈ st.2.1, Legs e.2 := by
      refine post_inv (P := fun st => (∀ o ∈ st.1, WithHeight r f x s t h v g o) ∧ ∀ e ∈ st.2.1, Legs e.2) ⟨hl, nothing⟩ ?_ st hst
      rintro vt hvt ⟨res, ca, wi⟩ ⟨hres, hca⟩
      dsimp -zeta only
      split
      · rename_i ig hig
        extract_lets -underBinder res' ca'' ca' wi' key cached J
        have j : ∀ u ca p, (∀ e ∈ ca, Legs e.2) → Legs p → Post (fun b => (∀ o ∈ b.value.1, WithHeight r f x s t h v g o) ∧
            ∀ e ∈ b.value.2.1, Legs e.2) (J u ca p) := by
          rintro u ca p hca ⟨i, hp⟩
          dsimp -zeta only [J]
          extract_lets -underBinder ic one
          refine post_bind fun st hst => post_pure ⟨?_, hca⟩
          refine post_inv (P := fun st => ∀ o ∈ st.1, WithHeight r f x s t h v g o) hres ?_ st hst
          intro a ha st hs
          refine post_bind fun st hst => post_pure ?_
          refine post_inv (P := fun st => ∀ o ∈ st.1, WithHeight r f x s t h v g o) hs ?_ st hst
          intro b hb st hs
          refine post_ite (fun _ => post_pure hs) (fun _ => ?_)
          split
          · rename_i o ho
            exact post_pure (mem_push hs (.grid hp ha hb (hv _ hvt) ho))
          · exact post_pure hs
        clear_value J
        have hc : ∀ p, cached = some p → Legs p := by
          intro p e
          obtain ⟨k, _, e⟩ := Option.bind_eq_some_iff.mp e
          obtain ⟨e, m, rfl⟩ := get_mem e
          exact hca _ m
        clear_value cached key
        split
        · exact j () _ _ hca (hc _ rfl)
        · refine post_bind fun p hp => ?_
          split
          · exact j () _ _ (put_mem (P := Legs) hca ⟨_, hp⟩) ⟨_, hp⟩
          · exact j () _ _ hca ⟨_, hp⟩
      · exact post_pure ⟨hres, hca⟩
    refine post_bind fun res hres => post_pure ?_
    refine post_loop k.1 ?_ res hres
    intro vt hvt s' hs
    refine post_ite (fun _ => ?_) (fun _ => post_pure hs)
    refine post_bind fun res hres => post_pure ?_
    refine post_loop hs ?_ res hres
    intro a ha s' hs
    exact post_pure (mem_add hs fun o e => .both ⟨_, hh, ha⟩ (hv _ hvt) e)
  clear_value last all_grids
  split
  · rename_i vc hvc
    extract_lets -underBinder
    refine post_bind fun v1 h1 => ?_
    have k1 : ∀ o ∈ v1, Height r f v g o := fun o ho => ⟨vc, _, _, _, hvc, h1, ho⟩
    extract_lets -underBinder v1'
    generalize all_grids v1' = ag
    obtain ⟨ag, ag'⟩ := ag
    dsimp -zeta only
    extract_lets -underBinder sg dg J
    have j : ∀ u (v' : Array (CoordinateOperation α)), (∀ o ∈ v', Height r f v g o) →
        Post (fun l => ∀ o ∈ l, WithHeight r f x s t h v g o) (J u v') := by
      intro u v' hv
      dsimp -zeta only [J]
      refine post_ite (fun _ => ?_) (fun _ => last_ok () _ _ hv nothing)
      extract_lets -underBinder c0
      refine post_bind fun cs _ => ?_
      refine post_bind fun res hres => last_ok () _ _ hv ?_
      refine post_loop nothing ?_ res hres
      intro m hm st hst
      refine post_bind fun v2 h2 => ?_
      refine post_ite (fun _ => post_pure hst) (fun _ => ?_)
      refine post_bind fun ops1 o1 => ?_
      refine post_bind fun ops2 o2 => ?_
      refine post_bind fun res hres => post_pure ?_
      refine post_loop hst ?_ res hres
      intro a ha st hst
      refine post_bind fun res hres => post_pure ?_
      refine post_loop hst ?_ res hres
      intro b hb st hst
      obtain ⟨a1, a2⟩ := Array.mem_filter.mp ha
      obtain ⟨b1, b2⟩ := Array.mem_filter.mp hb
      exact post_pure (mem_add hst fun o e => .between ⟨_, o1, a1⟩ ⟨_, o2, b1⟩ (by simpa using a2) (by simpa using b2) e)
    clear_value J
    refine post_ite (fun _ => ?_) (fun _ => j () _ k1)
    extract_lets -underBinder
    refine post_bind fun v2 h2 => ?_
    have k2 : ∀ o ∈ v2, Height r f v g o := fun o ho => ⟨vc, _, _, _, hvc, h2, ho⟩
    extract_lets -underBinder v2'
    generalize all_grids v2' = ag2
    obtain ⟨ag2, ag2'⟩ := ag2
    refine post_ite (fun _ => j () _ k2) (fun _ => post_ite (fun _ => j () _ ?_) (fun _ => j () _ k1))
    intro o ho
    exact (Array.mem_append.mp ho).elim (k1 o) (k2 o)
  · exact last_ok () _ _ nothing nothing

end ProjModel.Gen.iso19111.compound
