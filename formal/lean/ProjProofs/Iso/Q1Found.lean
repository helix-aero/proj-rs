import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the objects found by their name -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1Found

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

private def Q1Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

private theorem q1bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → Q1Ok P (k v)) : Q1Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

private theorem q1pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Q1Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

private theorem q1ok {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Q1Ok P (Except.ok v : Except ε β) := by
  intro w hw; cases hw; exact h

private theorem q1throw {ε β : Type} {P : β → Prop} {e : ε} : Q1Ok P (throw e : Except ε β) := by
  intro w hw; cases hw

private theorem q1ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → Q1Ok P x) (h2 : ¬ c → Q1Ok P y) :
    Q1Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem q1loop {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Q1Ok (fun t => match t with | .done s => P s | .yield s => P s) (f x s)) : Q1Ok P (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) P h0 (fun _ h => h) ?_ hv
  intro i hi s t hs ht
  have := step _ (Array.getElem_mem hi) s hs t ht
  cases t <;> exact this

private theorem q1loopI {β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Id (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → (match f x s with | .done s => P s | .yield s => P s)) : P (Id.run (forIn a init f)) := by
  refine LotC.array_inv a init f (fun _ => P) P h0 (fun _ h => h) ?_
  intro i hi s hs
  have := step _ (Array.getElem_mem hi) s hs
  cases h : f a[i] s with
  | done s' => rw [h] at this; exact Or.inl ⟨s', rfl, this⟩
  | yield s' => rw [h] at this; exact Or.inr ⟨s', rfl, this⟩

private theorem q1map_error {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

private theorem q1map {ε β γ : Type} {f : β → γ} {x : Except ε β} {v : γ} (h : Except.map f x = .ok v) : ∃ b, x = .ok b ∧ v = f b := by
  cases x <;> cases h; exact ⟨_, rfl, rfl⟩

private theorem q1find {ε β γ : Type} {Q : γ → Prop} (a : Array β) (f : β → Option γ × Unit → Except ε (ForInStep (Option γ × Unit)))
    (step : ∀ x ∈ a, Q1Ok (fun t => match t with | .done s => ∀ r, s.1 = some r → Q r | .yield s => s.1 = none) (f x (none, ()))) :
    Q1Ok (fun s : Option γ × Unit => ∀ r, s.1 = some r → Q r) (forIn a (none, ()) f) := by
  intro v hv
  refine LotC.array_inv_e a _ v f (fun _ s => s.1 = none) (fun s => ∀ r, s.1 = some r → Q r) rfl (fun s h r e => by rw [h] at e; cases e) ?_ hv
  intro i hi s t hs ht
  obtain ⟨o, u⟩ := s
  cases (show o = none from hs)
  have := step _ (Array.getElem_mem hi) t ht
  cases t <;> exact this

private theorem q1if {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : β} (h1 : c → P x) (h2 : ¬ c → P y) : P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem q1weaken {ε β : Type} {P Q : β → Prop} {x : Except ε β} (h : Q1Ok P x) (imp : ∀ v, P v → Q v) : Q1Ok Q x :=
  fun v hv => imp v (h v hv)

private theorem q1bindI {β γ : Type} {Q : γ → Prop} (P : β → Prop) {x : Id β} {k : β → Id γ} (h : P (Id.run x)) (hk : ∀ s, P s → Q (Id.run (k s))) :
    Q (Id.run (x >>= k)) := hk _ h

variable {α : Type} [Num α]

private theorem q1loop2 {ε β σ : Type} {P Q : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init) (hPQ : ∀ s, P s → Q s)
    (step : ∀ x ∈ a, ∀ s, P s → Q1Ok (fun t => (∃ s, t = .done s ∧ Q s) ∨ ∃ s, t = .yield s ∧ P s) (f x s)) : Q1Ok Q (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) Q h0 hPQ ?_ hv
  intro i hi s t hs ht
  rcases step _ (Array.getElem_mem hi) s hs t ht with ⟨s', rfl, h⟩ | ⟨s', rfl, h⟩ <;> exact h

/-- Every object found by a name was built, without error, from one row that the search by name answers, for the authority and the name written in
that row; and a limit is never exceeded. A name of which one character at most remains finds nothing. -/
theorem q1_objects_from_name_matched (f : AuthorityFactory α) (name : String) (tables : Array String) (mode : NameMatch) (limit : Int)
    (load : AuthorityFactory α → NameRow → Except FactoryError (AuthorityObject α)) :
    ∀ l, f.objects_from_name_matched name tables mode limit load = .ok l → l = #[] ∨ ∃ n d rows, f.name_rows tables n mode limit d = .ok rows
      ∧ (∀ x ∈ l, ∃ r ∈ rows, load (f.child r.authority) r = .ok x.1 ∧ x.2 = r.matched_name)
      ∧ (0 < limit → (l.size : Int) ≤ limit) := by
  show Q1Ok _ _
  unfold AuthorityFactory.objects_from_name_matched
  split
  rename_i n d _
  extract_lets -underBinder canonical
  refine q1ite (fun _ => q1pure (Or.inl rfl)) (fun _ => q1bind fun rows hr => ?_)
  extract_lets -underBinder -merge rows' seen0 built0 first0 dep0 off0 al0 cl0 one0
  have good : ∀ l : Array (BuiltObject α), ((∀ b ∈ l, ∃ r ∈ rows, load (f.child r.authority) r = .ok b.object ∧ b.matched_name = r.matched_name) ∧ (0 < limit → (l.size : Int) ≤ limit)) →
      ∀ l' : Array (BuiltObject α), l'.toList.Perm l.toList →
      ((l'.map (fun item => (item.object, item.matched_name))) = #[] ∨ ∃ n d rows, f.name_rows tables n mode limit d = .ok rows
        ∧ (∀ x ∈ l'.map (fun item => (item.object, item.matched_name)), ∃ r ∈ rows, load (f.child r.authority) r = .ok x.1 ∧ x.2 = r.matched_name)
        ∧ (0 < limit → ((l'.map (fun item => (item.object, item.matched_name))).size : Int) ≤ limit)) := by
    intro l h l' p
    refine Or.inr ⟨n, d, rows, hr, ?_, ?_⟩
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp hx
      exact h.1 b (by rw [← Array.mem_toList_iff]; exact p.mem_iff.mp (Array.mem_toList_iff.mpr hb))
    · intro k
      rw [Array.size_map, ← Array.length_toList, p.length_eq, Array.length_toList]
      exact h.2 k
  refine q1bind fun s hs => ?_
  have inv := q1loop2 (P := fun s : Array String × Array (BuiltObject α) × Bool × Bool × Int × Int × Option Int × Bool =>
        (∀ b ∈ s.2.1, ∃ r ∈ rows, load (f.child r.authority) r = .ok b.object ∧ b.matched_name = r.matched_name) ∧ (0 < limit → (s.2.1.size : Int) < limit))
      (Q := fun s => (∀ b ∈ s.2.1, ∃ r ∈ rows, load (f.child r.authority) r = .ok b.object ∧ b.matched_name = r.matched_name) ∧ (0 < limit → (s.2.1.size : Int) ≤ limit))
      rows _ _ ⟨fun b hb => absurd (Array.mem_toList_iff.mpr hb) List.not_mem_nil, fun k => by simpa [built0] using k⟩ (fun s h => ⟨h.1, fun k => le_of_lt (h.2 k)⟩) ?_ s hs
  · clear hs
    extract_lets -underBinder -merge a1 built a2 a3 a4 official a5 alias' a6 one last
    have last_ok : ∀ u l, ((∀ b ∈ l, ∃ r ∈ rows, load (f.child r.authority) r = .ok b.object ∧ b.matched_name = r.matched_name) ∧ (0 < limit → (l.size : Int) ≤ limit)) →
        Q1Ok (fun l => l = #[] ∨ ∃ n d rows, f.name_rows tables n mode limit d = .ok rows
          ∧ (∀ x ∈ l, ∃ r ∈ rows, load (f.child r.authority) r = .ok x.1 ∧ x.2 = r.matched_name)
          ∧ (0 < limit → (l.size : Int) ≤ limit)) (last u l) := by
      intro u l hl
      refine q1pure (good l hl _ ?_)
      unfold Rs.sortBy
      exact List.mergeSort_perm _ _
    refine q1ite (fun _ => last_ok () _ ⟨?_, ?_⟩) (fun _ => last_ok () _ inv)
    · intro b hb
      exact inv.1 b (Array.mem_filter.mp hb).1
    · intro k
      refine le_trans ?_ (inv.2 k)
      exact_mod_cast Array.size_filter_le
  · intro row hrow s hs
    obtain ⟨W, eW⟩ : ∃ W : ForInStep (Array String × Array (BuiltObject α) × Bool × Bool × Int × Int × Option Int × Bool) → Prop, W = fun t =>
          (∃ s, t = ForInStep.done s ∧ (∀ b ∈ s.2.1, ∃ r ∈ rows, load (f.child r.authority) r = .ok b.object ∧ b.matched_name = r.matched_name) ∧ (0 < limit → (s.2.1.size : Int) ≤ limit))
          ∨ ∃ s, t = ForInStep.yield s ∧ (∀ b ∈ s.2.1, ∃ r ∈ rows, load (f.child r.authority) r = .ok b.object ∧ b.matched_name = r.matched_name) ∧ (0 < limit → (s.2.1.size : Int) < limit) := ⟨_, rfl⟩
    refine q1weaken (P := W) ?_ (fun t h => by rw [eW] at h; exact h)
    have stay : ∀ a b c d e g h, Q1Ok W (pure (ForInStep.yield (a, s.2.1, b, c, d, e, g, h)) : Except FactoryError _) := by
      intro a b c d e g h
      exact q1pure (by rw [eW]; exact Or.inr ⟨_, rfl, hs⟩)
    have stop : ∀ a b c d e g h, Q1Ok W (pure (ForInStep.done (a, s.2.1, b, c, d, e, g, h)) : Except FactoryError _) := by
      intro a b c d e g h
      exact q1pure (by rw [eW]; exact Or.inl ⟨_, rfl, hs.1, fun k => le_of_lt (hs.2 k)⟩)
    have more : ∀ o, load (f.child row.authority) row = .ok o →
        ∀ b ∈ s.2.1.push { matched_name := row.matched_name, object := o }, ∃ r ∈ rows, load (f.child r.authority) r = .ok b.object ∧ b.matched_name = r.matched_name := by
      intro o ho b hb
      rcases Array.mem_push.mp hb with hb | rfl
      · exact hs.1 b hb
      · exact ⟨row, hrow, ho, rfl⟩
    have fin : ∀ o, load (f.child row.authority) row = .ok o → ∀ a b c d e g h, Q1Ok W
        (if limit > 0 ∧ Int.ofNat (s.2.1.push { matched_name := row.matched_name, object := o }).size = limit
          then pure (ForInStep.done (a, s.2.1.push { matched_name := row.matched_name, object := o }, b, c, d, e, g, h))
          else pure (ForInStep.yield (a, s.2.1.push { matched_name := row.matched_name, object := o }, b, c, d, e, g, h)) : Except FactoryError _) := by
      intro o ho a b c d e g h
      rw [eW]
      refine q1ite (fun k => q1pure (Or.inl ⟨_, rfl, more o ho, fun _ => le_of_eq k.2⟩)) (fun k => q1pure (Or.inr ⟨_, rfl, more o ho, fun k0 => ?_⟩))
      have h1 := hs.2 k0
      have h2 : ¬ Int.ofNat (s.2.1.push { matched_name := row.matched_name, object := o }).size = limit := fun e => k ⟨k0, e⟩
      simp only [Array.size_push, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] at h2 ⊢
      omega
    clear eW
    extract_lets -underBinder -merge seen1 s1 built1 s2 first1 s3 dep1 s4 off1 s5 al1 s6 cl1 one1 key new seen2 body
    refine q1ite (fun _ => stay _ _ _ _ _ _ _) (fun _ => ?_)
    refine q1ite (fun _ => stay _ _ _ _ _ _ _) (fun _ => ?_)
    have body_ok : ∀ u a b, Q1Ok W (body u a b) := by
      intro u a b
      dsimp -zeta only [body]
      refine q1ite (fun _ => stop _ _ _ _ _ _ _) (fun _ => ?_)
      cases ho : load (f.child row.authority) row with
      | error e => exact stay _ _ _ _ _ _ _
      | ok o =>
        dsimp -zeta only
        extract_lets -underBinder -merge count
        have count_ok : ∀ u x y, Q1Ok W (count u x y) := by
          intro u x y
          dsimp -zeta only [count]
          extract_lets -underBinder -merge cls build
          have build_ok : ∀ u x y, Q1Ok W (build u x y) := fun u x y => fin o ho _ _ _ _ _ _ _
          clear_value build
          cases cl1 with
          | some kept => exact q1ite (fun _ => build_ok () _ _) (fun _ => build_ok () _ _)
          | none => exact build_ok () _ _
        clear_value count
        exact q1ite (fun _ => count_ok () _ _) (fun _ => q1ite (fun _ => count_ok () _ _) (fun _ => count_ok () _ _))
    clear_value body
    exact q1ite (fun _ => body_ok () _ _) (fun _ => body_ok () _ _)

/-- The objects without their matched names are those of the search, in the same order, and none for a name the search refuses. -/
theorem q1_objects_from_name (f : AuthorityFactory α) (name : String) (tables : Array String) (mode : NameMatch) (limit : Int)
    (load : AuthorityFactory α → NameRow → Except FactoryError (AuthorityObject α)) (l : Array (AuthorityObject α))
    (h : f.objects_from_name name tables mode limit load = .ok l) : (0 < limit → (l.size : Int) ≤ limit)
      ∧ ∀ o ∈ l, ∃ n d rows, f.name_rows tables n mode limit d = .ok rows ∧ ∃ r ∈ rows, load (f.child r.authority) r = .ok o := by
  unfold AuthorityFactory.objects_from_name at h
  obtain ⟨m, hm, h⟩ := LotC.bind_eq_ok h
  cases h
  rcases q1_objects_from_name_matched f name tables mode limit load m hm with rfl | ⟨n, d, rows, hr, made, size⟩
  · exact ⟨fun k => by simpa using le_of_lt k, fun o ho => absurd ho (by simp)⟩
  · refine ⟨fun k => by simpa using size k, fun o ho => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp ho
    obtain ⟨r, hr', e, _⟩ := made x hx
    exact ⟨n, d, rows, hr, r, hr', e⟩

/-- Each vertical CRS found by its name is one that the factory builds, without error, for the code of a row of the search in the table of the
vertical CRSs. -/
theorem q1_create_vertical_crs_by_name (f : AuthorityFactory α) (name : String) (mode : NameMatch) :
    ∀ l, f.create_vertical_crs_by_name name mode = .ok l → ∀ c ∈ l, ∃ n d rows, f.name_rows #["vertical_crs"] n mode 0 d = .ok rows
      ∧ ∃ r ∈ rows, (f.child r.authority).create_vertical_crs r.code = .ok c := by
  show Q1Ok _ _
  unfold AuthorityFactory.create_vertical_crs_by_name
  refine q1bind fun found hf => q1bind fun l hl => q1pure ?_
  have made := (q1_objects_from_name f name _ mode 0 _ found hf).2
  refine q1loop (P := fun l : Array (VerticalCRS α) => ∀ c ∈ l, ∃ n d rows, f.name_rows #["vertical_crs"] n mode 0 d = .ok rows
      ∧ ∃ r ∈ rows, (f.child r.authority).create_vertical_crs r.code = .ok c) found _ _ (fun c hc => absurd (Array.mem_toList_iff.mpr hc) List.not_mem_nil) ?_ l hl
  intro o ho s hs
  dsimp only
  split
  · rename_i crs
    refine q1pure ?_
    intro c hc
    rcases Array.mem_push.mp hc with hc | rfl
    · exact hs c hc
    · obtain ⟨n, d, rows, hr, r, hr', e⟩ := made _ ho
      obtain ⟨c', e, h⟩ := q1map e
      cases h
      exact ⟨n, d, rows, hr, r, hr', e⟩
  · exact q1pure hs

/-- Each geodetic CRS found by its name is one that the factory builds, without error, for the code of a row of the search in the table of the
geodetic CRSs. -/
theorem q1_create_geodetic_crs_by_name (f : AuthorityFactory α) (name : String) (mode : NameMatch) :
    ∀ l, f.create_geodetic_crs_by_name name mode = .ok l → ∀ c ∈ l, ∃ n d rows, f.name_rows #["geodetic_crs"] n mode 0 d = .ok rows
      ∧ ∃ r ∈ rows, (f.child r.authority).create_geodetic_crs r.code = .ok c := by
  show Q1Ok _ _
  unfold AuthorityFactory.create_geodetic_crs_by_name
  refine q1bind fun found hf => q1bind fun l hl => q1pure ?_
  have made := (q1_objects_from_name f name _ mode 0 _ found hf).2
  refine q1loop (P := fun l : Array (GeodeticCRS α) => ∀ c ∈ l, ∃ n d rows, f.name_rows #["geodetic_crs"] n mode 0 d = .ok rows
      ∧ ∃ r ∈ rows, (f.child r.authority).create_geodetic_crs r.code = .ok c) found _ _ (fun c hc => absurd (Array.mem_toList_iff.mpr hc) List.not_mem_nil) ?_ l hl
  intro o ho s hs
  dsimp only
  split
  · rename_i crs
    refine q1pure ?_
    intro c hc
    rcases Array.mem_push.mp hc with hc | rfl
    · exact hs c hc
    · obtain ⟨n, d, rows, hr, r, hr', e⟩ := made _ ho
      obtain ⟨c', e, h⟩ := q1map e
      cases h
      exact ⟨n, d, rows, hr, r, hr', e⟩
  · exact q1pure hs

/-- Each compound CRS found by its name is one that the factory builds, without error, for the code of a row of the search in the table of the
compound CRSs. -/
theorem q1_create_compound_crs_by_name (f : AuthorityFactory α) (name : String) (mode : NameMatch) :
    ∀ l, f.create_compound_crs_by_name name mode = .ok l → ∀ c ∈ l, ∃ n d rows, f.name_rows #["compound_crs"] n mode 0 d = .ok rows
      ∧ ∃ r ∈ rows, (f.child r.authority).create_compound_crs r.code = .ok c := by
  show Q1Ok _ _
  unfold AuthorityFactory.create_compound_crs_by_name
  refine q1bind fun found hf => q1bind fun l hl => q1pure ?_
  have made := (q1_objects_from_name f name _ mode 0 _ found hf).2
  refine q1loop (P := fun l : Array (CompoundCRS α) => ∀ c ∈ l, ∃ n d rows, f.name_rows #["compound_crs"] n mode 0 d = .ok rows
      ∧ ∃ r ∈ rows, (f.child r.authority).create_compound_crs r.code = .ok c) found _ _ (fun c hc => absurd (Array.mem_toList_iff.mpr hc) List.not_mem_nil) ?_ l hl
  intro o ho s hs
  dsimp only
  split
  · rename_i crs
    refine q1pure ?_
    intro c hc
    rcases Array.mem_push.mp hc with hc | rfl
    · exact hs c hc
    · obtain ⟨n, d, rows, hr, r, hr', e⟩ := made _ ho
      obtain ⟨c', e, h⟩ := q1map e
      cases h
      exact ⟨n, d, rows, hr, r, hr', e⟩
  · exact q1pure hs

/-- Each projected CRS found by its name comes with the name that matched, the one written in a row of the search in the table of the projected
CRSs, and it is the one built, without error, for the code of that row. -/
theorem q1_create_projected_crs_by_name_matched (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (name : String) (mode : NameMatch) :
    ∀ l, AuthorityFactory.create_projected_crs_by_name_matched.once r f name mode = .ok l → ∀ c ∈ l, ∃ n d rows, f.name_rows #["projected_crs"] n mode 0 d = .ok rows
      ∧ ∃ w ∈ rows, (r ()).part1.iso19111_factory_AuthorityFactory_create_projected_crs (f.child w.authority) w.code = .ok c.1 ∧ c.2 = w.matched_name := by
  show Q1Ok _ _
  unfold AuthorityFactory.create_projected_crs_by_name_matched.once
  refine q1bind fun found hf => q1bind fun l hl => q1pure ?_
  have made := q1_objects_from_name_matched f name _ mode 0 _ found hf
  refine q1loop (P := fun l : Array (ProjectedCRS α × String) => ∀ c ∈ l, ∃ n d rows, f.name_rows #["projected_crs"] n mode 0 d = .ok rows
      ∧ ∃ w ∈ rows, (r ()).part1.iso19111_factory_AuthorityFactory_create_projected_crs (f.child w.authority) w.code = .ok c.1 ∧ c.2 = w.matched_name) found _ _
      (fun c hc => absurd (Array.mem_toList_iff.mpr hc) List.not_mem_nil) ?_ l hl
  rintro ⟨o, m⟩ ho s hs
  dsimp only
  split
  · rename_i crs
    refine q1pure ?_
    intro c hc
    rcases Array.mem_push.mp hc with hc | rfl
    · exact hs c hc
    · rcases made with rfl | ⟨n, d, rows, hr, made, _⟩
      · exact absurd (Array.mem_toList_iff.mpr ho) List.not_mem_nil
      · obtain ⟨w, hw, e, h2⟩ := made _ ho
        obtain ⟨c', e, h⟩ := q1map e
        cases h
        exact ⟨n, d, rows, hr, w, hw, e, h2⟩
  · exact q1pure hs

/-- The public search by name gives objects that were each loaded from a row of the tables of the kinds asked for, and never more than the limit. -/
theorem q1_create_objects_from_name (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (name : String) (types : Array ObjectType)
    (mode : NameMatch) (limit : Int) (l : Array (AuthorityObject α)) (h : AuthorityFactory.create_objects_from_name.once r f name types mode limit = .ok l) :
    (0 < limit → (l.size : Int) ≤ limit) ∧ ∀ o ∈ l, ∃ n d rows, f.name_rows (name_keys (α := α) types name) n mode limit d = .ok rows
      ∧ ∃ w ∈ rows, (r ()).part1.iso19111_factory_load_named (f.child w.authority) w types = .ok o :=
  q1_objects_from_name f name _ mode limit _ l h

end ProjModel.Q1Found
