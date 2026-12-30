import ProjProofs.LemmasC
import ProjProofs.Iso.M8Last
import ProjModel.Gen.iso19111.model.s18
import ProjModel.Gen.iso19111.identify.s17

/-! # `iso19111::identify`: the search of a geodetic CRS in the registry -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.identify

open LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.factory

variable {α : Type} [Num α]

private def Step {σ : Type} (P : σ → Prop) (x : Id (ForInStep σ)) : Prop := P (@ForInStep.value σ x)

private theorem id_inv {ι σ : Type} {P : σ → Prop} {l : Array ι} {init : σ} {f : ι → σ → Id (ForInStep σ)}
    (h0 : P init) (h : ∀ a ∈ l, ∀ s, P s → Step P (f a s)) : P (show σ from forIn (m := Id) l init f) := by
  rw [← Array.forIn_toList]
  replace h : ∀ a ∈ l.toList, ∀ s, P s → Step P (f a s) := fun a ha => h a (Array.mem_toList_iff.mp ha)
  generalize l.toList = l at h
  induction l generalizing init with
  | nil => exact h0
  | cons a l ih =>
    rw [List.forIn_cons]
    have k := h a List.mem_cons_self init h0
    match e : f a init with
    | .done s' => rw [e] at k; change P s' at k; exact k
    | .yield s' => rw [e] at k; change P s' at k; exact ih k (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- Each element satisfies `G`. -/
private def Every {β : Type} (G : β → Prop) (l : Array β) : Prop := ∀ p ∈ l, G p

/-- A list given back in the middle of a loop, if any, satisfies `G`. -/
private def Early {β : Type} (G : β → Prop) (o : Option (Array β)) : Prop := ∀ l, o = some l → ∀ p ∈ l, G p

private theorem mem_push {β : Type} {G : β → Prop} {s : Array β} {o : β} (h : Every G s) (k : G o) : Every G (s.push o) := by
  intro y hy
  rcases Array.mem_push.mp hy with hy | e
  · exact h _ hy
  · rw [e]; exact k

private theorem nothing {β : Type} {G : β → Prop} : Every G #[] := fun x m => absurd m (Array.not_mem_empty x)

private theorem early_none {β : Type} {G : β → Prop} : Early G none := fun _ e => by cases e

private theorem early_some {β : Type} {G : β → Prop} {l : Array β} (h : Every G l) : Early G (some l) := fun _ e => by cases e; exact h

/-- A hit found through a datum: a CRS the registry has on it, the same as the one looked for, with 70. -/
def ByDatum (c : GeodeticCRS α) (f : AuthorityFactory α) (db : DatabaseContext α) (o : equiv.IdentifyAxisOrder) (t : String) (h : Hit α) : Prop :=
  h.confidence = 70 ∧ db_equivalent c h.crs o db = true ∧
    ∃ s k l, AuthorityFactory.create_geodetic_crs_from_datum f s k t = .ok l ∧ h.crs ∈ l

/-- A hit found through an ellipsoid: a CRS the registry has on it, whose own ellipsoid has the same parameters, with 60. -/
def ByEllipsoid (f : AuthorityFactory α) (t : String) (h : Hit α) : Prop :=
  h.confidence = 60 ∧ (∃ s k l, AuthorityFactory.create_geodetic_crs_from_ellipsoid f s k t = .ok l ∧ h.crs ∈ l) ∧
    ∃ g e, owning_frame h.crs = some g ∧ equiv.ellipsoid_parameters_match g.ellipsoid' e = true

/-- The first list is kept, and what the second has more satisfies `G`. -/
def Adds (G : Hit α → Prop) (a b : Array (Hit α)) : Prop := (∀ x ∈ a, x ∈ b) ∧ ∀ x ∈ b, x ∈ a ∨ G x

omit [Num α] in
private theorem Adds.refl {G : Hit α → Prop} (a : Array (Hit α)) : Adds G a a := ⟨fun _ h => h, fun _ h => Or.inl h⟩

omit [Num α] in
private theorem Adds.push {G : Hit α → Prop} {a b : Array (Hit α)} (h : Adds G a b) {x : Hit α} (hx : G x) : Adds G a (b.push x) :=
  ⟨fun y hy => Array.mem_push.mpr (Or.inl (h.1 y hy)), fun y hy => (Array.mem_push.mp hy).elim (h.2 y) fun e => Or.inr (by rw [e]; exact hx)⟩

omit [Num α] in
private theorem Adds.trans {G H : Hit α → Prop} {a b c : Array (Hit α)} (h : Adds G a b) (k : Adds H b c) (gh : ∀ x, H x → G x) : Adds G a c :=
  ⟨fun y hy => k.1 y (h.1 y hy), fun y hy => (k.2 y hy).elim (h.2 y) fun e => Or.inr (gh y e)⟩

omit [Num α] in
private theorem Adds.weaken {G H : Hit α → Prop} {a b : Array (Hit α)} (h : Adds G a b) (gh : ∀ x, G x → H x) : Adds H a b :=
  ⟨h.1, fun y hy => (h.2 y hy).imp_right (gh y)⟩

/-- **The search by the codes of a datum** keeps the hits it is given and adds only CRS of the registry on this datum, equivalent to the one
looked for, with 70; it says that it found something only when it has. -/
theorem n2_search_by_datum_code (c : GeodeticCRS α) (d : GeodeticReferenceFrame α) (f : AuthorityFactory α) (db : DatabaseContext α)
    (o : equiv.IdentifyAxisOrder) (t : String) (a : Array (Hit α)) :
    Adds (ByDatum c f db o t) a (search_by_datum_code c d f db o t a).2 ∧
      ((search_by_datum_code c d f db o t a).1 = true → ∃ x ∈ (search_by_datum_code c d f db o t a).2, ByDatum c f db o t x) := by
  let P : Array (Hit α) × Bool → Prop := fun s => Adds (ByDatum c f db o t) a s.1 ∧ (s.2 = true → ∃ x ∈ s.1, ByDatum c f db o t x)
  unfold search_by_datum_code
  dsimp -zeta only [Id.run, pure, bind]
  extract_lets -underBinder a0 no b9 m9
  have inv : P (b9, m9) := by
    refine id_inv (P := P) (l := d.identifiers) (init := (a0, no)) ⟨Adds.refl a, fun e => by cases e⟩ ?_
    rintro i hi ⟨b, m⟩ hs
    extract_lets -underBinder b0 m0
    split
    · rename_i l hl
      refine id_inv (P := P) (l := l) (init := (b0, m0)) hs ?_
      rintro q hq ⟨b, m⟩ hs
      extract_lets -underBinder b1 m1
      split
      · rename_i e
        have g : ByDatum c f db o t ⟨q, 70⟩ := ⟨rfl, e, _, _, _, hl, hq⟩
        exact ⟨hs.1.push g, fun _ => ⟨_, Array.mem_push_self, g⟩⟩
      · exact hs
    · exact hs
  exact inv

/-- **The search by ellipsoid** keeps the hits it is given and adds only CRS of the registry on an ellipsoid with these parameters, with 60. -/
theorem n2_search_by_ellipsoid (c : GeodeticCRS α) (d : GeodeticReferenceFrame α) (f : AuthorityFactory α) (db : DatabaseContext α)
    (o : equiv.IdentifyAxisOrder) (t : String) (a : Array (Hit α)) :
    Adds (ByEllipsoid f t) a (search_by_ellipsoid c d f db o t a) := by
  unfold search_by_ellipsoid
  dsimp -zeta only [Id.run, pure, bind]
  extract_lets -underBinder a0 es ax
  refine id_inv (P := Adds (ByEllipsoid f t) a) (l := es) (init := a0) (Adds.refl a) ?_
  intro e he s hs
  refine id_inv (P := Adds (ByEllipsoid f t) a) (l := e.identifiers) (init := s) hs ?_
  intro i hi s hs
  split
  · rename_i l hl
    refine id_inv (P := Adds (ByEllipsoid f t) a) (l := l) (init := s) hs ?_
    intro q hq s hs
    split
    · rename_i g hg
      extract_lets -underBinder m1 m2 m3
      split
      · rename_i k
        exact hs.push ⟨rfl, ⟨_, _, _, hl, hq⟩, g, e, hg, k.1.1⟩
      · exact hs
    · exact hs
  · exact hs

/-- **The search by datum, then by ellipsoid** keeps the hits it is given and adds only hits of one of the two searches. -/
theorem n2_search_by_datum_or_ellipsoid (c : GeodeticCRS α) (f : AuthorityFactory α) (db : DatabaseContext α)
    (o : equiv.IdentifyAxisOrder) (t : String) (a : Array (Hit α)) :
    Adds (fun x => ByDatum c f db o t x ∨ ByEllipsoid f t x) a (search_by_datum_or_ellipsoid c f db o t a) := by
  unfold search_by_datum_or_ellipsoid
  dsimp -zeta only [Id.run, pure, bind]
  split
  · rename_i g hg
    let G : Hit α → Prop := fun x => ByDatum c f db o t x ∨ ByEllipsoid f t x
    have byd : ∀ d b, Adds G a b → Adds G a (search_by_datum_code c d f db o t b).2 := fun d b h =>
      h.trans (n2_search_by_datum_code c d f db o t b).1 fun _ => Or.inl
    have last : ∀ b (m : Bool), Adds G a b → Adds G a (if ¬m = true then search_by_ellipsoid c g f db o t b else b) := by
      intro b m h
      split
      · exact h.trans (n2_search_by_ellipsoid c g f db o t b) fun _ => Or.inr
      · exact h
    split
    · exact byd g a (Adds.refl a)
    · split
      · refine last _ _ ?_
        refine id_inv (P := fun s : Array (Hit α) × Bool => Adds G a s.1) (init := (a, false)) (Adds.refl a) ?_
        rintro d hd ⟨b, m⟩ hs
        have k := byd d b hs
        dsimp only
        split
        · exact k
        · exact k
      · exact last _ _ (Adds.refl a)
  · exact Adds.refl a

/-- Where a geodetic CRS proposed comes from, and what its confidence says. -/
def Origin (c : GeodeticCRS α) (f : AuthorityFactory α) (p : Crs α × ℤ) : Prop :=
  hardcoded_match c (axis_order c) f.database_context = some p ∨ identify_by_code c f f.database_context (axis_order c) = some p ∨
  ∃ h : Hit α, p = (to_crs h.crs, h.confidence) ∧
    (ByDatum c f f.database_context (axis_order c) (geodetic_type c) h ∨ ByEllipsoid f (geodetic_type c) h ∨
      (∃ mode l, AuthorityFactory.create_geodetic_crs_by_name f c.name mode = .ok l ∧ h.crs ∈ l) ∧
        (h.confidence = 25 ∧ db_equivalent c h.crs (axis_order c) f.database_context = false ∨
          (h.confidence = 70 ∨ h.confidence = 90 ∨ h.confidence = 100 ∧ h.crs.name = c.name) ∧
            db_equivalent c h.crs (axis_order c) f.database_context = true))

/-- **`GeodeticCRS::identify`**: every CRS proposed is one of the three known by heart, or one the registry has under an identifier of the
CRS, on its datum, on its ellipsoid or by its name; found by name, it has 25 exactly when it is not the same CRS. -/
theorem n2_geodetic_identify (c : GeodeticCRS α) (f : AuthorityFactory α) : ∀ p ∈ c.identify_with (some f), Origin c f p := by
  unfold GeodeticCRS.identify_with
  change Every (Origin c f) _
  dsimp -zeta only [Id.run, pure, bind]
  extract_lets -underBinder db order h0 J
  let G : Hit α → Prop := fun h => Origin c f (to_crs h.crs, h.confidence)
  have single : ∀ {p}, Origin c f p → Every (Origin c f) #[p] := fun {p} h q hq => by
    have : q = p := by simpa using hq
    rw [this]; exact h
  have found : ∀ {b}, Every G b → Every G (search_by_datum_or_ellipsoid c f db order (geodetic_type c) b) := by
    intro b hb x hx
    rcases (n2_search_by_datum_or_ellipsoid c f db order (geodetic_type c) b).2 x hx with h | h | h
    · exact hb x h
    · exact Or.inr (Or.inr ⟨x, rfl, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨x, rfl, Or.inr (Or.inl h)⟩)
  have j : ∀ u, Every (Origin c f) (J u) := by
    intro u
    dsimp -zeta only [J]
    extract_lets -underBinder crs_type name last f1 f1' no back st hits1 above
    have sorted : ∀ {b}, Every G b → Every G (sort_hits c db b) := fun h p hp =>
      h p (Array.mem_toList_iff.mp ((ProjModel.M8Last.m8_sort_hits c db _).1.mem_iff.mp (Array.mem_toList_iff.mpr hp)))
    have last_ok : ∀ u b, Every G b → Every (Origin c f) (last u b) := by
      intro u b hb
      dsimp -zeta only [last]
      extract_lets -underBinder s1 s2 cut
      have cut_ok : ∀ u b, Every G b → Every (Origin c f) (cut u b) := by
        intro u b hb p hp
        obtain ⟨q, hq, rfl⟩ := Array.mem_map.mp hp
        exact hb q hq
      have hs : Every G s2 := sorted hb
      clear_value cut s2
      split
      · refine cut_ok _ _ (id_inv (P := Every G) (l := s2) (init := #[]) nothing ?_)
        intro q hq s h
        dsimp only
        split
        · exact mem_push h (hs q hq)
        · exact h
      · exact cut_ok _ _ hs
    clear_value last
    split
    · exact last_ok _ _ (found nothing)
    · split
      · split
        · rename_i p hp
          exact single (Or.inr (Or.inl hp))
        · exact last_ok _ _ nothing
      · let P : Option (Array (Crs α × ℤ)) × Array (Hit α) × Bool → Prop := fun s => Early (Origin c f) s.1 ∧ Every G s.2.1
        have inv : Early (Origin c f) back ∧ Every G st.1 := by
          refine id_inv (P := P) (l := #[NameMatch.Exact, NameMatch.Approximate]) (init := (none, h0, no)) ⟨early_none, nothing⟩ ?_
          rintro mode hm ⟨_, b, m⟩ ⟨_, hb⟩
          extract_lets -underBinder s0 b0 m0
          split
          · rename_i l hl
            extract_lets -underBinder back st b2 m2
            have inv : Early (Origin c f) back ∧ Every G st.1 := by
              refine id_inv (P := P) (l := l) (init := (none, b0, m0)) ⟨early_none, hb⟩ ?_
              rintro q hq ⟨_, b, m⟩ ⟨_, hb⟩
              have src : ∃ mode l, AuthorityFactory.create_geodetic_crs_by_name f c.name mode = .ok l ∧ q ∈ l := ⟨_, _, hl, hq⟩
              dsimp only
              split
              · rename_i e
                split
                · rename_i n
                  exact ⟨early_some (single (Or.inr (Or.inr ⟨⟨q, 100⟩, rfl, Or.inr (Or.inr ⟨src, Or.inr ⟨Or.inr (Or.inr ⟨rfl, n⟩), e⟩⟩)⟩))), hb⟩
                · refine ⟨early_none, mem_push hb (Or.inr (Or.inr ⟨_, rfl, Or.inr (Or.inr ⟨src, Or.inr ⟨?_, e⟩⟩)⟩))⟩
                  dsimp only
                  split
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl rfl
              · rename_i e
                exact ⟨early_none, mem_push hb (Or.inr (Or.inr ⟨_, rfl, Or.inr (Or.inr ⟨src, Or.inl ⟨rfl, Bool.eq_false_iff.mpr e⟩⟩)⟩))⟩
            obtain ⟨i1, i2⟩ := inv
            have i2 : Every G b2 := i2
            clear_value back b2
            split
            · exact ⟨i1, i2⟩
            · split
              · exact ⟨early_none, i2⟩
              · exact ⟨early_none, i2⟩
          · exact ⟨early_none, hb⟩
        obtain ⟨i1, i2⟩ := inv
        have i2 : Every G hits1 := i2
        clear_value back hits1
        split
        · exact i1 _ rfl
        · split
          · exact last_ok _ _ (found i2)
          · exact last_ok _ _ i2
  clear_value J
  split
  · split
    · rename_i p hp
      exact single (Or.inl hp)
    · exact j ()
  · exact j ()

end ProjModel.Gen.iso19111.identify
