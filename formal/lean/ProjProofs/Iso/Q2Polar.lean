import ProjProofs.LemmasA
import ProjModel.Gen.crs.s15

/-! # The polar stereographic projection of WKT 1: which variant it is read as -/

namespace ProjModel.Q2Polar

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import LotA

variable {α : Type} [Num α]

private theorem q2_bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

private theorem q2_okOr {ε β : Type} {x : Option β} {e : ε} {b : β} (h : Rs.okOr x e = .ok b) : x = some b := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

private theorem q2_map_ok {ε β γ : Type} {x : Except ε β} {f : β → γ} {c : γ} (h : Except.map f x = .ok c) : ∃ b, x = .ok b ∧ f b = c := by
  cases x with
  | error e => cases h
  | ok b => cases h; exact ⟨b, rfl, rfl⟩

private theorem q2_ite {β : Type} {P c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x)
    (h1 : c → a = x → P) (h2 : ¬ c → b = x → P) : P := by
  by_cases k : c
  · exact h1 k ((ite_eq_left k).symm.trans h)
  · exact h2 k ((ite_eq_right k).symm.trans h)


private theorem q2_bind {β γ : Type} {G : Prop} (P : β → Prop) {x : Id β} {f : β → Id γ} {r : γ} (h : (x >>= f) = r) (hx : P x)
    (k : ∀ s, P s → f s = r → G) : G := k x hx h


/-- The latitude of origin is a standard parallel: there is one, and no scale factor other than one. -/
def VariantB (l : Array (Parameter α)) : Prop :=
  (∃ x ∈ l, ci_eq (α := α) (Parameter.name' (α := α) x) "latitude_of_origin" = true) ∧
    ∀ x ∈ l, ci_eq (α := α) (Parameter.name' (α := α) x) "scale_factor" = true → is_one_measure (α := α) x = true

/-- The method chosen without the tables of ESRI. -/
def Chosen (l : Array (Parameter α)) (m : OperationMethod α) : Prop :=
  (VariantB l → m.name = "Polar Stereographic (variant B)" ∧ m.code = "9829") ∧
  (¬ VariantB l → latitude_near_pole (α := α) l = true → m.name = "Polar Stereographic (variant A)" ∧ m.code = "9810") ∧
  (¬ VariantB l → latitude_near_pole (α := α) l = false → m.code = "")

theorem q2_polar_stereographic (p q : WktParser α) (n j : WktNode) (lin ang : UnitOfMeasure α) (u : esri_parammap.ReferenceSurface) (c : Conversion α)
    (hm : ci_eq (α := α) (strip_quotes (α := α) (Rs.idx j.children 0)) "Polar_Stereographic" = true)
    (h : WktParser.build_wkt1_projection (α := α) p n j lin ang u = .ok (c, q)) :
    ∃ l r, WktParser.parameters_of (α := α) p n lin ang .Wkt = .ok (l, r) ∧
      (((r.esri = true ∨ r.maybe_esri = true) ∧ ∃ m w g s, WktParser.conversion_from_esri (α := α) r n m w (lin, ang) u g = .ok (some c, s)) ∨
        Chosen l c.method) := by
  have e : ∀ k, ci_eq (α := α) (strip_quotes (α := α) (Rs.idx j.children 0)) k = ci_eq (α := α) "Polar_Stereographic" k := by
    intro k
    unfold ci_eq Rs.eqIgnoreCase at hm ⊢
    rw [beq_iff_eq] at hm
    rw [hm]
  have f1 : ci_eq (α := α) "Polar_Stereographic" "Transverse_Mercator" = false := by show Rs.eqIgnoreCase _ _ = false; decide
  have f2 : ci_eq (α := α) "Polar_Stereographic" "Transverse_Mercator_South_Orientated" = false := by show Rs.eqIgnoreCase _ _ = false; decide
  have f3 : ci_eq (α := α) "Polar_Stereographic" "Mercator_1SP" = false := by show Rs.eqIgnoreCase _ _ = false; decide
  have f4 : ci_eq (α := α) "Polar_Stereographic" "Krovak" = false := by show Rs.eqIgnoreCase _ _ = false; decide
  have f5 : ci_eq (α := α) "Polar_Stereographic" "Polar_Stereographic" = true := by show Rs.eqIgnoreCase _ _ = true; decide
  unfold WktParser.build_wkt1_projection at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.build_wkt1_projection.once at h
  dsimp (config := { zeta := false, zetaDelta := false }) only at h
  extract_lets s0 m0 cn m1 neg jN neg1 m2 jB jA at h
  have em : ∀ k, ci_eq (α := α) m0 k = ci_eq (α := α) "Polar_Stereographic" k := e
  refine q2_ite h (fun _ h => by cases h) (fun _ h => ?_)
  unfold jA at h
  refine q2_ite h (fun k _ => absurd ((em _).trans f5) k.2) (fun _ h => ?_)
  unfold jB at h
  obtain ⟨x, hl, h⟩ := q2_bind_ok h
  refine ⟨x.1, x.2, hl, ?_⟩
  extract_lets s1 l1 vb jC jD lB at h
  have hvb : vb = true ↔ VariantB (α := α) x.1 := by
    show ((ci_eq (α := α) m0 "Polar_Stereographic" && x.1.any _) && (x.1.filter _).all _) = true ↔ _
    rw [em, f5, Bool.true_and, Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true']
    unfold VariantB
    refine and_congr Iff.rfl ⟨fun h x hx k => h x (Array.mem_filter.mpr ⟨hx, k⟩), fun h x hx => ?_⟩
    obtain ⟨a, b⟩ := Array.mem_filter.mp hx
    exact h x a b
  suffices hC : ∀ ps : Array (Parameter α), (vb = false → ps = x.1) → jC () m0 ps = .ok (c, q) → 
      ((x.2.esri = true ∨ x.2.maybe_esri = true) ∧ ∃ m w g s, WktParser.conversion_from_esri (α := α) x.2 n m w (lin, ang) u g = .ok (some c, s)) ∨
        Chosen x.1 c.method by
    clear_value jC vb
    have hD : ∀ ps : Array (Parameter α), (vb = false → ps = x.1) → jD () ps = .ok (c, q) → 
        ((x.2.esri = true ∨ x.2.maybe_esri = true) ∧ ∃ m w g s, WktParser.conversion_from_esri (α := α) x.2 n m w (lin, ang) u g = .ok (some c, s)) ∨
          Chosen x.1 c.method := by
      intro ps k h
      unfold jD at h
      exact q2_ite h (fun k _ => absurd (((em _).trans f1).symm.trans k.2) Bool.false_ne_true) (fun _ h => hC ps k h)
    refine q2_ite h (fun k h => hD _ (fun k' => ?_) h) (fun _ h => hD _ (fun _ => rfl) h)
    rw [k] at k'; cases k'
  clear h
  intro ps hps h
  unfold jC at h
  clear_value vb
  extract_lets so ori jE at h
  suffices hE : ∀ s, jE () s = .ok (c, q) → Chosen x.1 c.method by
    clear_value jE
    refine q2_ite h (fun k h => ?_) (fun _ h => .inr (hE _ h))
    obtain ⟨⟨a, s'⟩, h1, h⟩ := q2_bind_ok h
    dsimp only at h
    cases a with
    | none => exact .inr (hE _ h)
    | some a => cases h; exact .inl ⟨k.2, m0, cn, _, _, h1⟩
  clear h
  intro s h
  unfold jE at h
  clear jE
  extract_lets jF at h
  refine q2_ite h (fun k _ => absurd (((em _).trans f3).symm.trans k.1) Bool.false_ne_true) (fun _ h' => ?_)
  clear h
  unfold jF at h'
  clear jF
  extract_lets jG at h'
  refine q2_ite h' (fun k _ => absurd (((em _).trans f3).symm.trans k.1) Bool.false_ne_true) (fun _ h => ?_)
  clear h'
  unfold jG at h
  clear jG
  extract_lets va amb mn cd jH pA at h
  have key : (vb = true ∧ mn = "Polar Stereographic (variant B)" ∧ cd = "9829") ∨
      (vb = false ∧ latitude_near_pole (α := α) x.1 = true ∧ mn = "Polar Stereographic (variant A)" ∧ cd = "9810") ∨
      (vb = false ∧ latitude_near_pole (α := α) x.1 = false ∧ amb = true ∧ cd = "") := by
    have va' : va = (!vb && latitude_near_pole (α := α) ps) := by
      show (ci_eq (α := α) m0 "Polar_Stereographic" && !vb && latitude_near_pole (α := α) ps) = _
      rw [em, f5, Bool.true_and]
    have amb' : amb = (!vb && !va) := by
      show (ci_eq (α := α) m0 "Polar_Stereographic" && !vb && !va) = _
      rw [em, f5, Bool.true_and]
    have kr : ¬ (ci_eq (α := α) m0 "Krovak" = true ∧ ¬ axes_are (α := α) n "SOUTH" "WEST" = true) := by
      rw [em, f4]; exact fun k => absurd k.1 Bool.false_ne_true
    subst mn cd
    clear_value va amb
    cases vb with
    | true => exact .inl ⟨rfl, rfl, rfl⟩
    | false =>
      rw [hps rfl] at va'
      cases k : latitude_near_pole (α := α) x.1 with
      | true => rw [k] at va'; subst va'; exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
      | false =>
        rw [k] at va'; subst va'; subst amb'
        refine .inr (.inr ⟨rfl, rfl, rfl, ?_⟩)
        rw [ite_eq_right kr]; rfl
  clear_value mn cd va amb pA
  have hH : ∀ ps', jH () ps' = .ok (c, q) → c.method.name = (if cd.isEmpty = true then m0 else mn) ∧ c.method.code = cd := by
    clear h
    intro ps' h
    unfold jH at h
    clear jH
    extract_lets jI at h
    refine q2_ite h (fun k _ => ?_) (fun _ h' => ?_)
    · rcases key with k' | k' | k'
      · rw [k'.2.2] at k; exact absurd k.1 (by decide)
      · rw [k'.2.2.2] at k; exact absurd k.1 (by decide)
      · exact absurd k'.2.2.1 k.2
    · clear h
      unfold jI at h'
      clear jI
      extract_lets se jJ at h'
      have hJ : ∀ nm, jJ () nm = .ok (c, q) → c.method.name = nm ∧ c.method.code = cd := by
        clear h'
        intro nm h
        unfold jJ at h
        clear jJ
        obtain ⟨pp, -, h⟩ := q2_bind_ok h
        extract_lets pn jK at h
        have hK : ∀ s ps, jK () s ps = .ok (c, q) → c.method.name = nm ∧ c.method.code = cd := by
          intro s ps h
          unfold jK at h
          cases h
          exact ⟨rfl, rfl⟩
        clear_value jK
        refine q2_ite h (fun _ h => ?_) (fun _ h => hK _ _ h)
        obtain ⟨s2, -, h⟩ := q2_bind_ok h
        exact hK _ _ h
      clear_value jJ
      refine q2_ite h' (fun k h => ?_) (fun k h => ?_)
      · rw [ite_eq_right k]; exact hJ _ h
      · rw [ite_eq_left (not_not.mp k)]; exact hJ _ h
  have fin : c.method.name = (if cd.isEmpty = true then m0 else mn) ∧ c.method.code = cd := by
    clear_value jH
    exact q2_ite h (fun _ h => hH _ h) (fun _ h => hH _ h)
  clear h hH
  refine ⟨fun v => ?_, fun v k => ?_, fun v k => ?_⟩
  · rcases key with k' | k' | k'
    · rw [fin.1, fin.2, k'.2.1, k'.2.2]; exact ⟨rfl, rfl⟩
    · exact absurd (hvb.mpr v) (by rw [k'.1]; exact Bool.false_ne_true)
    · exact absurd (hvb.mpr v) (by rw [k'.1]; exact Bool.false_ne_true)
  · rcases key with k' | k' | k'
    · exact absurd (hvb.mp k'.1) v
    · rw [fin.1, fin.2, k'.2.2.1, k'.2.2.2]; exact ⟨rfl, rfl⟩
    · rw [k] at k'; exact absurd k'.2.1 (by decide)
  · rcases key with k' | k' | k'
    · exact absurd (hvb.mp k'.1) v
    · rw [k] at k'; exact absurd k'.2.1 (by decide)
    · rw [fin.2, k'.2.2.2]

end ProjModel.Q2Polar
