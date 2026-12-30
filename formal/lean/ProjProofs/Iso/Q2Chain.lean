import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # The reader of WKT: chains of operations, bound CRSs, and the kinds of object -/

namespace ProjModel.Q2Chain

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import LotA

variable {α : Type} [Num α]

set_option linter.unusedSimpArgs false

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

/-! ## A chain of operations -/

private theorem q2_direction_size (s : Crs α) (l : Array (ConcatenatedStep α)) (i : Int) :
    (fix_transformation_direction (α := α) s l i).size = l.size := by
  unfold fix_transformation_direction
  simp only [Id.run, pure, bind]
  repeat' split
  all_goals simp only [LotC.setIdx_size]

private theorem q2_ends_size (s t : Crs α) (l : Array (ConcatenatedStep α)) : (fix_axis_order_ends (α := α) s t l).size = l.size := by
  unfold fix_axis_order_ends
  simp only [Id.run, pure, bind]
  repeat' split
  all_goals simp only [LotC.setIdx_size]

private theorem q2_intermediate_size (l : Array (ConcatenatedStep α)) (i : Int) :
    (fix_intermediate_conversion (α := α) l i).size = l.size := by
  unfold fix_intermediate_conversion
  simp only [Id.run, pure, bind]
  repeat' split
  all_goals simp only [LotC.setIdx_size]

private theorem q2_fix_steps_size (s t : Crs α) (l : Array (ConcatenatedStep α)) : (fix_steps (α := α) s t l).size = l.size := by
  rw [← q2_ends_size s t l]
  unfold fix_steps
  simp only [Id.run, pure, bind]
  generalize fix_axis_order_ends (α := α) s t l = l
  refine LotC.array_inv _ _ _ (fun _ (m : Array (ConcatenatedStep α)) => m.size = l.size)
    (fun (m : Array (ConcatenatedStep α)) => m.size = l.size) rfl (fun _ h => h) ?_
  intro i hi m hm
  refine .inr ?_
  repeat' split
  all_goals exact ⟨_, rfl, by simp only [q2_direction_size, q2_intermediate_size, LotC.setIdx_size, hm]⟩

private theorem q2_count {ι σ β ε : Type} (l : List ι) (f : ι → σ × Array β → Except ε (ForInStep (σ × Array β))) (p : ι → Bool)
    (hf : ∀ a s r, f a s = .ok r → ∃ s', r = .yield s' ∧ s'.2.size = s.2.size + (if p a = true then 1 else 0)) (s t : σ × Array β)
    (h : forIn l s f = .ok t) : t.2.size = s.2.size + l.countP p := by
  induction l generalizing s with
  | nil => cases h; simp
  | cons a l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, h1, h⟩ := q2_bind_ok h
    obtain ⟨s', rfl, h2⟩ := hf a s r h1
    have := ih s' h
    rw [this, h2, List.countP_cons]; omega

/-- **A chain read has one step for each `STEP` of its node, and at least two**; its two ends are those the node says, and none
when it does not say them. -/
theorem q2_build_concatenated (p q : WktParser α) (n : WktNode) (c : ConcatenatedOperation α)
    (h : WktParser.build_concatenated (α := α) p n = .ok (c, q)) :
    c.steps.size = n.children.toList.countP (fun k => ci_eq (α := α) k.value "STEP") ∧ 2 ≤ c.steps.size ∧
      c.source.isSome = (WktNode.child (α := α) n #["SOURCECRS"]).isSome ∧ c.target.isSome = (WktNode.child (α := α) n #["TARGETCRS"]).isSome := by
  unfold WktParser.build_concatenated at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.build_concatenated.once at h
  obtain ⟨⟨x, p1⟩, -, h⟩ := q2_bind_ok h
  obtain ⟨⟨p2, steps⟩, h1, h⟩ := q2_bind_ok h
  have sz : steps.size = n.children.toList.countP (fun k => ci_eq (α := α) k.value "STEP") := by
    rw [← Array.forIn_toList] at h1
    have := q2_count _ _ (fun k => ci_eq (α := α) k.value "STEP") ?_ _ _ h1
    · simpa using this
    · intro a s r e
      dsimp only at e
      refine q2_ite e (fun k e => ?_) (fun k e => ?_)
      · simp only [k, ite_true]
        obtain ⟨i, -, e⟩ := q2_bind_ok e
        obtain ⟨⟨o, p3⟩, -, e⟩ := q2_bind_ok e
        dsimp only at e
        split at e <;> cases e
        all_goals exact ⟨_, rfl, by simp⟩
      · simp only [k]
        cases e
        exact ⟨_, rfl, by simp⟩
  dsimp only at h
  refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
  have k : 2 ≤ steps.size := by simp only [Int.ofNat_eq_natCast] at k; omega
  refine q2_ite h (fun s h => ?_) (fun s h => ?_)
  · obtain ⟨y, -, h⟩ := q2_bind_ok h
    refine q2_ite h (fun t h => ?_) (fun t h => ?_)
    · obtain ⟨z, -, h⟩ := q2_bind_ok h
      obtain ⟨u, -, h⟩ := q2_bind_ok h
      cases h
      refine ⟨(q2_fix_steps_size _ _ _).trans sz, ?_, s.symm, t.symm⟩
      show 2 ≤ (fix_steps (α := α) _ _ steps).size
      rw [q2_fix_steps_size]; exact k
    · obtain ⟨u, -, h⟩ := q2_bind_ok h
      cases h
      exact ⟨sz, k, s.symm, (Bool.eq_false_iff.mpr t).symm⟩
  · refine q2_ite h (fun t h => ?_) (fun t h => ?_)
    · obtain ⟨z, -, h⟩ := q2_bind_ok h
      obtain ⟨u, -, h⟩ := q2_bind_ok h
      cases h
      exact ⟨sz, k, (Bool.eq_false_iff.mpr s).symm, t.symm⟩
    · obtain ⟨u, -, h⟩ := q2_bind_ok h
      cases h
      exact ⟨sz, k, (Bool.eq_false_iff.mpr s).symm, (Bool.eq_false_iff.mpr t).symm⟩

/-! ## The kinds of object -/

/-- The keywords a node of WKT may have at the top of a text, but for those of a geodetic CRS. -/
def objects : List String := ["PROJCS", "PROJCRS", "PROJECTEDCRS", "VERTCRS", "VERTICALCRS", "VERT_CS", "VERTCS", "COMPOUNDCRS", "COMPD_CS",
  "BOUNDCRS", "ENGCRS", "ENGINEERINGCRS", "LOCAL_CS", "TIMECRS", "PARAMETRICCRS", "DERIVEDPROJCRS", "TDATUM", "TIMEDATUM", "PDATUM",
  "PARAMETRICDATUM", "AUTHORITY", "ID", "ENSEMBLE", "VDATUM", "VERT_DATUM", "VERTICALDATUM", "VRF", "EDATUM", "ENGINEERINGDATUM", "ELLIPSOID",
  "SPHEROID", "CONVERSION", "COORDINATEOPERATION", "POINTMOTIONOPERATION", "CONCATENATEDOPERATION"]

/-- **A keyword that is not known is refused**, whatever the node holds: nothing is guessed. -/
theorem q2_build_object (p q : WktParser α) (n : WktNode) (o : WktObject α) (h : WktParser.build_object (α := α) p n = .ok (o, q)) :
    is_geodetic_keyword (α := α) n.value = true ∨ ∃ k ∈ objects, ci_eq (α := α) n.value k = true := by
  by_contra c
  push Not at c
  obtain ⟨c0, c⟩ := c
  unfold objects at c
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at c
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29,
    c30, c31, c32, c33, c34, c35⟩ := c
  unfold WktParser.build_object at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.build_object.once at h
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28,
    c29, c30, c31, c32, c33, c34, c35, or_self, ite_false] at h
  cases h

end ProjModel.Q2Chain
