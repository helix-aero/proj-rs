import ProjProofs.LemmasC
import ProjModel.Gen.proj_iso.s04
import ProjModel.Gen.projections.webmerc_batch.s02
import ProjModel.Gen.engine.plan.s02
import ProjModel.Gen.engine.s03
import ProjModel.Gen.proj.s05

/-! # The program of a transform for the GPU, from its steps -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ProjModel.W1Lower

open Gen.gpu.program Gen.engine Gen.engine.plan Gen.proj

variable {α : Type} [Num α]

/-- What adds operations to a program: it answers `b` and writes `ops` at the end, whatever the program holds before. -/
def Lowers (f : GpuProgram α → Bool × GpuProgram α) (b : Bool) (ops : Array (GpuOp α)) : Prop :=
  ∀ p, f p = (b, ⟨p.ops ++ ops⟩)

/-- One element of a plan. -/
def one (e : Exec α) (p : GpuProgram α) : Bool × GpuProgram α :=
  match e with
  | .Forward step => step.lower_gpu .Forward p
  | .Inverse step => step.lower_gpu .Inverse p
  | .Affine affine => affine.lower_gpu p

/-- The elements in order, up to the first that has no operation. -/
def all : List (Exec α) → GpuProgram α → Bool × GpuProgram α
  | [], p => (true, p)
  | e :: l, p => if (one e p).1 = true then all l (one e p).2 else (false, (one e p).2)

/-- Whatever the steps are: a plan is given to them in order, each after what the ones before wrote, and stops at the first that says no; it says yes exactly when
all of them did. -/
theorem w1_plan (plan : Array (Exec α)) (p : GpuProgram α) : Gen.engine.plan.lower_gpu plan p = all plan.toList p := by
  unfold Gen.engine.plan.lower_gpu
  dsimp only
  rw [← Array.forIn_toList]
  suffices H : ∀ (l : List (Exec α)) (p : GpuProgram α) (f : Exec α → Option (Bool × GpuProgram α) × GpuProgram α → Id (ForInStep (Option (Bool × GpuProgram α) × GpuProgram α)))
      (k : Option (Bool × GpuProgram α) × GpuProgram α → Id (Bool × GpuProgram α)), (∀ r q, k (some r, q) = r) → (∀ q, k (none, q) = (true, q)) →
      (∀ e q, f e (none, q) = if (one e q).1 = true then .yield (none, (one e q).2) else .done (some (false, (one e q).2), (one e q).2)) →
      Id.run (forIn l (none, p) f >>= k) = all l p by
    refine H plan.toList p _ _ (fun r q => rfl) (fun q => rfl) ?_
    intro e q
    by_cases h : (one e q).1 = true
    · rw [if_pos h]
      cases e <;> simp only [one] at h ⊢ <;> rw [if_neg (not_not.2 h)] <;> rfl
    · rw [if_neg h]
      cases e <;> simp only [one] at h ⊢ <;> rw [if_pos h] <;> rfl
  intro l
  induction l with
  | nil => intro p f k h1 h2 hf; exact h2 p
  | cons e l ih =>
    intro p f k h1 h2 hf
    rw [List.forIn_cons, hf, all]
    by_cases h : (one e p).1 = true
    · rw [if_pos h, if_pos h]
      exact ih _ f k h1 h2 hf
    · rw [if_neg h, if_neg h]
      exact h1 _ _

/-- The elements of a plan before the first that has no operation, that one with them. -/
def upTo (b : Exec α → Bool) : List (Exec α) → List (Exec α)
  | [] => []
  | e :: l => if b e = true then e :: upTo b l else [e]

/-- When each step only adds its own operations at the end: a plan has a program exactly when all its steps have one, and the program is then the old one followed by
the operations of each step, in the order of the plan. -/
theorem w1_plan_appends (plan : Array (Exec α)) (b : Exec α → Bool) (ops : Exec α → Array (GpuOp α)) (h : ∀ e ∈ plan, Lowers (one e) (b e) (ops e)) :
    Lowers (Gen.engine.plan.lower_gpu plan) (plan.all b) ((upTo b plan.toList).map ops).toArray.flatten ∧
      (plan.all b = true → upTo b plan.toList = plan.toList) := by
  have H : ∀ (l : List (Exec α)), (∀ e ∈ l, Lowers (one e) (b e) (ops e)) → ∀ p, all l p = (l.all b, ⟨p.ops ++ ((upTo b l).map ops).toArray.flatten⟩) := by
    intro l
    induction l with
    | nil => intro _ p; simp [all, upTo]
    | cons e l ih =>
      intro h p
      rw [all, h e (by simp) p]
      dsimp only
      by_cases hb : b e = true
      · rw [if_pos hb, ih (fun x hx => h x (by simp [hx]))]
        simp only [upTo, hb, if_true, List.all_cons, Bool.true_and, List.map_cons, Prod.mk.injEq, true_and, GpuProgram.mk.injEq]
        apply Array.toList_inj.1
        simp
      · rw [if_neg hb]
        simp only [upTo, hb, List.all_cons, if_false, List.map_cons, List.map_nil, Prod.mk.injEq, GpuProgram.mk.injEq]
        refine ⟨by simp, ?_⟩
        apply Array.toList_inj.1
        simp
  refine ⟨fun p => ?_, fun hb => ?_⟩
  · rw [w1_plan, H _ (fun e he => h e (by simpa using he))]
    simp
  · have : ∀ l : List (Exec α), l.all b = true → upTo b l = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons e l ih =>
        intro h
        simp only [List.all_cons, Bool.and_eq_true] at h
        rw [upTo, if_pos h.1, ih h.2]
    exact this _ (by simpa using hb)

/-- A scaling of the axes has an operation exactly when it leaves the first two axes in place or exchanges them; the operation carries the two factors. -/
theorem w1_affine (a : Affine α) :
    Lowers (one (.Affine a))
      (decide ((Rs.idx a.src 0 = 0 ∧ Rs.idx a.src 1 = 1) ∨ (Rs.idx a.src 0 = 1 ∧ Rs.idx a.src 1 = 0)))
      (if Rs.idx a.src 0 = 0 ∧ Rs.idx a.src 1 = 1 then #[⟨.Affine, .No, #[Rs.idx a.mul 0, Rs.idx a.mul 1]⟩]
        else if Rs.idx a.src 0 = 1 ∧ Rs.idx a.src 1 = 0 then #[⟨.Affine, .Yes, #[Rs.idx a.mul 0, Rs.idx a.mul 1]⟩] else #[]) := by
  intro p
  unfold one Affine.lower_gpu
  dsimp only
  by_cases h1 : Rs.idx a.src 0 = 0 ∧ Rs.idx a.src 1 = 1
  · rw [if_pos ⟨rfl, h1.1, h1.2⟩, if_pos h1]
    simp only [h1]
    rfl
  · rw [if_neg (fun h => h1 ⟨h.2.1, h.2.2⟩), if_neg h1]
    by_cases h2 : Rs.idx a.src 0 = 1 ∧ Rs.idx a.src 1 = 0
    · rw [if_pos ⟨rfl, h2.1, h2.2⟩, if_pos h2]
      simp only [h2]
      rfl
    · rw [if_neg (fun h => h2 ⟨h.2.1, h.2.2⟩), if_neg h2]
      simp only [h1, h2, or_self, decide_false]
      cases p
      simp

/-- By definition: a step without a GPU path answers no and leaves the program, and a projection without a GPU kernel has none. -/
theorem w1_defaults (step : Step α) (kernel : Kernel α) (way : Direction) :
    Lowers (Step.lower_gpu' step way) false #[] ∧ Kernel.gpu_kernel' kernel way = none := by
  refine ⟨fun p => ?_, rfl⟩
  cases p
  simp [Step.lower_gpu']

/-- A projection in its frame has a program exactly when it neither keeps longitudes as they are (`+over`) nor reads geocentric latitudes, and its kernel has an operation. It is
then three operations: the frame before, with its constants in the way asked, the kernel, the frame after. Otherwise the program is left as it was. -/
theorem w1_classic (c : Classic α) (way : Direction) :
    let f := c.frame
    let offset := f.from_greenwich + f.lam0
    (f.over = false → f.geoc = false → ∀ kernel, c.kernel.gpu_kernel way = some kernel →
        Lowers (c.lower_gpu way) true (if way = .Inverse then
            #[⟨.PrepInv, .No, #[f.to_meter, f.x0, f.y0, f.earth.ra']⟩, kernel, ⟨.FinishInv, .No, #[offset]⟩]
          else #[⟨.PrepFwd, .No, #[offset]⟩, kernel, ⟨.FinishFwd, .No, #[f.fr_meter * f.earth.a', f.fr_meter * f.x0, f.fr_meter * f.y0]⟩])) ∧
      (f.over = true ∨ f.geoc = true ∨ c.kernel.gpu_kernel way = none → Lowers (c.lower_gpu way) false #[]) := by
  dsimp only
  refine ⟨fun h1 h2 kernel hk p => ?_, fun h p => ?_⟩
  · unfold Classic.lower_gpu
    simp only [h1, h2, hk, Bool.false_eq_true, or_self, if_false]
    cases way <;> cases p <;> simp [GpuProgram.push, GpuOp.new] <;> rfl
  · unfold Classic.lower_gpu
    dsimp only
    have e : (⟨p.ops ++ #[]⟩ : GpuProgram α) = p := by cases p; simp
    rw [e]
    by_cases h1 : c.frame.over = true ∨ c.frame.geoc = true
    · rw [if_pos h1]; rfl
    · rw [if_neg h1]
      have hk : c.kernel.gpu_kernel way = none := by
        rcases h with h | h | h
        · exact absurd (Or.inl h) h1
        · exact absurd (Or.inr h) h1
        · exact h
      rw [hk]
      rfl

/-- A pipeline that keeps coordinates aside has no program; another has the one of its plan in the way asked. An operation has the program of its step, and the Web Mercator
step the one of its scalar form. The records the crate builds from a projection, a pipeline and a Web Mercator step answer with these functions. -/
theorem w1_pipeline (pipeline : Pipeline α) (operation : Operation α) (web : Gen.projections.webmerc_batch.WebMercStep α) (way : Direction) (p : GpuProgram α) :
    pipeline.lower_gpu way p = (if pipeline.uses_stack = true then (false, p)
        else Gen.engine.plan.lower_gpu (if way = .Inverse then pipeline.inverse_plan else pipeline.forward_plan) p) ∧
      operation.lower_gpu way p = operation.step.lower_gpu way p ∧ web.lower_gpu way p = web.scalar.lower_gpu way p ∧
      pipeline.toStep.lower_gpu = pipeline.lower_gpu ∧ web.toStep.lower_gpu = web.lower_gpu ∧ ∀ c : Classic α, c.toStep.lower_gpu = c.lower_gpu := by
  refine ⟨?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  unfold Pipeline.lower_gpu
  dsimp only
  split <;> rfl

/-- The exchange of the axes of a side whose first axis is a latitude or a northing. -/
def swapOf (side : Gen.proj_iso.Side) : Array (GpuOp α) :=
  if side.lead = .LatOrNorthing then #[⟨.Affine, .Yes, #[(1.0 : α), 1.0]⟩] else #[]

/-- A transform between two CRS has a program only when it is one operation; the program is then the exchange of the axes of the side it reads, the operations of the
transform, and the exchange of the side it writes. A transform that picks its operation for each point has none. -/
theorem w1_iso (iso : Gen.proj_iso.IsoPipeline α) (way : Direction) (p : GpuProgram α) :
    let sides := match way with | .Forward => (iso.source, iso.target) | .Inverse => (iso.target, iso.source)
    (∀ operation, iso.route = .Single operation → ∀ r, operation.step.lower_gpu way ⟨p.ops ++ swapOf sides.1⟩ = r →
        iso.lower_gpu way p = if r.1 = true then (true, ⟨r.2.ops ++ swapOf sides.2⟩) else (false, r.2)) ∧
      ((∀ operation, iso.route ≠ .Single operation) → iso.lower_gpu way p = (false, p)) := by
  dsimp only
  refine ⟨fun operation h r hr => ?_, fun h => ?_⟩
  · unfold Gen.proj_iso.IsoPipeline.lower_gpu
    rw [h]
    dsimp only
    subst hr
    cases way <;> cases p <;> dsimp only <;>
      cases h1 : iso.source.lead <;> cases h2 : iso.target.lead <;>
      simp [h1, h2, swapOf, GpuOp.affine, GpuProgram.push, Operation.lower_gpu] <;> split <;> split <;> first | rfl | exact absurd (Eq.trans (Eq.symm ‹_ = false›) ‹_ = true›) (by decide) | exact absurd (Bool.eq_false_iff.2 ‹¬ _ = true›) ‹¬ _ = false›
  · unfold Gen.proj_iso.IsoPipeline.lower_gpu
    cases hr : iso.route with
    | Single operation => exact absurd hr (h operation)
    | _ => rfl

/-- A transform has a program `q` exactly when its body, given an empty program, says yes and leaves `q`; a body that is neither an operation nor a pair of CRS has none. -/
theorem w1_gpu_program (proj : Proj α) (way : Direction) (q : GpuProgram α) :
    proj.gpu_program way = some q ↔
      (∃ operation, proj.body = .Native operation ∧ operation.step.lower_gpu way ⟨#[]⟩ = (true, q)) ∨
        (∃ iso, proj.body = .Iso iso ∧ iso.lower_gpu way ⟨#[]⟩ = (true, q)) := by
  unfold Proj.gpu_program
  cases h : proj.body with
  | Native operation =>
    simp only [Operation.lower_gpu]
    constructor
    · intro e
      refine Or.inl ⟨operation, rfl, ?_⟩
      change (if (operation.step.lower_gpu way ⟨#[]⟩).1 = true then some (operation.step.lower_gpu way ⟨#[]⟩).2 else none) = some q at e
      split at e
      · next t => cases e; exact Prod.ext t rfl
      · cases e
    · rintro (⟨o, ho, e⟩ | ⟨o, ho, _⟩)
      · cases ho
        change (if (operation.step.lower_gpu way ⟨#[]⟩).1 = true then some (operation.step.lower_gpu way ⟨#[]⟩).2 else none) = some q
        rw [e]; rfl
      · cases ho
  | Iso iso =>
    constructor
    · intro e
      refine Or.inr ⟨iso, rfl, ?_⟩
      change (if (iso.lower_gpu way ⟨#[]⟩).1 = true then some (iso.lower_gpu way ⟨#[]⟩).2 else none) = some q at e
      split at e
      · next t => cases e; exact Prod.ext t rfl
      · cases e
    · rintro (⟨o, ho, _⟩ | ⟨o, ho, e⟩)
      · cases ho
      · cases ho
        change (if (iso.lower_gpu way ⟨#[]⟩).1 = true then some (iso.lower_gpu way ⟨#[]⟩).2 else none) = some q
        rw [e]; rfl
  | _ => simp

end ProjModel.W1Lower
