import ProjProofs.LemmasB
import ProjModel.Gen.projections.more.s01
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.projections.patterson.s01

/-! # Maps drawn from a formula of the literature: natural earth, Patterson -/

namespace ProjModel.X1Drawn

open Real Set LemmasB

/-- A well drawn map of the globe: the parallels are straight and shorten towards the poles, the meridians are evenly spaced on
them, south and west are the images of north and east, the north is always up, and no two points share a place, poles included. -/
def Drawn {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) : Prop :=
  ∃ w h : ℝ → ℝ, (∀ l p, f l p = .ok (l * w p, h p)) ∧ (∀ p, w (-p) = w p ∧ h (-p) = -h p) ∧
    StrictMonoOn h (Icc (-(π / 2)) (π / 2)) ∧ AntitoneOn w (Icc 0 (π / 2)) ∧ (∀ p ∈ Icc (-(π / 2)) (π / 2), 0 < w p) ∧
    InjOn (fun p : ℝ × ℝ => f p.1 p.2) {p | |p.2| ≤ π / 2}

theorem x1_square_le {p : ℝ} (h : |p| ≤ π / 2) : p ^ 2 ≤ 617 / 250 := by
  have := pi_lt_d4
  have h1 : |p| ≤ 1.5709 := by norm_num at this ⊢; linarith
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by norm_num)

theorem x1_drawn {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} (w h w' h' : ℝ → ℝ) (ok : ∀ l p, f l p = .ok (l * w p, h p))
    (ev : ∀ p, w (-p) = w p ∧ h (-p) = -h p) (dh : ∀ p, HasDerivAt h (h' p) p) (dw : ∀ p, HasDerivAt w (-(p * w' p)) p)
    (ph : ∀ p, |p| ≤ π / 2 → 0 < h' p) (pw : ∀ p, |p| ≤ π / 2 → 0 < w p) (nw : ∀ p, |p| ≤ π / 2 → 0 ≤ w' p) : Drawn f := by
  have hπ := pi_pos
  have mono : StrictMonoOn h (Icc (-(π / 2)) (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun p _ => (dh p).continuousAt.continuousWithinAt) fun p hp => ?_
    rw [interior_Icc] at hp
    rw [(dh p).deriv]; exact ph p (abs_le.mpr ⟨hp.1.le, hp.2.le⟩)
  refine ⟨w, h, ok, ev, mono, ?_, fun p hp => pw p (abs_le.mpr hp), fun p hp q hq e => ?_⟩
  · refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun p _ => (dw p).continuousAt.continuousWithinAt)
      (fun p _ => (dw p).differentiableAt.differentiableWithinAt) fun p hp => ?_
    rw [interior_Icc] at hp
    rw [(dw p).deriv, neg_nonpos]
    exact mul_nonneg hp.1.le (nw p (abs_le.mpr ⟨by linarith [hp.1], hp.2.le⟩))
  · simp only [ok, Except.ok.injEq, Prod.mk.injEq] at e
    have e2 := mono.injOn (abs_le.mp hp) (abs_le.mp hq) e.2
    rw [e2] at e
    exact Prod.ext (mul_right_cancel₀ (pw q.2 hq).ne' e.1) e2

theorem x1_pos_ne_h {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 617/250) : 0 ≤ (503113/500000) + (9051/200000) * t ^ 1 + (-12453/40000) * t ^ 3 + (129933/500000) * t ^ 4 + (-16269/250000) * t ^ 5 := by
  have a : 0 ≤ t - 0 := by linarith
  have b : 0 ≤ 617/250 - t := by linarith
  rw [show (503113/500000) + (9051/200000) * t ^ 1 + (-12453/40000) * t ^ 3 + (129933/500000) * t ^ 4 + (-16269/250000) * t ^ 5 = 982642578125/89418178782857 * ((t - 0) ^ 0 * (617/250 - t) ^ 5) + 20089138046875/357672715131428 * ((t - 0) ^ 1 * (617/250 - t) ^ 4) + 10262712265625/89418178782857 * ((t - 0) ^ 2 * (617/250 - t) ^ 3) + 94568080320275/1430690860525712 * ((t - 0) ^ 3 * (617/250 - t) ^ 2) + 11248021796862443/178836357565714000 * ((t - 0) ^ 4 * (617/250 - t) ^ 1) + 29399701993020467/22354544695714250000 * ((t - 0) ^ 5 * (617/250 - t) ^ 0) by ring]
  positivity

theorem x1_pos_ne_w {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 617/250) : 0 ≤ (8697/10000) + (-131979/1000000) * t ^ 1 + (-13791/1000000) * t ^ 2 + (3971/1000000) * t ^ 5 + (-1529/1000000) * t ^ 6 := by
  have a : 0 ≤ t - 0 := by linarith
  have b : 0 ≤ 617/250 - t := by linarith
  rw [show (8697/10000) + (-131979/1000000) * t ^ 1 + (-13791/1000000) * t ^ 2 + (3971/1000000) * t ^ 5 + (-1529/1000000) * t ^ 6 = 212329101562500/55171016309022769 * ((t - 0) ^ 0 * (617/250 - t) ^ 6) + 2388904212890625/110342032618045538 * ((t - 0) ^ 1 * (617/250 - t) ^ 5) + 11067263503921875/220684065236091076 * ((t - 0) ^ 2 * (617/250 - t) ^ 4) + 3369324470718750/55171016309022769 * ((t - 0) ^ 3 * (617/250 - t) ^ 3) + 4533325394578125/110342032618045538 * ((t - 0) ^ 4 * (617/250 - t) ^ 2) + 3532397841915475147/220684065236091076000 * ((t - 0) ^ 5 * (617/250 - t) ^ 1) + 116711878874404222949/55171016309022769000000 * ((t - 0) ^ 6 * (617/250 - t) ^ 0) by ring]
  positivity

theorem x1_pos_ne_d {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 617/250) : 0 ≤ (130979/1000000) + (13791/500000) * t ^ 1 + (-3971/200000) * t ^ 4 + (4587/500000) * t ^ 5 := by
  have a : 0 ≤ t - 0 := by linarith
  have b : 0 ≤ 617/250 - t := by linarith
  rw [show (130979/1000000) + (13791/500000) * t ^ 1 + (-3971/200000) * t ^ 4 + (4587/500000) * t ^ 5 = 255818359375/178836357565714 * ((t - 0) ^ 0 * (617/250 - t) ^ 5) + 706022828125/89418178782857 * ((t - 0) ^ 1 * (617/250 - t) ^ 4) + 1544999515625/89418178782857 * ((t - 0) ^ 2 * (617/250 - t) ^ 3) + 1677953375000/89418178782857 * ((t - 0) ^ 3 * (617/250 - t) ^ 2) + 148869234192909/71534543026285600 * ((t - 0) ^ 4 * (617/250 - t) ^ 1) + 9229418971330199/2794318086964281250 * ((t - 0) ^ 5 * (617/250 - t) ^ 0) by ring]
  positivity

theorem x1_pos_n2_h {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 617/250) : 0 ≤ (101083/100000) + (-189/800) * t ^ 4 + (10593/50000) * t ^ 5 + (-1287/25000) * t ^ 6 := by
  have a : 0 ≤ t - 0 := by linarith
  have b : 0 ≤ 617/250 - t := by linarith
  rw [show (101083/100000) + (-189/800) * t ^ 4 + (10593/50000) * t ^ 5 + (-1287/25000) * t ^ 6 = 246784667968750/55171016309022769 * ((t - 0) ^ 0 * (617/250 - t) ^ 6) + 1480708007812500/55171016309022769 * ((t - 0) ^ 1 * (617/250 - t) ^ 5) + 3701770019531250/55171016309022769 * ((t - 0) ^ 2 * (617/250 - t) ^ 4) + 4935693359375000/55171016309022769 * ((t - 0) ^ 3 * (617/250 - t) ^ 3) + 12494999104831875/441368130472182152 * ((t - 0) ^ 4 * (617/250 - t) ^ 2) + 387390316838397951/11034203261804553800 * ((t - 0) ^ 5 * (617/250 - t) ^ 1) + 67986404675330797/1379275407725569225000 * ((t - 0) ^ 6 * (617/250 - t) ^ 0) by ring]
  positivity

theorem x1_pos_n2_w {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 617/250) : 0 ≤ (84619/100000) + (-13063/100000) * t ^ 1 + (-903/20000) * t ^ 6 + (2747/50000) * t ^ 7 + (-1163/50000) * t ^ 8 + (331/100000) * t ^ 9 := by
  have a : 0 ≤ t - 0 := by linarith
  have b : 0 ≤ 617/250 - t := by linarith
  rw [show (84619/100000) + (-13063/100000) * t ^ 1 + (-903/20000) * t ^ 6 + (2747/50000) * t ^ 7 + (-1163/50000) * t ^ 8 + (331/100000) * t ^ 9 = 3227958679199218750000/12958850400069656016137897 * ((t - 0) ^ 0 * (617/250 - t) ^ 9) + 27821789398193359375000/12958850400069656016137897 * ((t - 0) ^ 1 * (617/250 - t) ^ 8) + 106367802734375000000000/12958850400069656016137897 * ((t - 0) ^ 2 * (617/250 - t) ^ 7) + 236713045043945312500000/12958850400069656016137897 * ((t - 0) ^ 3 * (617/250 - t) ^ 6) + 337851825561523437500000/12958850400069656016137897 * ((t - 0) ^ 4 * (617/250 - t) ^ 5) + 320634083557128906250000/12958850400069656016137897 * ((t - 0) ^ 5 * (617/250 - t) ^ 4) + 653424532493601373728125/51835401600278624064551588 * ((t - 0) ^ 6 * (617/250 - t) ^ 3) + 163786740342096140980515/25917700800139312032275794 * ((t - 0) ^ 7 * (617/250 - t) ^ 2) + 2817889248543809247065167/2591770080013931203227579400 * ((t - 0) ^ 8 * (617/250 - t) ^ 1) + 72467299513195871551602407/1295885040006965601613789700000 * ((t - 0) ^ 9 * (617/250 - t) ^ 0) by ring]
  positivity

theorem x1_pos_n2_d {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 617/250) : 0 ≤ (12963/100000) + (2709/10000) * t ^ 5 + (-19229/50000) * t ^ 6 + (1163/6250) * t ^ 7 + (-2979/100000) * t ^ 8 := by
  rcases le_total t (617/500) with h | h
  · have a : 0 ≤ t - 0 := by linarith
    have b : 0 ≤ 617/500 - t := by linarith
    rw [show (12963/100000) + (2709/10000) * t ^ 5 + (-19229/50000) * t ^ 6 + (1163/6250) * t ^ 7 + (-2979/100000) * t ^ 8 = 506367187500000000000/21002999027665568907841 * ((t - 0) ^ 0 * (617/500 - t) ^ 8) + 4050937500000000000000/21002999027665568907841 * ((t - 0) ^ 1 * (617/500 - t) ^ 7) + 14178281250000000000000/21002999027665568907841 * ((t - 0) ^ 2 * (617/500 - t) ^ 6) + 28356562500000000000000/21002999027665568907841 * ((t - 0) ^ 3 * (617/500 - t) ^ 5) + 35445703125000000000000/21002999027665568907841 * ((t - 0) ^ 4 * (617/500 - t) ^ 4) + 31384485579034495162500/21002999027665568907841 * ((t - 0) ^ 5 * (617/500 - t) ^ 3) + 17957633124072491361995/21002999027665568907841 * ((t - 0) ^ 6 * (617/500 - t) ^ 2) + 142325042963800985660448/525074975691639222696025 * ((t - 0) ^ 7 * (617/500 - t) ^ 1) + 77132326997988592915833661/2100299902766556890784100000 * ((t - 0) ^ 8 * (617/500 - t) ^ 0) by ring]
    positivity
  replace h0 := h
  clear h
  have a : 0 ≤ t - 617/500 := by linarith
  have b : 0 ≤ 617/250 - t := by linarith
  rw [show (12963/100000) + (2709/10000) * t ^ 5 + (-19229/50000) * t ^ 6 + (1163/6250) * t ^ 7 + (-2979/100000) * t ^ 8 = 77132326997988592915833661/2100299902766556890784100000 * ((t - 617/500) ^ 0 * (617/250 - t) ^ 8) + 41551066257038346500721661/131268743922909805674006250 * ((t - 617/500) ^ 1 * (617/250 - t) ^ 7) + 154023845638069771611736377/131268743922909805674006250 * ((t - 617/500) ^ 2 * (617/250 - t) ^ 6) + 160774351570165580078967254/65634371961454902837003125 * ((t - 617/500) ^ 3 * (617/250 - t) ^ 5) + 43062759976191082096887127/13126874392290980567400625 * ((t - 617/500) ^ 4 * (617/250 - t) ^ 4) + 209941489390725992740325016/65634371961454902837003125 * ((t - 617/500) ^ 5 * (617/250 - t) ^ 3) + 157259467630073138680303016/65634371961454902837003125 * ((t - 617/500) ^ 6 * (617/250 - t) ^ 2) + 72259092335150802893589152/65634371961454902837003125 * ((t - 617/500) ^ 7 * (617/250 - t) ^ 1) + 9799642935079228908501288/65634371961454902837003125 * ((t - 617/500) ^ 8 * (617/250 - t) ^ 0) by ring]
  positivity

theorem x1_pos_pa_h {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 617/250) : 0 ≤ (5069/5000) + (4637/4000) * t ^ 2 + (-101493/100000) * t ^ 3 + (10827/50000) * t ^ 4 := by
  have a : 0 ≤ t - 0 := by linarith
  have b : 0 ≤ 617/250 - t := by linarith
  rw [show (5069/5000) + (4637/4000) * t ^ 2 + (-101493/100000) * t ^ 3 + (10827/50000) * t ^ 4 = 3960156250/144924114721 * ((t - 0) ^ 0 * (617/250 - t) ^ 4) + 15840625000/144924114721 * ((t - 0) ^ 1 * (617/250 - t) ^ 3) + 410744361625/1159392917768 * ((t - 0) ^ 2 * (617/250 - t) ^ 2) + 4562741388791/57969645888400 * ((t - 0) ^ 3 * (617/250 - t) ^ 1) + 41576810256723/1811551434012500 * ((t - 0) ^ 4 * (617/250 - t) ^ 0) by ring]
  positivity

end ProjModel.X1Drawn

namespace ProjModel.Gen.projections

open Real Set LemmasB X1Drawn

/-- **Natural Earth** (`natearth`): the published polynomials draw the globe well, poles included. -/
theorem more.x1_natearth (o : more.NatEarth) : Drawn (more.NatEarth.forward o (α := ℝ)) := by
  have dp : ∀ (n : ℕ) (c p : ℝ), HasDerivAt (fun p : ℝ => c * p ^ n) (c * (n * p ^ (n - 1))) p := fun n c p => (hasDerivAt_pow n p).const_mul c
  refine x1_drawn (fun p => (8707/10000) * p ^ 0 + (-131979/1000000) * p ^ 2 + (-13791/1000000) * p ^ 4 + (3971/1000000) * p ^ 10 + (-1529/1000000) * p ^ 12) (fun p => (503613/500000) * p ^ 1 + (3017/200000) * p ^ 3 + (-1779/40000) * p ^ 7 + (14437/500000) * p ^ 9 + (-1479/250000) * p ^ 11) (fun p => (-2 * (-131979/1000000)) * p ^ 0 + (-4 * (-13791/1000000)) * p ^ 2 + (-10 * (3971/1000000)) * p ^ 8 + (-12 * (-1529/1000000)) * p ^ 10) (fun p => (1 * (503613/500000)) * p ^ 0 + (3 * (3017/200000)) * p ^ 2 + (7 * (-1779/40000)) * p ^ 6 + (9 * (14437/500000)) * p ^ 8 + (11 * (-1479/250000)) * p ^ 10) (fun l p => ?_) (fun p => ?_) (fun p => ?_) (fun p => ?_)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · unfold more.NatEarth.forward
    num_goal
    congr 2 <;> norm_num <;> first | ring1 | (left; ring1)
  · constructor <;> ring
  · refine ((((((dp 1 (503613/500000) p).add (dp 3 (3017/200000) p)).add (dp 7 (-1779/40000) p)).add (dp 9 (14437/500000) p)).add (dp 11 (-1479/250000) p))).congr_deriv ?_
    norm_num; ring
  · refine ((((((dp 0 (8707/10000) p).add (dp 2 (-131979/1000000) p)).add (dp 4 (-13791/1000000) p)).add (dp 10 (3971/1000000) p)).add (dp 12 (-1529/1000000) p))).congr_deriv ?_
    norm_num; ring
  · have := x1_pos_ne_h (sq_nonneg p) (x1_square_le hp)
    norm_num at this ⊢; linarith
  · have := x1_pos_ne_w (sq_nonneg p) (x1_square_le hp)
    norm_num at this ⊢; linarith
  · have := x1_pos_ne_d (sq_nonneg p) (x1_square_le hp)
    norm_num at this ⊢; linarith

/-- **Natural Earth II** (`natearth2`): the same. -/
theorem more.x1_natearth2 (o : more.NatEarth2) : Drawn (more.NatEarth2.forward o (α := ℝ)) := by
  have dp : ∀ (n : ℕ) (c p : ℝ), HasDerivAt (fun p : ℝ => c * p ^ n) (c * (n * p ^ (n - 1))) p := fun n c p => (hasDerivAt_pow n p).const_mul c
  refine x1_drawn (fun p => (84719/100000) * p ^ 0 + (-13063/100000) * p ^ 2 + (-903/20000) * p ^ 12 + (2747/50000) * p ^ 14 + (-1163/50000) * p ^ 16 + (331/100000) * p ^ 18) (fun p => (101183/100000) * p ^ 1 + (-21/800) * p ^ 9 + (963/50000) * p ^ 11 + (-99/25000) * p ^ 13) (fun p => (-2 * (-13063/100000)) * p ^ 0 + (-12 * (-903/20000)) * p ^ 10 + (-14 * (2747/50000)) * p ^ 12 + (-16 * (-1163/50000)) * p ^ 14 + (-18 * (331/100000)) * p ^ 16) (fun p => (1 * (101183/100000)) * p ^ 0 + (9 * (-21/800)) * p ^ 8 + (11 * (963/50000)) * p ^ 10 + (13 * (-99/25000)) * p ^ 12) (fun l p => ?_) (fun p => ?_) (fun p => ?_) (fun p => ?_)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · unfold more.NatEarth2.forward
    num_goal
    congr 2 <;> norm_num <;> first | ring1 | (left; ring1)
  · constructor <;> ring
  · refine (((((dp 1 (101183/100000) p).add (dp 9 (-21/800) p)).add (dp 11 (963/50000) p)).add (dp 13 (-99/25000) p))).congr_deriv ?_
    norm_num; ring
  · refine (((((((dp 0 (84719/100000) p).add (dp 2 (-13063/100000) p)).add (dp 12 (-903/20000) p)).add (dp 14 (2747/50000) p)).add (dp 16 (-1163/50000) p)).add (dp 18 (331/100000) p))).congr_deriv ?_
    norm_num; ring
  · have := x1_pos_n2_h (sq_nonneg p) (x1_square_le hp)
    norm_num at this ⊢; linarith
  · have := x1_pos_n2_w (sq_nonneg p) (x1_square_le hp)
    norm_num at this ⊢; linarith
  · have := x1_pos_n2_d (sq_nonneg p) (x1_square_le hp)
    norm_num at this ⊢; linarith

/-- **Patterson** (`patterson`): the same, with parallels that keep the length of the equator. -/
theorem patterson.x1_patterson (o : patterson.Patterson) : Drawn (patterson.Patterson.forward o (α := ℝ)) := by
  have dp : ∀ (n : ℕ) (c p : ℝ), HasDerivAt (fun p : ℝ => c * p ^ n) (c * (n * p ^ (n - 1))) p := fun n c p => (hasDerivAt_pow n p).const_mul c
  refine x1_drawn (fun p => (1) * p ^ 0) (fun p => (2537/2500) * p ^ 1 + (4637/20000) * p ^ 5 + (-14499/100000) * p ^ 7 + (1203/50000) * p ^ 9) (fun p => 0) (fun p => (1 * (2537/2500)) * p ^ 0 + (5 * (4637/20000)) * p ^ 4 + (7 * (-14499/100000)) * p ^ 6 + (9 * (1203/50000)) * p ^ 8) (fun l p => ?_) (fun p => ?_) (fun p => ?_) (fun p => ?_)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · unfold patterson.Patterson.forward patterson.K1 patterson.K2 patterson.K3 patterson.K4
    num_goal
    congr 2 <;> norm_num
    ring1
  · constructor <;> ring
  · refine (((((dp 1 (2537/2500) p).add (dp 5 (4637/20000) p)).add (dp 7 (-14499/100000) p)).add (dp 9 (1203/50000) p))).congr_deriv ?_
    norm_num; ring
  · refine ((dp 0 (1) p)).congr_deriv ?_
    norm_num
  · have := x1_pos_pa_h (sq_nonneg p) (x1_square_le hp)
    norm_num at this ⊢; linarith
  · norm_num
  · norm_num

end ProjModel.Gen.projections
