import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.projections.robin.s01

/-! # Robinson: the published table, a map without folds beyond two metres -/

namespace ProjModel.X1Robin

open Real Set ProjModel.LotA Gen.projections.robin

def row (T : Array (Coefs ℝ)) (k : ℕ) : Coefs ℝ := T.getD k default

/-- Robinson's table: every five degrees from the equator, the length of the parallel and its distance to the equator. -/
noncomputable def table : List (ℝ × ℝ) := [(1, 0), (0.9986, 0.062), (0.9954, 0.124), (0.99, 0.186), (0.9822, 0.248), (0.973, 0.31), (0.96, 0.372), (0.9427, 0.434), (0.9216, 0.4958), (0.8962, 0.5571), (0.8679, 0.6176), (0.835, 0.6769), (0.7986, 0.7346), (0.7597, 0.7903), (0.7186, 0.8435), (0.6732, 0.8936), (0.6213, 0.9394), (0.5722, 0.9761), (0.5322, 1)]

noncomputable def low : List ℝ := [1239/100000, 1239/100000, 1239/100000, 1239/100000, 1239/100000, 1239/100000, 619/50000, 1231/100000, 1219/100000, 1199/100000, 1171/100000, 227/20000, 1091/100000, 517/50000, 969/100000, 21/2500, 77/12500, 41/12500, 41/12500]

noncomputable def band (p : ℝ) : ℕ := ⌊|p| * 11.45915590261646417544 + 1.0e-15⌋₊

noncomputable def off (p : ℝ) : ℝ := 57.295779513082321 * (|p| - 0.08726646259971647884 * band p)

private theorem x1_rX0 : row X 0 = ⟨1.0, 0.0000000000000000221989997769713007409742022701948371832258999347686767578125, -0.0000715514979674480855464935302734375, 0.0000031102999855647794902324676513671875⟩ := rfl
private theorem x1_rX1 : row X 1 = ⟨0.998600006103515625, -0.00048224299098365008831024169921875, -0.00002489699909347109496593475341796875, -0.00000133089997689239680767059326171875⟩ := rfl
private theorem x1_rX2 : row X 2 = ⟨0.995400011539459228515625, -0.0008310300181619822978973388671875, -0.00004486049874685704708099365234375, -0.000000986701024885405786335468292236328125⟩ := rfl
private theorem x1_rX3 : row X 3 = ⟨0.9900000095367431640625, -0.001353639992885291576385498046875, -0.00005966100070509128272533416748046875, 0.000003677700078696943819522857666015625⟩ := rfl
private theorem x1_rX4 : row X 4 = ⟨0.98220002651214599609375, -0.00167441996745765209197998046875, -0.00000449546996605931781232357025146484375, -0.00000572410999666317366063594818115234375⟩ := rfl
private theorem x1_rX5 : row X 5 = ⟨0.972999989986419677734375, -0.0021486799232661724090576171875, -0.0000903570980881340801715850830078125, 0.000000018735999418595383758656680583953857421875⟩ := rfl
private theorem x1_rX6 : row X 6 = ⟨0.959999978542327880859375, -0.00305085000582039356231689453125, -0.0000900761006050743162631988525390625, 0.0000016491700307597056962549686431884765625⟩ := rfl
private theorem x1_rX7 : row X 7 = ⟨0.94270002841949462890625, -0.00382791995070874691009521484375, -0.0000653386014164425432682037353515625, -0.000002615400035210768692195415496826171875⟩ := rfl
private theorem x1_rX8 : row X 8 = ⟨0.92159998416900634765625, -0.0046774600632488727569580078125, -0.0001045699973474256694316864013671875, 0.00000481242977912188507616519927978515625⟩ := rfl
private theorem x1_rX9 : row X 9 = ⟨0.896200001239776611328125, -0.0053622298873960971832275390625, -0.00003238310091546736657619476318359375, -0.000005434319973574019968509674072265625⟩ := rfl
private theorem x1_rX10 : row X 10 = ⟨0.86790001392364501953125, -0.0060936301015317440032958984375, -0.000113898000563494861125946044921875, 0.000003324840008644969202578067779541015625⟩ := rfl
private theorem x1_rX11 : row X 11 = ⟨0.834999978542327880859375, -0.0069832499139010906219482421875, -0.000064025298343040049076080322265625, 0.00000093495901865026098676025867462158203125⟩ := rfl
private theorem x1_rX12 : row X 12 = ⟨0.798600018024444580078125, -0.0075533799827098846435546875, -0.00005000090095563791692256927490234375, 0.0000009353240102427662350237369537353515625⟩ := rfl
private theorem x1_rX13 : row X 13 = ⟨0.759700000286102294921875, -0.007983240298926830291748046875, -0.00003597099930630065500736236572265625, -0.000002276259920108714140951633453369140625⟩ := rfl
private theorem x1_rX14 : row X 14 = ⟨0.718599975109100341796875, -0.0085136704146862030029296875, -0.000070114896516315639019012451171875, -0.0000086302998170140199363231658935546875⟩ := rfl
private theorem x1_rX15 : row X 15 = ⟨0.67320001125335693359375, -0.009862090460956096649169921875, -0.000199568996322341263294219970703125, 0.00001919739952427335083484649658203125⟩ := rfl
private theorem x1_rX16 : row X 16 = ⟨0.6212999820709228515625, -0.01041799969971179962158203125, 0.0000883922984939999878406524658203125, 0.00000624051017439342103898525238037109375⟩ := rfl
private theorem x1_rX17 : row X 17 = ⟨0.572200000286102294921875, -0.00906600989401340484619140625, 0.000182000003405846655368804931640625, 0.00000624051017439342103898525238037109375⟩ := rfl
private theorem x1_rX18 : row X 18 = ⟨0.53219997882843017578125, -0.00677797012031078338623046875, 0.00027560800663195550441741943359375, 0.00000624051017439342103898525238037109375⟩ := rfl
private theorem x1_rY0 : row Y 0 = ⟨-0.00000000000000000520417001434011500672193600847137417986232321709394454956054688, 0.012400000356137752532958984375, 0.00000000000000000121431003141942957175873282760214522113528801128268241882324219, -0.00000000008452839816985857623876654542982578277587890625⟩ := rfl
private theorem x1_rY1 : row Y 1 = ⟨0.061999998986721038818359375, 0.012400000356137752532958984375, -0.0000000012679299832285551019595004618167877197265625, 0.0000000004226420047270806890082894824445247650146484375⟩ := rfl
private theorem x1_rY2 : row Y 2 = ⟨0.12399999797344207763671875, 0.012400000356137752532958984375, 0.0000000050717101629516037064604461193084716796875, -0.0000000016060399676831593751558102667331695556640625⟩ := rfl
private theorem x1_rY3 : row Y 3 = ⟨0.18600000441074371337890625, 0.012399899773299694061279296875, -0.0000000190189002324814282474108040332794189453125, 0.00000000600152016971833290881477296352386474609375⟩ := rfl
private theorem x1_rY4 : row Y 4 = ⟨0.2479999959468841552734375, 0.012400199659168720245361328125, 0.00000007100390320147198508493602275848388671875, -0.0000000224000000770274709793739020824432373046875⟩ := rfl
private theorem x1_rY5 : row Y 5 = ⟨0.310000002384185791015625, 0.0123992003500461578369140625, -0.000000264996998566857655532658100128173828125, 0.00000008359860004247821052558720111846923828125⟩ := rfl
private theorem x1_rY6 : row Y 6 = ⟨0.3720000088214874267578125, 0.012402899563312530517578125, 0.000000988982947092154063284397125244140625, -0.000000311994000412596506066620349884033203125⟩ := rfl
private theorem x1_rY7 : row Y 7 = ⟨0.4339999854564666748046875, 0.01238930039107799530029296875, -0.00000369093004337628372013568878173828125, -0.000000435620989946983172558248043060302734375⟩ := rfl
private theorem x1_rY8 : row Y 8 = ⟨0.4957999885082244873046875, 0.012319800443947315216064453125, -0.000010225199730484746396541595458984375, -0.00000034552300576251582242548465728759765625⟩ := rfl
private theorem x1_rY9 : row Y 9 = ⟨0.557099997997283935546875, 0.012191600166261196136474609375, -0.000015408100807690061628818511962890625, -0.00000058228800980941741727292537689208984375⟩ := rfl
private theorem x1_rY10 : row Y 10 = ⟨0.617600023746490478515625, 0.011993800289928913116455078125, -0.000024142400434357114136219024658203125, -0.0000005253269819149863906204700469970703125⟩ := rfl
private theorem x1_rY11 : row Y 11 = ⟨0.67690002918243408203125, 0.01171300001442432403564453125, -0.00003202230072929523885250091552734375, -0.00000051640500942085054703056812286376953125⟩ := rfl
private theorem x1_rY12 : row Y 12 = ⟨0.734600007534027099609375, 0.0113540999591350555419921875, -0.00003976840162067674100399017333984375, -0.000000609051994615583680570125579833984375⟩ := rfl
private theorem x1_rY13 : row Y 13 = ⟨0.79030001163482666015625, 0.010910700075328350067138671875, -0.000048904199502430856227874755859375, -0.00000104739001471898518502712249755859375⟩ := rfl
private theorem x1_rY14 : row Y 14 = ⟨0.84350001811981201171875, 0.010343099944293498992919921875, -0.000064615000155754387378692626953125, -0.0000000014037400131172717010485939681529998779296875⟩ := rfl
private theorem x1_rY15 : row Y 15 = ⟨0.893599987030029296875, 0.0096968598663806915283203125, -0.000064635998569428920745849609375, -0.000008547000106773339211940765380859375⟩ := rfl
private theorem x1_rY16 : row Y 16 = ⟨0.939400017261505126953125, 0.0084094703197479248046875, -0.000192841005627997219562530517578125, -0.00000421059985455940477550029754638671875⟩ := rfl
private theorem x1_rY17 : row Y 17 = ⟨0.976100027561187744140625, 0.0061652702279388904571533203125, -0.00025599999935366213321685791015625, -0.00000421059985455940477550029754638671875⟩ := rfl
private theorem x1_rY18 : row Y 18 = ⟨1.0, 0.0032894699834287166595458984375, -0.000319159007631242275238037109375, -0.00000421059985455940477550029754638671875⟩ := rfl
private theorem x1_l0 : low.getD 0 0 = 1239/100000 := rfl
private theorem x1_l1 : low.getD 1 0 = 1239/100000 := rfl
private theorem x1_l2 : low.getD 2 0 = 1239/100000 := rfl
private theorem x1_l3 : low.getD 3 0 = 1239/100000 := rfl
private theorem x1_l4 : low.getD 4 0 = 1239/100000 := rfl
private theorem x1_l5 : low.getD 5 0 = 1239/100000 := rfl
private theorem x1_l6 : low.getD 6 0 = 619/50000 := rfl
private theorem x1_l7 : low.getD 7 0 = 1231/100000 := rfl
private theorem x1_l8 : low.getD 8 0 = 1219/100000 := rfl
private theorem x1_l9 : low.getD 9 0 = 1199/100000 := rfl
private theorem x1_l10 : low.getD 10 0 = 1171/100000 := rfl
private theorem x1_l11 : low.getD 11 0 = 227/20000 := rfl
private theorem x1_l12 : low.getD 12 0 = 1091/100000 := rfl
private theorem x1_l13 : low.getD 13 0 = 517/50000 := rfl
private theorem x1_l14 : low.getD 14 0 = 969/100000 := rfl
private theorem x1_l15 : low.getD 15 0 = 21/2500 := rfl
private theorem x1_l16 : low.getD 16 0 = 77/12500 := rfl
private theorem x1_l17 : low.getD 17 0 = 41/12500 := rfl
private theorem x1_l18 : low.getD 18 0 = 41/12500 := rfl
private theorem x1_t0 : table.getD 0 0 = (1, 0) := rfl
private theorem x1_t1 : table.getD 1 0 = (0.9986, 0.062) := rfl
private theorem x1_t2 : table.getD 2 0 = (0.9954, 0.124) := rfl
private theorem x1_t3 : table.getD 3 0 = (0.99, 0.186) := rfl
private theorem x1_t4 : table.getD 4 0 = (0.9822, 0.248) := rfl
private theorem x1_t5 : table.getD 5 0 = (0.973, 0.31) := rfl
private theorem x1_t6 : table.getD 6 0 = (0.96, 0.372) := rfl
private theorem x1_t7 : table.getD 7 0 = (0.9427, 0.434) := rfl
private theorem x1_t8 : table.getD 8 0 = (0.9216, 0.4958) := rfl
private theorem x1_t9 : table.getD 9 0 = (0.8962, 0.5571) := rfl
private theorem x1_t10 : table.getD 10 0 = (0.8679, 0.6176) := rfl
private theorem x1_t11 : table.getD 11 0 = (0.835, 0.6769) := rfl
private theorem x1_t12 : table.getD 12 0 = (0.7986, 0.7346) := rfl
private theorem x1_t13 : table.getD 13 0 = (0.7597, 0.7903) := rfl
private theorem x1_t14 : table.getD 14 0 = (0.7186, 0.8435) := rfl
private theorem x1_t15 : table.getD 15 0 = (0.6732, 0.8936) := rfl
private theorem x1_t16 : table.getD 16 0 = (0.6213, 0.9394) := rfl
private theorem x1_t17 : table.getD 17 0 = (0.5722, 0.9761) := rfl
private theorem x1_t18 : table.getD 18 0 = (0.5322, 1) := rfl

theorem x1_rob_cubic {c0 c1 c2 c3 lo hi m d e : ℝ} (h0 : m ≤ c1 + 2 * c2 * lo + 3 * c3 * lo ^ 2)
    (h1 : m ≤ c1 + c2 * (lo + hi) + 3 * c3 * lo * hi) (h2 : m ≤ c1 + 2 * c2 * hi + 3 * c3 * hi ^ 2)
    (l : lo < hi) (a : lo ≤ d) (b : d ≤ e) (c : e ≤ hi) : m * (e - d) ≤ poly ⟨c0, c1, c2, c3⟩ e - poly ⟨c0, c1, c2, c3⟩ d := by
  have S : ∀ x, lo ≤ x → x ≤ hi → m ≤ c1 + 2 * c2 * x + 3 * c3 * x ^ 2 := fun x h k => by
    have u := mul_nonneg (sub_nonneg.mpr h0) (sq_nonneg (hi - x))
    have v := mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k))
    have w := mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (x - lo))
    have L : 0 < (hi - lo) ^ 2 := pow_pos (sub_pos.mpr l) 2
    refine le_of_mul_le_mul_right ?_ L
    linear_combination u + 2 * v + w
  have s1 := S d a (b.trans c)
  have s2 := S e (a.trans b) c
  have s3 := S ((d + e) / 2) (by linarith) (by linarith)
  have q : m ≤ c1 + c2 * (d + e) + c3 * (d ^ 2 + d * e + e ^ 2) := by linear_combination (1 / 6 : ℝ) * s1 + (1 / 6 : ℝ) * s2 + (2 / 3 : ℝ) * s3
  have := mul_le_mul_of_nonneg_right q (sub_nonneg.mpr b)
  unfold poly
  linear_combination this

noncomputable def top (k : ℕ) : ℝ := if k = 18 then 1e-9 else 5 + 1e-9

theorem x1_rob_rise (k : ℕ) (hk : k ≤ 18) {d e : ℝ} (a : -1e-9 ≤ d) (b : d ≤ e) (c : e ≤ top k) :
    low.getD k 0 * (e - d) ≤ poly (row Y k) e - poly (row Y k) d := by
  interval_cases k <;> simp only [x1_rY0, x1_rY1, x1_rY2, x1_rY3, x1_rY4, x1_rY5, x1_rY6, x1_rY7, x1_rY8, x1_rY9, x1_rY10, x1_rY11, x1_rY12, x1_rY13, x1_rY14, x1_rY15, x1_rY16, x1_rY17, x1_rY18, x1_l0, x1_l1, x1_l2, x1_l3, x1_l4, x1_l5, x1_l6, x1_l7, x1_l8, x1_l9, x1_l10, x1_l11, x1_l12, x1_l13, x1_l14, x1_l15, x1_l16, x1_l17, x1_l18] <;>
    refine x1_rob_cubic (lo := -1e-9) (hi := top _) ?_ ?_ ?_ ?_ a b c <;> norm_num [top]

theorem x1_rob_fall (k : ℕ) (hk : k ≤ 18) {d e : ℝ} (a : -1e-9 ≤ d) (b : d ≤ e) (c : e ≤ top k) :
    poly (row X k) e ≤ poly (row X k) d + 2e-13 * (e - d) := by
  have key : ∀ C : Coefs ℝ, -2e-13 * (e - d) ≤ poly ⟨-C.c0, -C.c1, -C.c2, -C.c3⟩ e - poly ⟨-C.c0, -C.c1, -C.c2, -C.c3⟩ d →
      poly C e ≤ poly C d + 2e-13 * (e - d) := fun C h => by unfold poly at *; linear_combination h
  apply key
  interval_cases k <;> simp only [x1_rX0, x1_rX1, x1_rX2, x1_rX3, x1_rX4, x1_rX5, x1_rX6, x1_rX7, x1_rX8, x1_rX9, x1_rX10, x1_rX11, x1_rX12, x1_rX13, x1_rX14, x1_rX15, x1_rX16, x1_rX17, x1_rX18] <;>
    refine x1_rob_cubic (lo := -1e-9) (hi := top _) ?_ ?_ ?_ ?_ a b c <;> norm_num [top]

theorem x1_rob_join (k : ℕ) (hk : k < 18) :
    (poly (row Y k) (5 + 1e-9) - poly (row Y (k + 1)) (-1e-9) ≤ 2.1e-5 * low.getD k 0 ∧
      poly (row Y k) (5 + 1e-9) - poly (row Y (k + 1)) (-1e-9) ≤ 2.1e-5 * low.getD (k + 1) 0) ∧
    poly (row X (k + 1)) (-1e-9) ≤ poly (row X k) (5 + 1e-9) + 1.46e-7 ∧
    poly (row Y k) (-1e-9) + 0.02 < poly (row Y (k + 1)) (-1e-9) ∧ poly (row X (k + 1)) (-1e-9) < poly (row X k) (-1e-9) := by
  interval_cases k <;> simp only [Nat.reduceAdd, x1_rX0, x1_rX1, x1_rX2, x1_rX3, x1_rX4, x1_rX5, x1_rX6, x1_rX7, x1_rX8, x1_rX9, x1_rX10, x1_rX11, x1_rX12, x1_rX13, x1_rX14, x1_rX15, x1_rX16, x1_rX17, x1_rX18, x1_rY0, x1_rY1, x1_rY2, x1_rY3, x1_rY4, x1_rY5, x1_rY6, x1_rY7, x1_rY8, x1_rY9, x1_rY10, x1_rY11, x1_rY12, x1_rY13, x1_rY14, x1_rY15, x1_rY16, x1_rY17, x1_rY18, x1_l0, x1_l1, x1_l2, x1_l3, x1_l4, x1_l5, x1_l6, x1_l7, x1_l8, x1_l9, x1_l10, x1_l11, x1_l12, x1_l13, x1_l14, x1_l15, x1_l16, x1_l17, x1_l18, poly] <;> norm_num

theorem x1_rob_skip (k : ℕ) (hk : k < 17) : poly (row Y k) (5 + 1e-9) < poly (row Y (k + 2)) (-1e-9) ∧
    poly (row X (k + 2)) (-1e-9) < poly (row X k) (5 + 1e-9) := by
  interval_cases k <;> simp only [Nat.reduceAdd, x1_rX0, x1_rX1, x1_rX2, x1_rX3, x1_rX4, x1_rX5, x1_rX6, x1_rX7, x1_rX8, x1_rX9, x1_rX10, x1_rX11, x1_rX12, x1_rX13, x1_rX14, x1_rX15, x1_rX16, x1_rX17, x1_rX18, x1_rY0, x1_rY1, x1_rY2, x1_rY3, x1_rY4, x1_rY5, x1_rY6, x1_rY7, x1_rY8, x1_rY9, x1_rY10, x1_rY11, x1_rY12, x1_rY13, x1_rY14, x1_rY15, x1_rY16, x1_rY17, x1_rY18, poly] <;> norm_num

theorem x1_rob_low (k : ℕ) (hk : k ≤ 18) : 0.00328 ≤ low.getD k 0 := by
  interval_cases k <;> simp only [x1_l0, x1_l1, x1_l2, x1_l3, x1_l4, x1_l5, x1_l6, x1_l7, x1_l8, x1_l9, x1_l10, x1_l11, x1_l12, x1_l13, x1_l14, x1_l15, x1_l16, x1_l17, x1_l18] <;> norm_num

theorem x1_rob_table (k : ℕ) (hk : k ≤ 18) :
    (|poly (row X k) (-1e-9) - (table.getD k 0).1| ≤ 4e-8 ∧ |poly (row X k) 1e-9 - (table.getD k 0).1| ≤ 4e-8) ∧
    |poly (row Y k) (-1e-9) - (table.getD k 0).2| ≤ 4e-8 ∧ |poly (row Y k) 1e-9 - (table.getD k 0).2| ≤ 4e-8 := by
  interval_cases k <;> simp only [x1_rX0, x1_rX1, x1_rX2, x1_rX3, x1_rX4, x1_rX5, x1_rX6, x1_rX7, x1_rX8, x1_rX9, x1_rX10, x1_rX11, x1_rX12, x1_rX13, x1_rX14, x1_rX15, x1_rX16, x1_rX17, x1_rX18, x1_rY0, x1_rY1, x1_rY2, x1_rY3, x1_rY4, x1_rY5, x1_rY6, x1_rY7, x1_rY8, x1_rY9, x1_rY10, x1_rY11, x1_rY12, x1_rY13, x1_rY14, x1_rY15, x1_rY16, x1_rY17, x1_rY18, x1_t0, x1_t1, x1_t2, x1_t3, x1_t4, x1_t5, x1_t6, x1_t7, x1_t8, x1_t9, x1_t10, x1_t11, x1_t12, x1_t13, x1_t14, x1_t15, x1_t16, x1_t17, x1_t18, poly] <;> norm_num [abs_le]

theorem x1_rob_drop (k : ℕ) (hk : k ≤ 18) {d e : ℝ} (a : -1e-9 ≤ d) (b : d ≤ e) (c : e ≤ top k) :
    -0.011 * (e - d) ≤ poly (row X k) e - poly (row X k) d ∧
      (k < 18 → poly (row X k) (5 + 1e-9) ≤ poly (row X (k + 1)) (-1e-9) + 5.7e-8) := by
  interval_cases k <;> simp only [Nat.reduceAdd, x1_rX0, x1_rX1, x1_rX2, x1_rX3, x1_rX4, x1_rX5, x1_rX6, x1_rX7, x1_rX8, x1_rX9, x1_rX10, x1_rX11, x1_rX12, x1_rX13, x1_rX14, x1_rX15, x1_rX16, x1_rX17, x1_rX18] <;> refine ⟨x1_rob_cubic (lo := -1e-9) (hi := top _) ?_ ?_ ?_ ?_ a b c, ?_⟩ <;>
    norm_num [top, poly]

theorem x1_rob_ends : |poly (row Y 0) (-1e-9)| ≤ 1e-10 ∧ 0.53 < poly (row X 18) 1e-9 := by
  simp only [x1_rY0, x1_rX18, poly]; norm_num [abs_le]

theorem x1_rob_order : (∀ i j : ℕ, i ≤ j → j ≤ 18 → poly (row Y i) (-1e-9) ≤ poly (row Y j) (-1e-9)) ∧
    (∀ i j : ℕ, i ≤ j → j ≤ 18 → poly (row X j) (-1e-9) ≤ poly (row X i) (-1e-9)) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩ <;> induction j, h using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ n hn ih => intro hj; have := x1_rob_join n (by omega); have := ih (by omega); linarith [this]

/-- Two parallels, given by their bands and their places in them, more than `2.15e-5` degrees apart. -/
theorem x1_rob_up {i j : ℕ} {d e : ℝ} (ij : i ≤ j) (hj : j ≤ 18) (d0 : -1e-9 ≤ d) (d1 : d ≤ top i) (e0 : -1e-9 ≤ e)
    (e1 : e ≤ top j) (x1_far : 5 * i + d + 2.15e-5 < 5 * j + e) : poly (row Y i) d < poly (row Y j) e := by
  have li := x1_rob_low i (by omega)
  have lj := x1_rob_low j hj
  have a0 : -1e-9 ≤ top j := e0.trans e1
  rcases Nat.lt_or_ge i j with h | h
  · have ti : top i = 5 + 1e-9 := ite_eq_right (by omega)
    have r1 := x1_rob_rise i (by omega) d0 (ti ▸ d1 : d ≤ 5 + 1e-9) ti.ge
    have r2 := x1_rob_rise j hj le_rfl e0 e1
    rcases Nat.lt_or_ge (i + 1) j with h' | h'
    · have s := (x1_rob_skip i (by omega)).1
      have o := x1_rob_order.1 (i + 2) j h' hj
      rw [ti] at d1
      have p1 := mul_nonneg (show 0 ≤ low.getD i 0 by linarith) (sub_nonneg.mpr d1)
      have p2 := mul_nonneg (show 0 ≤ low.getD j 0 by linarith) (sub_nonneg.mpr e0)
      linarith
    · obtain rfl : j = i + 1 := by omega
      obtain ⟨j1, j2⟩ := (x1_rob_join i (by omega)).1
      push_cast at x1_far
      rw [ti] at d1
      have u := sub_nonneg.mpr d1
      have v := sub_nonneg.mpr e0
      have s : 2.1e-5 < (5 + 1e-9 - d) + (e - -1e-9) := by norm_num at x1_far ⊢; linarith
      set J := poly (row Y i) (5 + 1e-9) - poly (row Y (i + 1)) (-1e-9) with hJ
      set mi := low.getD i 0
      set mj := low.getD (i + 1) 0
      have x1_t1 := mul_le_mul_of_nonneg_right j1 u
      have x1_t2 := mul_le_mul_of_nonneg_right j2 v
      have : J < mi * (5 + 1e-9 - d) + mj * (e - -1e-9) := by
        rcases le_or_gt J 0 with n | n
        · have w1 := mul_le_mul_of_nonneg_right li u
          have w2 := mul_le_mul_of_nonneg_right lj v
          linarith
        · have := mul_lt_mul_of_pos_left s n
          linarith
      linarith
  · obtain rfl : i = j := by omega
    have r := x1_rob_rise i hj d0 (by linarith) e1
    have : 0 < low.getD i 0 * (e - d) := mul_pos (by linarith) (by linarith)
    linarith

theorem x1_rob_narrow {i j : ℕ} {d e : ℝ} (ij : i ≤ j) (hj : j ≤ 18) (d0 : -1e-9 ≤ d) (d1 : d ≤ top i) (e0 : -1e-9 ≤ e)
    (e1 : e ≤ top j) (x1_far : i = j → d ≤ e) : poly (row X j) e ≤ poly (row X i) d + 1.461e-7 := by
  have tj : top j ≤ 5 + 1e-9 := by unfold top; split <;> norm_num
  have r2 := x1_rob_fall j hj le_rfl e0 e1
  rcases Nat.lt_or_ge i j with h | h
  · have ti : top i = 5 + 1e-9 := ite_eq_right (by omega)
    have r1 := x1_rob_fall i (by omega) d0 (ti ▸ d1 : d ≤ 5 + 1e-9) ti.ge
    rcases Nat.lt_or_ge (i + 1) j with h' | h'
    · have s := (x1_rob_skip i (by omega)).2
      have o := x1_rob_order.2 (i + 2) j h' hj
      linarith
    · obtain rfl : j = i + 1 := by omega
      have := (x1_rob_join i (by omega)).2.1
      linarith
  · obtain rfl : i = j := by omega
    have r := x1_rob_fall i hj d0 (x1_far rfl) e1
    linarith

theorem x1_rob_read (o : Robin) (l p : ℝ) (h : |p| ≤ π / 2) : band p ≤ 18 ∧ -1e-9 ≤ off p ∧ off p ≤ top (band p) ∧
    Robin.forward o l p = .ok (l * (poly (row X (band p)) (off p) * 0.8487),
      if p < 0 then -(poly (row Y (band p)) (off p) * 1.3523) else poly (row Y (band p)) (off p) * 1.3523) := by
  have hπ := pi_lt_d20
  have h0 := abs_nonneg p
  have eb : band p = ⌊|p| * 11.45915590261646417544 + 1.0e-15⌋₊ := rfl
  have eo : off p = 57.295779513082321 * (|p| - 0.08726646259971647884 * band p) := rfl
  set u : ℝ := |p| * 11.45915590261646417544 + 1.0e-15 with hu
  have u0 : 0 ≤ u := by positivity
  have u1 : u < 19 := by rw [hu]; norm_num at hπ ⊢; linarith
  have f1 := Nat.floor_le u0
  have f2 := Nat.lt_floor_add_one u
  rw [← eb] at f1 f2
  have fl : ⌊u⌋ = (band p : ℤ) := by rw [eb, Int.natCast_floor_eq_floor u0]
  have k18 : band p ≤ 18 := by rw [eb]; have := (Nat.floor_lt u0).mpr (by exact_mod_cast u1 : u < (19 : ℕ)); omega
  have k18' : (band p : ℝ) ≤ 18 := by exact_mod_cast k18
  have k0 : (0 : ℝ) ≤ band p := Nat.cast_nonneg _
  have idx : ∀ T : Array (Coefs ℝ), Rs.idx T (Rs.wrapU 64 (band p : ℤ)) = row T (band p) := fun T => by
    unfold Rs.wrapU Rs.idx row
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  refine ⟨k18, ?_, ?_, ?_⟩
  · rw [eo]; rw [hu] at f1; norm_num at *; linarith
  · rw [eo]; rw [hu] at f2; unfold top; split
    · next e => rw [e]; norm_num at *; linarith
    · norm_num at *; linarith
  · unfold Robin.forward FXC FYC NODES C1 RC1 RAD_TO_DEG
    simp only [num_isNan, Bool.false_eq_true, ite_false, lit0, pure_ok, throw_error, num_abs, num_floor]
    rw [← hu, fl, LotC.satInt_int _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
    have e : (if (band p : ℤ) ≥ 18 then (18 : ℤ) else (band p : ℤ)) = band p := by split <;> omega
    by_cases c : (band p : ℤ) ≥ 18
    · have e : (18 : ℤ) = band p := by omega
      rw [ite_eq_left c, e, idx, idx]
      show (if p < 0 then _ else _) = _
      split <;> rw [mul_comm l] <;> rfl
    · rw [ite_eq_right c, idx, idx]
      show (if p < 0 then _ else _) = _
      split <;> rw [mul_comm l] <;> rfl

noncomputable def wide (p : ℝ) : ℝ := poly (row X (band p)) (off p) * 0.8487

noncomputable def high (p : ℝ) : ℝ := poly (row Y (band p)) (off p) * 1.3523

theorem x1_rob_abs (p : ℝ) : wide |p| = wide p ∧ high |p| = high p := by unfold wide high off band; simp only [abs_abs, and_self]

theorem x1_rob_band {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) : band p ≤ band q ∧ (band p = band q → off p ≤ off q) := by
  unfold off band
  rw [abs_of_nonneg hp, abs_of_nonneg (hp.trans h)]
  refine ⟨Nat.floor_le_floor (by linarith), fun e => ?_⟩
  rw [e]; linarith

private theorem x1_far {a b P Q : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 18) (h : P + 3.8e-7 < Q) :
    5 * a + 57.295779513082321 * (P - 0.08726646259971647884 * a) + 2.15e-5 < 5 * b + 57.295779513082321 * (Q - 0.08726646259971647884 * b) := by
  norm_num at *; linarith

private theorem x1_near {a b P Q : ℝ} (h1 : 0 ≤ b) (h2 : a ≤ 18) (h : Q ≤ P + 3.8e-7) :
    5 * b + 57.295779513082321 * (Q - 0.08726646259971647884 * b) ≤ 5 * a + 57.295779513082321 * (P - 0.08726646259971647884 * a) + 2.2e-5 := by
  norm_num at *; linarith

theorem x1_rob_high {p q : ℝ} (hp : 0 ≤ p) (h : p + 3.8e-7 < q) (hq : q ≤ π / 2) : high p < high q := by
  have hpq : p ≤ q := by linarith
  have a := x1_rob_read ⟨⟩ 0 p (by rw [abs_of_nonneg hp]; linarith)
  have b := x1_rob_read ⟨⟩ 0 q (by rw [abs_of_nonneg (hp.trans hpq)]; exact hq)
  obtain ⟨c, _⟩ := x1_rob_band hp hpq
  refine mul_lt_mul_of_pos_right (x1_rob_up c b.1 a.2.1 a.2.2.1 b.2.1 b.2.2.1 ?_) (by norm_num)
  unfold off
  rw [abs_of_nonneg hp, abs_of_nonneg (hp.trans hpq)]
  exact x1_far (Nat.cast_nonneg _) (by exact_mod_cast b.1) h

theorem x1_rob_wide {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) (hq : q ≤ π / 2) : wide q ≤ wide p + 1.3e-7 := by
  have a := x1_rob_read ⟨⟩ 0 p (by rw [abs_of_nonneg hp]; linarith)
  have b := x1_rob_read ⟨⟩ 0 q (by rw [abs_of_nonneg (hp.trans h)]; exact hq)
  obtain ⟨c, c'⟩ := x1_rob_band hp h
  have := x1_rob_narrow c b.1 a.2.1 a.2.2.1 b.2.1 b.2.2.1 c'
  unfold wide
  norm_num at this ⊢; linarith

theorem x1_rob_near {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) (hq : q ≤ π / 2) (n : q ≤ p + 3.8e-7) : wide p ≤ wide q + 2.6e-7 := by
  have a := x1_rob_read ⟨⟩ 0 p (by rw [abs_of_nonneg hp]; linarith)
  have b := x1_rob_read ⟨⟩ 0 q (by rw [abs_of_nonneg (hp.trans h)]; exact hq)
  obtain ⟨c, c'⟩ := x1_rob_band hp h
  have rel : 5 * (band q : ℝ) + off q ≤ 5 * band p + off p + 2.2e-5 := by
    unfold off
    rw [abs_of_nonneg hp, abs_of_nonneg (hp.trans h)]
    exact x1_near (Nat.cast_nonneg _) (by exact_mod_cast a.1) n
  have a1 := a.2.1; have a2 := a.2.2.1; have b1 := b.2.1; have b2 := b.2.2.1
  have a3 := a.1; have b3 := b.1
  unfold wide
  generalize band p = i at *
  generalize band q = j at *
  generalize off p = d at *
  generalize off q = e at *
  rcases Nat.lt_or_ge i j with g | g
  · have ti : top i = 5 + 1e-9 := ite_eq_right (by omega)
    have ij : j = i + 1 := by
      by_contra z
      have : (i : ℝ) + 2 ≤ j := by exact_mod_cast (show i + 2 ≤ j by omega)
      rw [ti] at a2; norm_num at *; linarith
    subst ij
    push_cast at rel
    have r1 := x1_rob_drop i a3 a1 (ti ▸ a2 : d ≤ 5 + 1e-9) ti.ge
    have r2 := (x1_rob_drop (i + 1) b3 le_rfl b1 b2).1
    have := r1.2 (by omega)
    have := r1.1
    norm_num at *; linarith
  · obtain rfl : i = j := by omega
    have := (x1_rob_drop i a3 a1 (c' rfl) b2).1
    norm_num at *; linarith

theorem x1_rob_wide_pos {p : ℝ} (h : |p| ≤ π / 2) : 0.44 < wide p := by
  have hπ := pi_pos
  have a := x1_rob_wide (abs_nonneg p) h le_rfl
  have r := x1_rob_read ⟨⟩ 0 (π / 2) (abs_of_pos (by positivity : 0 < π / 2)).le
  have m := x1_rob_narrow (i := band (π / 2)) (j := 18) (d := off (π / 2)) (e := 1e-9) r.1 le_rfl r.2.1 r.2.2.1 (by norm_num) (by norm_num [top])
    (fun e => by have := r.2.2.1; rw [e] at this; simpa [top] using this)
  have e := x1_rob_ends.2
  rw [(x1_rob_abs p).1] at a
  unfold wide at a ⊢
  norm_num at *; linarith

theorem x1_rob_high_pos {p : ℝ} (h0 : 0 ≤ p) (h : p ≤ π / 2) : -2e-10 ≤ high p ∧ (1.9e-7 ≤ p → 1e-8 < high p) := by
  have r := x1_rob_read ⟨⟩ 0 p (by rwa [abs_of_nonneg h0])
  have e := abs_le.mp x1_rob_ends.1
  have m := x1_rob_rise (band p) r.1 le_rfl r.2.1 r.2.2.1
  have l := x1_rob_low (band p) r.1
  have o := x1_rob_order.1 0 (band p) (Nat.zero_le _) r.1
  have v := mul_le_mul_of_nonneg_right l (show 0 ≤ off p - -1e-9 by linarith [r.2.1])
  unfold high
  refine ⟨by have := r.2.1; norm_num at *; linarith, fun hp => ?_⟩
  rcases Nat.eq_zero_or_pos (band p) with z | z
  · have eo : off p = 57.295779513082321 * p := by unfold off; rw [z, abs_of_nonneg h0]; push_cast; ring
    have w := x1_rob_low 0 (by norm_num)
    rw [z] at m v ⊢
    norm_num at *; linarith
  · have o1 := x1_rob_order.1 1 (band p) z r.1
    have j := (x1_rob_join 0 (by norm_num)).2.2.1
    have := r.2.1
    norm_num at *; linarith

theorem x1_rob_at (k : ℕ) (hk : k ≤ 18) : |wide (k * (π / 36)) - 0.8487 * (table.getD k 0).1| ≤ 4e-7 ∧
    |high (k * (π / 36)) - 1.3523 * (table.getD k 0).2| ≤ 4e-7 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have k1 : (k : ℝ) ≤ 18 := by exact_mod_cast hk
  have p0 : 0 ≤ (k : ℝ) * (π / 36) := by positivity
  have a1 := mul_nonneg k0 (sub_nonneg.mpr h1.le)
  have a2 := mul_nonneg k0 (sub_nonneg.mpr h2.le)
  have b : band (k * (π / 36)) = k := by
    unfold band
    rw [abs_of_nonneg p0, Nat.floor_eq_iff (by positivity)]
    constructor <;> norm_num at h1 h2 a1 a2 ⊢ <;> linarith
  have o : -1e-9 ≤ off (k * (π / 36)) ∧ off (k * (π / 36)) ≤ 1e-9 := by
    unfold off
    rw [abs_of_nonneg p0, b]
    constructor <;> norm_num at h1 h2 a1 a2 ⊢ <;> linarith
  have x1_t9 : (1e-9 : ℝ) ≤ top k := by unfold top; split <;> norm_num
  obtain ⟨⟨x1_t1, x1_t2⟩, x1_t3, x1_t4⟩ := x1_rob_table k hk
  have l := x1_rob_low k hk
  have r1 := x1_rob_rise k hk le_rfl o.1 (o.2.trans x1_t9)
  have r2 := x1_rob_rise k hk o.1 o.2 x1_t9
  have f1 := x1_rob_fall k hk le_rfl o.1 (o.2.trans x1_t9)
  have f2 := x1_rob_fall k hk o.1 o.2 x1_t9
  have q1 := mul_nonneg (show 0 ≤ low.getD k 0 by linarith) (sub_nonneg.mpr o.1)
  have q2 := mul_nonneg (show 0 ≤ low.getD k 0 by linarith) (sub_nonneg.mpr o.2)
  unfold wide high
  rw [b]
  rw [abs_le] at x1_t1 x1_t2 x1_t3 x1_t4
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> norm_num at * <;> linarith

/-- **Robinson** (`robin`). The map meets the table that Robinson published, every five degrees; the parallels are straight,
evenly divided and shorten towards the poles; south and west are the images of north and east; and the map has no fold beyond
`3.8e-7` radian, 2.4 metres: north is up between any two parallels farther apart than that, and two points drawn at the same place are
that near in latitude. The pieces of the published cubics do not quite meet, and nothing better holds. -/
theorem _root_.ProjModel.Gen.projections.robin.x1_robin (o : Robin) : ∃ w h : ℝ → ℝ,
    (∀ l p, |p| ≤ π / 2 → Robin.forward o l p = .ok (l * w p, h p)) ∧
    (∀ k : ℕ, k ≤ 18 → |w (k * (π / 36)) - 0.8487 * (table.getD k 0).1| ≤ 4e-7 ∧ |h (k * (π / 36)) - 1.3523 * (table.getD k 0).2| ≤ 4e-7) ∧
    (∀ p, w (-p) = w p ∧ (p ≠ 0 → h (-p) = -h p)) ∧
    (∀ p q, -(π / 2) ≤ p → p + 3.8e-7 < q → q ≤ π / 2 → h p < h q) ∧
    (∀ p q, 0 ≤ p → p ≤ q → q ≤ π / 2 → w q ≤ w p + 1.3e-7) ∧
    ∀ l p m q, |p| ≤ π / 2 → |q| ≤ π / 2 → Robin.forward o l p = Robin.forward o m q →
      |p - q| ≤ 3.8e-7 ∧ |l - m| ≤ 6e-7 * |m| := by
  have ab := x1_rob_abs
  set h : ℝ → ℝ := fun p => if p < 0 then -high p else high p with hh
  have ok : ∀ l p, |p| ≤ π / 2 → Robin.forward o l p = .ok (l * wide p, h p) := fun l p hp => (x1_rob_read o l p hp).2.2.2
  have ev : ∀ p, wide (-p) = wide p ∧ high (-p) = high p := fun p => by
    have a := ab p; have b := ab (-p); rw [abs_neg] at b
    exact ⟨b.1.symm.trans a.1, b.2.symm.trans a.2⟩
  have up : ∀ p q, -(π / 2) ≤ p → p + 3.8e-7 < q → q ≤ π / 2 → h p < h q := fun p q hp hpq hq => by
    simp only [hh]
    rcases lt_or_ge p 0 with n | n
    · rw [ite_eq_left n]
      rcases lt_or_ge q 0 with m | m
      · rw [ite_eq_left m, neg_lt_neg_iff, ← (ev p).2, ← (ev q).2]
        exact x1_rob_high (by linarith) (by linarith) (by linarith)
      · rw [ite_eq_right (not_lt.mpr m), ← (ev p).2]
        have a := x1_rob_high_pos (p := -p) (by linarith) (by linarith)
        have b := x1_rob_high_pos m hq
        rcases le_total 1.9e-7 q with c | c
        · have := b.2 c; have := a.1; norm_num at *; linarith
        · have := a.2 (by norm_num at *; linarith); have := b.1; norm_num at *; linarith
    · have m : 0 ≤ q := by norm_num at hpq; linarith
      rw [ite_eq_right (not_lt.mpr n), ite_eq_right (not_lt.mpr m)]
      exact x1_rob_high n hpq hq
  refine ⟨wide, h, ok, fun k hk => ?_, fun p => ⟨(ev p).1, fun h0 => ?_⟩, up, fun p q => x1_rob_wide, fun l p m q hp hq e => ?_⟩
  · have a := x1_rob_at k hk
    refine ⟨a.1, ?_⟩
    simp only [hh]
    rw [ite_eq_right (not_lt.mpr (by positivity))]
    exact a.2
  · simp only [hh, (ev p).2]
    rcases lt_or_gt_of_ne h0 with n | n <;> split_ifs <;> linarith
  · rw [ok l p hp, ok m q hq] at e
    simp only [Except.ok.injEq, Prod.mk.injEq] at e
    have p1 := abs_le.mp hp
    have q1 := abs_le.mp hq
    have x1_near : |p - q| ≤ 3.8e-7 := by
      rw [abs_le]
      constructor <;> by_contra c
      · exact (up p q p1.1 (by linarith) q1.2).ne e.2
      · exact (up q p q1.1 (by linarith) p1.2).ne' e.2
    refine ⟨x1_near, ?_⟩
    have d : |wide q - wide p| ≤ 2.6e-7 := by
      rw [← (ab p).1, ← (ab q).1, abs_le]
      rcases le_total |p| |q| with c | c
      · have := x1_rob_wide (abs_nonneg p) c hq
        have := x1_rob_near (abs_nonneg p) c hq (by have := abs_abs_sub_abs_le q p; rw [abs_sub_comm q p] at this; linarith [le_abs_self (|q| - |p|)])
        constructor <;> norm_num at * <;> linarith
      · have := x1_rob_wide (abs_nonneg q) c hp
        have := x1_rob_near (abs_nonneg q) c hp (by have := abs_abs_sub_abs_le p q; linarith [le_abs_self (|p| - |q|)])
        constructor <;> norm_num at * <;> linarith
    have w := x1_rob_wide_pos hp
    have f : (l - m) * wide p = m * (wide q - wide p) := by linear_combination e.1
    have g : |l - m| * wide p = |m| * |wide q - wide p| := by rw [← abs_mul, ← f, abs_mul, abs_of_pos (by linarith : 0 < wide p)]
    have m0 := abs_nonneg m
    have g1 := mul_le_mul_of_nonneg_left d (abs_nonneg m)
    have g2 := mul_le_mul_of_nonneg_left w.le (abs_nonneg (l - m))
    norm_num at d g1 g2 ⊢; linarith

end ProjModel.X1Robin
