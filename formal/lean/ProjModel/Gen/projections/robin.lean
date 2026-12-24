-- Written by formal/extract from src/projections/robin.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.robin.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "robin" then (some #[]) else none

def Gen.projections.robin.C1 {α : Type} [Num α] : α :=
  (11.45915590261646417544 : α)

structure Gen.projections.robin.Coefs (α : Type) where
  c0 : α
  c1 : α
  c2 : α
  c3 : α
deriving Inhabited

def Gen.projections.robin.DEG {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

def Gen.projections.robin.FXC {α : Type} [Num α] : α :=
  (0.8487 : α)

def Gen.projections.robin.FYC {α : Type} [Num α] : α :=
  (1.3523 : α)

def Gen.projections.robin.NODES {α : Type} [Num α] : Int :=
  (18 : Int)

def Gen.projections.robin.ONEEPS {α : Type} [Num α] : α :=
  (1.000001 : α)

def Gen.projections.robin.RAD_TO_DEG {α : Type} [Num α] : α :=
  (57.295779513082321 : α)

def Gen.projections.robin.RC1 {α : Type} [Num α] : α :=
  (0.08726646259971647884 : α)

structure Gen.projections.robin.Robin where
deriving Inhabited, Repr, DecidableEq

def Gen.projections.robin.X {α : Type} [Num α] : (Array (Gen.projections.robin.Coefs α)) :=
  #[({ c0 := (1.0 : α), c1 := (0.0000000000000000221989997769713007409742022701948371832258999347686767578125 : α), c2 := (-0.0000715514979674480855464935302734375 : α), c3 := (0.0000031102999855647794902324676513671875 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.998600006103515625 : α), c1 := (-0.00048224299098365008831024169921875 : α), c2 := (-0.00002489699909347109496593475341796875 : α), c3 := (-0.00000133089997689239680767059326171875 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.995400011539459228515625 : α), c1 := (-0.0008310300181619822978973388671875 : α), c2 := (-0.00004486049874685704708099365234375 : α), c3 := (-0.000000986701024885405786335468292236328125 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.9900000095367431640625 : α), c1 := (-0.001353639992885291576385498046875 : α), c2 := (-0.00005966100070509128272533416748046875 : α), c3 := (0.000003677700078696943819522857666015625 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.98220002651214599609375 : α), c1 := (-0.00167441996745765209197998046875 : α), c2 := (-0.00000449546996605931781232357025146484375 : α), c3 := (-0.00000572410999666317366063594818115234375 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.972999989986419677734375 : α), c1 := (-0.0021486799232661724090576171875 : α), c2 := (-0.0000903570980881340801715850830078125 : α), c3 := (0.000000018735999418595383758656680583953857421875 : α) } : (Gen.projections.robin.Coefs α)),
    ({ c0 := (0.959999978542327880859375 : α), c1 := (-0.00305085000582039356231689453125 : α), c2 := (-0.0000900761006050743162631988525390625 : α), c3 := (0.0000016491700307597056962549686431884765625 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.94270002841949462890625 : α), c1 := (-0.00382791995070874691009521484375 : α), c2 := (-0.0000653386014164425432682037353515625 : α), c3 := (-0.000002615400035210768692195415496826171875 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.92159998416900634765625 : α), c1 := (-0.0046774600632488727569580078125 : α), c2 := (-0.0001045699973474256694316864013671875 : α), c3 := (0.00000481242977912188507616519927978515625 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.896200001239776611328125 : α), c1 := (-0.0053622298873960971832275390625 : α), c2 := (-0.00003238310091546736657619476318359375 : α), c3 := (-0.000005434319973574019968509674072265625 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.86790001392364501953125 : α), c1 := (-0.0060936301015317440032958984375 : α), c2 := (-0.000113898000563494861125946044921875 : α), c3 := (0.000003324840008644969202578067779541015625 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.834999978542327880859375 : α), c1 := (-0.0069832499139010906219482421875 : α), c2 := (-0.000064025298343040049076080322265625 : α), c3 := (0.00000093495901865026098676025867462158203125 : α) } : (Gen.projections.robin.Coefs α)),
    ({ c0 := (0.798600018024444580078125 : α), c1 := (-0.0075533799827098846435546875 : α), c2 := (-0.00005000090095563791692256927490234375 : α), c3 := (0.0000009353240102427662350237369537353515625 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.759700000286102294921875 : α), c1 := (-0.007983240298926830291748046875 : α), c2 := (-0.00003597099930630065500736236572265625 : α), c3 := (-0.000002276259920108714140951633453369140625 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.718599975109100341796875 : α), c1 := (-0.0085136704146862030029296875 : α), c2 := (-0.000070114896516315639019012451171875 : α), c3 := (-0.0000086302998170140199363231658935546875 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.67320001125335693359375 : α), c1 := (-0.009862090460956096649169921875 : α), c2 := (-0.000199568996322341263294219970703125 : α), c3 := (0.00001919739952427335083484649658203125 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.6212999820709228515625 : α), c1 := (-0.01041799969971179962158203125 : α), c2 := (0.0000883922984939999878406524658203125 : α), c3 := (0.00000624051017439342103898525238037109375 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.572200000286102294921875 : α), c1 := (-0.00906600989401340484619140625 : α), c2 := (0.000182000003405846655368804931640625 : α), c3 := (0.00000624051017439342103898525238037109375 : α) } : (Gen.projections.robin.Coefs α)),
    ({ c0 := (0.53219997882843017578125 : α), c1 := (-0.00677797012031078338623046875 : α), c2 := (0.00027560800663195550441741943359375 : α), c3 := (0.00000624051017439342103898525238037109375 : α) } : (Gen.projections.robin.Coefs α))]

def Gen.projections.robin.Y {α : Type} [Num α] : (Array (Gen.projections.robin.Coefs α)) :=
  #[({ c0 := (-0.00000000000000000520417001434011500672193600847137417986232321709394454956054688 : α), c1 := (0.012400000356137752532958984375 : α), c2 := (0.00000000000000000121431003141942957175873282760214522113528801128268241882324219 : α), c3 := (-0.00000000008452839816985857623876654542982578277587890625 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.061999998986721038818359375 : α), c1 := (0.012400000356137752532958984375 : α), c2 := (-0.0000000012679299832285551019595004618167877197265625 : α), c3 := (0.0000000004226420047270806890082894824445247650146484375 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.12399999797344207763671875 : α), c1 := (0.012400000356137752532958984375 : α), c2 := (0.0000000050717101629516037064604461193084716796875 : α), c3 := (-0.0000000016060399676831593751558102667331695556640625 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.18600000441074371337890625 : α), c1 := (0.012399899773299694061279296875 : α), c2 := (-0.0000000190189002324814282474108040332794189453125 : α), c3 := (0.00000000600152016971833290881477296352386474609375 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.2479999959468841552734375 : α), c1 := (0.012400199659168720245361328125 : α), c2 := (0.00000007100390320147198508493602275848388671875 : α), c3 := (-0.0000000224000000770274709793739020824432373046875 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.310000002384185791015625 : α), c1 := (0.0123992003500461578369140625 : α), c2 := (-0.000000264996998566857655532658100128173828125 : α), c3 := (0.00000008359860004247821052558720111846923828125 : α) } : (Gen.projections.robin.Coefs α)),
    ({ c0 := (0.3720000088214874267578125 : α), c1 := (0.012402899563312530517578125 : α), c2 := (0.000000988982947092154063284397125244140625 : α), c3 := (-0.000000311994000412596506066620349884033203125 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.4339999854564666748046875 : α), c1 := (0.01238930039107799530029296875 : α), c2 := (-0.00000369093004337628372013568878173828125 : α), c3 := (-0.000000435620989946983172558248043060302734375 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.4957999885082244873046875 : α), c1 := (0.012319800443947315216064453125 : α), c2 := (-0.000010225199730484746396541595458984375 : α), c3 := (-0.00000034552300576251582242548465728759765625 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.557099997997283935546875 : α), c1 := (0.012191600166261196136474609375 : α), c2 := (-0.000015408100807690061628818511962890625 : α), c3 := (-0.00000058228800980941741727292537689208984375 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.617600023746490478515625 : α), c1 := (0.011993800289928913116455078125 : α), c2 := (-0.000024142400434357114136219024658203125 : α), c3 := (-0.0000005253269819149863906204700469970703125 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.67690002918243408203125 : α), c1 := (0.01171300001442432403564453125 : α), c2 := (-0.00003202230072929523885250091552734375 : α), c3 := (-0.00000051640500942085054703056812286376953125 : α) } : (Gen.projections.robin.Coefs α)),
    ({ c0 := (0.734600007534027099609375 : α), c1 := (0.0113540999591350555419921875 : α), c2 := (-0.00003976840162067674100399017333984375 : α), c3 := (-0.000000609051994615583680570125579833984375 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.79030001163482666015625 : α), c1 := (0.010910700075328350067138671875 : α), c2 := (-0.000048904199502430856227874755859375 : α), c3 := (-0.00000104739001471898518502712249755859375 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.84350001811981201171875 : α), c1 := (0.010343099944293498992919921875 : α), c2 := (-0.000064615000155754387378692626953125 : α), c3 := (-0.0000000014037400131172717010485939681529998779296875 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.893599987030029296875 : α), c1 := (0.0096968598663806915283203125 : α), c2 := (-0.000064635998569428920745849609375 : α), c3 := (-0.000008547000106773339211940765380859375 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.939400017261505126953125 : α), c1 := (0.0084094703197479248046875 : α), c2 := (-0.000192841005627997219562530517578125 : α), c3 := (-0.00000421059985455940477550029754638671875 : α) } : (Gen.projections.robin.Coefs α)), ({ c0 := (0.976100027561187744140625 : α), c1 := (0.0061652702279388904571533203125 : α), c2 := (-0.00025599999935366213321685791015625 : α), c3 := (-0.00000421059985455940477550029754638671875 : α) } : (Gen.projections.robin.Coefs α)),
    ({ c0 := (1.0 : α), c1 := (0.0032894699834287166595458984375 : α), c2 := (-0.000319159007631242275238037109375 : α), c3 := (-0.00000421059985455940477550029754638671875 : α) } : (Gen.projections.robin.Coefs α))]

def Gen.projections.robin.poly {α : Type} [Num α] (coef : (Gen.projections.robin.Coefs α)) (z : α) : α :=
  (let c0 := coef.c0; let c1 := coef.c1; let c2 := coef.c2; let c3 := coef.c3; c0 + (z * (c1 + (z * (c2 + (z * c3))))))

def Gen.projections.robin.Robin.forward {α : Type} [Num α] (self : Gen.projections.robin.Robin) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut width := Num.abs phi
  if (Num.isNan width) = true then
    throw Gen.engine.TransformError.OutsideDomain
  let mut index := Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) (Num.floor ((width * (Gen.projections.robin.C1 (α := α) : α)) + (1.0e-15 : α)))
  if index < (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  if index ≥ (Gen.projections.robin.NODES (α := α) : Int) then
    index := (Gen.projections.robin.NODES (α := α) : Int)
  width := (Gen.projections.robin.RAD_TO_DEG (α := α) : α) * (width - ((Gen.projections.robin.RC1 (α := α) : α) * (Num.ofInt index : α)))
  let x := (((Gen.projections.robin.poly (α := α)) (Rs.idx (Gen.projections.robin.X (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 index)) width) * (Gen.projections.robin.FXC (α := α) : α)) * lam
  let mut y := ((Gen.projections.robin.poly (α := α)) (Rs.idx (Gen.projections.robin.Y (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 index)) width) * (Gen.projections.robin.FYC (α := α) : α)
  if phi < (0.0 : α) then
    y := -y
  return (x, y)

def Gen.projections.robin.slope {α : Type} [Num α] (coef : (Gen.projections.robin.Coefs α)) (z : α) : α :=
  (let c1 := coef.c1; let c2 := coef.c2; let c3 := coef.c3; (c1 + (((2.0 : α) * z) * c2)) + (((z * z) * (3.0 : α)) * c3))

def Gen.projections.robin.Robin.inverse {α : Type} [Num α] (self : Gen.projections.robin.Robin) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam := x / (Gen.projections.robin.FXC (α := α) : α)
  let mut phi := Num.abs (y / (Gen.projections.robin.FYC (α := α) : α))
  if phi ≥ (1.0 : α) then
    if phi > (Gen.projections.robin.ONEEPS (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    phi := if y < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
    lam := lam / (Rs.idx (Gen.projections.robin.X (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 (Gen.projections.robin.NODES (α := α) : Int))).c0
    return (lam, phi)
  let mut index := Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) (Num.floor (phi * (Num.ofInt (Gen.projections.robin.NODES (α := α) : Int) : α)))
  if (index < (0 : Int)) ∨ (index ≥ (Gen.projections.robin.NODES (α := α) : Int)) then
    throw Gen.engine.TransformError.OutsideDomain
  for _ in [0:Rs.loopFuel] do
    if (Rs.idx (Gen.projections.robin.Y (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 index)).c0 > phi then
      index := index - (1 : Int)
    else
      if (Rs.idx (Gen.projections.robin.Y (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 (index + (1 : Int)))).c0 ≤ phi then
        index := index + (1 : Int)
      else
        break
    if ¬ ((decide ((0 : Int) ≤ index) && decide (index < (Gen.projections.robin.NODES (α := α) : Int))) = true) then
      throw Gen.engine.TransformError.OutsideDomain
  let row := Rs.idx (Gen.projections.robin.Y (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 index)
  let mut t := ((5.0 : α) * (phi - row.c0)) / ((Rs.idx (Gen.projections.robin.Y (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 (index + (1 : Int)))).c0 - row.c0)
  let mut guard := (100 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let step := (((Gen.projections.robin.poly (α := α)) row t) - phi) / ((Gen.projections.robin.slope (α := α)) row t)
    t := t - step
    if (Num.abs step) < (1.0e-10 : α) then
      break
    guard := guard - (1 : Int)
  if guard = (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  phi := (((5.0 : α) * (Num.ofInt index : α)) + t) * (Gen.projections.robin.DEG (α := α) : α)
  if y < (0.0 : α) then
    phi := -phi
  lam := lam / ((Gen.projections.robin.poly (α := α)) (Rs.idx (Gen.projections.robin.X (α := α) : (Array (Gen.projections.robin.Coefs α))) (Rs.wrapU 64 index)) t)
  if (Num.abs lam) > (Num.pi : α) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lam, phi)

end ProjModel
