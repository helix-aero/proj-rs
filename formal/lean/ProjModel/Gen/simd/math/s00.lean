-- Written by formal/extract from src/simd/math.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.simd.math.C1 {α : Type} [Num α] : α :=
  (4.16666666666666019037e-2 : α)

@[nospecialize] def Gen.simd.math.C2 {α : Type} [Num α] : α :=
  (-1.38888888888741095749e-3 : α)

@[nospecialize] def Gen.simd.math.C3 {α : Type} [Num α] : α :=
  (2.48015872894767294178e-5 : α)

@[nospecialize] def Gen.simd.math.C4 {α : Type} [Num α] : α :=
  (-2.75573143513906633035e-7 : α)

@[nospecialize] def Gen.simd.math.C5 {α : Type} [Num α] : α :=
  (2.08757232129817482790e-9 : α)

@[nospecialize] def Gen.simd.math.C6 {α : Type} [Num α] : α :=
  (-1.13596475577881948265e-11 : α)

@[nospecialize] def Gen.simd.math.PIO2_HI {α : Type} [Num α] : α :=
  (1.5707963267948965580 : α)

@[nospecialize] def Gen.simd.math.PIO2_LO {α : Type} [Num α] : α :=
  (-1.4973849048591698e-33 : α)

@[nospecialize] def Gen.simd.math.PIO2_MID {α : Type} [Num α] : α :=
  (6.1232339957367660359e-17 : α)

@[nospecialize] def Gen.simd.math.REDUCTION_LIMIT {α : Type} [Num α] : α :=
  (1048576.0 : α)

@[nospecialize] def Gen.simd.math.S1 {α : Type} [Num α] : α :=
  (-1.66666666666666324348e-1 : α)

@[nospecialize] def Gen.simd.math.S2 {α : Type} [Num α] : α :=
  (8.33333333332248946124e-3 : α)

@[nospecialize] def Gen.simd.math.S3 {α : Type} [Num α] : α :=
  (-1.98412698298579493134e-4 : α)

@[nospecialize] def Gen.simd.math.S4 {α : Type} [Num α] : α :=
  (2.75573137070700676789e-6 : α)

@[nospecialize] def Gen.simd.math.S5 {α : Type} [Num α] : α :=
  (-2.50507602534068634195e-8 : α)

@[nospecialize] def Gen.simd.math.S6 {α : Type} [Num α] : α :=
  (1.58969099521155010221e-10 : α)

@[nospecialize] def Gen.simd.math.TWO_OVER_PI {α : Type} [Num α] : α :=
  (6.3661977236758138243e-1 : α)

@[nospecialize] def Gen.simd.math.ATAN_SMALL {α : Type} [Num α] : α :=
  (0.66 : α)

@[nospecialize] def Gen.simd.math.TAN_3PI_8 {α : Type} [Num α] : α :=
  (2.414213562373095 : α)

@[nospecialize] def Gen.simd.math.ATAN_P {α : Type} [Num α] : (Array α) :=
  #[(-6.485021904942025371773e1 : α), (-1.228866684490136173410e2 : α), (-7.500855792314704667340e1 : α), (-1.615753718733365076637e1 : α), (-8.750608600031904122785e-1 : α)]

@[nospecialize] def Gen.simd.math.ATAN_Q {α : Type} [Num α] : (Array α) :=
  #[(1.945506571482613964425e2 : α), (4.853903996359136964868e2 : α), (4.328810604912902668951e2 : α), (1.650270098316988542046e2 : α), (2.485846490142306297962e1 : α)]

@[nospecialize] def Gen.simd.math.PI_HI {α : Type} [Num α] : α :=
  (3.1415926535897931160 : α)

@[nospecialize] def Gen.simd.math.PI_LO {α : Type} [Num α] : α :=
  (1.2246467991473531772e-16 : α)

@[nospecialize] def Gen.simd.math.INV_LN2 {α : Type} [Num α] : α :=
  (1.44269504088896338700 : α)

@[nospecialize] def Gen.simd.math.LN2_HI {α : Type} [Num α] : α :=
  (6.93147180369123816490e-1 : α)

@[nospecialize] def Gen.simd.math.LN2_LO {α : Type} [Num α] : α :=
  (1.90821492927058770002e-10 : α)

@[nospecialize] def Gen.simd.math.EXP_COEFFS {α : Type} [Num α] : (Array α) :=
  #[(1.0 : α) / (2.0 : α), (1.0 : α) / (6.0 : α), (1.0 : α) / (24.0 : α), (1.0 : α) / (120.0 : α), (1.0 : α) / (720.0 : α), (1.0 : α) / (5040.0 : α),
    (1.0 : α) / (40320.0 : α), (1.0 : α) / (362880.0 : α), (1.0 : α) / (3628800.0 : α), (1.0 : α) / (39916800.0 : α), (1.0 : α) / (479001600.0 : α), (1.0 : α) / (6227020800.0 : α)]

@[nospecialize] def Gen.simd.math.LOG_P {α : Type} [Num α] : (Array α) :=
  #[(7.70838733755885391666 : α), (1.79368678507819816313e1 : α), (1.44989225341610930846e1 : α), (4.70579119878881725854 : α), (4.97494994976747001425e-1 : α), (1.01875663804580931796e-4 : α)]

@[nospecialize] def Gen.simd.math.LOG_Q {α : Type} [Num α] : (Array α) :=
  #[(2.31251620126765340583e1 : α), (7.11544750618563894466e1 : α), (8.29875266912776603211e1 : α), (4.52279145837532221105e1 : α), (1.12873587189167450590e1 : α)]

@[nospecialize] def Gen.simd.math.SQRT_2 {α : Type} [Num α] : α :=
  (1.4142135623730951 : α)

@[nospecialize] def Gen.simd.math.SERIES_LIMIT {α : Type} [Num α] : α :=
  (0.15 : α)

end ProjModel
