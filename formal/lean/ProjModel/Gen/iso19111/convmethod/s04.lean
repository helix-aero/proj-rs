-- Written by formal/extract from src/iso19111/convmethod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.convmethod.s00
import ProjModel.Gen.iso19111.convmethod.s01
import ProjModel.Gen.iso19111.convmethod.s02
import ProjModel.Gen.iso19111.esri_parammap.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.convmethod.build {α : Type} [Num α] (code : Int) (values : (Array (Gen.iso19111.model.ParameterValue α))) : (Option (Gen.iso19111.model.Conversion α)) :=
  ((Gen.iso19111.model.Conversion.from_code (α := α)) (Gen.iso19111.buildop.OpProps.new (α := α)) code values).toOption

@[nospecialize] def Gen.iso19111.convmethod.measure {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (code : Int) (default_unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Measure α) :=
  (Gen.iso19111.model.Conversion.measure_of_code (α := α) conversion code).getD ({ value := (0.0 : α), unit := default_unit } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.convmethod.si {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (code : Int) : α :=
  Gen.iso19111.model.Conversion.numeric_si (α := α) conversion code

@[nospecialize] def Gen.iso19111.convmethod.lcc_1sp_to_2sp {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (e2 : α) (a : α) : (Option (Gen.iso19111.model.Conversion α)) := Id.run do
  let latitude_of_origin := (Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.LATITUDE_NATURAL_ORIGIN (α := α) : Int) (Gen.iso19111.convmethod.degree (α := α))
  let phi0 := Gen.iso19111.model.Measure.si_value (α := α) latitude_of_origin
  let k0 := (Gen.iso19111.convmethod.si (α := α)) conversion (Gen.iso19111.convmethod.SCALE_FACTOR (α := α) : Int)
  if ¬ ((Num.abs phi0) < (Rs.fracPi2 : α)) then
    return none
  if ¬ ((k0 > (0.0 : α)) ∧ (k0 ≤ ((1.0 : α) + (1.0e-10 : α)))) then
    return none
  let ec := Num.sqrt e2
  let m0 := (Gen.projmath.msfn (α := α)) (Num.sin phi0) (Num.cos phi0) e2
  let t0 := (Gen.projmath.tsfn (α := α)) phi0 (Num.sin phi0) ec
  let n := Num.sin phi0
  if (Num.abs n) < (1.0e-10 : α) then
    return none
  let longitude_of_origin := (Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.LONGITUDE_NATURAL_ORIGIN (α := α) : Int) (Gen.iso19111.convmethod.degree (α := α))
  let easting := (Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.FALSE_EASTING (α := α) : Int) (Gen.iso19111.convmethod.metre (α := α))
  let northing_si := (Gen.iso19111.convmethod.si (α := α)) conversion (Gen.iso19111.convmethod.FALSE_NORTHING (α := α) : Int)
  if (Num.abs (k0 - (1.0 : α))) ≤ (1.0e-10 : α) then
    return (Gen.iso19111.convmethod.build (α := α)) (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int) #[(Gen.iso19111.convmethod.passthrough (α := α)) latitude_of_origin, (Gen.iso19111.convmethod.passthrough (α := α)) longitude_of_origin, (Gen.iso19111.convmethod.passthrough (α := α)) latitude_of_origin, (Gen.iso19111.convmethod.passthrough (α := α)) latitude_of_origin, (Gen.iso19111.convmethod.passthrough (α := α)) easting, (Gen.iso19111.convmethod.passthrough (α := α)) ((Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.FALSE_NORTHING (α := α) : Int) (Gen.iso19111.convmethod.metre (α := α)))]
  let big_k := (k0 * m0) / (Num.powf t0 n)
  let phi1 := Num.asin ((Gen.iso19111.convmethod.find_zero_lcc_1sp_to_2sp (α := α)) n Gen.iso19111.convmethod.Parallel.North big_k ec)
  let phi2 := Num.asin ((Gen.iso19111.convmethod.find_zero_lcc_1sp_to_2sp (α := α)) n Gen.iso19111.convmethod.Parallel.South big_k ec)
  let phi1_deg := (Gen.iso19111.convmethod.round_thousandth_if_close (α := α)) ((Gen.iso19111.convmethod.rad_to_deg (α := α)) phi1)
  let phi2_deg := (Gen.iso19111.convmethod.round_thousandth_if_close (α := α)) ((Gen.iso19111.convmethod.rad_to_deg (α := α)) phi2)
  let latitude_of_origin_deg := phi0 / (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.convmethod.degree (α := α)))
  if (Num.abs ((latitude_of_origin_deg * (2.0 : α)) - (Num.floor ((latitude_of_origin_deg * (2.0 : α)) + (0.5 : α))))) < (0.2 : α) then
    let rounded_lat_of_origin := (Num.floor ((latitude_of_origin_deg * (2.0 : α)) + (0.5 : α))) / (2.0 : α)
    let m1 := (Gen.projmath.msfn (α := α)) (Num.sin phi1) (Num.cos phi1) e2
    let t1 := (Gen.projmath.tsfn (α := α)) phi1 (Num.sin phi1) ec
    let f := m1 / (n * (Num.powf t1 n))
    let t_rounded := (Gen.projmath.tsfn (α := α)) ((Gen.iso19111.convmethod.deg_to_rad (α := α)) rounded_lat_of_origin) (Num.sin ((Gen.iso19111.convmethod.deg_to_rad (α := α)) rounded_lat_of_origin)) ec
    let fn_correction := (a * f) * ((Num.powf t_rounded n) - (Num.powf t0 n))
    let fn_corrected := northing_si - fn_correction
    let fn_corrected_rounded := Num.floor (fn_corrected + (0.5 : α))
    if (Num.abs (fn_corrected - fn_corrected_rounded)) < (1.0e-8 : α) then
      return (Gen.iso19111.convmethod.build (α := α)) (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int) #[(Gen.iso19111.convmethod.angle_value (α := α)) rounded_lat_of_origin, (Gen.iso19111.convmethod.passthrough (α := α)) longitude_of_origin, (Gen.iso19111.convmethod.angle_value (α := α)) phi1_deg, (Gen.iso19111.convmethod.angle_value (α := α)) phi2_deg, (Gen.iso19111.convmethod.passthrough (α := α)) easting, (Gen.iso19111.convmethod.length_value (α := α)) fn_corrected_rounded]
  return (Gen.iso19111.convmethod.build (α := α)) (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int) #[(Gen.iso19111.convmethod.passthrough (α := α)) latitude_of_origin, (Gen.iso19111.convmethod.passthrough (α := α)) longitude_of_origin, (Gen.iso19111.convmethod.angle_value (α := α)) phi1_deg, (Gen.iso19111.convmethod.angle_value (α := α)) phi2_deg, (Gen.iso19111.convmethod.passthrough (α := α)) easting, (Gen.iso19111.convmethod.length_value (α := α)) northing_si]

@[nospecialize] def Gen.iso19111.convmethod.lcc_2sp_to_1sp {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (e2 : α) (a : α) : (Option (Gen.iso19111.model.Conversion α)) := Id.run do
  let phi_f := Gen.iso19111.model.Measure.si_value (α := α) ((Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.LATITUDE_FALSE_ORIGIN (α := α) : Int) (Gen.iso19111.convmethod.degree (α := α)))
  let phi1 := (Gen.iso19111.convmethod.si (α := α)) conversion (Gen.iso19111.convmethod.LATITUDE_1ST_STD_PARALLEL (α := α) : Int)
  let phi2 := (Gen.iso19111.convmethod.si (α := α)) conversion (Gen.iso19111.convmethod.LATITUDE_2ND_STD_PARALLEL (α := α) : Int)
  if ((¬ ((Num.abs phi_f) < (Rs.fracPi2 : α))) ∨ (¬ ((Num.abs phi1) < (Rs.fracPi2 : α)))) ∨ (¬ ((Num.abs phi2) < (Rs.fracPi2 : α))) then
    return none
  let ec := Num.sqrt e2
  let m1 := (Gen.projmath.msfn (α := α)) (Num.sin phi1) (Num.cos phi1) e2
  let m2 := (Gen.projmath.msfn (α := α)) (Num.sin phi2) (Num.cos phi2) e2
  let t1 := (Gen.projmath.tsfn (α := α)) phi1 (Num.sin phi1) ec
  let t2 := (Gen.projmath.tsfn (α := α)) phi2 (Num.sin phi2) ec
  let n_denom := (Num.ln t1) - (Num.ln t2)
  let n := if (Num.abs n_denom) < (1.0e-10 : α) then (Num.sin phi1) else (((Num.ln m1) - (Num.ln m2)) / n_denom)
  if (Num.abs n) < (1.0e-10 : α) then
    return none
  let f := m1 / (n * (Num.powf t1 n))
  let phi0 := Num.asin n
  let m0 := (Gen.projmath.msfn (α := α)) (Num.sin phi0) (Num.cos phi0) e2
  let t0 := (Gen.projmath.tsfn (α := α)) phi0 (Num.sin phi0) ec
  let f0 := m0 / (n * (Num.powf t0 n))
  let k0 := f / f0
  let t_f := (Gen.projmath.tsfn (α := α)) phi_f (Num.sin phi_f) ec
  let fn_correction := (a * f) * ((Num.powf t_f n) - (Num.powf t0 n))
  let phi0_deg := (Gen.iso19111.convmethod.round_thousandth_if_close (α := α)) ((Gen.iso19111.convmethod.rad_to_deg (α := α)) phi0)
  let northing := ((Gen.iso19111.convmethod.si (α := α)) conversion (Gen.iso19111.convmethod.NORTHING_FALSE_ORIGIN (α := α) : Int)) + (if (Num.abs fn_correction) > (1.0e-8 : α) then fn_correction else (0.0 : α))
  return (Gen.iso19111.convmethod.build (α := α)) (Gen.iso19111.convmethod.LCC_1SP (α := α) : Int) #[(Gen.iso19111.convmethod.angle_value (α := α)) phi0_deg, (Gen.iso19111.convmethod.passthrough (α := α)) ((Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.LONGITUDE_FALSE_ORIGIN (α := α) : Int) (Gen.iso19111.convmethod.degree (α := α))), Gen.iso19111.model.ParameterValue.Measure ((Gen.iso19111.model.Measure.scale (α := α)) k0), (Gen.iso19111.convmethod.passthrough (α := α)) ((Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.EASTING_FALSE_ORIGIN (α := α) : Int) (Gen.iso19111.convmethod.metre (α := α))), (Gen.iso19111.convmethod.length_value (α := α)) northing]

@[nospecialize] def Gen.iso19111.convmethod.mercator_a_to_b {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (e2 : α) : (Option (Gen.iso19111.model.Conversion α)) := Id.run do
  if ¬ Num.eq ((Gen.iso19111.convmethod.si (α := α)) conversion (Gen.iso19111.convmethod.LATITUDE_NATURAL_ORIGIN (α := α) : Int)) (0.0 : α) then
    return none
  let k0 := (Gen.iso19111.convmethod.si (α := α)) conversion (Gen.iso19111.convmethod.SCALE_FACTOR (α := α) : Int)
  if ¬ ((k0 > (0.0 : α)) ∧ (k0 ≤ ((1.0 : α) + (1.0e-10 : α)))) then
    return none
  let phi1 := if k0 ≥ (1.0 : α) then (0.0 : α) else (Num.acos (Num.sqrt (((1.0 : α) - e2) / (((1.0 : α) / (k0 * k0)) - e2))))
  return (Gen.iso19111.convmethod.build (α := α)) (Gen.iso19111.convmethod.MERCATOR_B (α := α) : Int) #[(Gen.iso19111.convmethod.angle_value (α := α)) (phi1 / (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.convmethod.degree (α := α)))), (Gen.iso19111.convmethod.passthrough (α := α)) ((Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.LONGITUDE_NATURAL_ORIGIN (α := α) : Int) (Gen.iso19111.convmethod.degree (α := α))), (Gen.iso19111.convmethod.passthrough (α := α)) ((Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.FALSE_EASTING (α := α) : Int) (Gen.iso19111.convmethod.metre (α := α))), (Gen.iso19111.convmethod.passthrough (α := α)) ((Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.FALSE_NORTHING (α := α) : Int) (Gen.iso19111.convmethod.metre (α := α)))]

@[nospecialize] def Gen.iso19111.convmethod.mercator_b_to_a {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (e2 : α) : (Option (Gen.iso19111.model.Conversion α)) := Id.run do
  let phi1 := (Gen.iso19111.convmethod.si (α := α)) conversion (Gen.iso19111.convmethod.LATITUDE_1ST_STD_PARALLEL (α := α) : Int)
  if ¬ ((Num.abs phi1) < (Rs.fracPi2 : α)) then
    return none
  let k0 := (Gen.projmath.msfn (α := α)) (Num.sin phi1) (Num.cos phi1) e2
  return (Gen.iso19111.convmethod.build (α := α)) (Gen.iso19111.convmethod.MERCATOR_A (α := α) : Int) #[(Gen.iso19111.convmethod.angle_value (α := α)) (0.0 : α), (Gen.iso19111.convmethod.passthrough (α := α)) ((Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.LONGITUDE_NATURAL_ORIGIN (α := α) : Int) (Gen.iso19111.convmethod.degree (α := α))), Gen.iso19111.model.ParameterValue.Measure ((Gen.iso19111.model.Measure.scale (α := α)) k0), (Gen.iso19111.convmethod.passthrough (α := α)) ((Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.FALSE_EASTING (α := α) : Int) (Gen.iso19111.convmethod.metre (α := α))), (Gen.iso19111.convmethod.passthrough (α := α)) ((Gen.iso19111.convmethod.measure (α := α)) conversion (Gen.iso19111.convmethod.FALSE_NORTHING (α := α) : Int) (Gen.iso19111.convmethod.metre (α := α)))]

@[nospecialize] def Gen.iso19111.convmethod.convert_to_other_method {α : Type} [Num α] (base : (Gen.iso19111.model.GeodeticCRS α)) (conversion : (Gen.iso19111.model.Conversion α)) (target : Int) : (Option (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← (Gen.iso19111.convmethod.method_code (α := α)) conversion
  let current := t'1
  if current = target then
    return (← some conversion)
  let t'2 ← Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) base
  let ellipsoid := t'2
  let e2 := (Gen.iso19111.esri_parammap.squared_eccentricity (α := α)) ellipsoid
  if e2 < (0.0 : α) then
    return (← none)
  let t'3 := (current, target)
  let (part__4, part__5) := t'3
  if (part__4 = (Gen.iso19111.convmethod.MERCATOR_A (α := α) : Int)) ∧ (part__5 = (Gen.iso19111.convmethod.MERCATOR_B (α := α) : Int)) then
    (Gen.iso19111.convmethod.mercator_a_to_b (α := α)) conversion e2
  else
    let (part__6, part__7) := t'3
    if (part__6 = (Gen.iso19111.convmethod.MERCATOR_B (α := α) : Int)) ∧ (part__7 = (Gen.iso19111.convmethod.MERCATOR_A (α := α) : Int)) then
      (Gen.iso19111.convmethod.mercator_b_to_a (α := α)) conversion e2
    else
      let (part__8, part__9) := t'3
      if (part__8 = (Gen.iso19111.convmethod.LCC_1SP (α := α) : Int)) ∧ (part__9 = (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int)) then
        (Gen.iso19111.convmethod.lcc_1sp_to_2sp (α := α)) conversion e2 (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) ellipsoid))
      else
        let (part__10, part__11) := t'3
        if (part__10 = (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int)) ∧ (part__11 = (Gen.iso19111.convmethod.LCC_1SP (α := α) : Int)) then
          (Gen.iso19111.convmethod.lcc_2sp_to_1sp (α := α)) conversion e2 (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) ellipsoid))
        else
          match t'3 with
          | _ =>
            none

end ProjModel
