-- Written by formal/extract from src/ellipsoid.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.error

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.ellipsoid.PJ_ELLPS {α : Type} [Num α] : (Array (String × String × α × α × Bool)) :=
  #[("MERIT", "MERIT 1983", (6378137.0 : α), (298.257 : α), true), ("SGS85", "Soviet Geodetic System 85", (6378136.0 : α), (298.257 : α), true), ("GRS80", "GRS 1980(IUGG, 1980)", (6378137.0 : α), (298.257222101 : α), true), ("IAU76", "IAU 1976", (6378140.0 : α), (298.257 : α), true), ("airy", "Airy 1830", (6377563.396 : α), (299.3249646 : α), true), ("APL4.9", "Appl. Physics. 1965", (6378137.0 : α), (298.25 : α), true),
    ("NWL9D", "Naval Weapons Lab., 1965", (6378145.0 : α), (298.25 : α), true), ("mod_airy", "Modified Airy", (6377340.189 : α), (6356034.446 : α), false), ("andrae", "Andrae 1876 (Den., Iclnd.)", (6377104.43 : α), (300.0 : α), true), ("danish", "Andrae 1876 (Denmark, Iceland)", (6377019.2563 : α), (300.0 : α), true), ("aust_SA", "Australian Natl & S. Amer. 1969", (6378160.0 : α), (298.25 : α), true), ("GRS67", "GRS 67(IUGG 1967)", (6378160.0 : α), (298.247167427 : α), true),
    ("GSK2011", "GSK-2011", (6378136.5 : α), (298.2564151 : α), true), ("bessel", "Bessel 1841", (6377397.155 : α), (299.1528128 : α), true), ("bess_nam", "Bessel 1841 (Namibia)", (6377483.865 : α), (299.1528128 : α), true), ("clrk66", "Clarke 1866", (6378206.4 : α), (6356583.8 : α), false), ("clrk80", "Clarke 1880 mod.", (6378249.145 : α), (293.4663 : α), true), ("clrk80ign", "Clarke 1880 (IGN).", (6378249.2 : α), (293.4660212936269 : α), true),
    ("CPM", "Comm. des Poids et Mesures 1799", (6375738.7 : α), (334.29 : α), true), ("delmbr", "Delambre 1810 (Belgium)", (6376428.0 : α), (311.5 : α), true), ("engelis", "Engelis 1985", (6378136.05 : α), (298.2566 : α), true), ("evrst30", "Everest 1830", (6377276.345 : α), (300.8017 : α), true), ("evrst48", "Everest 1948", (6377304.063 : α), (300.8017 : α), true), ("evrst56", "Everest 1956", (6377301.243 : α), (300.8017 : α), true),
    ("evrst69", "Everest 1969", (6377295.664 : α), (300.8017 : α), true), ("evrstSS", "Everest (Sabah & Sarawak)", (6377298.556 : α), (300.8017 : α), true), ("fschr60", "Fischer (Mercury Datum) 1960", (6378166.0 : α), (298.3 : α), true), ("fschr60m", "Modified Fischer 1960", (6378155.0 : α), (298.3 : α), true), ("fschr68", "Fischer 1968", (6378150.0 : α), (298.3 : α), true), ("helmert", "Helmert 1906", (6378200.0 : α), (298.3 : α), true),
    ("hough", "Hough", (6378270.0 : α), (297.0 : α), true), ("intl", "International 1924 (Hayford 1909, 1910)", (6378388.0 : α), (297.0 : α), true), ("krass", "Krassovsky, 1942", (6378245.0 : α), (298.3 : α), true), ("kaula", "Kaula 1961", (6378163.0 : α), (298.24 : α), true), ("lerch", "Lerch 1979", (6378139.0 : α), (298.257 : α), true), ("mprts", "Maupertius 1738", (6397300.0 : α), (191.0 : α), true),
    ("new_intl", "New International 1967", (6378157.5 : α), (6356772.2 : α), false), ("plessis", "Plessis 1817 (France)", (6376523.0 : α), (6355863.0 : α), false), ("PZ90", "PZ-90", (6378136.0 : α), (298.25784 : α), true), ("SEasia", "Southeast Asia", (6378155.0 : α), (6356773.3205 : α), false), ("walbeck", "Walbeck", (6376896.0 : α), (6355834.8467 : α), false), ("WGS60", "WGS 60", (6378165.0 : α), (298.3 : α), true),
    ("WGS66", "WGS 66", (6378145.0 : α), (298.25 : α), true), ("WGS72", "WGS 72", (6378135.0 : α), (298.26 : α), true), ("WGS84", "WGS 84", (6378137.0 : α), (298.257223563 : α), true), ("sphere", "Normal Sphere (r=6370997)", (6370997.0 : α), (6370997.0 : α), false)]

structure Gen.ellipsoid.Ellipsoid (α : Type) where
  a : α
  f : α
  es : α
  e : α
  n : α
  ra : α
deriving Inhabited

@[nospecialize] def Gen.ellipsoid.Ellipsoid.es' {α : Type} [Num α] (self : (Gen.ellipsoid.Ellipsoid α)) : α :=
  self.es

@[nospecialize] def Gen.ellipsoid.Ellipsoid.one_es {α : Type} [Num α] (self : (Gen.ellipsoid.Ellipsoid α)) : α :=
  (1.0 : α) - self.es

@[nospecialize] def Gen.ellipsoid.third_flattening {α : Type} [Num α] (e : α) : α :=
  (let t := Num.tan ((Num.asin e) / (2.0 : α)); t * t)

@[nospecialize] def Gen.ellipsoid.Ellipsoid.try_from_a_es {α : Type} [Num α] (a : α) (es : α) : (Except Gen.error.EllipsoidError (Gen.ellipsoid.Ellipsoid α)) := do
  if (¬ ((Num.isFinite a) = true)) ∨ (¬ ((Num.isFinite es) = true)) then
    throw Gen.error.EllipsoidError.NonFiniteParameter
  if a ≤ (0.0 : α) then
    throw Gen.error.EllipsoidError.NonPositiveSemiMajorAxis
  if ¬ ((decide ((0.0 : α) ≤ es) && decide (es < (1.0 : α))) = true) then
    throw Gen.error.EllipsoidError.InvalidFlattening
  let f := if Num.eq es (0.0 : α) then (0.0 : α) else ((1.0 : α) - (Num.sqrt ((1.0 : α) - es)))
  let e := Num.sqrt es
  return ({ a := a, f := f, es := es, e := e, n := (Gen.ellipsoid.third_flattening (α := α)) e, ra := (1.0 : α) / a } : (Gen.ellipsoid.Ellipsoid α))

@[nospecialize] def Gen.ellipsoid.Ellipsoid.a' {α : Type} [Num α] (self : (Gen.ellipsoid.Ellipsoid α)) : α :=
  self.a

@[nospecialize] def Gen.ellipsoid.Ellipsoid.try_new {α : Type} [Num α] (a : α) (inv_f : α) : (Except Gen.error.EllipsoidError (Gen.ellipsoid.Ellipsoid α)) := do
  if (¬ ((Num.isFinite a) = true)) ∨ (¬ ((Num.isFinite inv_f) = true)) then
    throw Gen.error.EllipsoidError.NonFiniteParameter
  if a ≤ (0.0 : α) then
    throw Gen.error.EllipsoidError.NonPositiveSemiMajorAxis
  if inv_f ≤ (1.0 : α) then
    throw Gen.error.EllipsoidError.InvalidFlattening
  let f := (1.0 : α) / inv_f
  let es := f * ((2.0 : α) - f)
  let e := Num.sqrt es
  return ({ a := a, f := f, es := es, e := e, n := (Gen.ellipsoid.third_flattening (α := α)) e, ra := (1.0 : α) / a } : (Gen.ellipsoid.Ellipsoid α))

@[nospecialize] def Gen.ellipsoid.Ellipsoid.grs80 {α : Type} [Num α] : (Gen.ellipsoid.Ellipsoid α) :=
  ((Gen.ellipsoid.Ellipsoid.try_new (α := α)) (6378137.0 : α) (298.257222101 : α)).toOption.getD default

@[nospecialize] def Gen.ellipsoid.Ellipsoid.b {α : Type} [Num α] (self : (Gen.ellipsoid.Ellipsoid α)) : α :=
  self.a * ((1.0 : α) - self.f)

@[nospecialize] def Gen.ellipsoid.Ellipsoid.e2s {α : Type} [Num α] (self : (Gen.ellipsoid.Ellipsoid α)) : α :=
  self.es / ((1.0 : α) - self.es)

@[nospecialize] def Gen.ellipsoid.Ellipsoid.flattening {α : Type} [Num α] (self : (Gen.ellipsoid.Ellipsoid α)) : α :=
  self.f

@[nospecialize] def Gen.ellipsoid.Ellipsoid.ra' {α : Type} [Num α] (self : (Gen.ellipsoid.Ellipsoid α)) : α :=
  self.ra

@[nospecialize] def Gen.ellipsoid.Ellipsoid.n' {α : Type} [Num α] (self : (Gen.ellipsoid.Ellipsoid α)) : α :=
  self.n

@[nospecialize] def Gen.ellipsoid.Ellipsoid.e' {α : Type} [Num α] (self : (Gen.ellipsoid.Ellipsoid α)) : α :=
  self.e

@[nospecialize] def Gen.ellipsoid.Ellipsoid.beq {α : Type} [Num α] (a b : (Gen.ellipsoid.Ellipsoid α)) : Bool :=
  (decide (Num.eq a.a b.a)) && (decide (Num.eq a.f b.f)) && (decide (Num.eq a.es b.es)) && (decide (Num.eq a.e b.e)) && (decide (Num.eq a.n b.n)) && (decide (Num.eq a.ra b.ra))

@[nospecialize] def Gen.ellipsoid.Ellipsoid.wgs84 {α : Type} [Num α] : (Gen.ellipsoid.Ellipsoid α) :=
  ((Gen.ellipsoid.Ellipsoid.try_new (α := α)) (6378137.0 : α) (298.257223563 : α)).toOption.getD default

end ProjModel
