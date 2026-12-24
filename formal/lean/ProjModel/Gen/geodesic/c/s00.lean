-- Written by formal/extract from src/geodesic_c.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.geodesic.c.GeodGeodesic (α : Type) where
  a : α
  f : α
  f1 : α
  e2 : α
  ep2 : α
  n : α
  b : α
  c2 : α
  etol2 : α
  a3x : (Array α)
  c3x : (Array α)
  c4x : (Array α)
deriving Inhabited

structure Gen.geodesic.c.GeodGeodesicLine (α : Type) where
  lat1 : α
  lon1 : α
  azi1 : α
  a : α
  f : α
  salp1 : α
  calp1 : α
  a13 : α
  s13 : α
  b : α
  c2 : α
  f1 : α
  salp0 : α
  calp0 : α
  k2 : α
  ssig1 : α
  csig1 : α
  dn1 : α
  stau1 : α
  ctau1 : α
  somg1 : α
  comg1 : α
  a1m1 : α
  a2m1 : α
  a3c : α
  b11 : α
  b21 : α
  b31 : α
  a4 : α
  b41 : α
  c1a : (Array α)
  c1pa : (Array α)
  c2a : (Array α)
  c3a : (Array α)
  c4a : (Array α)
  caps : Int
deriving Inhabited

structure Gen.geodesic.c.GeodPolygon (α : Type) where
  lat : α
  lon : α
  lat0 : α
  lon0 : α
  area : (Array α)
  perimeter : (Array α)
  polyline : Int
  crossings : Int
  num : Int
deriving Inhabited

end ProjModel
