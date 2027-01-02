-- Written by formal/extract from src/geodesic.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.geodesic.c.s00
import ProjModel.Gen.geodesic.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.geodesic.Geodesic.from_GeodGeodesic {α : Type} [Num α] (g : (Gen.geodesic.c.GeodGeodesic α)) : (Gen.geodesic.Geodesic α) :=
  ({ a := g.a, f := g.f, f1 := g.f1, ep2 := g.ep2, n := g.n, b := g.b, e2 := g.e2, c2 := g.c2, etol2 := g.etol2, a3x := g.a3x, c3x := g.c3x, c4x := g.c4x } : (Gen.geodesic.Geodesic α))

@[nospecialize] def Gen.geodesic.GeodesicLine.from_GeodGeodesicLine {α : Type} [Num α] (l : (Gen.geodesic.c.GeodGeodesicLine α)) : (Gen.geodesic.GeodesicLine α) :=
  ({ lat1 := l.lat1, lon1 := l.lon1, azi1 := l.azi1, salp1 := l.salp1, calp1 := l.calp1, a := l.a, b := l.b, c2 := l.c2, f := l.f, f1 := l.f1, salp0 := l.salp0, calp0 := l.calp0, k2 := l.k2, ssig1 := l.ssig1, csig1 := l.csig1, dn1 := l.dn1, stau1 := l.stau1, ctau1 := l.ctau1, somg1 := l.somg1, comg1 := l.comg1, a1m1 := l.a1m1, a2m1 := l.a2m1, a3c := l.a3c, b11 := l.b11, b21 := l.b21, b31 := l.b31, c1a := l.c1a, c1pa := l.c1pa, c2a := l.c2a, c3a := l.c3a, a4 := l.a4, b41 := l.b41, c4a := l.c4a, a13 := l.a13, s13 := l.s13, caps := l.caps } : (Gen.geodesic.GeodesicLine α))

@[nospecialize] def Gen.geodesic.Polygon.from_GeodPolygon {α : Type} [Num α] (p : (Gen.geodesic.c.GeodPolygon α)) : (Gen.geodesic.Polygon α) :=
  ({ polyline := decide (p.polyline ≠ (0 : Int)), lat0 := p.lat0, lon0 := p.lon0, lat := p.lat, lon := p.lon, perimeter := p.perimeter, area := p.area, num := p.num, crossings := p.crossings } : (Gen.geodesic.Polygon α))

end ProjModel
