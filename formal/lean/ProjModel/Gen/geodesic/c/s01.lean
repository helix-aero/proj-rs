-- Written by formal/extract from src/geodesic_c.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.geodesic.c.s00
import ProjModel.Gen.geodesic.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.geodesic.c.GeodGeodesic.from_Geodesic {α : Type} [Num α] (g : (Gen.geodesic.Geodesic α)) : (Gen.geodesic.c.GeodGeodesic α) :=
  ({ a := g.a, f := g.f, f1 := g.f1, e2 := g.e2, ep2 := g.ep2, n := g.n, b := g.b, c2 := g.c2, etol2 := g.etol2, a3x := g.a3x, c3x := g.c3x, c4x := g.c4x } : (Gen.geodesic.c.GeodGeodesic α))

@[nospecialize] def Gen.geodesic.c.GeodGeodesicLine.from_GeodesicLine {α : Type} [Num α] (l : (Gen.geodesic.GeodesicLine α)) : (Gen.geodesic.c.GeodGeodesicLine α) :=
  ({ lat1 := l.lat1, lon1 := l.lon1, azi1 := l.azi1, a := l.a, f := l.f, salp1 := l.salp1, calp1 := l.calp1, a13 := l.a13, s13 := l.s13, b := l.b, c2 := l.c2, f1 := l.f1, salp0 := l.salp0, calp0 := l.calp0, k2 := l.k2, ssig1 := l.ssig1, csig1 := l.csig1, dn1 := l.dn1, stau1 := l.stau1, ctau1 := l.ctau1, somg1 := l.somg1, comg1 := l.comg1, a1m1 := l.a1m1, a2m1 := l.a2m1, a3c := l.a3c, b11 := l.b11, b21 := l.b21, b31 := l.b31, a4 := l.a4, b41 := l.b41, c1a := l.c1a, c1pa := l.c1pa, c2a := l.c2a, c3a := l.c3a, c4a := l.c4a, caps := l.caps } : (Gen.geodesic.c.GeodGeodesicLine α))

@[nospecialize] def Gen.geodesic.c.GeodPolygon.from_Polygon {α : Type} [Num α] (p : (Gen.geodesic.Polygon α)) : (Gen.geodesic.c.GeodPolygon α) :=
  ({ lat := p.lat, lon := p.lon, lat0 := p.lat0, lon0 := p.lon0, area := p.area, perimeter := p.perimeter, polyline := if p.polyline then (1 : Int) else 0, crossings := p.crossings, num := p.num } : (Gen.geodesic.c.GeodPolygon α))

end ProjModel
