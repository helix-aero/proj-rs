-- Written by formal/extract from src/projections/cart_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.cart_batch.vector.forward {α : Type} [Num α] (earth : (Gen.ellipsoid.Ellipsoid α)) (tok : Gen.outside.PacketToken) (lam : (Gen.outside.Packet α)) (phi : (Gen.outside.Packet α)) (height : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α) × (Gen.outside.Packet α))) := Id.run do
  let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value
  if ¬ ((Gen.outside.PacketMask.all (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) lam) (Gen.outside.Packet.is_finite (α := α) phi)) (Gen.outside.Packet.is_finite (α := α) height))) = true) then
    return none
  let (sin_phi, cos_phi) := Gen.outside.Packet.sin_cos (α := α) phi
  let (sin_lam, cos_lam) := Gen.outside.Packet.sin_cos (α := α) lam
  let n := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (0.0 : α) then (k (Gen.ellipsoid.Ellipsoid.a' (α := α) earth)) else (Gen.outside.Packet.div (α := α) (k (Gen.ellipsoid.Ellipsoid.a' (α := α) earth)) (Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.sub (α := α) (k (1.0 : α)) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k (Gen.ellipsoid.Ellipsoid.es' (α := α) earth)) sin_phi) sin_phi))))
  let radius := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.add (α := α) n height) cos_phi
  let z := Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.add (α := α) (Gen.outside.Packet.mul (α := α) n (k ((1.0 : α) - (Gen.ellipsoid.Ellipsoid.es' (α := α) earth)))) height) sin_phi
  return some (Gen.outside.Packet.mul (α := α) radius cos_lam, Gen.outside.Packet.mul (α := α) radius sin_lam, z)

@[nospecialize] def Gen.engine.cart_batch.vector.inverse {α : Type} [Num α] (earth : (Gen.ellipsoid.Ellipsoid α)) (tok : Gen.outside.PacketToken) (x : (Gen.outside.Packet α)) (y : (Gen.outside.Packet α)) (z : (Gen.outside.Packet α)) : (Option ((Gen.outside.Packet α) × (Gen.outside.Packet α) × (Gen.outside.Packet α))) :=
  (let k := fun value => (Gen.outside.Packet.splat (α := α)) tok value; let b_div := (1.0 : α) - (Gen.ellipsoid.Ellipsoid.flattening (α := α) earth); let (x_div, y_div, z_div) := (Gen.outside.Packet.mul (α := α) x (k (Gen.ellipsoid.Ellipsoid.ra' (α := α) earth)), Gen.outside.Packet.mul (α := α) y (k (Gen.ellipsoid.Ellipsoid.ra' (α := α) earth)), Gen.outside.Packet.mul (α := α) z (k (Gen.ellipsoid.Ellipsoid.ra' (α := α) earth))); let p_div := Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.mul_add (α := α) x_div x_div (Gen.outside.Packet.mul (α := α) y_div y_div)); let p_b := Gen.outside.Packet.mul (α := α) p_div (k b_div); let norm := Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.mul_add (α := α) z_div z_div (Gen.outside.Packet.mul (α := α) p_b p_b)); let inv_norm := Gen.outside.Packet.div (α := α) (k (1.0 : α)) norm; let (c, s) := (Gen.outside.Packet.mul (α := α) p_b inv_norm, Gen.outside.Packet.mul (α := α) z_div inv_norm); let y_phi := Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k ((Gen.ellipsoid.Ellipsoid.e2s (α := α) earth) * b_div)) s) s) s z_div; let x_phi := Gen.outside.Packet.sub (α := α) p_div (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k (Gen.ellipsoid.Ellipsoid.es' (α := α) earth)) c) c) c); let norm_phi := Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.mul_add (α := α) y_phi y_phi (Gen.outside.Packet.mul (α := α) x_phi x_phi)); let inv_norm_phi := Gen.outside.Packet.div (α := α) (k (1.0 : α)) norm_phi; let (cos_phi, sin_phi) := (Gen.outside.Packet.mul (α := α) x_phi inv_norm_phi, Gen.outside.Packet.mul (α := α) y_phi inv_norm_phi); let phi := Gen.outside.Packet.atan (α := α) (Gen.outside.Packet.div (α := α) y_phi x_phi); let lam := Gen.outside.Packet.atan2 (α := α) y_div x_div; let n := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (0.0 : α) then (k (Gen.ellipsoid.Ellipsoid.a' (α := α) earth)) else (Gen.outside.Packet.div (α := α) (k (Gen.ellipsoid.Ellipsoid.a' (α := α) earth)) (Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.sub (α := α) (k (1.0 : α)) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) (k (Gen.ellipsoid.Ellipsoid.es' (α := α) earth)) sin_phi) sin_phi)))); let height := Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) (k (Gen.ellipsoid.Ellipsoid.a' (α := α) earth)) p_div) cos_phi) n; let in_domain := Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.gt (α := α) x_phi (k (0.0 : α))) (Gen.outside.Packet.gt (α := α) norm (k (0.0 : α)))) (Gen.outside.Packet.ge (α := α) cos_phi (k (1.0e-6 : α)))) (Gen.outside.Packet.is_finite (α := α) x_div)) (Gen.outside.Packet.is_finite (α := α) y_div)) (Gen.outside.Packet.is_finite (α := α) z_div); if (Gen.outside.PacketMask.all (α := α) in_domain) then some (lam, phi, height) else none)

end ProjModel
