import ProjProofs.Reals
import ProjModel.Gen.engine.s00

/-! # Small steps of the engine: the plane calls of `cart` and of the geocentric identity -/

namespace ProjModel.TxUnit

open ProjModel Gen.engine

/-- The two-coordinate forward of `cart` drops the height of the point above the equator: a latitude and its opposite
give the same answer, so the two-coordinate inverse cannot find the latitude back. -/
theorem tx_cart_unit_loses_hemisphere (s : CartStep ℝ) (lam phi : ℝ) :
    CartStep.unit_forward s lam (-phi) = CartStep.unit_forward s lam phi := by
  have h1 : (Num.sin (-phi) : ℝ) = -Num.sin phi := Real.sin_neg phi
  have h2 : (Num.cos (-phi) : ℝ) = Num.cos phi := Real.cos_neg phi
  unfold CartStep.unit_forward geodetic_to_cartesian
  dsimp only
  rw [h1, h2]
  simp only [mul_neg, neg_mul, neg_neg]

/-- The geocentric identity gives any pair back unchanged, both ways. -/
theorem tx_geocent_unit_round_trip (s : GeocentIdentity ℝ) (x y : ℝ) :
    (GeocentIdentity.unit_forward s x y >>= fun q => GeocentIdentity.unit_inverse s q.1 q.2) = .ok (x, y)
      ∧ (GeocentIdentity.unit_inverse s x y >>= fun q => GeocentIdentity.unit_forward s q.1 q.2) = .ok (x, y) :=
  ⟨rfl, rfl⟩

/-- One token of a PROJ string: nothing for an empty one, an error for a value without a name. -/
noncomputable def itemOf (raw : String) : Except CreateError (Option Item) :=
  let token := Rs.trimStartMatches (Gen.proj_words.unquote (α := ℝ) raw) (Rs.pChar '+')
  let text := Rs.trimStartMatches raw (Rs.pChar '+')
  if token.isEmpty = true then .ok none
  else match Rs.splitOnce token (Rs.pChar '=') with
    | some (key, value) =>
      if key.isEmpty = true then .error (.IllegalValue "parameter")
      else .ok (some { key := key, value := some value, text := text, visible := true, used := false })
    | none => .ok (some { key := token, value := none, text := text, visible := true, used := false })

/-- The tokens `parse` reads: those before the first `#`. -/
noncomputable def tokens (input : String) : Array String :=
  Gen.proj_words.split (α := ℝ)
    ((Rs.getO (Rs.split (Gen.proj_words.shrink (α := ℝ) input) (Rs.pChar '#')) 0).getD "")

/-- `parse` reads every token once, in order: it is refused exactly by a token with a value and no name (`+=5` at the head; elsewhere `shrink` joins it to the token before), and
otherwise the list holds one item for each token that is not empty, no parameter being lost or merged. -/
theorem tx_params_parse_exact (input : String) :
    Params.parse (α := ℝ) input
      = ((tokens input).toList.mapM itemOf).map (fun l => { items := (l.filterMap id).toArray }) := by
  have key : ∀ (l : List String) (f : String → Array Item → Except CreateError (ForInStep (Array Item))),
      (∀ raw acc, f raw acc = (itemOf raw).map (fun o => ForInStep.yield (acc ++ o.toArray))) →
      ∀ acc, forIn l acc f = (l.mapM itemOf).map (fun r => acc ++ (r.filterMap id).toArray) := by
    intro l f hf
    induction l with
    | nil => intro acc; simp [pure, Except.pure, Except.map]
    | cons raw l ih =>
      intro acc
      rw [List.forIn_cons, hf, List.mapM_cons]
      cases h : itemOf raw with
      | error e => rfl
      | ok o =>
        change forIn l (acc ++ o.toArray) f = _
        rw [ih]
        cases h2 : l.mapM itemOf with
        | error e => rfl
        | ok r => cases o <;> simp [Except.map, bind, Except.bind, pure, Except.pure]
  unfold Params.parse
  dsimp only
  rw [← Array.forIn_toList]
  refine (congrArg (fun z => z >>= _) (key _ _ ?_ #[])).trans ?_
  · intro raw acc
    unfold itemOf
    dsimp only
    split
    · simp [Except.map, pure, Except.pure]
    · cases Rs.splitOnce (Rs.trimStartMatches (Gen.proj_words.unquote (α := ℝ) raw) (Rs.pChar '+')) (Rs.pChar '=') with
      | none => simp [Except.map, pure, Except.pure, Item.new]
      | some kv =>
        dsimp only
        split <;> simp [Except.map, pure, Except.pure, Item.new, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · unfold tokens
    cases List.mapM itemOf _ with
    | error e => rfl
    | ok r => simp [Except.map, bind, Except.bind, pure, Except.pure]

end ProjModel.TxUnit
