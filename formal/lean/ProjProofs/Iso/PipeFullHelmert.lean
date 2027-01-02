import ProjModel.Gen.engine.datum_ops.s03
import ProjProofs.Iso.PipeHelmert
import ProjProofs.Iso.PipeChain

/-! # `+proj=helmert`: what `datum_ops::helmert` builds, and the steps the PROJ exporter writes -/

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace ProjProofs.PipeFull
open ProjModel ProjModel.Gen.engine ProjModel.Gen.engine.datum_ops

/-- Arc-seconds to radians, as the engine writes it. -/
noncomputable abbrev arc : ℝ := Real.pi / (180 * 3600)

theorem arc_eq : ARCSEC_TO_RAD (α := ℝ) = arc := by
  have h1 : (180.0 : ℝ) = 180 := by norm_num
  have h2 : (3600.0 : ℝ) = 3600 := by norm_num
  have hp : (Num.pi : ℝ) = Real.pi := rfl
  unfold ARCSEC_TO_RAD arc
  rw [hp, h1, h2]

/-- What the parameters of one `helmert` say, as numbers. -/
structure Values where
  (x y z rx ry rz s dx dy dz drx dry drz ds dtheta te : ℝ)

structure Says (p : Params) (v : Values) : Prop where
  x : optional_number (α := ℝ) p "x" = .ok v.x
  y : optional_number (α := ℝ) p "y" = .ok v.y
  z : optional_number (α := ℝ) p "z" = .ok v.z
  rx : optional_number (α := ℝ) p "rx" = .ok v.rx
  ry : optional_number (α := ℝ) p "ry" = .ok v.ry
  rz : optional_number (α := ℝ) p "rz" = .ok v.rz
  s : optional_number (α := ℝ) p "s" = .ok v.s
  dx : optional_number (α := ℝ) p "dx" = .ok v.dx
  dy : optional_number (α := ℝ) p "dy" = .ok v.dy
  dz : optional_number (α := ℝ) p "dz" = .ok v.dz
  drx : optional_number (α := ℝ) p "drx" = .ok v.drx
  dry : optional_number (α := ℝ) p "dry" = .ok v.dry
  drz : optional_number (α := ℝ) p "drz" = .ok v.drz
  ds : optional_number (α := ℝ) p "ds" = .ok v.ds
  dtheta : optional_number (α := ℝ) p "dtheta" = .ok v.dtheta
  te : optional_number (α := ℝ) p "t_epoch" = .ok v.te

/-- Some rotation or rotation rate is not zero. -/
def Spins (v : Values) : Prop := v.rx ≠ 0 ∨ v.ry ≠ 0 ∨ v.rz ≠ 0 ∨ v.drx ≠ 0 ∨ v.dry ≠ 0 ∨ v.drz ≠ 0

def word : Convention → String
  | .PositionVector => "position_vector"
  | .CoordinateFrame => "coordinate_frame"

/-- The shift that a spatial `helmert` with these numbers is. -/
noncomputable def shift (f : Frame ℝ) (v : Values) (angles : AngleLaw) (c : Convention) : EpochShift ℝ :=
  EpochShift.new f #[v.x, v.y, v.z] #[v.dx, v.dy, v.dz] v.te
    (Law.Spatial angles c v.s v.ds (v.rx * arc) (v.ry * arc) (v.rz * arc) (v.drx * arc) (v.dry * arc) (v.drz * arc)
      0 0 0)

theorem convention_named (p : Params) (c : Convention) (ht : Params.text (α := ℝ) p "convention" = some (word c))
    (hw : Params.flag (α := ℝ) p "towgs84" = false) : convention_of (α := ℝ) p true = .ok c := by
  have hf : Params.flag (α := ℝ) p "convention" = true := by
    unfold Params.flag
    unfold Params.text at ht
    cases h : Params.read (α := ℝ) p "convention" with
    | none => rw [h] at ht; simp at ht
    | some i => rfl
  unfold convention_of
  cases c <;> simp [ht, hf, hw, word, pure, Except.pure, bind, Except.bind]

/-- **What `helmert` builds** (no `transpose`, `towgs84` or `theta`; `s > -1e6`): translations and ppm as written,
rotations and their rates turned from arc-seconds into radians, the convention named when something rotates (position
vector otherwise), the full matrix exactly with `+exact`. -/
theorem helmert_builds (p : Params) (f : Frame ℝ) (v : Values) (c : Convention) (full : Bool) (h : Says p v)
    (ht : switch (α := ℝ) p "transpose" = .ok none) (hw : Params.flag (α := ℝ) p "towgs84" = false)
    (hth : Params.flag (α := ℝ) p "theta" = false)
    (he : switch (α := ℝ) p "exact" = .ok (if full = true then some .On else none))
    (hc : Spins v → Params.text (α := ℝ) p "convention" = some (word c)) (hs : -1000000 < v.s)
    [Decidable (Spins v)] :
    helmert (α := ℝ) p f = .ok (shift f v (if full = true then .Exact else .Linear)
      (if Spins v then c else .PositionVector)).toStep := by
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have m : (-1.0e6 : ℝ) = -1000000 := by norm_num
  have hs' : ¬ v.s ≤ -1000000 := not_le.mpr hs
  have flag_s : Params.flag (α := ℝ) p "s" = false → v.s = 0 := by
    intro hf
    have := h.s
    unfold optional_number at this
    simp [hf, pure, Except.pure, z0] at this
    exact this.symm
  have hcv : Spins v → convention_of (α := ℝ) p true = .ok c := fun sp => convention_named p c (hc sp) hw
  have spin : (((((¬v.rx = 0 ∨ ¬v.ry = 0) ∨ ¬v.rz = 0) ∨ ¬v.drx = 0) ∨ ¬v.dry = 0) ∨ ¬v.drz = 0) = Spins v := by
    simp only [Spins, ne_eq, or_assoc]
  unfold helmert
  by_cases fs : Params.flag (α := ℝ) p "s" = true <;> by_cases sp : Spins v
  all_goals
    simp only [ht, hw, hth, he, h.x, h.y, h.z, h.rx, h.ry, h.rz, h.s, h.dx, h.dy, h.dz, h.drx, h.dry, h.drz, h.ds,
      h.dtheta, h.te, fs, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte,
      false_and, m, z0, arc_eq]
  all_goals
    try simp only [spin, decide_not, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, spin]
    try have s0 := flag_s (by simpa using fs)
    cases full <;> simp [*, shift]

end ProjProofs.PipeFull

/-! ## From the exported step to the built shift -/

namespace ProjProofs.PipeFull
open ProjModel ProjModel.Gen.engine ProjModel.Gen.engine.datum_ops
open ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model
open ProjProofs.PipeHelmert

/-- Engine parameters holding exactly these `key=value` pairs. -/
noncomputable def held (kvs : List (String × String)) : Params :=
  ⟨(kvs.map fun kv => Item.new (α := ℝ) kv.1 (some kv.2) (kv.1 ++ "=" ++ kv.2) true).toArray⟩

/-- The engine's number parser reads `s` as `a`. -/
def Reads (s : String) (a : ℝ) : Prop :=
  s.isEmpty = false ∧ Rs.contains s (Rs.pChar '_') = false ∧ Gen.engine.proj_number (α := ℝ) s = some a

theorem read_held (kvs : List (String × String)) (k : String) :
    Params.read (α := ℝ) (held kvs) k =
      (kvs.find? fun kv => decide (kv.1 = k)).map fun kv =>
        Item.new (α := ℝ) kv.1 (some kv.2) (kv.1 ++ "=" ++ kv.2) true := by
  have : Params.lookup (α := ℝ) (held kvs) k =
      (kvs.find? fun kv => decide (kv.1 = k)).map fun kv =>
        Item.new (α := ℝ) kv.1 (some kv.2) (kv.1 ++ "=" ++ kv.2) true := by
    unfold Params.lookup held
    rw [List.find?_toArray, List.find?_map]
    rfl
  unfold Params.read
  rw [this]
  cases kvs.find? _ <;> rfl

theorem flag_held (kvs : List (String × String)) (k : String) :
    Params.flag (α := ℝ) (held kvs) k = (kvs.find? fun kv => decide (kv.1 = k)).isSome := by
  unfold Params.flag
  rw [read_held]
  simp

theorem text_held (kvs : List (String × String)) (k : String) :
    Params.text (α := ℝ) (held kvs) k = (kvs.find? fun kv => decide (kv.1 = k)).map (·.2) := by
  unfold Params.text
  rw [read_held, Option.map_map]
  rfl

theorem number_absent (kvs : List (String × String)) (k : String)
    (h : (kvs.find? fun kv => decide (kv.1 = k)) = none) : optional_number (α := ℝ) (held kvs) k = .ok 0 := by
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  unfold optional_number
  simp [flag_held, h, pure, Except.pure, z0]

theorem number_present (kvs : List (String × String)) (k k' s : String) (a : ℝ)
    (h : (kvs.find? fun kv => decide (kv.1 = k)) = some (k', s)) (r : Reads s a) :
    optional_number (α := ℝ) (held kvs) k = .ok a := by
  have fin : Num.isFinite a = true := rfl
  unfold optional_number Params.number
  simp [flag_held, text_held, h, r.1, r.2.1, r.2.2, Option.filter, Rs.okOr, fin, pure, Except.pure, bind,
    Except.bind]

/-- The seven strings the exporter wrote are read as these numbers. -/
structure ReadsSeven (x y z rx ry rz s : String) (v : Fin 7 → ℝ) : Prop where
  x : Reads x (v 0)
  y : Reads y (v 1)
  z : Reads z (v 2)
  rx : Reads rx (v 3)
  ry : Reads ry (v 4)
  rz : Reads rz (v 5)
  s : Reads s (v 6)

/-- The parameters of a seven-parameter step, as the exporter lists them. -/
def sevenList (full pv : Bool) (x y z rx ry rz s : String) : List (String × String) :=
  (if full = true then [("exact", "")] else []) ++
    [("x", x), ("y", y), ("z", z), ("rx", rx), ("ry", ry), ("rz", rz), ("s", s),
      ("convention", if pv = true then "position_vector" else "coordinate_frame")]

/-- Seven numbers as `helmert` takes them: rates zero. -/
def ofSeven (v : Fin 7 → ℝ) : Values := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem seven_builds (full pv : Bool) (x y z rx ry rz s : String) (v : Fin 7 → ℝ) (f : Frame ℝ)
    (r : ReadsSeven x y z rx ry rz s v) (hs : -1000000 < v 6) [Decidable (Spins (ofSeven v))] :
    helmert (α := ℝ) (held (sevenList full pv x y z rx ry rz s)) f =
      .ok (shift f (ofSeven v) (if full = true then .Exact else .Linear)
        (if Spins (ofSeven v) then (if pv = true then .PositionVector else .CoordinateFrame)
          else .PositionVector)).toStep := by
  refine helmert_builds _ f (ofSeven v) _ full ?_ ?_ ?_ ?_ ?_ ?_ hs
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
        | (refine number_absent _ _ ?_; cases full <;> simp [sevenList]; done)
        | (refine number_present _ _ _ _ _ (by cases full <;> simp [sevenList] <;> exact ⟨rfl, rfl⟩) ?_
           first
             | exact r.x | exact r.y | exact r.z | exact r.rx | exact r.ry | exact r.rz | exact r.s)
  · unfold switch
    cases full <;> simp [flag_held, sevenList, pure, Except.pure]
  · cases full <;> simp [flag_held, sevenList]
  · cases full <;> simp [flag_held, sevenList]
  · have e : Rs.getO (Rs.bytes "") 0 = none := by simp [Rs.getO, Rs.bytes]
    unfold switch
    cases full <;> simp [flag_held, text_held, sevenList, e, pure, Except.pure]
  · intro _
    cases full <;> cases pv <;> simp [text_held, sevenList, word]

/-- **Exported, then built**: a seven-parameter `+proj=helmert` step written by the PROJ exporter (no CRS, no epoch),
once its seven numbers are read back, builds the shift with those translations, rotations in arc-seconds, scale in ppm,
the convention of the method and the full matrix exactly for a full-matrix method. -/
theorem exported_seven_builds (op : Transformation ℝ) (pv full : Bool) (g g' : PipelineFormatter) (f : Frame ℝ)
    (v : Fin 7 → ℝ) (hsrc : op.source_epoch = none) (htgt : op.target_epoch = none)
    (hx : Gen.iso19111.transform_export.helmert (α := ℝ) op ⟨pv, .Seven, full⟩ none none g = .ok g')
    (r : ReadsSeven (Gen.iso19111.pipeline.proj_number (α := ℝ) (si_value (α := ℝ) op 8605))
      (Gen.iso19111.pipeline.proj_number (α := ℝ) (si_value (α := ℝ) op 8606))
      (Gen.iso19111.pipeline.proj_number (α := ℝ) (si_value (α := ℝ) op 8607))
      (written op 8608 (Real.pi / 180 / 3600)) (written op 8609 (Real.pi / 180 / 3600))
      (written op 8610 (Real.pi / 180 / 3600)) (written op 8611 (1 / 1000000)) v)
    (hs : -1000000 < v 6) [Decidable (Spins (ofSeven v))] :
    ∃ st : Gen.iso19111.pipeline.Step, g'.steps = g.steps.push st ∧ st.name = "helmert" ∧ st.inverted = false ∧
      helmert (α := ℝ) (held (st.params.toList.map fun p => (p.key, p.value))) f =
        .ok (shift f (ofSeven v) (if full = true then .Exact else .Linear)
          (if Spins (ofSeven v) then (if pv = true then .PositionVector else .CoordinateFrame)
            else .PositionVector)).toStep := by
  have e : set_step_years (α := ℝ) op.source_epoch op.target_epoch = (none, none) := by
    rw [hsrc, htgt]; rfl
  rw [helmert_step op ⟨pv, .Seven, full⟩ g none none e] at hx
  injection hx with hx
  subst hx
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  rw [← seven_builds full pv _ _ _ _ _ _ _ v f r hs]
  congr 2
  cases full <;> cases pv <;>
    simp [helmertParams, translations, rotations, sevenList]

open ProjModel.Gen.iso19111.buildop ProjModel.Gen.iso19111.buildop.transformations in
/-- **Seven values to the engine**: a position vector transformation built from seven values, exported and built again,
shifts by those very values (metres, arc-seconds turned into radians, ppm), position vector, small-angle matrix. -/
theorem position_vector_to_engine (props : Gen.iso19111.buildop.OpProps) (source target : Crs ℝ)
    (x y z rx ry rz s : ℝ) (acc : Option ℝ) (op : Transformation ℝ)
    (h : Transformation.create_position_vector (α := ℝ) props source target
      #[x, y, z, rx, ry, rz, s] acc = .ok op)
    (hsrc : op.source_epoch = none) (htgt : op.target_epoch = none) (g g' : PipelineFormatter) (f : Frame ℝ)
    (hx : Gen.iso19111.transform_export.helmert (α := ℝ) op ⟨true, .Seven, false⟩ none none g = .ok g')
    (r : ReadsSeven (Gen.iso19111.pipeline.proj_number (α := ℝ) x) (Gen.iso19111.pipeline.proj_number (α := ℝ) y)
      (Gen.iso19111.pipeline.proj_number (α := ℝ) z) (Gen.iso19111.pipeline.proj_number (α := ℝ) rx)
      (Gen.iso19111.pipeline.proj_number (α := ℝ) ry) (Gen.iso19111.pipeline.proj_number (α := ℝ) rz)
      (Gen.iso19111.pipeline.proj_number (α := ℝ) s) ![x, y, z, rx, ry, rz, s])
    (hs : -1000000 < s) [Decidable (Spins (ofSeven ![x, y, z, rx, ry, rz, s]))] :
    ∃ st : Gen.iso19111.pipeline.Step, g'.steps = g.steps.push st ∧ st.name = "helmert" ∧ st.inverted = false ∧
      helmert (α := ℝ) (held (st.params.toList.map fun p => (p.key, p.value))) f =
        .ok (shift f (ofSeven ![x, y, z, rx, ry, rz, s]) .Linear .PositionVector).toStep := by
  obtain ⟨a, b, c, d, e, k, m⟩ := PipeChain.position_vector_read_back props source target x y z rx ry rz s acc op h
  have u := PipeHelmert.units
  have n8 : written op 8608 (Real.pi / 180 / 3600) = Gen.iso19111.pipeline.proj_number (α := ℝ) rx := by
    rw [written, ← d, u.1]; rfl
  have n9 : written op 8609 (Real.pi / 180 / 3600) = Gen.iso19111.pipeline.proj_number (α := ℝ) ry := by
    rw [written, ← e, u.1]; rfl
  have n10 : written op 8610 (Real.pi / 180 / 3600) = Gen.iso19111.pipeline.proj_number (α := ℝ) rz := by
    rw [written, ← k, u.1]; rfl
  have n11 : written op 8611 (1 / 1000000) = Gen.iso19111.pipeline.proj_number (α := ℝ) s := by
    rw [written, ← m, u.2.1]; rfl
  have := exported_seven_builds op true false g g' f ![x, y, z, rx, ry, rz, s] hsrc htgt hx
    (by rw [a, b, c, n8, n9, n10, n11]; exact r) hs
  simpa using this

/-- **Three parameters, exported then built**: translations only, no convention, rotations and scale zero. -/
theorem exported_three_builds (op : Transformation ℝ) (pv full : Bool) (f : Frame ℝ) (v : Fin 3 → ℝ)
    (x : Reads (Gen.iso19111.pipeline.proj_number (α := ℝ) (si_value (α := ℝ) op 8605)) (v 0))
    (y : Reads (Gen.iso19111.pipeline.proj_number (α := ℝ) (si_value (α := ℝ) op 8606)) (v 1))
    (z : Reads (Gen.iso19111.pipeline.proj_number (α := ℝ) (si_value (α := ℝ) op 8607)) (v 2))
    [Decidable (Spins ⟨v 0, v 1, v 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)] :
    helmert (α := ℝ) (held ((helmertParams op ⟨pv, .Three, full⟩))) f =
      .ok (shift f ⟨v 0, v 1, v 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (if full = true then .Exact else .Linear)
        .PositionVector).toStep := by
  have ns : ¬ Spins ⟨v 0, v 1, v 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by simp [Spins]
  rw [helmert_builds _ f ⟨v 0, v 1, v 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ .PositionVector full
    ?_ ?_ ?_ ?_ ?_ (fun h => absurd h ns) (by norm_num), if_neg ns]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
        | (refine number_absent _ _ ?_; cases full <;> simp [helmertParams, translations]; done)
        | (refine number_present _ _ _ _ _ (by cases full <;> simp [helmertParams, translations] <;> exact ⟨rfl, rfl⟩) ?_
           first | exact x | exact y | exact z)
  · unfold switch
    cases full <;> simp [flag_held, helmertParams, translations, pure, Except.pure]
  · cases full <;> simp [flag_held, helmertParams, translations]
  · cases full <;> simp [flag_held, helmertParams, translations]
  · have e : Rs.getO (Rs.bytes "") 0 = none := by simp [Rs.getO, Rs.bytes]
    unfold switch
    cases full <;> simp [flag_held, text_held, helmertParams, translations, e, pure, Except.pure]

end ProjProofs.PipeFull
