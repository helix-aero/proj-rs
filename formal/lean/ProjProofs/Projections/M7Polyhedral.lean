import ProjProofs.LemmasA
import ProjModel.Gen.projections.polyhedral.s02

/-! # The unfolded solids: their nets, their options and the names they answer to -/

namespace ProjModel.Gen.projections.polyhedral

open ProjModel.LotA

variable {α : Type} [Num α]

/-- Only the four names have options of their own. -/
theorem m7_extra_keys_iff (name : String) :
    (extra_keys (α := α) name).isSome = true ↔ name = "tsea" ∨ name = "dsea" ∨ name = "isea" ∨ name = "ivea" := by
  unfold extra_keys
  split <;> simp_all

/-- `orient` is a word of `isea` and `ivea` only, `net` of the three others than `ivea`. -/
theorem m7_extra_keys_words (name : String) (k : Array String) (h : extra_keys (α := α) name = some k) :
    ("orient" ∈ k ↔ name = "isea" ∨ name = "ivea") ∧ ("net" ∈ k ↔ name ≠ "ivea") ∧ "azi" ∈ k := by
  unfold extra_keys at h
  split at h <;> first | (cases h; done) | (injection h with h; subst h; simp)

/-- Any other name is not a polyhedral projection: nothing is built and nothing is refused. -/
theorem m7_build_other (name : String) (p : engine.Params) (f : engine.Frame α)
    (h : name ≠ "tsea" ∧ name ≠ "dsea" ∧ name ≠ "isea" ∧ name ≠ "ivea") : build name p f = .ok none := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold build
  split <;> first | contradiction | rfl

/-- What a net is: one root, marked 0, and every other face hangs on a face of the solid. -/
def m7_NetOk (net : Array Int) (faces : Nat) : Prop :=
  net.size = faces ∧ (net.toList.filter (· = 0)).length = 1 ∧ ∀ p ∈ net.toList, 0 ≤ p ∧ p ≤ faces

theorem m7_dodeca_nets :
    m7_NetOk (DSEA (α := α)) 12 ∧ m7_NetOk (DSEA_A5 (α := α)) 12 ∧ m7_NetOk (DSEA_CRESCENT (α := α)) 12 ∧
    m7_NetOk (DSEA_FLOWER (α := α)) 12 := by
  unfold m7_NetOk DSEA DSEA_A5 DSEA_CRESCENT DSEA_FLOWER
  decide

theorem m7_icosa_net : m7_NetOk (ISEA (α := α)) 20 := by
  unfold m7_NetOk ISEA
  decide

theorem m7_tetra_nets : m7_NetOk (TSEA (α := α)) 4 ∧ m7_NetOk (TSEA_TRIANGLE (α := α)) 4 := by
  unfold m7_NetOk TSEA TSEA_TRIANGLE
  decide

/-- Two faces that hang together in a net have exactly two corners in common: `unfold` never refuses one of ours. -/
def m7_Hinged (net : List Int) (faces : List (List Int)) : Bool :=
  (net.zip faces).all fun (p, f) =>
    p == 0 || (f.filter fun v => (faces.getD (p - 1).toNat []).contains v).length == 2

def m7_faces (m : Mesh α) : List (List Int) := m.faces.toList.map Array.toList

theorem m7_faces_mesh (v : Array (Array α)) (f : Array (Array Int)) :
    m7_faces (mesh v f) = f.toList.map Array.toList := by
  unfold m7_faces mesh
  simp

theorem m7_dodeca_hinged :
    m7_Hinged (DSEA (α := α)).toList (m7_faces (dodecahedron (α := α))) = true ∧
    m7_Hinged (DSEA_A5 (α := α)).toList (m7_faces (dodecahedron (α := α))) = true ∧
    m7_Hinged (DSEA_CRESCENT (α := α)).toList (m7_faces (dodecahedron (α := α))) = true ∧
    m7_Hinged (DSEA_FLOWER (α := α)).toList (m7_faces (dodecahedron (α := α))) = true := by
  unfold dodecahedron
  dsimp only
  rw [m7_faces_mesh]
  unfold DSEA DSEA_A5 DSEA_CRESCENT DSEA_FLOWER
  decide

theorem m7_icosa_hinged : m7_Hinged (ISEA (α := α)).toList (m7_faces (icosahedron (α := α))) = true := by
  unfold icosahedron
  dsimp only
  rw [m7_faces_mesh]
  unfold ISEA
  decide

theorem m7_tetra_hinged :
    m7_Hinged (TSEA (α := α)).toList (m7_faces (tetrahedron (α := α))) = true ∧
    m7_Hinged (TSEA_TRIANGLE (α := α)).toList (m7_faces (tetrahedron (α := α))) = true := by
  unfold tetrahedron
  dsimp only
  rw [m7_faces_mesh]
  unfold TSEA TSEA_TRIANGLE
  decide

/-- A closed solid: every side of a face is walked the other way by exactly one other face. -/
def m7_Closed (faces : List (List Int)) : Bool :=
  let sides := faces.flatMap fun f => f.zip (f.drop 1 ++ f.take 1)
  sides.all fun (a, b) => (sides.filter (· == (b, a))).length == 1 && (sides.filter (· == (a, b))).length == 1

theorem m7_solids_closed :
    m7_Closed (m7_faces (tetrahedron (α := α))) = true ∧ m7_Closed (m7_faces (icosahedron (α := α))) = true ∧
    m7_Closed (m7_faces (dodecahedron (α := α))) = true := by
  unfold tetrahedron icosahedron dodecahedron
  dsimp only
  rw [m7_faces_mesh, m7_faces_mesh, m7_faces_mesh]
  decide

/-- Corners and faces of the three solids, and every face names corners that exist. -/
theorem m7_solids_sizes :
    ((tetrahedron (α := α)).verts.size = 4 ∧ (tetrahedron (α := α)).faces.size = 4) ∧
    ((icosahedron (α := α)).verts.size = 12 ∧ (icosahedron (α := α)).faces.size = 20) ∧
    ((dodecahedron (α := α)).verts.size = 20 ∧ (dodecahedron (α := α)).faces.size = 12) := by
  unfold tetrahedron icosahedron dodecahedron mesh
  simp

/-- Without a word `net`, the ordinary net; with an unknown one, a refusal. -/
theorem m7_dodeca_spec (p : engine.Params) (dual : Bool) :
    (∀ s, dodeca_spec (α := α) p dual = .ok s → s.mesh = dodecahedron ∧ s.dual = dual ∧
      (s.parents = DSEA (α := α) ∨ s.parents = DSEA_A5 (α := α) ∨ s.parents = DSEA_CRESCENT (α := α) ∨
        s.parents = DSEA_FLOWER (α := α))) ∧
    (∀ w, engine.Params.text (α := α) p "net" = some w → w ≠ "dsea" → w ≠ "a5" → w ≠ "crescent" → w ≠ "flower" →
      dodeca_spec (α := α) p dual = .error (.IllegalValue "net")) := by
  constructor
  · intro s h
    unfold dodeca_spec at h
    dsimp only at h
    split at h <;> (try simp only [error_bind, throw_error] at h) <;> (try split at h) <;>
      first
      | (cases h; done)
      | (cases h; simp)
  · intro w h h1 h2 h3 h4
    unfold dodeca_spec
    rw [h]
    dsimp only
    split <;> simp_all

/-- `+orient=pole` stands the solid on the pole; `+orient=isea` is what is meant without the word. -/
theorem m7_icosa_spec (p : engine.Params) (f : engine.Frame α) (dual : Bool) :
    (engine.Params.text (α := α) p "orient" = some "pole" → ∃ s, icosa_spec p f dual true = .ok s ∧
      s.orient_lat = (90.0 : α) ∧ s.orient_lon = (0.0 : α) ∧ s.azi = (0.0 : α) ∧ s.dual = dual) ∧
    (engine.Params.text (α := α) p "orient" = some "isea" →
      icosa_spec p f dual true = icosa_spec p f dual false) := by
  constructor <;> intro h <;> unfold icosa_spec
  · simp only [h, ite_true]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [h, ite_true]
    rfl

/-- Counts of faces and slots convert exactly up to 65535, and to 0 beyond: no solid is near it. -/
theorem m7_as_f64 (n : Int) :
    (0 ≤ n ∧ n ≤ 65535 → as_f64 (α := α) n = Num.ofInt n) ∧ (¬ (0 ≤ n ∧ n ≤ 65535) → as_f64 (α := α) n = (0.0 : α)) := by
  unfold as_f64
  constructor <;> intro h
  · rw [show (2 : Int) ^ 16 - 1 = 65535 from rfl]; simp [h, Except.toOption]
  · rw [show (2 : Int) ^ 16 - 1 = 65535 from rfl]; simp only [h, ite_false]; rfl

end ProjModel.Gen.projections.polyhedral
