import ProjProofs.Reals
import ProjModel.Gen.projections.s00
import ProjModel.Gen.projections.s02

/-! # Which file answers to which projection name -/

namespace ProjModel.Gen.projections

variable {α : Type} [Num α]

private theorem q6_n_simple (n : String) : (simple.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["fouc_s", "wag3", "wink1", "mill", "gall", "eck1", "eck2", "eck3", "eck4", "eck5", "putp1", "wag6",
    "kav7", "cc", "tcc", "tcea", "crast", "fahey", "comill", "wag2", "collg"] := by
  unfold simple.extra_keys
  dsimp only [Id.run]
  split <;> simp_all [pure]

private theorem q6_n_adams (n : String) : (adams.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["adams_hemi", "adams_ws1", "adams_ws2"] := by
  unfold adams.extra_keys
  split <;> simp_all

private theorem q6_n_aeqd (n : String) : (aeqd.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["aeqd"] := by
  unfold aeqd.extra_keys
  split <;> simp_all

private theorem q6_n_affine (n : String) : (affine.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["affine", "geogoffset", "vertoffset"] := by
  unfold affine.extra_keys
  split <;> simp_all

private theorem q6_n_airocean (n : String) : (airocean.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["airocean"] := by
  unfold airocean.extra_keys
  split <;> simp_all

private theorem q6_n_axisswap (n : String) : (axisswap.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["axisswap"] := by
  unfold axisswap.extra_keys
  split <;> simp_all

private theorem q6_n_airy (n : String) : (airy.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["airy"] := by
  unfold airy.extra_keys
  split <;> simp_all

private theorem q6_n_bipc (n : String) : (bipc.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["bipc"] := by
  unfold bipc.extra_keys
  split <;> simp_all

private theorem q6_n_calcofi (n : String) : (calcofi.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["calcofi"] := by
  unfold calcofi.extra_keys
  split <;> simp_all

private theorem q6_n_cass (n : String) : (cass.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["cass"] := by
  unfold cass.extra_keys
  split <;> simp_all

private theorem q6_n_ccon (n : String) : (ccon.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["ccon"] := by
  unfold ccon.extra_keys
  split <;> simp_all

private theorem q6_n_cea (n : String) : (cea.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["cea"] := by
  unfold cea.extra_keys
  split <;> simp_all

private theorem q6_n_chamb (n : String) : (chamb.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["chamb"] := by
  unfold chamb.extra_keys
  split <;> simp_all

private theorem q6_n_col_urban (n : String) : (col_urban.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["col_urban"] := by
  unfold col_urban.extra_keys
  split <;> simp_all

private theorem q6_n_conversions (n : String) : (conversions.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["unitconvert", "noop", "push", "pop", "set"] := by
  unfold conversions.extra_keys
  split <;> simp_all

private theorem q6_n_ellip (n : String) : (ellip.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["somerc", "gstmerc"] := by
  unfold ellip.extra_keys
  split <;> simp_all

private theorem q6_n_geos (n : String) : (geos.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["geos"] := by
  unfold geos.extra_keys
  split <;> simp_all

private theorem q6_n_gnom (n : String) : (gnom.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["gnom"] := by
  unfold gnom.extra_keys
  split <;> simp_all

private theorem q6_n_gridshift (n : String) : (gridshift.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["hgridshift", "vgridshift", "gridshift", "xyzgridshift"] := by
  unfold gridshift.extra_keys
  split <;> simp_all

private theorem q6_n_guyou (n : String) : (guyou.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["guyou"] := by
  unfold guyou.extra_keys
  split <;> simp_all

private theorem q6_n_imw_p (n : String) : (imw_p.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["imw_p"] := by
  unfold imw_p.extra_keys
  split <;> simp_all

private theorem q6_n_healpix (n : String) : (healpix.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["healpix", "rhealpix"] := by
  unfold healpix.extra_keys
  split <;> simp_all

private theorem q6_n_hourglass (n : String) : (hourglass.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["hourglass"] := by
  unfold hourglass.extra_keys
  split <;> simp_all

private theorem q6_n_interrupt (n : String) : (interrupt.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["igh", "igh_o", "imoll", "imoll_o"] := by
  unfold interrupt.extra_keys
  split <;> simp_all [or_assoc]

private theorem q6_n_interrupted (n : String) : (interrupted.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["interrupted"] := by
  unfold interrupted.extra_keys
  split <;> simp_all

private theorem q6_n_krovak (n : String) : (krovak.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["krovak", "mod_krovak"] := by
  unfold krovak.extra_keys
  split <;> simp_all

private theorem q6_n_labrd (n : String) : (labrd.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["labrd"] := by
  unfold labrd.extra_keys
  split <;> simp_all

private theorem q6_n_laea (n : String) : (laea.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["laea"] := by
  unfold laea.extra_keys
  split <;> simp_all

private theorem q6_n_lcca (n : String) : (lcca.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["lcca"] := by
  unfold lcca.extra_keys
  split <;> simp_all

private theorem q6_n_lagrng (n : String) : (lagrng.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["lagrng"] := by
  unfold lagrng.extra_keys
  split <;> simp_all

private theorem q6_n_misc (n : String) : (misc.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["august", "boggs", "denoy", "larr", "lask", "nell", "putp2", "wag7"] := by
  unfold misc.extra_keys
  split <;> simp_all

private theorem q6_n_more (n : String) : (more.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["urm5", "rpoly", "vandg", "natearth", "natearth2", "poly", "vandg2", "vandg3", "vandg4", "nicol"] := by
  unfold more.extra_keys
  dsimp only [Id.run]
  split <;> simp_all [pure]

private theorem q6_n_mod_ster (n : String) : (mod_ster.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["alsk", "gs50", "gs48", "lee_os", "mil_os"] := by
  unfold mod_ster.extra_keys
  split <;> simp_all

private theorem q6_n_models (n : String) : (models.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["deformation", "defmodel", "tinshift", "horner"] := by
  unfold models.extra_keys
  split <;> simp_all

private theorem q6_n_nsper (n : String) : (nsper.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["nsper", "tpers"] := by
  unfold nsper.extra_keys
  split <;> simp_all

private theorem q6_n_nzmg (n : String) : (nzmg.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["nzmg"] := by
  unfold nzmg.extra_keys
  split <;> simp_all

private theorem q6_n_ob_tran (n : String) : (ob_tran.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["ob_tran"] := by
  unfold ob_tran.extra_keys
  split <;> simp_all

private theorem q6_n_ocea (n : String) : (ocea.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["ocea"] := by
  unfold ocea.extra_keys
  split <;> simp_all

private theorem q6_n_oea (n : String) : (oea.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["oea"] := by
  unfold oea.extra_keys
  split <;> simp_all

private theorem q6_n_omerc (n : String) : (omerc.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["omerc"] := by
  unfold omerc.extra_keys
  split <;> simp_all

private theorem q6_n_patterson (n : String) : (patterson.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["patterson"] := by
  unfold patterson.extra_keys
  split <;> simp_all

private theorem q6_n_peirce (n : String) : (peirce.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["peirce_q"] := by
  unfold peirce.extra_keys
  split <;> simp_all

private theorem q6_n_polyhedral (n : String) : (polyhedral.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["tsea", "dsea", "isea", "ivea"] := by
  unfold polyhedral.extra_keys
  split <;> simp_all

private theorem q6_n_qsc (n : String) : (qsc.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["qsc"] := by
  unfold qsc.extra_keys
  split <;> simp_all

private theorem q6_n_robin (n : String) : (robin.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["robin"] := by
  unfold robin.extra_keys
  split <;> simp_all

private theorem q6_n_rouss (n : String) : (rouss.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["rouss"] := by
  unfold rouss.extra_keys
  split <;> simp_all

private theorem q6_n_s2 (n : String) : (s2.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["s2"] := by
  unfold s2.extra_keys
  split <;> simp_all

private theorem q6_n_sch (n : String) : (sch.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["sch"] := by
  unfold sch.extra_keys
  split <;> simp_all

private theorem q6_n_som (n : String) : (som.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["som", "misrsom", "lsat"] := by
  unfold som.extra_keys
  dsimp only [Id.run]
  split <;> simp_all [pure]

private theorem q6_n_sphere2 (n : String) : (sphere2.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["hammer", "wink2", "loxim", "gn_sinu", "urmfps", "kav5", "qua_aut", "fouc", "mbt_s", "moll", "wag4",
    "wag5", "tobmerc", "putp3", "putp3p", "putp4p", "weren", "putp5", "putp5p", "putp6", "putp6p", "sinu",
    "eck6", "mbtfps", "hatano", "mbt_fps", "nell_h", "mbtfpp", "mbtfpq", "bacon", "apian", "ortel", "times",
    "wag1", "gins8", "goode"] := by
  unfold sphere2.extra_keys
  dsimp only [Id.run]
  split <;> simp_all [pure]

private theorem q6_n_sphere3 (n : String) : (sphere3.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["euler", "murd1", "murd2", "murd3", "pconic", "tissot", "vitk1", "wintri", "aitoff"] := by
  unfold sphere3.extra_keys
  dsimp only [Id.run]
  split <;> simp_all [pure]

private theorem q6_n_sphere_ops (n : String) : (sphere_ops.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["eqearth", "bertin1953"] := by
  unfold sphere_ops.extra_keys
  split <;> simp_all

private theorem q6_n_spheroid (n : String) : (spheroid.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["geoc"] := by
  unfold spheroid.extra_keys
  split <;> simp_all

private theorem q6_n_spilhaus (n : String) : (spilhaus.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["spilhaus"] := by
  unfold spilhaus.extra_keys
  split <;> simp_all

private theorem q6_n_stere (n : String) : (stere.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["stere", "ups"] := by
  unfold stere.extra_keys
  split <;> simp_all

private theorem q6_n_sterea (n : String) : (sterea.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["sterea"] := by
  unfold sterea.extra_keys
  split <;> simp_all

private theorem q6_n_tmerczoned (n : String) : (tmerczoned.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["tmerczoned"] := by
  unfold tmerczoned.extra_keys
  split <;> simp_all

private theorem q6_n_tpeqd (n : String) : (tpeqd.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["tpeqd"] := by
  unfold tpeqd.extra_keys
  split <;> simp_all

private theorem q6_n_topocentric (n : String) : (topocentric.extra_keys (α := α) n).isSome = true ↔ n ∈
    ["topocentric"] := by
  unfold topocentric.extra_keys
  split <;> simp_all

private theorem q6_foldl_or (n : String) (fs : List (String → Option (Array String))) (a : Option (Array String)) :
    fs.foldl (fun acc f => acc.or (f n)) a = a.or (fs.findSome? (· n)) := by
  induction fs generalizing a with
  | nil => cases a <;> rfl
  | cons f fs ih =>
    rw [List.foldl_cons, ih, List.findSome?_cons]
    cases a <;> cases f n <;> rfl

private theorem q6_apart (n : String) (fs : List (String → Option (Array String))) (ls : List (List String))
    (h : List.Forall₂ (fun f l => ((f n).isSome = true ↔ n ∈ l)) fs ls) (hn : ls.flatten.Nodup) :
    (fs.filterMap (· n) = (fs.findSome? (· n)).toList) ∧ (n ∉ ls.flatten → fs.filterMap (· n) = []) := by
  induction h with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | @cons f l fs ls h1 _ ih =>
    rw [List.flatten_cons, List.nodup_append] at hn
    obtain ⟨ih1, ih2⟩ := ih hn.2.1
    rw [List.filterMap_cons, List.findSome?_cons]
    cases hf : f n with
    | none =>
      refine ⟨ih1, fun hm => ih2 fun hx => hm ?_⟩
      rw [List.flatten_cons]; exact List.mem_append_right _ hx
    | some k =>
      have hl : n ∈ l := h1.1 (by rw [hf]; rfl)
      refine ⟨?_, fun hm => absurd (by rw [List.flatten_cons]; exact List.mem_append_left _ hl) hm⟩
      show k :: _ = [k]
      rw [ih2 fun hx => hn.2.2 n hl n hx rfl]

private theorem q6_claimed (n : String) (fs : List (String → Option (Array String))) (ls : List (List String))
    (h : List.Forall₂ (fun f l => ((f n).isSome = true ↔ n ∈ l)) fs ls) (hn : fs.filterMap (· n) = []) :
    n ∉ ls.flatten := by
  induction h with
  | nil => exact List.not_mem_nil
  | @cons f l fs ls h1 _ ih =>
    rw [List.filterMap_cons] at hn
    cases hf : f n with
    | some k => rw [hf] at hn; cases hn
    | none =>
      rw [hf] at hn
      rw [List.flatten_cons, List.mem_append]
      rintro (h | h)
      · rw [hf] at h1; cases h1.2 h
      · exact ih hn h

private def q6Names : List (List String) :=
   [["fouc_s", "wag3", "wink1", "mill", "gall", "eck1", "eck2", "eck3", "eck4", "eck5", "putp1", "wag6",
     "kav7", "cc", "tcc", "tcea", "crast", "fahey", "comill", "wag2", "collg"],
    ["adams_hemi", "adams_ws1", "adams_ws2"],
    ["aeqd"],
    ["affine", "geogoffset", "vertoffset"],
    ["airocean"],
    ["axisswap"],
    ["airy"],
    ["bipc"],
    ["calcofi"],
    ["cass"],
    ["ccon"],
    ["cea"],
    ["chamb"],
    ["col_urban"],
    ["unitconvert", "noop", "push", "pop", "set"],
    ["somerc", "gstmerc"],
    ["geos"],
    ["gnom"],
    ["hgridshift", "vgridshift", "gridshift", "xyzgridshift"],
    ["guyou"],
    ["imw_p"],
    ["healpix", "rhealpix"],
    ["hourglass"],
    ["igh", "igh_o", "imoll", "imoll_o"],
    ["interrupted"],
    ["krovak", "mod_krovak"],
    ["labrd"],
    ["laea"],
    ["lcca"],
    ["lagrng"],
    ["august", "boggs", "denoy", "larr", "lask", "nell", "putp2", "wag7"],
    ["urm5", "rpoly", "vandg", "natearth", "natearth2", "poly", "vandg2", "vandg3", "vandg4", "nicol"],
    ["alsk", "gs50", "gs48", "lee_os", "mil_os"],
    ["deformation", "defmodel", "tinshift", "horner"],
    ["nsper", "tpers"],
    ["nzmg"],
    ["ob_tran"],
    ["ocea"],
    ["oea"],
    ["omerc"],
    ["patterson"],
    ["peirce_q"],
    ["tsea", "dsea", "isea", "ivea"],
    ["qsc"],
    ["robin"],
    ["rouss"],
    ["s2"],
    ["sch"],
    ["som", "misrsom", "lsat"],
    ["hammer", "wink2", "loxim", "gn_sinu", "urmfps", "kav5", "qua_aut", "fouc", "mbt_s", "moll", "wag4",
     "wag5", "tobmerc", "putp3", "putp3p", "putp4p", "weren", "putp5", "putp5p", "putp6", "putp6p", "sinu",
     "eck6", "mbtfps", "hatano", "mbt_fps", "nell_h", "mbtfpp", "mbtfpq", "bacon", "apian", "ortel", "times",
     "wag1", "gins8", "goode"],
    ["euler", "murd1", "murd2", "murd3", "pconic", "tissot", "vitk1", "wintri", "aitoff"],
    ["eqearth", "bertin1953"],
    ["geoc"],
    ["spilhaus"],
    ["stere", "ups"],
    ["sterea"],
    ["tmerczoned"],
    ["tpeqd"],
    ["topocentric"]]

private theorem q6_nodup : q6Names.flatten.Nodup := by decide +kernel

private theorem q6_files (n : String) : List.Forall₂ (fun f l => ((f n).isSome = true ↔ n ∈ l))
    [simple.extra_keys (α := α), adams.extra_keys (α := α), aeqd.extra_keys (α := α), affine.extra_keys
      (α := α), airocean.extra_keys (α := α), axisswap.extra_keys (α := α), airy.extra_keys (α := α),
      bipc.extra_keys (α := α), calcofi.extra_keys (α := α), cass.extra_keys (α := α), ccon.extra_keys (α
      := α), cea.extra_keys (α := α), chamb.extra_keys (α := α), col_urban.extra_keys (α := α),
      conversions.extra_keys (α := α), ellip.extra_keys (α := α), geos.extra_keys (α := α),
      gnom.extra_keys (α := α), gridshift.extra_keys (α := α), guyou.extra_keys (α := α), imw_p.extra_keys
      (α := α), healpix.extra_keys (α := α), hourglass.extra_keys (α := α), interrupt.extra_keys (α := α),
      interrupted.extra_keys (α := α), krovak.extra_keys (α := α), labrd.extra_keys (α := α),
      laea.extra_keys (α := α), lcca.extra_keys (α := α), lagrng.extra_keys (α := α), misc.extra_keys (α
      := α), more.extra_keys (α := α), mod_ster.extra_keys (α := α), models.extra_keys (α := α),
      nsper.extra_keys (α := α), nzmg.extra_keys (α := α), ob_tran.extra_keys (α := α), ocea.extra_keys (α
      := α), oea.extra_keys (α := α), omerc.extra_keys (α := α), patterson.extra_keys (α := α),
      peirce.extra_keys (α := α), polyhedral.extra_keys (α := α), qsc.extra_keys (α := α),
      robin.extra_keys (α := α), rouss.extra_keys (α := α), s2.extra_keys (α := α), sch.extra_keys (α :=
      α), som.extra_keys (α := α), sphere2.extra_keys (α := α), sphere3.extra_keys (α := α),
      sphere_ops.extra_keys (α := α), spheroid.extra_keys (α := α), spilhaus.extra_keys (α := α),
      stere.extra_keys (α := α), sterea.extra_keys (α := α), tmerczoned.extra_keys (α := α),
      tpeqd.extra_keys (α := α), topocentric.extra_keys (α := α)] q6Names := by
  unfold q6Names
  refine List.Forall₂.cons (q6_n_simple n) ?_
  refine List.Forall₂.cons (q6_n_adams n) ?_
  refine List.Forall₂.cons (q6_n_aeqd n) ?_
  refine List.Forall₂.cons (q6_n_affine n) ?_
  refine List.Forall₂.cons (q6_n_airocean n) ?_
  refine List.Forall₂.cons (q6_n_axisswap n) ?_
  refine List.Forall₂.cons (q6_n_airy n) ?_
  refine List.Forall₂.cons (q6_n_bipc n) ?_
  refine List.Forall₂.cons (q6_n_calcofi n) ?_
  refine List.Forall₂.cons (q6_n_cass n) ?_
  refine List.Forall₂.cons (q6_n_ccon n) ?_
  refine List.Forall₂.cons (q6_n_cea n) ?_
  refine List.Forall₂.cons (q6_n_chamb n) ?_
  refine List.Forall₂.cons (q6_n_col_urban n) ?_
  refine List.Forall₂.cons (q6_n_conversions n) ?_
  refine List.Forall₂.cons (q6_n_ellip n) ?_
  refine List.Forall₂.cons (q6_n_geos n) ?_
  refine List.Forall₂.cons (q6_n_gnom n) ?_
  refine List.Forall₂.cons (q6_n_gridshift n) ?_
  refine List.Forall₂.cons (q6_n_guyou n) ?_
  refine List.Forall₂.cons (q6_n_imw_p n) ?_
  refine List.Forall₂.cons (q6_n_healpix n) ?_
  refine List.Forall₂.cons (q6_n_hourglass n) ?_
  refine List.Forall₂.cons (q6_n_interrupt n) ?_
  refine List.Forall₂.cons (q6_n_interrupted n) ?_
  refine List.Forall₂.cons (q6_n_krovak n) ?_
  refine List.Forall₂.cons (q6_n_labrd n) ?_
  refine List.Forall₂.cons (q6_n_laea n) ?_
  refine List.Forall₂.cons (q6_n_lcca n) ?_
  refine List.Forall₂.cons (q6_n_lagrng n) ?_
  refine List.Forall₂.cons (q6_n_misc n) ?_
  refine List.Forall₂.cons (q6_n_more n) ?_
  refine List.Forall₂.cons (q6_n_mod_ster n) ?_
  refine List.Forall₂.cons (q6_n_models n) ?_
  refine List.Forall₂.cons (q6_n_nsper n) ?_
  refine List.Forall₂.cons (q6_n_nzmg n) ?_
  refine List.Forall₂.cons (q6_n_ob_tran n) ?_
  refine List.Forall₂.cons (q6_n_ocea n) ?_
  refine List.Forall₂.cons (q6_n_oea n) ?_
  refine List.Forall₂.cons (q6_n_omerc n) ?_
  refine List.Forall₂.cons (q6_n_patterson n) ?_
  refine List.Forall₂.cons (q6_n_peirce n) ?_
  refine List.Forall₂.cons (q6_n_polyhedral n) ?_
  refine List.Forall₂.cons (q6_n_qsc n) ?_
  refine List.Forall₂.cons (q6_n_robin n) ?_
  refine List.Forall₂.cons (q6_n_rouss n) ?_
  refine List.Forall₂.cons (q6_n_s2 n) ?_
  refine List.Forall₂.cons (q6_n_sch n) ?_
  refine List.Forall₂.cons (q6_n_som n) ?_
  refine List.Forall₂.cons (q6_n_sphere2 n) ?_
  refine List.Forall₂.cons (q6_n_sphere3 n) ?_
  refine List.Forall₂.cons (q6_n_sphere_ops n) ?_
  refine List.Forall₂.cons (q6_n_spheroid n) ?_
  refine List.Forall₂.cons (q6_n_spilhaus n) ?_
  refine List.Forall₂.cons (q6_n_stere n) ?_
  refine List.Forall₂.cons (q6_n_sterea n) ?_
  refine List.Forall₂.cons (q6_n_tmerczoned n) ?_
  refine List.Forall₂.cons (q6_n_tpeqd n) ?_
  refine List.Forall₂.cons (q6_n_topocentric n) ?_
  exact List.Forall₂.nil

/-- One file at most answers to a name, and its answer is that of the whole: the answers of all the files, put in one
list, are the one answer of the crate or nothing, so the order in which the files are asked does not matter. The six
names of `aea`, `bonne`, `eqc`, `eqdc` and `ortho`, asked last, have keys and no other file claims them. -/
theorem q6_extra_keys_one_owner (n : String) :
    let files : List (String → Option (Array String)) :=
      [simple.extra_keys (α := α), adams.extra_keys (α := α), aeqd.extra_keys (α := α), affine.extra_keys
      (α := α), airocean.extra_keys (α := α), axisswap.extra_keys (α := α), airy.extra_keys (α := α),
      bipc.extra_keys (α := α), calcofi.extra_keys (α := α), cass.extra_keys (α := α), ccon.extra_keys (α
      := α), cea.extra_keys (α := α), chamb.extra_keys (α := α), col_urban.extra_keys (α := α),
      conversions.extra_keys (α := α), ellip.extra_keys (α := α), geos.extra_keys (α := α),
      gnom.extra_keys (α := α), gridshift.extra_keys (α := α), guyou.extra_keys (α := α), imw_p.extra_keys
      (α := α), healpix.extra_keys (α := α), hourglass.extra_keys (α := α), interrupt.extra_keys (α := α),
      interrupted.extra_keys (α := α), krovak.extra_keys (α := α), labrd.extra_keys (α := α),
      laea.extra_keys (α := α), lcca.extra_keys (α := α), lagrng.extra_keys (α := α), misc.extra_keys (α
      := α), more.extra_keys (α := α), mod_ster.extra_keys (α := α), models.extra_keys (α := α),
      nsper.extra_keys (α := α), nzmg.extra_keys (α := α), ob_tran.extra_keys (α := α), ocea.extra_keys (α
      := α), oea.extra_keys (α := α), omerc.extra_keys (α := α), patterson.extra_keys (α := α),
      peirce.extra_keys (α := α), polyhedral.extra_keys (α := α), qsc.extra_keys (α := α),
      robin.extra_keys (α := α), rouss.extra_keys (α := α), s2.extra_keys (α := α), sch.extra_keys (α :=
      α), som.extra_keys (α := α), sphere2.extra_keys (α := α), sphere3.extra_keys (α := α),
      sphere_ops.extra_keys (α := α), spheroid.extra_keys (α := α), spilhaus.extra_keys (α := α),
      stere.extra_keys (α := α), sterea.extra_keys (α := α), tmerczoned.extra_keys (α := α),
      tpeqd.extra_keys (α := α), topocentric.extra_keys (α := α)]
    (n ∉ ["aea", "leac", "bonne", "eqc", "eqdc", "ortho"] →
      files.filterMap (· n) = (extra_keys (α := α) n).toList) ∧
    (n ∈ ["aea", "leac", "bonne", "eqc", "eqdc", "ortho"] →
      files.filterMap (· n) = [] ∧ (extra_keys (α := α) n).isSome = true) := by
  intro files
  have hf : List.Forall₂ (fun f l => ((f n).isSome = true ↔ n ∈ l)) files q6Names := q6_files n
  obtain ⟨h1, h2⟩ := q6_apart n files q6Names hf q6_nodup
  have h3 : extra_keys (α := α) n = (files.findSome? (· n)).or (if n = "aea" ∨ n = "leac" then some (aea.KEYS (α := α)) else
      if n = "bonne" then some (bonne.KEYS (α := α)) else if n = "eqc" then some (eqc.KEYS (α := α)) else
      if n = "eqdc" then some (eqdc.KEYS (α := α)) else if n = "ortho" then some (ortho.KEYS (α := α)) else none) := by
    have h4 := q6_foldl_or n files none
    rw [Option.none_or] at h4
    rw [← h4]
    unfold extra_keys
    dsimp only [Id.run, pure, bind]
    show (match files.foldl (fun acc f => acc.or (f n)) none with | some keys => _ | _ => _) = _
    cases files.foldl (fun acc f => acc.or (f n)) none with
    | some k => rfl
    | none =>
      rw [Option.none_or]
      dsimp only
      split <;> simp_all
  constructor
  · intro hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rw [h1, h3]
    simp [hn]
  · intro hn
    have h5 : files.filterMap (· n) = [] := h2 (by revert hn; intro hn; fin_cases hn <;> decide +kernel)
    refine ⟨h5, ?_⟩
    rw [h5] at h1
    have h6 : files.findSome? (· n) = none := by
      cases hh : files.findSome? (· n) with
      | none => rfl
      | some k => rw [hh] at h1; cases h1
    rw [h3, h6]
    fin_cases hn <;> rfl

private theorem q6_name_or {n a : String} {L : List String} {f : n = a → Bool} {g : ¬ n = a → Bool}
    (h : dite (n = a) f g = true) (ha : a ∈ L) (k : ∀ hn, g hn = true → n ∈ L) : n ∈ L := by
  by_cases e : n = a
  · exact e ▸ ha
  · rw [dite_eq_right e] at h
    exact k e h

set_option linter.auxLemma false in
/-- Every name in the list of the projections that PROJ computes on a sphere is a projection of the crate: no line of
the list is dead because of a misspelt name. -/
theorem q6_forces_sphere_known (n : String) (h : forces_sphere_factors (α := α) n = true) :
    (extra_keys (α := α) n).isSome = true := by
  have hm : n ∈ q6Names.flatten := by
    unfold forces_sphere_factors at h
    delta forces_sphere_factors.match_1 at h
    repeat refine q6_name_or h (by decide +kernel) fun _ h => ?_
    cases h
  have ht : n ∉ ["aea", "leac", "bonne", "eqc", "eqdc", "ortho"] := by
    intro hn; revert hm; fin_cases hn <;> decide +kernel
  have h1 := (q6_extra_keys_one_owner (α := α) n).1 ht
  cases h2 : extra_keys (α := α) n with
  | some k => rfl
  | none =>
    rw [h2] at h1
    exact absurd hm (q6_claimed n _ q6Names (q6_files n) h1)

end ProjModel.Gen.projections
