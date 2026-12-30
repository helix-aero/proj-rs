import ProjProofs.Reals
import ProjModel.Gen.projections.s02
import ProjModel.Gen.crs.s15

set_option linter.unusedSimpArgs false

/-! # Which file builds which projection -/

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

variable (n : String) (p : engine.Params) (fr : engine.Frame α)

private theorem q6_b_simple (h : n ∉ ["fouc_s", "wag3", "wink1", "mill", "gall", "eck1", "eck2", "eck3", "eck4", "eck5", "putp1", "wag6",
    "kav7", "cc", "tcc", "tcea", "crast", "fahey", "comill", "wag2", "collg"]) :
    simple.build n p fr = .ok none := by
  unfold simple.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_adams (h : n ∉ ["adams_hemi", "adams_ws1", "adams_ws2"]) :
    adams.build n p fr = .ok none := by
  unfold adams.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_aeqd (h : n ∉ ["aeqd"]) :
    aeqd.build n p fr = .ok none := by
  unfold aeqd.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_affine (h : n ∉ ["affine", "geogoffset", "vertoffset"]) :
    affine.build n p fr = .ok none := by
  unfold affine.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_airocean (h : n ∉ ["airocean"]) :
    airocean.build n p fr = .ok none := by
  unfold airocean.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_axisswap (h : n ∉ ["axisswap"]) :
    axisswap.build n p fr = .ok none := by
  unfold axisswap.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_airy (h : n ∉ ["airy"]) :
    airy.build n p fr = .ok none := by
  unfold airy.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_bipc (h : n ∉ ["bipc"]) :
    bipc.build n p fr = .ok none := by
  unfold bipc.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_calcofi (h : n ∉ ["calcofi"]) :
    calcofi.build n p fr = .ok none := by
  unfold calcofi.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_cass (h : n ∉ ["cass"]) :
    cass.build n p fr = .ok none := by
  unfold cass.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_ccon (h : n ∉ ["ccon"]) :
    ccon.build n p fr = .ok none := by
  unfold ccon.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_cea (h : n ∉ ["cea"]) :
    cea.build n p fr = .ok none := by
  unfold cea.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_chamb (h : n ∉ ["chamb"]) :
    chamb.build n p fr = .ok none := by
  unfold chamb.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_col_urban (h : n ∉ ["col_urban"]) :
    col_urban.build n p fr = .ok none := by
  unfold col_urban.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_conversions (h : n ∉ ["unitconvert", "noop", "push", "pop", "set"]) :
    conversions.build n p fr = .ok none := by
  unfold conversions.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_ellip (h : n ∉ ["somerc", "gstmerc"]) :
    ellip.build n p fr = .ok none := by
  unfold ellip.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [h, pure, Except.pure]

private theorem q6_b_geos (h : n ∉ ["geos"]) :
    geos.build n p fr = .ok none := by
  unfold geos.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_gnom (h : n ∉ ["gnom"]) :
    gnom.build n p fr = .ok none := by
  unfold gnom.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_gridshift (h : n ∉ ["hgridshift", "vgridshift", "gridshift", "xyzgridshift"]) :
    gridshift.build n p fr = .ok none := by
  unfold gridshift.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_guyou (h : n ∉ ["guyou"]) :
    guyou.build n p fr = .ok none := by
  unfold guyou.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_imw_p (h : n ∉ ["imw_p"]) :
    imw_p.build n p fr = .ok none := by
  unfold imw_p.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_healpix (h : n ∉ ["healpix", "rhealpix"]) :
    healpix.build n p fr = .ok none := by
  unfold healpix.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_hourglass (h : n ∉ ["hourglass"]) :
    hourglass.build n p fr = .ok none := by
  unfold hourglass.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_interrupt (h : n ∉ ["igh", "igh_o", "imoll", "imoll_o"]) :
    interrupt.build n p fr = .ok none := by
  unfold interrupt.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [h, pure, Except.pure]

private theorem q6_b_interrupted (rec' : Unit → crs.ignf_definition.Cycle α) (h : n ∉ ["interrupted"]) :
    interrupted.build.once rec' n p fr = .ok none := by
  unfold interrupted.build.once
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_krovak (h : n ∉ ["krovak", "mod_krovak"]) :
    krovak.build n p fr = .ok none := by
  unfold krovak.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_labrd (h : n ∉ ["labrd"]) :
    labrd.build n p fr = .ok none := by
  unfold labrd.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_laea (h : n ∉ ["laea"]) :
    laea.build n p fr = .ok none := by
  unfold laea.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_lcca (h : n ∉ ["lcca"]) :
    lcca.build n p fr = .ok none := by
  unfold lcca.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_lagrng (h : n ∉ ["lagrng"]) :
    lagrng.build n p fr = .ok none := by
  unfold lagrng.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_misc (h : n ∉ ["august", "boggs", "denoy", "larr", "lask", "nell", "putp2", "wag7"]) :
    misc.build n p fr = .ok none := by
  unfold misc.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_more (h : n ∉ ["urm5", "rpoly", "vandg", "natearth", "natearth2", "poly", "vandg2", "vandg3", "vandg4", "nicol"]) :
    more.build n p fr = .ok none := by
  unfold more.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_mod_ster (h : n ∉ ["alsk", "gs50", "gs48", "lee_os", "mil_os"]) :
    mod_ster.build n p fr = .ok none := by
  unfold mod_ster.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  dsimp only
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_models (h : n ∉ ["deformation", "defmodel", "tinshift", "horner"]) :
    models.build n p fr = .ok none := by
  unfold models.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_nsper (h : n ∉ ["nsper", "tpers"]) :
    nsper.build n p fr = .ok none := by
  unfold nsper.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_nzmg (h : n ∉ ["nzmg"]) :
    nzmg.build n p fr = .ok none := by
  unfold nzmg.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_ob_tran (rec' : Unit → crs.ignf_definition.Cycle α) (h : n ∉ ["ob_tran"]) :
    ob_tran.build.once rec' n p fr = .ok none := by
  unfold ob_tran.build.once
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_ocea (h : n ∉ ["ocea"]) :
    ocea.build n p fr = .ok none := by
  unfold ocea.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_oea (h : n ∉ ["oea"]) :
    oea.build n p fr = .ok none := by
  unfold oea.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_omerc (h : n ∉ ["omerc"]) :
    omerc.build n p fr = .ok none := by
  unfold omerc.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_patterson (h : n ∉ ["patterson"]) :
    patterson.build n p fr = .ok none := by
  unfold patterson.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_peirce (h : n ∉ ["peirce_q"]) :
    peirce.build n p fr = .ok none := by
  unfold peirce.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_polyhedral (h : n ∉ ["tsea", "dsea", "isea", "ivea"]) :
    polyhedral.build n p fr = .ok none := by
  unfold polyhedral.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_qsc (h : n ∉ ["qsc"]) :
    qsc.build n p fr = .ok none := by
  unfold qsc.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_robin (h : n ∉ ["robin"]) :
    robin.build n p fr = .ok none := by
  unfold robin.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_rouss (h : n ∉ ["rouss"]) :
    rouss.build n p fr = .ok none := by
  unfold rouss.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_s2 (h : n ∉ ["s2"]) :
    s2.build n p fr = .ok none := by
  unfold s2.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_sch (h : n ∉ ["sch"]) :
    sch.build n p fr = .ok none := by
  unfold sch.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_som (h : n ∉ ["som", "misrsom", "lsat"]) :
    som.build n p fr = .ok none := by
  unfold som.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_sphere2 (h : n ∉ ["hammer", "wink2", "loxim", "gn_sinu", "urmfps", "kav5", "qua_aut", "fouc", "mbt_s", "moll", "wag4",
    "wag5", "tobmerc", "putp3", "putp3p", "putp4p", "weren", "putp5", "putp5p", "putp6", "putp6p", "sinu",
    "eck6", "mbtfps", "hatano", "mbt_fps", "nell_h", "mbtfpp", "mbtfpq", "bacon", "apian", "ortel", "times",
    "wag1", "gins8", "goode"]) :
    sphere2.build n p fr = .ok none := by
  unfold sphere2.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_sphere3 (h : n ∉ ["euler", "murd1", "murd2", "murd3", "pconic", "tissot", "vitk1", "wintri", "aitoff"]) :
    sphere3.build n p fr = .ok none := by
  unfold sphere3.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_sphere_ops (h : n ∉ ["eqearth", "bertin1953"]) :
    sphere_ops.build n p fr = .ok none := by
  unfold sphere_ops.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [h, pure, Except.pure]

private theorem q6_b_spheroid (h : n ∉ ["geoc"]) :
    spheroid.build n p fr = .ok none := by
  unfold spheroid.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_spilhaus (h : n ∉ ["spilhaus"]) :
    spilhaus.build n p fr = .ok none := by
  unfold spilhaus.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_stere (h : n ∉ ["stere", "ups"]) :
    stere.build n p fr = .ok none := by
  unfold stere.build
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  split <;> first | simp_all [pure, Except.pure]

private theorem q6_b_sterea (h : n ∉ ["sterea"]) :
    sterea.build n p fr = .ok none := by
  unfold sterea.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_tmerczoned (h : n ∉ ["tmerczoned"]) :
    tmerczoned.build n p fr = .ok none := by
  unfold tmerczoned.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_tpeqd (h : n ∉ ["tpeqd"]) :
    tpeqd.build n p fr = .ok none := by
  unfold tpeqd.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_b_topocentric (h : n ∉ ["topocentric"]) :
    topocentric.build n p fr = .ok none := by
  unfold topocentric.build
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp [h, pure, Except.pure]

private theorem q6_no {o : Option (Array String)} (h : o = none) (h2 : o.isSome = true) : False := by
  rw [h] at h2; cases h2

private def q6Chain {E S : Type} (tail : Except E (Option S)) : List (Except E (Option S)) → Option S → Except E (Option S)
  | [], some s => .ok (some s)
  | [], none => tail
  | b :: bs, acc => b >>= fun t => q6Chain tail bs (acc.or t)

private theorem q6_chain_none {E S : Type} (tail : Except E (Option S)) (bs : List (Except E (Option S)))
    (h : ∀ b ∈ bs, b = .ok none) (acc : Option S) : q6Chain tail bs acc = q6Chain tail [] acc := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [q6Chain, h b (List.mem_cons_self ..)]
    show q6Chain tail bs (acc.or none) = _
    rw [Option.or_none, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem q6_chain_owner {E S : Type} (n : String) (bs : List (Except E (Option S))) (ls : List (List String))
    (h : List.Forall₂ (fun b l => n ∉ l → b = .ok none) bs ls) (hn : ls.flatten.Nodup) :
    (n ∉ ls.flatten → ∀ b ∈ bs, b = .ok none) ∧
    (∀ (i : Nat) (b : Except E (Option S)) (l : List String), bs[i]? = some b → ls[i]? = some l → n ∈ l → q6Chain (.ok none) bs none = b) := by
  induction h with
  | nil => exact ⟨fun _ b hb => absurd hb List.not_mem_nil, fun i b l hb => by simp at hb⟩
  | @cons b l bs ls h1 _ ih =>
    rw [List.flatten_cons, List.nodup_append] at hn
    obtain ⟨ih1, ih2⟩ := ih hn.2.1
    refine ⟨fun hm b' hb => ?_, fun i b' l' hb hl hm => ?_⟩
    · rw [List.flatten_cons, List.mem_append, not_or] at hm
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h1 hm.1
      · exact ih1 hm.2 b' hb
    · cases i with
      | zero =>
        cases hb; cases hl
        have h2 := ih1 fun hx => hn.2.2 n hm n hx rfl
        rw [q6Chain]
        cases b with
        | error e => rfl
        | ok t =>
          show q6Chain _ bs (none.or t) = _
          rw [q6_chain_none _ _ h2]
          cases t <;> rfl
      | succ i =>
        have h3 : n ∈ ls.flatten := List.mem_flatten.2 ⟨l', List.mem_of_getElem? hl, hm⟩
        rw [q6Chain, h1 fun hx => hn.2.2 n hx n h3 rfl]
        exact ih2 i b' l' hb hl hm

private def q6BuiltNames : List (List String) :=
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
    ["tpeqd"],
    ["tmerczoned"],
    ["topocentric"]]

private theorem q6_built_nodup : q6BuiltNames.flatten.Nodup := by decide +kernel

private theorem q6_built_files (k : Nat) : List.Forall₂ (fun b l => n ∉ l → b = .ok none)
    [simple.build n p fr, adams.build n p fr, aeqd.build n p fr, affine.build n p fr, airocean.build n p
      fr, axisswap.build n p fr, airy.build n p fr, bipc.build n p fr, calcofi.build n p fr, cass.build n
      p fr, ccon.build n p fr, cea.build n p fr, chamb.build n p fr, col_urban.build n p fr,
      conversions.build n p fr, ellip.build n p fr, geos.build n p fr, gnom.build n p fr, gridshift.build
      n p fr, guyou.build n p fr, imw_p.build n p fr, healpix.build n p fr, hourglass.build n p fr,
      interrupt.build n p fr, ((crs.ignf_definition.deep (α := α) (k + 1))
      ()).part2.projections_interrupted_build n p fr, krovak.build n p fr, labrd.build n p fr, laea.build
      n p fr, lcca.build n p fr, lagrng.build n p fr, misc.build n p fr, more.build n p fr, mod_ster.build
      n p fr, models.build n p fr, nsper.build n p fr, nzmg.build n p fr, ((crs.ignf_definition.deep (α :=
      α) (k + 1)) ()).part2.projections_ob_tran_build n p fr, ocea.build n p fr, oea.build n p fr,
      omerc.build n p fr, patterson.build n p fr, peirce.build n p fr, polyhedral.build n p fr, qsc.build
      n p fr, robin.build n p fr, rouss.build n p fr, s2.build n p fr, sch.build n p fr, som.build n p fr,
      sphere2.build n p fr, sphere3.build n p fr, sphere_ops.build n p fr, spheroid.build n p fr,
      spilhaus.build n p fr, stere.build n p fr, sterea.build n p fr, tpeqd.build n p fr, tmerczoned.build
      n p fr, topocentric.build n p fr]
    q6BuiltNames := by
  unfold q6BuiltNames
  refine List.Forall₂.cons (q6_b_simple n p fr) ?_
  refine List.Forall₂.cons (q6_b_adams n p fr) ?_
  refine List.Forall₂.cons (q6_b_aeqd n p fr) ?_
  refine List.Forall₂.cons (q6_b_affine n p fr) ?_
  refine List.Forall₂.cons (q6_b_airocean n p fr) ?_
  refine List.Forall₂.cons (q6_b_axisswap n p fr) ?_
  refine List.Forall₂.cons (q6_b_airy n p fr) ?_
  refine List.Forall₂.cons (q6_b_bipc n p fr) ?_
  refine List.Forall₂.cons (q6_b_calcofi n p fr) ?_
  refine List.Forall₂.cons (q6_b_cass n p fr) ?_
  refine List.Forall₂.cons (q6_b_ccon n p fr) ?_
  refine List.Forall₂.cons (q6_b_cea n p fr) ?_
  refine List.Forall₂.cons (q6_b_chamb n p fr) ?_
  refine List.Forall₂.cons (q6_b_col_urban n p fr) ?_
  refine List.Forall₂.cons (q6_b_conversions n p fr) ?_
  refine List.Forall₂.cons (q6_b_ellip n p fr) ?_
  refine List.Forall₂.cons (q6_b_geos n p fr) ?_
  refine List.Forall₂.cons (q6_b_gnom n p fr) ?_
  refine List.Forall₂.cons (q6_b_gridshift n p fr) ?_
  refine List.Forall₂.cons (q6_b_guyou n p fr) ?_
  refine List.Forall₂.cons (q6_b_imw_p n p fr) ?_
  refine List.Forall₂.cons (q6_b_healpix n p fr) ?_
  refine List.Forall₂.cons (q6_b_hourglass n p fr) ?_
  refine List.Forall₂.cons (q6_b_interrupt n p fr) ?_
  refine List.Forall₂.cons (q6_b_interrupted n p fr _) ?_
  refine List.Forall₂.cons (q6_b_krovak n p fr) ?_
  refine List.Forall₂.cons (q6_b_labrd n p fr) ?_
  refine List.Forall₂.cons (q6_b_laea n p fr) ?_
  refine List.Forall₂.cons (q6_b_lcca n p fr) ?_
  refine List.Forall₂.cons (q6_b_lagrng n p fr) ?_
  refine List.Forall₂.cons (q6_b_misc n p fr) ?_
  refine List.Forall₂.cons (q6_b_more n p fr) ?_
  refine List.Forall₂.cons (q6_b_mod_ster n p fr) ?_
  refine List.Forall₂.cons (q6_b_models n p fr) ?_
  refine List.Forall₂.cons (q6_b_nsper n p fr) ?_
  refine List.Forall₂.cons (q6_b_nzmg n p fr) ?_
  refine List.Forall₂.cons (q6_b_ob_tran n p fr _) ?_
  refine List.Forall₂.cons (q6_b_ocea n p fr) ?_
  refine List.Forall₂.cons (q6_b_oea n p fr) ?_
  refine List.Forall₂.cons (q6_b_omerc n p fr) ?_
  refine List.Forall₂.cons (q6_b_patterson n p fr) ?_
  refine List.Forall₂.cons (q6_b_peirce n p fr) ?_
  refine List.Forall₂.cons (q6_b_polyhedral n p fr) ?_
  refine List.Forall₂.cons (q6_b_qsc n p fr) ?_
  refine List.Forall₂.cons (q6_b_robin n p fr) ?_
  refine List.Forall₂.cons (q6_b_rouss n p fr) ?_
  refine List.Forall₂.cons (q6_b_s2 n p fr) ?_
  refine List.Forall₂.cons (q6_b_sch n p fr) ?_
  refine List.Forall₂.cons (q6_b_som n p fr) ?_
  refine List.Forall₂.cons (q6_b_sphere2 n p fr) ?_
  refine List.Forall₂.cons (q6_b_sphere3 n p fr) ?_
  refine List.Forall₂.cons (q6_b_sphere_ops n p fr) ?_
  refine List.Forall₂.cons (q6_b_spheroid n p fr) ?_
  refine List.Forall₂.cons (q6_b_spilhaus n p fr) ?_
  refine List.Forall₂.cons (q6_b_stere n p fr) ?_
  refine List.Forall₂.cons (q6_b_sterea n p fr) ?_
  refine List.Forall₂.cons (q6_b_tpeqd n p fr) ?_
  refine List.Forall₂.cons (q6_b_tmerczoned n p fr) ?_
  refine List.Forall₂.cons (q6_b_topocentric n p fr) ?_
  exact List.Forall₂.nil

private theorem q6_build_chain (rec' : Unit → crs.ignf_definition.Cycle α)
    (hn : n ∉ ["aea", "leac", "bonne", "eqc", "eqdc", "ortho"]) :
    build.once rec' n p fr = q6Chain (.ok none)
      [simple.build n p fr, adams.build n p fr, aeqd.build n p fr, affine.build n p fr, airocean.build n p
      fr, axisswap.build n p fr, airy.build n p fr, bipc.build n p fr, calcofi.build n p fr, cass.build n
      p fr, ccon.build n p fr, cea.build n p fr, chamb.build n p fr, col_urban.build n p fr,
      conversions.build n p fr, ellip.build n p fr, geos.build n p fr, gnom.build n p fr, gridshift.build
      n p fr, guyou.build n p fr, imw_p.build n p fr, healpix.build n p fr, hourglass.build n p fr,
      interrupt.build n p fr, (rec' ()).part2.projections_interrupted_build n p fr, krovak.build n p fr,
      labrd.build n p fr, laea.build n p fr, lcca.build n p fr, lagrng.build n p fr, misc.build n p fr,
      more.build n p fr, mod_ster.build n p fr, models.build n p fr, nsper.build n p fr, nzmg.build n p
      fr, (rec' ()).part2.projections_ob_tran_build n p fr, ocea.build n p fr, oea.build n p fr,
      omerc.build n p fr, patterson.build n p fr, peirce.build n p fr, polyhedral.build n p fr, qsc.build
      n p fr, robin.build n p fr, rouss.build n p fr, s2.build n p fr, sch.build n p fr, som.build n p fr,
      sphere2.build n p fr, sphere3.build n p fr, sphere_ops.build n p fr, spheroid.build n p fr,
      spilhaus.build n p fr, stere.build n p fr, sterea.build n p fr, tpeqd.build n p fr, tmerczoned.build
      n p fr, topocentric.build n p fr] none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  unfold build.once
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  dsimp only [Option.none_or]
  split
  · next h => rw [h]; rfl
  · next h =>
    have h2 := Option.eq_none_iff_forall_ne_some.2 h
    rw [h2]
    show _ = Except.ok none
    dsimp only [pure, bind, Except.pure, Except.bind]
    split <;> simp_all

/-- The step built for a name is the one that its own file builds, whatever the other files are and in whatever order
they are asked, and a file refuses for its own names only. A name without keys in any file builds nothing, which is no
error. (`interrupted` and `ob_tran`, whose steps contain another projection, have their own theorems.) -/
theorem q6_build_by_owner :
    (∀ file ∈
      ([(simple.extra_keys (α := α), simple.build), (adams.extra_keys (α := α), adams.build),
      (aeqd.extra_keys (α := α), aeqd.build), (affine.extra_keys (α := α), affine.build),
      (airocean.extra_keys (α := α), airocean.build), (axisswap.extra_keys (α := α), axisswap.build),
      (airy.extra_keys (α := α), airy.build), (bipc.extra_keys (α := α), bipc.build), (calcofi.extra_keys (α := α),
      calcofi.build), (cass.extra_keys (α := α), cass.build), (ccon.extra_keys (α := α), ccon.build),
      (cea.extra_keys (α := α), cea.build), (chamb.extra_keys (α := α), chamb.build), (col_urban.extra_keys (α := α),
      col_urban.build), (conversions.extra_keys (α := α), conversions.build), (ellip.extra_keys (α := α),
      ellip.build), (geos.extra_keys (α := α), geos.build), (gnom.extra_keys (α := α), gnom.build),
      (gridshift.extra_keys (α := α), gridshift.build), (guyou.extra_keys (α := α), guyou.build),
      (imw_p.extra_keys (α := α), imw_p.build), (healpix.extra_keys (α := α), healpix.build),
      (hourglass.extra_keys (α := α), hourglass.build), (interrupt.extra_keys (α := α), interrupt.build),
      (krovak.extra_keys (α := α), krovak.build), (labrd.extra_keys (α := α), labrd.build),
      (laea.extra_keys (α := α), laea.build), (lcca.extra_keys (α := α), lcca.build), (lagrng.extra_keys (α := α),
      lagrng.build), (misc.extra_keys (α := α), misc.build), (more.extra_keys (α := α), more.build),
      (mod_ster.extra_keys (α := α), mod_ster.build), (models.extra_keys (α := α), models.build),
      (nsper.extra_keys (α := α), nsper.build), (nzmg.extra_keys (α := α), nzmg.build), (ocea.extra_keys (α := α),
      ocea.build), (oea.extra_keys (α := α), oea.build), (omerc.extra_keys (α := α), omerc.build),
      (patterson.extra_keys (α := α), patterson.build), (peirce.extra_keys (α := α), peirce.build),
      (polyhedral.extra_keys (α := α), polyhedral.build), (qsc.extra_keys (α := α), qsc.build),
      (robin.extra_keys (α := α), robin.build), (rouss.extra_keys (α := α), rouss.build), (s2.extra_keys (α := α),
      s2.build), (sch.extra_keys (α := α), sch.build), (som.extra_keys (α := α), som.build),
      (sphere2.extra_keys (α := α), sphere2.build), (sphere3.extra_keys (α := α), sphere3.build),
      (sphere_ops.extra_keys (α := α), sphere_ops.build), (spheroid.extra_keys (α := α), spheroid.build),
      (spilhaus.extra_keys (α := α), spilhaus.build), (stere.extra_keys (α := α), stere.build),
      (sterea.extra_keys (α := α), sterea.build), (tpeqd.extra_keys (α := α), tpeqd.build),
      (tmerczoned.extra_keys (α := α), tmerczoned.build), (topocentric.extra_keys (α := α), topocentric.build)] :
        List ((String → Option (Array String)) × (String → engine.Params → engine.Frame α →
          Except engine.CreateError (Option (engine.Step α))))),
      (file.1 n).isSome = true → build n p fr = file.2 n p fr) ∧
    ((extra_keys (α := α) n) = none → build n p fr = .ok none) := by
  have hf := q6_built_files n p fr 999999 (α := α)
  have hc : n ∈ q6BuiltNames.flatten → n ∉ ["aea", "leac", "bonne", "eqc", "eqdc", "ortho"] := by
    intro hm hn; revert hm; fin_cases hn <;> decide +kernel
  have own : ∀ (i : Nat) (b : Except engine.CreateError (Option (engine.Step α))) (l : List String),
      ([simple.build n p fr, adams.build n p fr, aeqd.build n p fr, affine.build n p fr, airocean.build n p
      fr, axisswap.build n p fr, airy.build n p fr, bipc.build n p fr, calcofi.build n p fr, cass.build n
      p fr, ccon.build n p fr, cea.build n p fr, chamb.build n p fr, col_urban.build n p fr,
      conversions.build n p fr, ellip.build n p fr, geos.build n p fr, gnom.build n p fr, gridshift.build
      n p fr, guyou.build n p fr, imw_p.build n p fr, healpix.build n p fr, hourglass.build n p fr,
      interrupt.build n p fr, ((crs.ignf_definition.deep (α := α) (999999 + 1))
      ()).part2.projections_interrupted_build n p fr, krovak.build n p fr, labrd.build n p fr, laea.build
      n p fr, lcca.build n p fr, lagrng.build n p fr, misc.build n p fr, more.build n p fr, mod_ster.build
      n p fr, models.build n p fr, nsper.build n p fr, nzmg.build n p fr, ((crs.ignf_definition.deep (α :=
      α) (999999 + 1)) ()).part2.projections_ob_tran_build n p fr, ocea.build n p fr, oea.build n p fr,
      omerc.build n p fr, patterson.build n p fr, peirce.build n p fr, polyhedral.build n p fr, qsc.build
      n p fr, robin.build n p fr, rouss.build n p fr, s2.build n p fr, sch.build n p fr, som.build n p fr,
      sphere2.build n p fr, sphere3.build n p fr, sphere_ops.build n p fr, spheroid.build n p fr,
      spilhaus.build n p fr, stere.build n p fr, sterea.build n p fr, tpeqd.build n p fr, tmerczoned.build
      n p fr, topocentric.build n p fr] :
        List (Except engine.CreateError (Option (engine.Step α))))[i]? = some b →
      q6BuiltNames[i]? = some l → n ∈ l → build n p fr = b := by
    intro i b l hb hl hm
    rw [show build n p fr = build.once (crs.ignf_definition.deep (α := α) (999999 + 1)) n p fr from rfl,
      q6_build_chain n p fr _ (hc (List.mem_flatten.2 ⟨l, List.mem_of_getElem? hl, hm⟩))]
    exact (q6_chain_owner n _ _ hf q6_built_nodup).2 i b l hb hl hm
  refine ⟨?_, ?_⟩
  · refine List.forall_mem_cons.2 ⟨fun h => own 0 _ _ rfl rfl ((q6_n_simple (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 1 _ _ rfl rfl ((q6_n_adams (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 2 _ _ rfl rfl ((q6_n_aeqd (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 3 _ _ rfl rfl ((q6_n_affine (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 4 _ _ rfl rfl ((q6_n_airocean (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 5 _ _ rfl rfl ((q6_n_axisswap (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 6 _ _ rfl rfl ((q6_n_airy (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 7 _ _ rfl rfl ((q6_n_bipc (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 8 _ _ rfl rfl ((q6_n_calcofi (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 9 _ _ rfl rfl ((q6_n_cass (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 10 _ _ rfl rfl ((q6_n_ccon (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 11 _ _ rfl rfl ((q6_n_cea (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 12 _ _ rfl rfl ((q6_n_chamb (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 13 _ _ rfl rfl ((q6_n_col_urban (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 14 _ _ rfl rfl ((q6_n_conversions (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 15 _ _ rfl rfl ((q6_n_ellip (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 16 _ _ rfl rfl ((q6_n_geos (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 17 _ _ rfl rfl ((q6_n_gnom (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 18 _ _ rfl rfl ((q6_n_gridshift (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 19 _ _ rfl rfl ((q6_n_guyou (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 20 _ _ rfl rfl ((q6_n_imw_p (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 21 _ _ rfl rfl ((q6_n_healpix (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 22 _ _ rfl rfl ((q6_n_hourglass (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 23 _ _ rfl rfl ((q6_n_interrupt (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 25 _ _ rfl rfl ((q6_n_krovak (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 26 _ _ rfl rfl ((q6_n_labrd (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 27 _ _ rfl rfl ((q6_n_laea (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 28 _ _ rfl rfl ((q6_n_lcca (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 29 _ _ rfl rfl ((q6_n_lagrng (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 30 _ _ rfl rfl ((q6_n_misc (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 31 _ _ rfl rfl ((q6_n_more (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 32 _ _ rfl rfl ((q6_n_mod_ster (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 33 _ _ rfl rfl ((q6_n_models (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 34 _ _ rfl rfl ((q6_n_nsper (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 35 _ _ rfl rfl ((q6_n_nzmg (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 37 _ _ rfl rfl ((q6_n_ocea (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 38 _ _ rfl rfl ((q6_n_oea (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 39 _ _ rfl rfl ((q6_n_omerc (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 40 _ _ rfl rfl ((q6_n_patterson (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 41 _ _ rfl rfl ((q6_n_peirce (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 42 _ _ rfl rfl ((q6_n_polyhedral (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 43 _ _ rfl rfl ((q6_n_qsc (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 44 _ _ rfl rfl ((q6_n_robin (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 45 _ _ rfl rfl ((q6_n_rouss (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 46 _ _ rfl rfl ((q6_n_s2 (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 47 _ _ rfl rfl ((q6_n_sch (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 48 _ _ rfl rfl ((q6_n_som (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 49 _ _ rfl rfl ((q6_n_sphere2 (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 50 _ _ rfl rfl ((q6_n_sphere3 (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 51 _ _ rfl rfl ((q6_n_sphere_ops (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 52 _ _ rfl rfl ((q6_n_spheroid (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 53 _ _ rfl rfl ((q6_n_spilhaus (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 54 _ _ rfl rfl ((q6_n_stere (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 55 _ _ rfl rfl ((q6_n_sterea (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 56 _ _ rfl rfl ((q6_n_tpeqd (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 57 _ _ rfl rfl ((q6_n_tmerczoned (α := α) n).1 h), ?_⟩
    refine List.forall_mem_cons.2 ⟨fun h => own 58 _ _ rfl rfl ((q6_n_topocentric (α := α) n).1 h), ?_⟩
    exact fun _ h => absurd h List.not_mem_nil
  · intro h
    have ht : n ∉ ["aea", "leac", "bonne", "eqc", "eqdc", "ortho"] := by
      intro hn
      have h2 : (extra_keys (α := α) n).isSome = true := by fin_cases hn <;> rfl
      rw [h] at h2; cases h2
    have hl : n ∉ q6BuiltNames.flatten := by
      unfold extra_keys at h
      dsimp only [Id.run, pure, bind] at h
      split at h
      · cases h
      next hh =>
        have h3 := Option.eq_none_iff_forall_ne_some.2 hh
        simp only [Option.or_eq_none_iff] at h3
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c_simple, c_adams⟩, c_aeqd⟩, c_affine⟩,
          c_airocean⟩, c_axisswap⟩, c_airy⟩, c_bipc⟩, c_calcofi⟩, c_cass⟩, c_ccon⟩, c_cea⟩, c_chamb⟩, c_col_urban⟩,
          c_conversions⟩, c_ellip⟩, c_geos⟩, c_gnom⟩, c_gridshift⟩, c_guyou⟩, c_imw_p⟩, c_healpix⟩, c_hourglass⟩,
          c_interrupt⟩, c_interrupted⟩, c_krovak⟩, c_labrd⟩, c_laea⟩, c_lcca⟩, c_lagrng⟩, c_misc⟩, c_more⟩,
          c_mod_ster⟩, c_models⟩, c_nsper⟩, c_nzmg⟩, c_ob_tran⟩, c_ocea⟩, c_oea⟩, c_omerc⟩, c_patterson⟩,
          c_peirce⟩, c_polyhedral⟩, c_qsc⟩, c_robin⟩, c_rouss⟩, c_s2⟩, c_sch⟩, c_som⟩, c_sphere2⟩, c_sphere3⟩,
          c_sphere_ops⟩, c_spheroid⟩, c_spilhaus⟩, c_stere⟩, c_sterea⟩, c_tmerczoned⟩, c_tpeqd⟩, c_topocentric⟩ := h3
        rw [List.mem_flatten]
        rintro ⟨l, hl, hm⟩
        revert l
        unfold q6BuiltNames
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_simple ((q6_n_simple (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_adams ((q6_n_adams (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_aeqd ((q6_n_aeqd (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_affine ((q6_n_affine (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_airocean ((q6_n_airocean (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_axisswap ((q6_n_axisswap (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_airy ((q6_n_airy (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_bipc ((q6_n_bipc (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_calcofi ((q6_n_calcofi (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_cass ((q6_n_cass (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_ccon ((q6_n_ccon (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_cea ((q6_n_cea (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_chamb ((q6_n_chamb (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_col_urban ((q6_n_col_urban (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_conversions ((q6_n_conversions (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_ellip ((q6_n_ellip (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_geos ((q6_n_geos (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_gnom ((q6_n_gnom (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_gridshift ((q6_n_gridshift (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_guyou ((q6_n_guyou (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_imw_p ((q6_n_imw_p (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_healpix ((q6_n_healpix (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_hourglass ((q6_n_hourglass (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_interrupt ((q6_n_interrupt (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_interrupted ((q6_n_interrupted (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_krovak ((q6_n_krovak (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_labrd ((q6_n_labrd (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_laea ((q6_n_laea (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_lcca ((q6_n_lcca (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_lagrng ((q6_n_lagrng (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_misc ((q6_n_misc (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_more ((q6_n_more (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_mod_ster ((q6_n_mod_ster (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_models ((q6_n_models (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_nsper ((q6_n_nsper (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_nzmg ((q6_n_nzmg (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_ob_tran ((q6_n_ob_tran (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_ocea ((q6_n_ocea (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_oea ((q6_n_oea (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_omerc ((q6_n_omerc (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_patterson ((q6_n_patterson (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_peirce ((q6_n_peirce (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_polyhedral ((q6_n_polyhedral (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_qsc ((q6_n_qsc (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_robin ((q6_n_robin (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_rouss ((q6_n_rouss (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_s2 ((q6_n_s2 (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_sch ((q6_n_sch (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_som ((q6_n_som (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_sphere2 ((q6_n_sphere2 (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_sphere3 ((q6_n_sphere3 (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_sphere_ops ((q6_n_sphere_ops (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_spheroid ((q6_n_spheroid (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_spilhaus ((q6_n_spilhaus (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_stere ((q6_n_stere (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_sterea ((q6_n_sterea (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_tpeqd ((q6_n_tpeqd (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_tmerczoned ((q6_n_tmerczoned (α := α) n).2 hm), ?_⟩
        refine List.forall_mem_cons.2 ⟨fun hm => q6_no c_topocentric ((q6_n_topocentric (α := α) n).2 hm), ?_⟩
        exact fun l hl => absurd hl List.not_mem_nil
    rw [show build n p fr = build.once (crs.ignf_definition.deep (α := α) (999999 + 1)) n p fr from rfl,
      q6_build_chain n p fr _ ht, q6_chain_none _ _ ((q6_chain_owner n _ _ hf q6_built_nodup).1 hl)]
    rfl

end ProjModel.Gen.projections
