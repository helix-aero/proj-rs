-- Written by formal/extract from src/ported.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.ported.PORTED {α : Type} [Num α] : (Array String) :=
  #["adams_hemi", "adams_ws1", "adams_ws2", "aea", "aeqd", "affine",
    "airocean", "airy", "aitoff", "alsk", "apian", "august",
    "axisswap", "bacon", "bertin1953", "bipc", "boggs", "bonne",
    "calcofi", "cart", "cass", "cc", "ccon", "cea",
    "chamb", "col_urban", "collg", "comill", "crast", "defmodel",
    "deformation", "denoy", "dsea", "eck1", "eck2", "eck3",
    "eck4", "eck5", "eck6", "eqc", "eqdc", "eqearth",
    "etmerc", "euler", "fahey", "fouc", "fouc_s", "gall",
    "geoc", "geocent", "geogoffset", "geos", "gins8", "gn_sinu",
    "gnom", "goode", "gridshift", "gs48", "gs50", "gstmerc",
    "guyou", "hammer", "hatano", "healpix", "helmert", "hgridshift",
    "hourglass", "igh", "igh_o", "imoll", "imoll_o", "imw_p",
    "interrupted", "isea", "ivea", "kav5", "kav7", "krovak",
    "labrd", "laea", "lagrng", "larr", "lask", "latlon",
    "latlong", "lcc", "lcca", "leac", "lee_os", "longlat",
    "lonlat", "loxim", "lsat", "mbt_fps", "mbt_s", "mbtfpp",
    "mbtfpq", "mbtfps", "merc", "mil_os", "mill", "misrsom",
    "mod_krovak", "moll", "molobadekas", "molodensky", "murd1", "murd2",
    "murd3", "natearth", "natearth2", "nell", "nell_h", "nicol",
    "nkg", "noop", "nsper", "nzmg", "ob_tran", "ocea",
    "oea", "omerc", "ortel", "ortho", "patterson", "peirce_q",
    "pconic", "poly", "pop", "putp1", "putp2", "putp3",
    "putp3p", "putp4p", "putp5", "putp5p", "putp6", "putp6p",
    "push", "qsc", "qua_aut", "rhealpix", "robin", "rouss",
    "rpoly", "s2", "sch", "set", "sinu", "som",
    "somerc", "spilhaus", "stere", "sterea", "tcc", "tcea",
    "times", "tinshift", "tissot", "tmerc", "tmerczoned", "tobmerc",
    "topocentric", "tpeqd", "tpers", "tsea", "unitconvert", "ups",
    "urm5", "urmfps", "utm", "vandg", "vandg2", "vandg3",
    "vandg4", "vertoffset", "vgridshift", "vitk1", "wag1", "wag2",
    "wag3", "wag4", "wag5", "wag6", "wag7", "webmerc",
    "weren", "wink1", "wink2", "wintri"]

@[nospecialize] def Gen.ported.bench_definition {α : Type} [Num α] (name : String) : String :=
  match name with | "utm" => "+proj=utm +zone=31 +ellps=WGS84" | "helmert" => "+proj=helmert +x=1 +y=2 +z=3" | "cart" | "geocent" => "+proj=" ++ name ++ " +ellps=WGS84" | "longlat" | "latlong" | "latlon" | "lonlat" => "+proj=" ++ name ++ " +ellps=WGS84" | "aea" | "leac" | "eqdc" => "+proj=" ++ name ++ " +lat_1=29 +lat_2=45 +ellps=WGS84" | "bonne" => "+proj=bonne +lat_1=45 +ellps=WGS84" | "euler" | "murd1" | "murd2" | "murd3" | "pconic" | "tissot" | "vitk1" => "+proj=" ++ name ++ " +lat_1=30 +lat_2=45" | "oea" => "+proj=oea +n=1 +m=1" | "lcc" => "+proj=lcc +lat_0=46.5 +lat_1=49 +lat_2=44 +lon_0=3 +ellps=GRS80" | "ccon" => "+proj=ccon +lat_1=45 +ellps=WGS84" | "imw_p" => "+proj=imw_p +lat_1=30 +lat_2=50 +ellps=WGS84" | "labrd" | "lcca" => "+proj=" ++ name ++ " +lat_0=45 +lon_0=3 +ellps=WGS84" | "axisswap" => "+proj=axisswap +order=2,1" | "ob_tran" => "+proj=ob_tran +o_proj=moll +o_lat_p=45 +o_lon_p=0" | "topocentric" => "+proj=topocentric +lat_0=48 +lon_0=2 +ellps=WGS84" | "sch" => "+proj=sch +plat_0=30 +plon_0=45 +phdg_0=-12 +ellps=WGS84" | "nsper" => "+proj=nsper +h=500000 +ellps=WGS84" | "tpers" => "+proj=tpers +h=500000 +tilt=10 +azi=20 +ellps=WGS84" | "geos" => "+proj=geos +h=35785831 +ellps=WGS84" | "chamb" => "+proj=chamb +lat_1=40 +lon_1=10 +lat_2=50 +lon_2=20 +lat_3=40 +lon_3=30 +ellps=WGS84" | "som" => "+proj=som +inc_angle=98.2 +asc_lon=-10 +ellps=WGS84" | "lsat" => "+proj=lsat +lsat=5 +path=10 +ellps=WGS84" | "misrsom" => "+proj=misrsom +path=1 +ellps=WGS84" | "rhealpix" => "+proj=rhealpix +north_square=1 +south_square=2" | "urm5" => "+proj=urm5 +n=1 +q=1 +alpha=0" | "gn_sinu" => "+proj=gn_sinu +m=1 +n=2" | "urmfps" => "+proj=urmfps +n=0.5" | "wink2" | "wintri" => "+proj=" ++ name ++ " +lat_1=40" | "loxim" | "collg" => "+proj=" ++ name ++ " +lat_1=40 +lat_2=50" | "omerc" => "+proj=omerc +lat_0=45 +lonc=10 +alpha=20 +ellps=WGS84" | "ocea" => "+proj=ocea +lat_1=40 +lon_1=-20 +lat_2=50 +lon_2=20" | "tpeqd" => "+proj=tpeqd +lat_1=40 +lon_1=-20 +lat_2=50 +lon_2=20" | "krovak" | "mod_krovak" => "+proj=" ++ name ++ " +ellps=bessel" | "gstmerc" | "somerc" => "+proj=" ++ name ++ " +lat_0=46.95 +lon_0=7.44 +ellps=bessel" | "ups" => "+proj=ups +ellps=WGS84" | "stere" => "+proj=stere +lat_ts=90 +lat_0=90 +ellps=WGS84" | "calcofi" | "s2" | "nzmg" => "+proj=" ++ name | "gridshift" => "+proj=gridshift +grids=tests/test_hgrid_with_subgrid.tif" | "hgridshift" => "+proj=hgridshift +grids=tests/test_hgrid.tif" | "vgridshift" => "+proj=vgridshift +grids=tests/test_vgrid_pixelispoint.tif +multiplier=1" | "interrupted" => "+proj=interrupted +base=sinu" | "deformation" => "+proj=deformation +grids=tests/nkgrf03vel_realigned_extract.tif +dt=1 +ellps=GRS80" | "defmodel" => "+proj=defmodel +model=tests/simple_model_degree_horizontal.json" | "tinshift" => "+proj=tinshift +file=tests/tinshift_crs_implicit.json" | "molodensky" => "+proj=molodensky +a=6378160 +rf=298.25 +da=0 +df=0 +dx=0 +dy=0 +dz=0" | "molobadekas" => "+proj=molobadekas +convention=position_vector" | "tmerczoned" => "+proj=tmerczoned +width=6 +k=0.9996 +ellps=WGS84" | "webmerc" => "+proj=webmerc +ellps=WGS84" | "nkg" => "urn:ogc:def:coordinateOperation:NKG::P1_2008_DK" | "noop" => "+proj=noop" | "pop" => "+proj=pop +v_1" | "push" => "+proj=push +v_1" | "set" => "+proj=set +v_1=1 +v_2=2" | "unitconvert" => "+proj=unitconvert +xy_in=m +xy_out=km" | _ => "+proj=" ++ name ++ " +ellps=WGS84"

end ProjModel
