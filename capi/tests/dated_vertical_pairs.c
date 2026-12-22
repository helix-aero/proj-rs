/* A pair of CRS as proj_create_crs_to_crs_from_pj gives it, then normalized for visualization:
   proj_pj_info before and after a point, the point both ways with its time, and the last used
   operation (name, type, definition, WKT, PROJJSON). Arguments: "source target" pairs; a side may
   carry an epoch (EPSG:7912@2010). run.sh compares the output with libproj of PROJ 9.9.1. */
#include <proj.h>
#include <stdio.h>

static const char *text(const char *value) { return value ? value : "-"; }

static void last_used(PJ *pair, PJ_COORD point) {
    PJ *last = proj_trans_get_last_used_operation(pair);
    if (!last) {
        printf("    last null\n");
        return;
    }
    PJ_PROJ_INFO info = proj_pj_info(last);
    PJ_COORD out = proj_trans(last, PJ_FWD, point);
    printf("    last [%s] type %d id %s {%s} inverse %d accuracy %g -> %.7f %.7f %.4f %g\n",
           text(proj_get_name(last)), (int)proj_get_type(last), text(info.id),
           text(info.definition), info.has_inverse, info.accuracy, out.v[0], out.v[1], out.v[2],
           out.v[3]);
    printf("%s\n", text(proj_as_wkt(NULL, last, PJ_WKT2_2019, NULL)));
    printf("%s\n", text(proj_as_projjson(NULL, last, NULL)));
    proj_destroy(last);
}

static void report(const char *order, PJ *pair, PJ_COORD point) {
    PJ_PROJ_INFO info = proj_pj_info(pair);
    printf("  %s [%s] {%s} inverse %d\n", order, text(info.description), text(info.definition),
           info.has_inverse);
    PJ_COORD out = proj_trans(pair, PJ_FWD, point);
    printf("    forward %.7f %.7f %.4f %g\n", out.v[0], out.v[1], out.v[2], out.v[3]);
    info = proj_pj_info(pair);
    printf("    after [%s] {%s}\n", text(info.description), text(info.definition));
    last_used(pair, point);
    out = proj_trans(pair, PJ_INV, out);
    printf("    inverse %.7f %.7f %.4f %g\n", out.v[0], out.v[1], out.v[2], out.v[3]);
}

int main(int argc, char **argv) {
    proj_log_level(NULL, PJ_LOG_NONE);
    for (int i = 1; i + 1 < argc; i += 2) {
        printf("%s %s\n", argv[i], argv[i + 1]);
        PJ *source = proj_create(NULL, argv[i]);
        PJ *target = proj_create(NULL, argv[i + 1]);
        PJ *pair = source && target ? proj_create_crs_to_crs_from_pj(NULL, source, target, NULL, NULL)
                                    : NULL;
        PJ *normalized = pair ? proj_normalize_for_visualization(NULL, pair) : NULL;
        if (pair) report("raw", pair, proj_coord(60, 9, 10, 0));
        else printf("  null\n");
        if (normalized) report("normalized", normalized, proj_coord(9, 60, 10, 0));
        else printf("  normalized null\n");
        proj_destroy(normalized);
        proj_destroy(pair);
        proj_destroy(target);
        proj_destroy(source);
    }
    return 0;
}
