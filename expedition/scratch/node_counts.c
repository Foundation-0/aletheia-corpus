#define main sweep_main_unused
#include "qldpc_sweep.c"
#undef main

typedef struct {
    const char *name;
    int kind; /* 0=bb, 1=cyc, 2=triv, 3=sd, 4=d12z3, 5=a4z3, 6=d6 */
    int p1, p2, p3;
    int wa;
    int sa[4], sb[4];
} Rec;

int main(void) {
    Rec recs[] = {
        {"BB_72_12_6",       0, 6, 6, 0, 3, {18,1,2,0},    {3,6,12,0}},
        {"BB_90_8_10",       0, 15, 3, 0, 3,{27,1,2,0},    {0,6,21,0}},
        {"BB_108_8_10",      0, 9, 6, 0, 3, {18,1,2,0},    {3,6,12,0}},
        {"IBM_Gross_144",    0, 12, 6, 0, 3,{18,1,2,0},    {3,6,12,0}},
        {"Triv_144_12_12_w6",2, 3, 4, 6, 3, {0,39,57,0},   {0,5,22,0}},
        {"GB_120_8_12_w6",   1, 60, 0, 0, 3,{0,12,11,0},   {0,23,32,0}},
        {"NA_Z27rt10Z3_w6",  3, 27, 3, 10,3,{0,4,17,0},    {0,11,28,0}},
        {"NA_Z15rt4Z6_w6",   3, 15, 6, 4, 3,{0,28,80,0},   {0,23,25,0}},
        {"NA_Z18rt7Z3_w6",   3, 18, 3, 7, 3,{0,15,21,0},   {0,10,38,0}},
        {"NA_A4xZ3_w6",      5, 0, 0, 0, 3, {0,16,8,0},    {0,3,27,0}},
        {"NA_D6_asym_w6",    6, 6, 0, 0, 3, {0,4,11,0},    {0,6,10,0}},
        {"Triv_144_16_12_w8",2, 3, 4, 6, 4, {0,26,56,24},  {0,35,71,42}},
        {"GB_120_12_12_w8",  1, 60, 0, 0, 4,{0,49,20,27},  {0,13,55,56}},
        {"Triv_108_10_12_w8",2, 3, 3, 6, 4, {0,11,52,12},  {0,21,16,38}},
        {"BB_90_14_9_w8",    0, 15, 3, 0, 4,{0,13,23,24},  {0,27,33,28}},
        {"GB_168_16_13_w8",  1, 84, 0, 0, 4,{0,25,77,34},  {0,28,2,38}},
        {"NA_D12xZ3_w8",     4, 0, 0, 0, 4, {0,30,14,26},  {0,65,66,17}},
        {"NA_Z12rt5Z6_w8",   3, 12, 6, 5, 4,{0,55,8,61},   {0,44,64,54}},
        {"NA_Z12rt5Z4_w8",   3, 12, 4, 5, 4,{0,19,36,46},  {0,14,7,11}},
    };
    FiniteGroup a4, z3, d12;
    grp_perm(&a4, 4, 1, "A4"); grp_cyclic(&z3, 3); grp_dihedral(&d12, 12);
    int nr = (int)(sizeof(recs)/sizeof(recs[0]));
    for (int i = 0; i < nr; ++i) {
        FiniteGroup g;
        if (recs[i].kind == 0) grp_bb(&g, recs[i].p1, recs[i].p2);
        else if (recs[i].kind == 1) grp_cyclic(&g, recs[i].p1);
        else if (recs[i].kind == 2) grp_triv(&g, recs[i].p1, recs[i].p2, recs[i].p3);
        else if (recs[i].kind == 3) grp_semidirect(&g, recs[i].p1, recs[i].p2, recs[i].p3);
        else if (recs[i].kind == 4) grp_direct(&g, &d12, &z3, "D12xZ3");
        else if (recs[i].kind == 5) grp_direct(&g, &a4, &z3, "A4xZ3");
        else grp_dihedral(&g, recs[i].p1);
        CSSCode code;
        build_2bga_with_orbits(&code, &g, recs[i].sa, recs[i].wa, recs[i].sb, recs[i].wa);
        Bits256 lx[MAX_N], lz[MAX_N]; int rx=0, rz=0;
        int k = build_logical_dual(code.hx, code.mx, code.hz, code.mz, code.n, lx, &rx, &rz);
        build_logical_dual(code.hz, code.mz, code.hx, code.mx, code.n, lz, &rz, &rx);
        DistResult dz = certify_dist_orbits(code.hx, code.mx, code.n, lx, k,
            code.num_orbits, code.orbit_rep, code.orbit_mask, 64, 10000000ULL, 0x7777ULL + (uint64_t)i);
        DistResult dx = g.is_abelian ? dz : certify_dist_orbits(code.hz, code.mz, code.n, lz, k,
            code.num_orbits, code.orbit_rep, code.orbit_mask, 64, 10000000ULL, 0x8888ULL + (uint64_t)i);
        int gx = exact_tanner_girth(code.hx, code.mx, code.n);
        int gz = g.is_abelian ? gx : exact_tanner_girth(code.hz, code.mz, code.n);
        printf("%-18s | ab=%d n=%3d w=%d k=%2d g=%d orb=%2d | dX=%2d%s dZ=%2d%s | nodes=(%7llu,%7llu)\n",
               recs[i].name, g.is_abelian, code.n, 2*recs[i].wa, k, gx<gz?gx:gz, code.num_orbits,
               dx.d_ub, dx.exact?"*":"?", dz.d_ub, dz.exact?"*":"?",
               (unsigned long long)dx.nodes, (unsigned long long)dz.nodes);
    }
    return 0;
}
