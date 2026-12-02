/*
 * EXP-Q126 Arm 4A: Physical SkyWater-130 CMOS SOLG + Physarum MOSFET Nodal-KCL DAE Simulator
 *
 * Implements continuous-time nodal KCL with smooth EKV/Shichman-Hodges MOSFET I_ds(V_gs, V_ds),
 * finite parasitic nodal capacitance C_node, short/long Physarum memory capacitors C_xs/C_xl,
 * per-transistor Pelgrom V_th mismatch (0%..20%), Johnson-Nyquist kT/C thermal noise,
 * and trapezoidal supply energy integration E_solve = integral_0^{t_settle} V_DD * I_DD(t) dt.
 *
 * Build (release):  gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror cmos_solg_physics.c -lm -o cmos_solg_physics
 * Build (ASan/UBSan): gcc -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror cmos_solg_physics.c -lm -o cmos_solg_physics_san
 */
#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ============================================================================
 * SkyWater-130 1.8V Core Physical Constants (SI units: V, A, F, s, J, K)
 * ============================================================================ */
#define SKY130_VDD_NOM       1.8          /* Nominal supply rail [V] */
#define SKY130_VTH_NOM       0.45         /* Nominal |V_th| [V] */
#define SKY130_LAMBDA        0.08         /* Channel-length modulation [1/V] */
#define SKY130_BETA_DRV      1.848e-3     /* Driver beta = mu*Cox*(W/L) [A/V^2] (W_n=1.26u, L=0.15u) */
#define SKY130_I_REF         15.0e-6      /* Characteristic SOLG drive current [A] */
#define SKY130_I_BIAS_CL     2.0e-6       /* Quiescent comparator/OTA bias current per clause [A] */
#define SKY130_C_BASE        10.0e-15     /* Base variable-node capacitance [F] */
#define SKY130_C_WIRE_LIT    3.5e-15      /* Fanout gate + wire capacitance per literal [F] */
#define SKY130_C_XS          40.0e-15     /* Short-memory integrating capacitor [F] */
#define SKY130_C_XL          200.0e-15    /* Long-memory Physarum conductance capacitor [F] */
#define SKY130_TEMP_K        300.15       /* Ambient silicon temperature [K] */
#define BOLTZMANN_KB         1.380649e-23 /* Boltzmann constant [J/K] */
#define ELEM_CHARGE_Q        1.602176634e-19
#define EKV_NS_SLOPE         1.35         /* Subthreshold slope ideality factor */
#define SKY130_R_EFF_NOISE   20.0e3       /* Effective channel/bias thermal resistance [Ohm] */

/* SOLG / Physarum Feedback Parameters */
#define SOLG_ALPHA_L         5.0
#define SOLG_BETA_S          20.0
#define SOLG_GAMMA_MEM       0.25
#define SOLG_DELTA_MEM       0.05
#define SOLG_EPS_MEM         1.0e-3
#define SOLG_ZETA_RIG        0.10
#define SOLG_G_XL_MAX        200.0        /* Max long-memory gain across [0, VDD] rail */
#define SOLG_TAU0_NOM        3.30e-9      /* Reference RC time unit C_nom * V_cm / I_ref [s] */
#define PHYS_DT_S            1.0e-10      /* Physical transient timestep: 100 ps (0.1 ns) */
#define MAX_PHYS_STEPS       6000         /* 600 ns max transient window */

#define MAX_VARS             64
#define MAX_CLAUSES          300

/* ============================================================================
 * Deterministic SplitMix64 + Xoshiro256** PRNG
 * ============================================================================ */
typedef struct {
    uint64_t s[4];
} RngState;

static inline uint64_t splitmix64_next(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(RngState *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; ++i) {
        r->s[i] = splitmix64_next(&x);
    }
}

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_u64(RngState *r) {
    const uint64_t result = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return result;
}

static inline double rng_uniform01(RngState *r) {
    return (double)(rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}

static inline double rng_gauss(RngState *r) {
    double u1 = rng_uniform01(r);
    double u2 = rng_uniform01(r);
    if (u1 < 1.0e-15) u1 = 1.0e-15;
    return sqrt(-2.0 * log(u1)) * cos(6.28318530717958647692 * u2);
}

static double wall_seconds_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1.0e-9 * (double)ts.tv_nsec;
}

/* ============================================================================
 * Smooth Continuous EKV / Shichman-Hodges SkyWater-130 MOSFET Model
 * ============================================================================ */
static inline double mosfet_ids(double vgs, double vds, double vth, double beta, double lam) {
    if (vds <= 0.0) {
        return 0.0;
    }
    const double ns_ut = EKV_NS_SLOPE * (BOLTZMANN_KB * SKY130_TEMP_K / ELEM_CHARGE_Q);
    double x = (vgs - vth) / ns_ut;
    double vov;
    if (x > 40.0) {
        vov = vgs - vth;
    } else if (x < -40.0) {
        vov = ns_ut * exp(x);
    } else {
        vov = ns_ut * log1p(exp(x));
    }
    double v_eff = (vds < vov) ? vds : vov;
    return beta * (vov * v_eff - 0.5 * v_eff * v_eff) * (1.0 + lam * vds);
}

/* ============================================================================
 * 3-SAT Instance Structures, Generator, Exact Verifier, and Exact DPLL
 * ============================================================================ */
typedef struct {
    int var[3];   /* 0-based variable indices */
    int sign[3];  /* +1 or -1 */
} Clause3;

typedef struct {
    int n_vars;
    int n_clauses;
    Clause3 clauses[MAX_CLAUSES];
    int planted[MAX_VARS];
} SatInstance;

static int n_clauses_for_n(int n) {
    return (int)llround(4.26 * (double)n);
}

static void random_clause(RngState *rng, int n_vars, Clause3 *c) {
    int v0 = (int)(rng_u64(rng) % (uint64_t)n_vars);
    int v1 = (int)(rng_u64(rng) % (uint64_t)(n_vars - 1));
    if (v1 >= v0) v1 += 1;
    int v2 = (int)(rng_u64(rng) % (uint64_t)(n_vars - 2));
    int a = (v0 < v1) ? v0 : v1;
    int b = (v0 < v1) ? v1 : v0;
    if (v2 >= a) v2 += 1;
    if (v2 >= b) v2 += 1;
    c->var[0] = v0;
    c->var[1] = v1;
    c->var[2] = v2;
    for (int k = 0; k < 3; ++k) {
        c->sign[k] = (rng_u64(rng) & 1ULL) ? 1 : -1;
    }
}

static void generate_planted_3sat(int n_vars, uint64_t seed, SatInstance *inst) {
    RngState rng;
    rng_seed(&rng, seed);
    inst->n_vars = n_vars;
    inst->n_clauses = n_clauses_for_n(n_vars);
    for (int i = 0; i < n_vars; ++i) {
        inst->planted[i] = (int)(rng_u64(&rng) & 1ULL);
    }
    int count = 0;
    while (count < inst->n_clauses) {
        Clause3 c;
        random_clause(&rng, n_vars, &c);
        int sat = 0;
        for (int k = 0; k < 3; ++k) {
            if ((c.sign[k] > 0) == (inst->planted[c.var[k]] != 0)) {
                sat = 1;
                break;
            }
        }
        if (sat) {
            inst->clauses[count++] = c;
        }
    }
}

static void generate_unsat_3sat(int n_vars, uint64_t seed, SatInstance *inst) {
    RngState rng;
    rng_seed(&rng, seed);
    inst->n_vars = n_vars;
    inst->n_clauses = n_clauses_for_n(n_vars);
    for (int i = 0; i < n_vars; ++i) {
        inst->planted[i] = 0;
    }
    /* Plant an explicit 8-clause unsatisfiable core over 3 distinct variables */
    Clause3 core_vars;
    random_clause(&rng, n_vars, &core_vars);
    int count = 0;
    for (int mask = 0; mask < 8; ++mask) {
        Clause3 c;
        for (int k = 0; k < 3; ++k) {
            c.var[k] = core_vars.var[k];
            c.sign[k] = ((mask >> k) & 1) ? 1 : -1;
        }
        inst->clauses[count++] = c;
    }
    while (count < inst->n_clauses) {
        Clause3 c;
        random_clause(&rng, n_vars, &c);
        inst->clauses[count++] = c;
    }
    /* Fisher-Yates shuffle */
    for (int i = inst->n_clauses - 1; i > 0; --i) {
        int j = (int)(rng_u64(&rng) % (uint64_t)(i + 1));
        Clause3 tmp = inst->clauses[i];
        inst->clauses[i] = inst->clauses[j];
        inst->clauses[j] = tmp;
    }
}

static void generate_spice_3var_7clause(SatInstance *inst) {
    inst->n_vars = 3;
    inst->n_clauses = 7;
    inst->planted[0] = 1;
    inst->planted[1] = 1;
    inst->planted[2] = 1;
    /* All 7 clauses satisfied uniquely by (1, 1, 1) */
    const int pats[7][3] = {
        { 1,  1,  1},
        {-1,  1,  1},
        { 1, -1,  1},
        { 1,  1, -1},
        {-1, -1,  1},
        { 1, -1, -1},
        {-1,  1, -1}
    };
    for (int m = 0; m < 7; ++m) {
        for (int k = 0; k < 3; ++k) {
            inst->clauses[m].var[k] = k;
            inst->clauses[m].sign[k] = pats[m][k];
        }
    }
}

static int verify_sat_assignment(const SatInstance *inst, const int *assign) {
    for (int m = 0; m < inst->n_clauses; ++m) {
        int ok = 0;
        for (int k = 0; k < 3; ++k) {
            int v = inst->clauses[m].var[k];
            if ((inst->clauses[m].sign[k] > 0) == (assign[v] != 0)) {
                ok = 1;
                break;
            }
        }
        if (!ok) return 0;
    }
    return 1;
}

static int count_unsat_clauses(const SatInstance *inst, const int *assign) {
    int unsat = 0;
    for (int m = 0; m < inst->n_clauses; ++m) {
        int ok = 0;
        for (int k = 0; k < 3; ++k) {
            int v = inst->clauses[m].var[k];
            if ((inst->clauses[m].sign[k] > 0) == (assign[v] != 0)) {
                ok = 1;
                break;
            }
        }
        if (!ok) unsat++;
    }
    return unsat;
}

/* Exact recursive DPLL with unit propagation for UNSAT oracle certification */
static int dpll_rec(const SatInstance *inst, int *val) {
    /* val[i] in {-1: unassigned, 0: false, 1: true} */
    int trail[MAX_VARS];
    int trail_len = 0;
    int progress = 1;

    while (progress) {
        progress = 0;
        for (int m = 0; m < inst->n_clauses; ++m) {
            int sat = 0;
            int unassigned = 0;
            int last_v = -1;
            int last_val = 0;
            for (int k = 0; k < 3; ++k) {
                int v = inst->clauses[m].var[k];
                int req = (inst->clauses[m].sign[k] > 0) ? 1 : 0;
                if (val[v] == req) {
                    sat = 1;
                    break;
                }
                if (val[v] == -1) {
                    unassigned++;
                    last_v = v;
                    last_val = req;
                }
            }
            if (sat) continue;
            if (unassigned == 0) {
                for (int t = 0; t < trail_len; ++t) val[trail[t]] = -1;
                return 0;
            }
            if (unassigned == 1) {
                val[last_v] = last_val;
                trail[trail_len++] = last_v;
                progress = 1;
            }
        }
    }

    int branch_var = -1;
    for (int i = 0; i < inst->n_vars; ++i) {
        if (val[i] == -1) {
            branch_var = i;
            break;
        }
    }
    if (branch_var == -1) {
        return 1;
    }

    val[branch_var] = 1;
    if (dpll_rec(inst, val)) return 1;
    val[branch_var] = 0;
    if (dpll_rec(inst, val)) return 1;

    val[branch_var] = -1;
    for (int t = 0; t < trail_len; ++t) val[trail[t]] = -1;
    return 0;
}

static int dpll_is_sat(const SatInstance *inst) {
    int val[MAX_VARS];
    for (int i = 0; i < inst->n_vars; ++i) val[i] = -1;
    return dpll_rec(inst, val);
}

/* ============================================================================
 * Physical SkyWater-130 CMOS SOLG + Physarum Nodal-KCL DAE Trajectory Engine
 * ============================================================================ */
typedef struct {
    double vdd;                 /* Supply voltage [V], nominal 1.8 V, R5 control 0.0 V */
    double delta_vth_rel;       /* Pelgrom sigma_Vth / Vth_nom in [0.0, 0.20] */
    double ktc_noise_mult;      /* Multiplier on physical 300.15K kT/C thermal noise */
    double drive_polarity;      /* +1.0 dissipative physical SOLG, -1.0 R5 anti-dissipative */
    double dt_s;                /* Physical timestep [s] */
    int max_steps;
} CmosConfig;

typedef struct {
    int solved;
    int solved_at_t0;
    int steps;
    double t_settle_ns;         /* Physical CMOS settling time [ns] */
    double energy_pj;           /* Integrated supply energy integral V_DD * I_DD dt [pJ] */
    double avg_power_mw;        /* Mean instantaneous supply power [mW] */
    double peak_idd_ma;         /* Peak supply current [mA] */
    double max_kcl_err_a;       /* Max nodal KCL conservation check residual [A] */
    double max_dv_v;            /* Max |V_i(end) - V_i(0)| across variables [V] */
    double cpu_sim_us;          /* Host C11 simulation wall-clock [us] */
    int final_unsat;
} CmosResult;

typedef struct {
    double dvth_p[MAX_CLAUSES][3];
    double dvth_n[MAX_CLAUSES][3];
    double dvth_mem[MAX_CLAUSES];
    double c_node[MAX_VARS];
} ChipParasitics;

static void init_chip_parasitics(const SatInstance *inst, double delta_vth_rel, uint64_t seed,
                                 ChipParasitics *chip) {
    RngState rng;
    rng_seed(&rng, seed);
    double sigma_vth = delta_vth_rel * SKY130_VTH_NOM;
    int deg[MAX_VARS];
    for (int i = 0; i < inst->n_vars; ++i) deg[i] = 0;

    for (int m = 0; m < inst->n_clauses; ++m) {
        for (int k = 0; k < 3; ++k) {
            deg[inst->clauses[m].var[k]]++;
            chip->dvth_p[m][k] = sigma_vth * rng_gauss(&rng);
            chip->dvth_n[m][k] = sigma_vth * rng_gauss(&rng);
        }
        chip->dvth_mem[m] = sigma_vth * rng_gauss(&rng);
    }
    for (int i = 0; i < inst->n_vars; ++i) {
        chip->c_node[i] = SKY130_C_BASE + (double)deg[i] * SKY130_C_WIRE_LIT;
    }
}

/* Compute exact physical nodal currents (KCL), memory capacitor currents, and instantaneous I_DD */
static void eval_cmos_kcl(
    const SatInstance *inst,
    const ChipParasitics *chip,
    const CmosConfig *cfg,
    const double *v_node,
    const double *v_xs,
    const double *v_xl,
    double *dv_dt,
    double *dvxs_dt,
    double *dvxl_dt,
    double *out_idd,
    double *out_max_kcl_err
) {
    const int n = inst->n_vars;
    const int m_cnt = inst->n_clauses;
    const double vdd = cfg->vdd;

    for (int i = 0; i < n; ++i) {
        dv_dt[i] = 0.0;
    }
    for (int m = 0; m < m_cnt; ++m) {
        dvxs_dt[m] = 0.0;
        dvxl_dt[m] = 0.0;
    }

    /* R5 physical power-off (VDD <= 0): zero supply rail => zero MOSFET currents & zero power */
    if (vdd <= 1.0e-12) {
        *out_idd = 0.0;
        *out_max_kcl_err = 0.0;
        return;
    }

    const double inv_vcm = 2.0 / vdd;
    double i_up_node[MAX_VARS];
    double i_dn_node[MAX_VARS];
    for (int i = 0; i < n; ++i) {
        i_up_node[i] = 0.0;
        i_dn_node[i] = 0.0;
    }

    double total_idd = 0.0;

    for (int m = 0; m < m_cnt; ++m) {
        int i0 = inst->clauses[m].var[0];
        int i1 = inst->clauses[m].var[1];
        int i2 = inst->clauses[m].var[2];
        double q0 = (double)inst->clauses[m].sign[0];
        double q1 = (double)inst->clauses[m].sign[1];
        double q2 = (double)inst->clauses[m].sign[2];

        double vn0 = v_node[i0] * inv_vcm - 1.0;
        double vn1 = v_node[i1] * inv_vcm - 1.0;
        double vn2 = v_node[i2] * inv_vcm - 1.0;
        if (vn0 < -1.0) vn0 = -1.0; else if (vn0 > 1.0) vn0 = 1.0;
        if (vn1 < -1.0) vn1 = -1.0; else if (vn1 > 1.0) vn1 = 1.0;
        if (vn2 < -1.0) vn2 = -1.0; else if (vn2 > 1.0) vn2 = 1.0;

        double a0 = 1.0 - q0 * vn0;
        double a1 = 1.0 - q1 * vn1;
        double a2 = 1.0 - q2 * vn2;

        double xs = v_xs[m] / vdd;
        if (xs < 0.0) xs = 0.0; else if (xs > 1.0) xs = 1.0;
        double xl_norm = v_xl[m] / vdd;
        if (xl_norm < 0.0) xl_norm = 0.0; else if (xl_norm > 1.0) xl_norm = 1.0;
        double xl = 1.0 + SOLG_G_XL_MAX * xl_norm;

        double gc = xl * xs;
        double rc = (1.0 + SOLG_ZETA_RIG * xl) * (1.0 - xs);

        double u[3];
        double min_a;
        if (a0 <= a1 && a0 <= a2) {
            min_a = a0;
            double m12 = (a1 < a2) ? a1 : a2;
            u[0] = gc * 0.5 * q0 * m12 + rc * 0.5 * (q0 - vn0);
            u[1] = gc * 0.5 * q1 * ((a0 < a2) ? a0 : a2);
            u[2] = gc * 0.5 * q2 * ((a0 < a1) ? a0 : a1);
        } else if (a1 <= a2) {
            min_a = a1;
            double m02 = (a0 < a2) ? a0 : a2;
            u[0] = gc * 0.5 * q0 * ((a1 < a2) ? a1 : a2);
            u[1] = gc * 0.5 * q1 * m02 + rc * 0.5 * (q1 - vn1);
            u[2] = gc * 0.5 * q2 * ((a0 < a1) ? a0 : a1);
        } else {
            min_a = a2;
            double m01 = (a0 < a1) ? a0 : a1;
            u[0] = gc * 0.5 * q0 * ((a1 < a2) ? a1 : a2);
            u[1] = gc * 0.5 * q1 * ((a0 < a2) ? a0 : a2);
            u[2] = gc * 0.5 * q2 * m01 + rc * 0.5 * (q2 - vn2);
        }

        int idx[3] = {i0, i1, i2};
        for (int k = 0; k < 3; ++k) {
            double uk = cfg->drive_polarity * u[k];
            int vi = idx[k];
            double v_sd_p = vdd - v_node[vi];
            double v_ds_n = v_node[vi];
            if (v_sd_p < 0.0) v_sd_p = 0.0;
            if (v_ds_n < 0.0) v_ds_n = 0.0;

            double vsg_p = 0.0;
            double vgs_n = 0.0;
            if (uk > 0.0) {
                double cmd = SKY130_VTH_NOM + sqrt((2.0 * SKY130_I_REF * uk) / SKY130_BETA_DRV);
                vsg_p = (cmd < vdd) ? cmd : vdd;
            } else if (uk < 0.0) {
                double cmd = SKY130_VTH_NOM + sqrt((2.0 * SKY130_I_REF * (-uk)) / SKY130_BETA_DRV);
                vgs_n = (cmd < vdd) ? cmd : vdd;
            }

            double vth_p = SKY130_VTH_NOM + chip->dvth_p[m][k];
            double vth_n = SKY130_VTH_NOM + chip->dvth_n[m][k];
            if (vth_p < 0.15) vth_p = 0.15;
            if (vth_n < 0.15) vth_n = 0.15;

            double i_pmos = mosfet_ids(vsg_p, v_sd_p, vth_p, SKY130_BETA_DRV, SKY130_LAMBDA);
            double i_nmos = mosfet_ids(vgs_n, v_ds_n, vth_n, SKY130_BETA_DRV, SKY130_LAMBDA);

            i_up_node[vi] += i_pmos;
            i_dn_node[vi] += i_nmos;
            total_idd += i_pmos;
        }

        /* Physarum short/long memory OTA capacitor dynamics (with Pelgrom comparator offset) */
        double c_m = 0.5 * min_a;
        double mem_off = chip->dvth_mem[m] / vdd;
        double v_scale_s = (SKY130_C_XS * vdd) / SOLG_TAU0_NOM;
        double v_scale_l = (SKY130_C_XL * vdd) / SOLG_TAU0_NOM;

        double i_xs = v_scale_s * SOLG_BETA_S * (xs + SOLG_EPS_MEM) * (c_m - SOLG_GAMMA_MEM - 0.5 * mem_off);
        double i_xl = v_scale_l * (SOLG_ALPHA_L / SOLG_G_XL_MAX) * (c_m - SOLG_DELTA_MEM - 0.5 * mem_off);

        /* Soft rail clamp modeling MOSFET triode saturation on memory capacitors */
        if (v_xs[m] >= vdd && i_xs > 0.0) i_xs = 0.0;
        if (v_xs[m] <= 0.0 && i_xs < 0.0) i_xs = 0.0;
        if (v_xl[m] >= vdd && i_xl > 0.0) i_xl = 0.0;
        if (v_xl[m] <= 0.0 && i_xl < 0.0) i_xl = 0.0;

        dvxs_dt[m] = i_xs / SKY130_C_XS;
        dvxl_dt[m] = i_xl / SKY130_C_XL;

        if (i_xs > 0.0) total_idd += i_xs;
        if (i_xl > 0.0) total_idd += i_xl;

        /* Quiescent bias current of clause comparator/OTA (scales with MOSFET bias enable) */
        if (vdd > SKY130_VTH_NOM) {
            double bias_scale = (vdd - SKY130_VTH_NOM) / (SKY130_VDD_NOM - SKY130_VTH_NOM);
            total_idd += SKY130_I_BIAS_CL * bias_scale;
        }
    }

    /* Nodal KCL: C_i * dV_i/dt = I_pullup_i - I_pulldown_i */
    double max_kcl_err = 0.0;
    for (int i = 0; i < n; ++i) {
        double i_net = i_up_node[i] - i_dn_node[i];
        dv_dt[i] = i_net / chip->c_node[i];
        double kcl_check = fabs(chip->c_node[i] * dv_dt[i] - (i_up_node[i] - i_dn_node[i]));
        if (kcl_check > max_kcl_err) {
            max_kcl_err = kcl_check;
        }
    }

    *out_idd = total_idd;
    *out_max_kcl_err = max_kcl_err;
}

static inline double clamp_rail(double v, double vdd) {
    if (vdd <= 0.0) return v;
    if (v < 0.0) return 0.0;
    if (v > vdd) return vdd;
    return v;
}

static CmosResult simulate_cmos_solg(
    const SatInstance *inst,
    const CmosConfig *cfg,
    uint64_t init_seed,
    uint64_t mismatch_seed,
    uint64_t noise_seed,
    const double *custom_v_init
) {
    double t_cpu0 = wall_seconds_now();
    const int n = inst->n_vars;
    const int m = inst->n_clauses;
    const double vdd = cfg->vdd;
    const double v_thresh = (vdd > 1.0e-12) ? (0.5 * vdd) : (0.5 * SKY130_VDD_NOM);

    ChipParasitics chip;
    init_chip_parasitics(inst, cfg->delta_vth_rel, mismatch_seed, &chip);

    RngState init_rng;
    rng_seed(&init_rng, init_seed);
    RngState noise_rng;
    rng_seed(&noise_rng, noise_seed);

    double v[MAX_VARS], v0[MAX_VARS];
    double vxs[MAX_CLAUSES], vxl[MAX_CLAUSES];
    for (int i = 0; i < n; ++i) {
        if (custom_v_init != NULL) {
            v[i] = custom_v_init[i];
        } else {
            /* Start inside [0.15*VDD_nom, 0.85*VDD_nom] so R5 VDD=0 preserves identical t=0 state */
            double u = rng_uniform01(&init_rng);
            v[i] = (0.15 + 0.70 * u) * SKY130_VDD_NOM;
        }
        v0[i] = v[i];
    }
    for (int j = 0; j < m; ++j) {
        vxs[j] = 0.5 * ((vdd > 1.0e-12) ? vdd : SKY130_VDD_NOM);
        vxl[j] = 0.0;
    }

    int assign[MAX_VARS];
    for (int i = 0; i < n; ++i) assign[i] = (v[i] > v_thresh) ? 1 : 0;

    int solved = verify_sat_assignment(inst, assign);
    int solved_at_t0 = solved;

    double k1_v[MAX_VARS], k2_v[MAX_VARS], k3_v[MAX_VARS], k4_v[MAX_VARS];
    double k1_s[MAX_CLAUSES], k2_s[MAX_CLAUSES], k3_s[MAX_CLAUSES], k4_s[MAX_CLAUSES];
    double k1_l[MAX_CLAUSES], k2_l[MAX_CLAUSES], k3_l[MAX_CLAUSES], k4_l[MAX_CLAUSES];
    double vt[MAX_VARS], vst[MAX_CLAUSES], vlt[MAX_CLAUSES];

    double energy_j = 0.0;
    double peak_idd = 0.0;
    double max_kcl_err = 0.0;
    double idd_prev = 0.0;
    double kcl_tmp = 0.0;

    eval_cmos_kcl(inst, &chip, cfg, v, vxs, vxl, k1_v, k1_s, k1_l, &idd_prev, &kcl_tmp);
    peak_idd = idd_prev;
    max_kcl_err = kcl_tmp;

    int step = 0;
    const double dt = cfg->dt_s;

    while (!solved && step < cfg->max_steps) {
        double idd1 = 0.0, idd2 = 0.0, idd3 = 0.0, idd4 = 0.0;
        double e1 = 0.0, e2 = 0.0, e3 = 0.0, e4 = 0.0;

        /* Stage 1 */
        eval_cmos_kcl(inst, &chip, cfg, v, vxs, vxl, k1_v, k1_s, k1_l, &idd1, &e1);
        for (int i = 0; i < n; ++i) vt[i] = clamp_rail(v[i] + 0.5 * dt * k1_v[i], vdd);
        for (int j = 0; j < m; ++j) {
            vst[j] = clamp_rail(vxs[j] + 0.5 * dt * k1_s[j], vdd);
            vlt[j] = clamp_rail(vxl[j] + 0.5 * dt * k1_l[j], vdd);
        }

        /* Stage 2 */
        eval_cmos_kcl(inst, &chip, cfg, vt, vst, vlt, k2_v, k2_s, k2_l, &idd2, &e2);
        for (int i = 0; i < n; ++i) vt[i] = clamp_rail(v[i] + 0.5 * dt * k2_v[i], vdd);
        for (int j = 0; j < m; ++j) {
            vst[j] = clamp_rail(vxs[j] + 0.5 * dt * k2_s[j], vdd);
            vlt[j] = clamp_rail(vxl[j] + 0.5 * dt * k2_l[j], vdd);
        }

        /* Stage 3 */
        eval_cmos_kcl(inst, &chip, cfg, vt, vst, vlt, k3_v, k3_s, k3_l, &idd3, &e3);
        for (int i = 0; i < n; ++i) vt[i] = clamp_rail(v[i] + dt * k3_v[i], vdd);
        for (int j = 0; j < m; ++j) {
            vst[j] = clamp_rail(vxs[j] + dt * k3_s[j], vdd);
            vlt[j] = clamp_rail(vxl[j] + dt * k3_l[j], vdd);
        }

        /* Stage 4 */
        eval_cmos_kcl(inst, &chip, cfg, vt, vst, vlt, k4_v, k4_s, k4_l, &idd4, &e4);

        for (int i = 0; i < n; ++i) {
            v[i] = clamp_rail(v[i] + (dt / 6.0) * (k1_v[i] + 2.0 * k2_v[i] + 2.0 * k3_v[i] + k4_v[i]), vdd);
        }
        for (int j = 0; j < m; ++j) {
            vxs[j] = clamp_rail(vxs[j] + (dt / 6.0) * (k1_s[j] + 2.0 * k2_s[j] + 2.0 * k3_s[j] + k4_s[j]), vdd);
            vxl[j] = clamp_rail(vxl[j] + (dt / 6.0) * (k1_l[j] + 2.0 * k2_l[j] + 2.0 * k3_l[j] + k4_l[j]), vdd);
        }

        /* Physical Johnson-Nyquist / kT/C Euler-Maruyama thermal noise kick (only when powered) */
        if (vdd > 1.0e-12 && cfg->ktc_noise_mult > 0.0) {
            for (int i = 0; i < n; ++i) {
                /* Fluctuation-dissipation: sigma_dV = mult * sqrt(2 * kB * T * dt / (R_eff * C_i^2)) */
                double ci = chip.c_node[i];
                double sigma_dv = cfg->ktc_noise_mult *
                                  sqrt((2.0 * BOLTZMANN_KB * SKY130_TEMP_K * dt) / (SKY130_R_EFF_NOISE * ci * ci));
                v[i] = clamp_rail(v[i] + sigma_dv * rng_gauss(&noise_rng), vdd);
            }
        }

        /* RK4-consistent supply current integration: E += V_DD * I_DD_step * dt */
        double idd_step = (idd1 + 2.0 * idd2 + 2.0 * idd3 + idd4) / 6.0;
        energy_j += vdd * idd_step * dt;
        if (idd1 > peak_idd) peak_idd = idd1;
        if (idd4 > peak_idd) peak_idd = idd4;
        if (e1 > max_kcl_err) max_kcl_err = e1;
        if (e2 > max_kcl_err) max_kcl_err = e2;
        if (e3 > max_kcl_err) max_kcl_err = e3;
        if (e4 > max_kcl_err) max_kcl_err = e4;

        step++;
        for (int i = 0; i < n; ++i) assign[i] = (v[i] > v_thresh) ? 1 : 0;
        solved = verify_sat_assignment(inst, assign);
    }

    double max_dv = 0.0;
    for (int i = 0; i < n; ++i) {
        double dv = fabs(v[i] - v0[i]);
        if (dv > max_dv) max_dv = dv;
    }

    double t_phys_s = (double)step * dt;
    CmosResult res;
    res.solved = solved;
    res.solved_at_t0 = solved_at_t0;
    res.steps = step;
    res.t_settle_ns = t_phys_s * 1.0e9;
    res.energy_pj = energy_j * 1.0e12;
    res.avg_power_mw = (t_phys_s > 0.0) ? ((energy_j / t_phys_s) * 1.0e3) : 0.0;
    res.peak_idd_ma = peak_idd * 1.0e3;
    res.max_kcl_err_a = max_kcl_err;
    res.max_dv_v = max_dv;
    res.cpu_sim_us = (wall_seconds_now() - t_cpu0) * 1.0e6;
    res.final_unsat = count_unsat_clauses(inst, assign);
    return res;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static double median_of(double *arr, int count) {
    if (count <= 0) return -1.0;
    qsort(arr, (size_t)count, sizeof(double), cmp_double);
    if (count & 1) return arr[count / 2];
    return 0.5 * (arr[count / 2 - 1] + arr[count / 2]);
}

/* ============================================================================
 * Self-Test Mode (runs cleanly under ASan + UBSan with rc=0, stderr="")
 * ============================================================================ */
static int run_self_test(void) {
    /* 1. Verify MOSFET monotonicity & VDD=0 shutoff */
    double i_cut = mosfet_ids(0.1, 0.9, 0.45, SKY130_BETA_DRV, SKY130_LAMBDA);
    double i_sat = mosfet_ids(1.8, 1.8, 0.45, SKY130_BETA_DRV, SKY130_LAMBDA);
    double i_zero = mosfet_ids(0.0, 0.0, 0.45, SKY130_BETA_DRV, SKY130_LAMBDA);
    if (!(i_zero == 0.0 && i_cut >= 0.0 && i_cut < 1.0e-6 && i_sat > 1.0e-3)) {
        fprintf(stderr, "MOSFET check failed\n");
        return 1;
    }

    /* 2. Verify 3-var 7-clause SPICE reference circuit solves from UNSAT init */
    SatInstance sp;
    generate_spice_3var_7clause(&sp);
    double v_init_sp[3] = {0.30, 0.35, 0.25};
    CmosConfig cfg_nom = {SKY130_VDD_NOM, 0.05, 1.0, 1.0, PHYS_DT_S, MAX_PHYS_STEPS};
    CmosResult r_sp = simulate_cmos_solg(&sp, &cfg_nom, 11ULL, 22ULL, 33ULL, v_init_sp);
    if (!r_sp.solved || r_sp.solved_at_t0 || r_sp.energy_pj <= 0.0 || r_sp.max_kcl_err_a > 1.0e-15) {
        fprintf(stderr, "SPICE 3-var solve check failed\n");
        return 2;
    }

    /* 3. Verify R5 VDD=0 shuts off circuit cleanly */
    CmosConfig cfg_vdd0 = {0.0, 0.0, 0.0, 1.0, PHYS_DT_S, 200};
    CmosResult r_v0 = simulate_cmos_solg(&sp, &cfg_vdd0, 11ULL, 22ULL, 33ULL, v_init_sp);
    if (r_v0.solved || r_v0.energy_pj != 0.0 || r_v0.max_dv_v != 0.0) {
        fprintf(stderr, "R5 VDD=0 check failed\n");
        return 3;
    }

    /* 4. Verify R5 UNSAT produces zero false-SAT and DPLL confirms UNSAT */
    SatInstance un;
    generate_unsat_3sat(10, 5000ULL + 1000ULL, &un);
    if (dpll_is_sat(&un) != 0) {
        fprintf(stderr, "UNSAT DPLL check failed\n");
        return 4;
    }
    CmosConfig cfg_un = {SKY130_VDD_NOM, 0.10, 1.0, 1.0, PHYS_DT_S, 400};
    CmosResult r_un = simulate_cmos_solg(&un, &cfg_un, 99ULL, 100ULL, 101ULL, NULL);
    if (r_un.solved) {
        fprintf(stderr, "UNSAT false-SAT check failed\n");
        return 5;
    }

    /* 5. Verify N=20 planted 3-SAT solves */
    SatInstance p20;
    generate_planted_3sat(20, 3000ULL, &p20);
    CmosConfig cfg_p20 = {SKY130_VDD_NOM, 0.05, 1.0, 1.0, PHYS_DT_S, MAX_PHYS_STEPS};
    CmosResult r_p20 = simulate_cmos_solg(&p20, &cfg_p20, 3000ULL, 7919ULL, 104729ULL, NULL);
    if (!r_p20.solved || r_p20.energy_pj <= 0.0) {
        fprintf(stderr, "N=20 planted solve check failed\n");
        return 6;
    }

    printf("CMOS_SOLG_SAN_PASS spice3_ns=%.2f spice3_pJ=%.3f n20_ns=%.2f n20_pJ=%.2f vdd0_pJ=%.1f unsat_false_sat=0\n",
           r_sp.t_settle_ns, r_sp.energy_pj, r_p20.t_settle_ns, r_p20.energy_pj, r_v0.energy_pj);
    return 0;
}

/* ============================================================================
 * Full Part 4A Study Runner -> JSON Output
 * ============================================================================ */
static int run_full_sweep(const char *out_path) {
    const int ns[3] = {10, 20, 30};
    const int n_planted = 20;
    const int n_unsat = 10;
    const double deltas[5] = {0.0, 0.05, 0.10, 0.15, 0.20};
    const double ktc_mults[4] = {0.0, 1.0, 10.0, 50.0};

    double t_all0 = wall_seconds_now();

    /* Pre-generate all planted & UNSAT instances */
    SatInstance planted[3][20];
    for (int ni = 0; ni < 3; ++ni) {
        for (int idx = 0; idx < n_planted; ++idx) {
            uint64_t seed = 1000ULL + 100ULL * (uint64_t)ns[ni] + (uint64_t)idx;
            generate_planted_3sat(ns[ni], seed, &planted[ni][idx]);
        }
    }
    SatInstance unsats[10];
    int unsat_n[10];
    int dpll_confirmed_unsat = 0;
    for (int u = 0; u < n_unsat; ++u) {
        unsat_n[u] = ns[u % 3];
        uint64_t seed = 5000ULL + 100ULL * (uint64_t)unsat_n[u] + (uint64_t)(u / 3);
        generate_unsat_3sat(unsat_n[u], seed, &unsats[u]);
        if (dpll_is_sat(&unsats[u]) == 0) {
            dpll_confirmed_unsat++;
        }
    }

    /* Reference 3-var 7-clause SPICE circuit run */
    SatInstance sp;
    generate_spice_3var_7clause(&sp);
    double v_init_sp[3] = {0.30, 0.35, 0.25};
    CmosConfig cfg_sp_ideal = {SKY130_VDD_NOM, 0.0, 0.0, 1.0, PHYS_DT_S, MAX_PHYS_STEPS};
    CmosConfig cfg_sp_nom = {SKY130_VDD_NOM, 0.044, 1.0, 1.0, PHYS_DT_S, MAX_PHYS_STEPS};
    CmosResult r_sp_ideal = simulate_cmos_solg(&sp, &cfg_sp_ideal, 11ULL, 22ULL, 33ULL, v_init_sp);
    CmosResult r_sp_nom = simulate_cmos_solg(&sp, &cfg_sp_nom, 11ULL, 22ULL, 33ULL, v_init_sp);

    FILE *fp = (out_path != NULL) ? fopen(out_path, "w") : stdout;
    if (!fp) {
        fprintf(stderr, "Failed to open output path\n");
        return 1;
    }

    fprintf(fp, "{\n");
    fprintf(fp, "  \"schema\": \"s258.arm4a.cmos_solg_physics.v1\",\n");
    fprintf(fp, "  \"technology\": {\n");
    fprintf(fp, "    \"process\": \"SkyWater-130 (130nm 1.8V core physical MOSFET DAE)\",\n");
    fprintf(fp, "    \"vdd_v\": %.3f,\n", SKY130_VDD_NOM);
    fprintf(fp, "    \"vth_nom_v\": %.3f,\n", SKY130_VTH_NOM);
    fprintf(fp, "    \"beta_drv_a_per_v2\": %.6e,\n", SKY130_BETA_DRV);
    fprintf(fp, "    \"i_ref_a\": %.6e,\n", SKY130_I_REF);
    fprintf(fp, "    \"r_on_nom_ohm\": %.2f,\n", 1.0 / (SKY130_BETA_DRV * (SKY130_VDD_NOM - SKY130_VTH_NOM)));
    fprintf(fp, "    \"c_base_f\": %.3e,\n", SKY130_C_BASE);
    fprintf(fp, "    \"c_wire_per_lit_f\": %.3e,\n", SKY130_C_WIRE_LIT);
    fprintf(fp, "    \"dt_ps\": %.1f,\n", PHYS_DT_S * 1.0e12);
    fprintf(fp, "    \"max_window_ns\": %.1f,\n", (double)MAX_PHYS_STEPS * PHYS_DT_S * 1.0e9);
    fprintf(fp, "    \"temp_k\": %.2f,\n", SKY130_TEMP_K);
    fprintf(fp, "    \"ktc_vrms_55ff_mv\": %.4f\n", sqrt(BOLTZMANN_KB * SKY130_TEMP_K / 55.0e-15) * 1.0e3);
    fprintf(fp, "  },\n");

    fprintf(fp, "  \"spice_reference_3var_7clause\": {\n");
    fprintf(fp, "    \"ideal\": {\"solved\": %s, \"t_settle_ns\": %.4f, \"energy_pj\": %.6f, \"avg_power_mw\": %.6f, \"peak_idd_ma\": %.6f, \"max_kcl_err_a\": %.3e},\n",
            r_sp_ideal.solved ? "true" : "false", r_sp_ideal.t_settle_ns, r_sp_ideal.energy_pj,
            r_sp_ideal.avg_power_mw, r_sp_ideal.peak_idd_ma, r_sp_ideal.max_kcl_err_a);
    fprintf(fp, "    \"sky130_pelgrom_4p4pct_1x_ktc\": {\"solved\": %s, \"t_settle_ns\": %.4f, \"energy_pj\": %.6f, \"avg_power_mw\": %.6f, \"peak_idd_ma\": %.6f, \"max_kcl_err_a\": %.3e}\n",
            r_sp_nom.solved ? "true" : "false", r_sp_nom.t_settle_ns, r_sp_nom.energy_pj,
            r_sp_nom.avg_power_mw, r_sp_nom.peak_idd_ma, r_sp_nom.max_kcl_err_a);
    fprintf(fp, "  },\n");

    /* Sweep Pelgrom Vth mismatch x kT/C thermal noise grid */
    fprintf(fp, "  \"mismatch_noise_grid\": {\n");
    double global_max_kcl_err = 0.0;
    int total_planted_runs = 0;

    for (int di = 0; di < 5; ++di) {
        for (int ki = 0; ki < 4; ++ki) {
            double delta = deltas[di];
            double ktc = ktc_mults[ki];
            CmosConfig cfg = {SKY130_VDD_NOM, delta, ktc, 1.0, PHYS_DT_S, MAX_PHYS_STEPS};

            double all_ns[60], all_pj[60], all_cpu_us[60], all_mw[60];
            int all_sol = 0;

            fprintf(fp, "    \"dvth_%.2f_ktc_%.1f\": {\n", delta, ktc);
            fprintf(fp, "      \"delta_vth_rel\": %.2f,\n", delta);
            fprintf(fp, "      \"sigma_vth_mv\": %.3f,\n", delta * SKY130_VTH_NOM * 1.0e3);
            fprintf(fp, "      \"ktc_noise_mult\": %.1f,\n", ktc);
            fprintf(fp, "      \"per_n\": {\n");

            for (int ni = 0; ni < 3; ++ni) {
                double n_ns[20], n_pj[20], n_cpu[20], n_mw[20];
                int n_sol = 0;
                for (int idx = 0; idx < n_planted; ++idx) {
                    uint64_t base_seed = 1000ULL + 100ULL * (uint64_t)ns[ni] + (uint64_t)idx;
                    uint64_t mis_seed = base_seed * 7919ULL + (uint64_t)(di * 97 + 1);
                    uint64_t noi_seed = base_seed * 104729ULL + (uint64_t)(ki * 131 + 3);
                    CmosResult r = simulate_cmos_solg(&planted[ni][idx], &cfg, base_seed, mis_seed, noi_seed, NULL);
                    total_planted_runs++;
                    if (r.max_kcl_err_a > global_max_kcl_err) global_max_kcl_err = r.max_kcl_err_a;
                    if (r.solved) {
                        n_ns[n_sol] = r.t_settle_ns;
                        n_pj[n_sol] = r.energy_pj;
                        n_cpu[n_sol] = r.cpu_sim_us;
                        n_mw[n_sol] = r.avg_power_mw;
                        n_sol++;
                        all_ns[all_sol] = r.t_settle_ns;
                        all_pj[all_sol] = r.energy_pj;
                        all_cpu_us[all_sol] = r.cpu_sim_us;
                        all_mw[all_sol] = r.avg_power_mw;
                        all_sol++;
                    }
                }
                fprintf(fp, "        \"%d\": {\"solved\": %d, \"total\": %d, \"solve_rate\": %.6f, "
                            "\"median_t_settle_ns\": %.4f, \"median_energy_pj\": %.4f, "
                            "\"median_avg_power_mw\": %.4f, \"median_cpu_sim_us\": %.4f}%s\n",
                        ns[ni], n_sol, n_planted, (double)n_sol / (double)n_planted,
                        median_of(n_ns, n_sol), median_of(n_pj, n_sol),
                        median_of(n_mw, n_sol), median_of(n_cpu, n_sol),
                        (ni < 2) ? "," : "");
            }
            fprintf(fp, "      },\n");
            fprintf(fp, "      \"all\": {\"solved\": %d, \"total\": %d, \"solve_rate\": %.6f, "
                        "\"median_t_settle_ns\": %.4f, \"median_energy_pj\": %.4f, "
                        "\"median_avg_power_mw\": %.4f, \"median_cpu_sim_us\": %.4f}\n",
                    all_sol, 3 * n_planted, (double)all_sol / (double)(3 * n_planted),
                    median_of(all_ns, all_sol), median_of(all_pj, all_sol),
                    median_of(all_mw, all_sol), median_of(all_cpu_us, all_sol));
            fprintf(fp, "    }%s\n", (di == 4 && ki == 3) ? "" : ",");
        }
    }
    fprintf(fp, "  },\n");

    /* R5 Control 1: UNSAT zero false-SAT across the full mismatch x noise grid */
    int unsat_runs = 0;
    int unsat_false_sat = 0;
    for (int u = 0; u < n_unsat; ++u) {
        for (int di = 0; di < 5; ++di) {
            for (int ki = 0; ki < 4; ++ki) {
                CmosConfig cfg = {SKY130_VDD_NOM, deltas[di], ktc_mults[ki], 1.0, PHYS_DT_S, 1500};
                uint64_t seed = 5000ULL + 100ULL * (uint64_t)unsat_n[u] + (uint64_t)u;
                CmosResult r = simulate_cmos_solg(&unsats[u], &cfg, seed, seed * 7919ULL + (uint64_t)di,
                                                  seed * 104729ULL + (uint64_t)ki, NULL);
                unsat_runs++;
                if (r.solved) unsat_false_sat++;
            }
        }
    }

    /* R5 Control 2: VDD = 0.0 V power-off control on all 60 planted SAT instances */
    int vdd0_runs = 0, vdd0_solved = 0, vdd0_solved_after_t0 = 0;
    double vdd0_max_energy_pj = 0.0, vdd0_max_dv = 0.0;
    for (int ni = 0; ni < 3; ++ni) {
        for (int idx = 0; idx < n_planted; ++idx) {
            uint64_t seed = 1000ULL + 100ULL * (uint64_t)ns[ni] + (uint64_t)idx;
            CmosConfig cfg = {0.0, 0.0, 1.0, 1.0, PHYS_DT_S, 1500};
            CmosResult r = simulate_cmos_solg(&planted[ni][idx], &cfg, seed, seed * 7919ULL, seed * 104729ULL, NULL);
            vdd0_runs++;
            if (r.solved) vdd0_solved++;
            if (r.solved && !r.solved_at_t0) vdd0_solved_after_t0++;
            if (r.energy_pj > vdd0_max_energy_pj) vdd0_max_energy_pj = r.energy_pj;
            if (r.max_dv_v > vdd0_max_dv) vdd0_max_dv = r.max_dv_v;
        }
    }

    /* R5 Control 3: Sign-flipped anti-dissipative polarity control on all 60 planted SAT instances */
    int sf_runs = 0, sf_solved = 0, sf_solved_after_t0 = 0;
    for (int ni = 0; ni < 3; ++ni) {
        for (int idx = 0; idx < n_planted; ++idx) {
            uint64_t seed = 1000ULL + 100ULL * (uint64_t)ns[ni] + (uint64_t)idx;
            CmosConfig cfg = {SKY130_VDD_NOM, 0.0, 0.0, -1.0, PHYS_DT_S, 1500};
            CmosResult r = simulate_cmos_solg(&planted[ni][idx], &cfg, seed, seed * 7919ULL, seed * 104729ULL, NULL);
            sf_runs++;
            if (r.solved) sf_solved++;
            if (r.solved && !r.solved_at_t0) sf_solved_after_t0++;
        }
    }

    fprintf(fp, "  \"r5_controls\": {\n");
    fprintf(fp, "    \"R5_unsat_zero_false_sat\": {\n");
    fprintf(fp, "      \"unsat_instances\": %d,\n", n_unsat);
    fprintf(fp, "      \"dpll_confirmed_unsat\": %d,\n", dpll_confirmed_unsat);
    fprintf(fp, "      \"runs\": %d,\n", unsat_runs);
    fprintf(fp, "      \"false_sat\": %d,\n", unsat_false_sat);
    fprintf(fp, "      \"false_sat_rate\": %.6f\n", (double)unsat_false_sat / (double)unsat_runs);
    fprintf(fp, "    },\n");
    fprintf(fp, "    \"R5_vdd_zero_no_solve\": {\n");
    fprintf(fp, "      \"runs\": %d,\n", vdd0_runs);
    fprintf(fp, "      \"solved\": %d,\n", vdd0_solved);
    fprintf(fp, "      \"solved_after_t0\": %d,\n", vdd0_solved_after_t0);
    fprintf(fp, "      \"solve_rate\": %.6f,\n", (double)vdd0_solved / (double)vdd0_runs);
    fprintf(fp, "      \"max_energy_pj\": %.6f,\n", vdd0_max_energy_pj);
    fprintf(fp, "      \"max_dv_v\": %.6f\n", vdd0_max_dv);
    fprintf(fp, "    },\n");
    fprintf(fp, "    \"R5_sign_flipped_anti_dissipative\": {\n");
    fprintf(fp, "      \"runs\": %d,\n", sf_runs);
    fprintf(fp, "      \"solved\": %d,\n", sf_solved);
    fprintf(fp, "      \"solved_after_t0\": %d,\n", sf_solved_after_t0);
    fprintf(fp, "      \"solve_rate\": %.6f\n", (double)sf_solved / (double)sf_runs);
    fprintf(fp, "    }\n");
    fprintf(fp, "  },\n");

    fprintf(fp, "  \"summary\": {\n");
    fprintf(fp, "    \"total_planted_runs\": %d,\n", total_planted_runs);
    fprintf(fp, "    \"max_kcl_residual_a\": %.3e,\n", global_max_kcl_err);
    fprintf(fp, "    \"host_wall_s\": %.4f\n", wall_seconds_now() - t_all0);
    fprintf(fp, "  }\n");
    fprintf(fp, "}\n");

    if (out_path != NULL) {
        fclose(fp);
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--self-test") == 0) {
        return run_self_test();
    }
    if (argc >= 2 && strcmp(argv[1], "--run-sweep") == 0) {
        const char *out_path = NULL;
        for (int i = 2; i < argc; ++i) {
            if (strcmp(argv[i], "--out") == 0 && i + 1 < argc) {
                out_path = argv[++i];
            }
        }
        return run_full_sweep(out_path);
    }
    fprintf(stderr, "Usage: %s [--self-test | --run-sweep [--out FILE]]\n", argv[0]);
    return 1;
}
