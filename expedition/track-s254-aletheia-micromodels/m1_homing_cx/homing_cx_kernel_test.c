/* ASan + UBSan self-test for homing_cx_kernel.c (Track S254 / EXP-Q122, M1-v2).
 *
 * Build + run ONLY in /tmp (never left in the workspace), e.g.:
 *   cc -std=c11 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
 *      -o /tmp/homing_cx_kernel_test homing_cx_kernel_test.c homing_cx_kernel.c -lm
 *   /tmp/homing_cx_kernel_test   # stderr must be empty; stdout ends SELFTEST PASS
 * Exercises both arches at k=1/8/20, range + determinism + clip invariants, and
 * the k clamp at the FFI boundary. Any address/UB report aborts non-zero.
 */
#include <math.h>
#include <stdio.h>

#define NF 19
#define HID 64
#define NP 32
#define RO 32
#define TB 20

void homing_gru_forward(const double *, const double *, const double *, const double *,
                        const double *, const double *, const double *, const double *,
                        const double *, const double *, const double *, int,
                        double *, double *);
void homing_cx_forward(const double *, const double *, const double *, const double *,
                       const double *, const double *, const double *, const double *,
                       const double *, const double *, const double *, const double *,
                       const double *, const double *, const double *, const double *,
                       const double *, int, double *, double *);

static int failures = 0;

static void expect(int cond, const char *msg)
{
    if (!cond) {
        fprintf(stdout, "FAIL: %s\n", msg);
        ++failures;
    }
}

static double lcg(unsigned *state)
{
    *state = (*state * 1103515245u + 12345u) & 0x7fffffffu;
    return ((double)(*state) / 1073741824.0) - 1.0;
}

int main(void)
{
    unsigned rng = 2026u;
    double Wih[3 * HID * NF], bih[3 * HID], Whh[3 * HID * HID], bhh[3 * HID];
    double Wth[NP * NF], bth[NP], Wu[HID * NF], bu[HID];
    double gz[HID], bz[HID], gv[HID], bv[HID];
    double Wr[RO * 2 * HID], br[RO], wf[RO], bf[1], ws[RO], bs[1];
    double mean[NF], std[NF], feats[TB * NF];
    for (int i = 0; i < 3 * HID * NF; ++i) Wih[i] = 0.1 * lcg(&rng);
    for (int i = 0; i < 3 * HID; ++i) bih[i] = 0.1 * lcg(&rng);
    for (int i = 0; i < 3 * HID * HID; ++i) Whh[i] = 0.1 * lcg(&rng);
    for (int i = 0; i < 3 * HID; ++i) bhh[i] = 0.1 * lcg(&rng);
    for (int i = 0; i < NP * NF; ++i) Wth[i] = 0.1 * lcg(&rng);
    for (int i = 0; i < NP; ++i) bth[i] = 0.1 * lcg(&rng);
    for (int i = 0; i < HID * NF; ++i) Wu[i] = 0.1 * lcg(&rng);
    for (int i = 0; i < HID; ++i) bu[i] = 0.1 * lcg(&rng);
    for (int i = 0; i < HID; ++i) { gz[i] = 1.0; bz[i] = 0.0; gv[i] = 1.0; bv[i] = 0.0; }
    for (int i = 0; i < RO * 2 * HID; ++i) Wr[i] = 0.1 * lcg(&rng);
    for (int i = 0; i < RO; ++i) br[i] = 0.1 * lcg(&rng);
    for (int i = 0; i < RO; ++i) { wf[i] = 0.1 * lcg(&rng); ws[i] = 0.1 * lcg(&rng); }
    bf[0] = 0.0; bs[0] = 0.0;
    for (int j = 0; j < NF; ++j) { mean[j] = 0.0; std[j] = 1.0; }
    for (int i = 0; i < TB * NF; ++i) feats[i] = lcg(&rng);

    const int ks[3] = {1, 8, 20};
    for (int q = 0; q < 3; ++q) {
        int k = ks[q];
        double p = -1.0, s = -1.0, p2 = -1.0, s2 = -1.0;
        homing_gru_forward(Wih, bih, Whh, bhh, Wr, br, wf, bf, mean, std, feats, k, &p, &s);
        homing_gru_forward(Wih, bih, Whh, bhh, Wr, br, wf, bf, mean, std, feats, k, &p2, &s2);
        expect(isfinite(p) && p >= 0.0 && p <= 1.0, "gru p range");
        expect(isfinite(s) && fabs(s - (1.0 - 2.0 * p)) < 1e-12, "gru score affine");
        expect(p == p2 && s == s2, "gru determinism");
        double cp = -1.0, cs = -1.0, cp2 = -1.0, cs2 = -1.0;
        homing_cx_forward(Wth, bth, Wu, bu, gz, bz, gv, bv, Wr, br, wf, bf, ws, bs,
                          mean, std, feats, k, &cp, &cs);
        homing_cx_forward(Wth, bth, Wu, bu, gz, bz, gv, bv, Wr, br, wf, bf, ws, bs,
                          mean, std, feats, k, &cp2, &cs2);
        expect(isfinite(cp) && cp >= 0.0 && cp <= 1.0, "cx p range");
        expect(isfinite(cs) && cs >= -1.0 && cs <= 1.0, "cx score range");
        expect(cp == cp2 && cs == cs2, "cx determinism");
    }

    /* Clip invariant: enormous features must saturate, not overflow/NaN. */
    double big[TB * NF];
    for (int i = 0; i < TB * NF; ++i) big[i] = (i % 2) ? 1e9 : -1e9;
    double bp = -1.0, bs2 = -1.0;
    homing_gru_forward(Wih, bih, Whh, bhh, Wr, br, wf, bf, mean, std, big, 20, &bp, &bs2);
    expect(isfinite(bp) && bp >= 0.0 && bp <= 1.0, "gru clip finite");
    double bcp = -1.0, bcs = -1.0;
    homing_cx_forward(Wth, bth, Wu, bu, gz, bz, gv, bv, Wr, br, wf, bf, ws, bs,
                      mean, std, big, 20, &bcp, &bcs);
    expect(isfinite(bcp) && isfinite(bcs), "cx clip finite");

    /* FFI boundary clamp: out-of-range k must not overflow the stack buffers. */
    double kp = -1.0, ks2 = -1.0;
    homing_gru_forward(Wih, bih, Whh, bhh, Wr, br, wf, bf, mean, std, feats, 999, &kp, &ks2);
    expect(isfinite(kp), "gru k clamp high");
    homing_gru_forward(Wih, bih, Whh, bhh, Wr, br, wf, bf, mean, std, feats, -5, &kp, &ks2);
    expect(isfinite(kp), "gru k clamp low");

    if (failures == 0) {
        fprintf(stdout, "SELFTEST PASS\n");
        return 0;
    }
    fprintf(stdout, "SELFTEST FAIL (%d)\n", failures);
    return 1;
}
