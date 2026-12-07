/* aletheia-homing-cx C11 CPU inference kernel (Track S254 / EXP-Q122, M1-v2).
 *
 * Bit-faithful double-precision port of the pure-stdlib forward passes in
 * homing_infer.py (forward_gru / forward_cx). Compiled ONLY to a shared library
 * under $HOME/hf-releases/aletheia-micromodels/m1-homing-cx/libhoming_cx.so and
 * loaded via stdlib ctypes; never linked into the workspace. Build contract:
 *   cc -std=c11 -O3 -Wall -Wextra -Werror -fPIC -shared -o libhoming_cx.so \
 *      homing_cx_kernel.c -lm
 * Dimensions and CLIP_Z mirror homing_core.py (N_FEATURES=19, HIDDEN=64,
 * N_PAIRS=32, READOUT=32, T_BINS=20, CLIP_Z=6.0); the kernel-vs-Python parity
 * test fails closed if they ever drift. All buffers are fixed-size stack arrays
 * bounded by T_BINS; k is clamped at the FFI boundary so no input can overflow
 * them (zero UB under -fsanitize=address,undefined). Advisory model only.
 */
#include <math.h>

#define NF 19
#define HID 64
#define NP 32
#define RO 32
#define TB 20
#define CLIPZ 6.0

static double hsigmoid(double x)
{
    if (x >= 0.0) {
        return 1.0 / (1.0 + exp(-x));
    }
    double e = exp(x);
    return e / (1.0 + e);
}

static double dot(const double *a, const double *b, int n)
{
    double s = 0.0;
    for (int i = 0; i < n; ++i) {
        s += a[i] * b[i];
    }
    return s;
}

static void standardize(const double *feats, int k, const double *mean,
                        const double *std, double *xs)
{
    for (int t = 0; t < k; ++t) {
        for (int j = 0; j < NF; ++j) {
            double z = (feats[t * NF + j] - mean[j]) / std[j];
            if (z > CLIPZ) {
                z = CLIPZ;
            } else if (z < -CLIPZ) {
                z = -CLIPZ;
            }
            xs[t * NF + j] = z;
        }
    }
}

static double readout_logit(const double *Wr, const double *br,
                            const double *wf, const double *bf,
                            const double *feat, double *e)
{
    for (int r = 0; r < RO; ++r) {
        e[r] = tanh(dot(Wr + r * (2 * HID), feat, 2 * HID) + br[r]);
    }
    return dot(wf, e, RO) + bf[0];
}

void homing_gru_forward(const double *Wih, const double *bih,
                        const double *Whh, const double *bhh,
                        const double *Wr, const double *br,
                        const double *wf, const double *bf,
                        const double *mean, const double *std,
                        const double *feats, int k,
                        double *out_p, double *out_score)
{
    if (k < 1) {
        k = 1;
    } else if (k > TB) {
        k = TB;
    }
    double xs[TB * NF];
    standardize(feats, k, mean, std, xs);
    double h[HID] = {0.0};
    double acc[HID] = {0.0};
    double gi[3 * HID];
    double gh[3 * HID];
    double nh[HID];
    for (int t = 0; t < k; ++t) {
        const double *xt = xs + t * NF;
        for (int i = 0; i < 3 * HID; ++i) {
            gi[i] = dot(Wih + i * NF, xt, NF) + bih[i];
            gh[i] = dot(Whh + i * HID, h, HID);
        }
        for (int i = 0; i < HID; ++i) {
            double r = hsigmoid(gi[i] + gh[i] + bhh[i]);
            double z = hsigmoid(gi[HID + i] + gh[HID + i] + bhh[HID + i]);
            double n = tanh(gi[2 * HID + i] + r * (gh[2 * HID + i] + bhh[2 * HID + i]));
            nh[i] = (1.0 - z) * n + z * h[i];
            acc[i] += nh[i];
        }
        for (int i = 0; i < HID; ++i) {
            h[i] = nh[i];
        }
    }
    double feat[2 * HID];
    for (int i = 0; i < HID; ++i) {
        feat[i] = acc[i] / (double)k;
        feat[HID + i] = h[i];
    }
    double e[RO];
    double logit = readout_logit(Wr, br, wf, bf, feat, e);
    double p = hsigmoid(logit);
    *out_p = p;
    *out_score = 1.0 - 2.0 * p;
}

void homing_cx_forward(const double *Wth, const double *bth,
                       const double *Wu, const double *bu,
                       const double *gz, const double *bz,
                       const double *gv, const double *bv,
                       const double *Wr, const double *br,
                       const double *wf, const double *bf,
                       const double *ws, const double *bs,
                       const double *mean, const double *std,
                       const double *feats, int k,
                       double *out_p, double *out_score)
{
    if (k < 1) {
        k = 1;
    } else if (k > TB) {
        k = TB;
    }
    double xs[TB * NF];
    standardize(feats, k, mean, std, xs);
    double h[HID] = {0.0};
    double acc[HID] = {0.0};
    double th[NP];
    double u[HID];
    double hr[HID];
    for (int t = 0; t < k; ++t) {
        const double *xt = xs + t * NF;
        for (int j = 0; j < NP; ++j) {
            th[j] = dot(Wth + j * NF, xt, NF) + bth[j];
        }
        for (int i = 0; i < HID; ++i) {
            u[i] = dot(Wu + i * NF, xt, NF) + bu[i];
        }
        for (int j = 0; j < NP; ++j) {
            double c = cos(th[j]);
            double s = sin(th[j]);
            double a = h[2 * j];
            double b = h[2 * j + 1];
            hr[2 * j] = a * c - b * s;
            hr[2 * j + 1] = a * s + b * c;
        }
        for (int i = 0; i < HID; ++i) {
            double ui = u[i];
            double z = hsigmoid(gz[i] * ui + bz[i]);
            double v = tanh(gv[i] * ui + bv[i]);
            h[i] = (1.0 - z) * hr[i] + z * v;
            acc[i] += h[i];
        }
    }
    double feat[2 * HID];
    for (int i = 0; i < HID; ++i) {
        feat[i] = acc[i] / (double)k;
        feat[HID + i] = h[i];
    }
    double e[RO];
    double logit = readout_logit(Wr, br, wf, bf, feat, e);
    *out_p = hsigmoid(logit);
    *out_score = tanh(dot(ws, e, RO) + bs[0]);
}
