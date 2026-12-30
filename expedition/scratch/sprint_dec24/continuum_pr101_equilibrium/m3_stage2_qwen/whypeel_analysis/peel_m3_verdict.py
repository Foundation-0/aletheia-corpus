#!/usr/bin/env python3
"""Independent CPU-only audit of the M3 stage-2 verdict receipt.

Zero shared code with the stage-2 runner and codec module: every statistic
(sign test, paired bootstrap, Holm step-down, medians, budgets, crossover
rate-distortion algebra) is reimplemented here from the preregistered
protocol text. Pure standard library: no numpy, no GPU, no model weights.

The paired-bootstrap index stream reproduces NumPy's
`default_rng(421).integers(0, 96, (10000, 96))` bit-exactly via a pure-Python
reimplementation of SeedSequence + PCG64 (XSL-RR 128/64, advance-then-output)
+ the buffered-uint32 Lemire bounded-integer path. The stream was validated
bit-exactly against NumPy 2.5.5 for this seed, range and shape before use;
a prefix check below guards it at runtime.

R4 parity: zero bare `assert` statements; all checks are explicit `check()`
calls that raise SystemExit, so `-I -B`, `-I -O -B` and `-I -B -W error`
produce byte-identical JSON output under any CPython 3.
"""
import hashlib
import json
import math
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
VERDICT_PATH = BASE / "STAGE2_M3_VERDICT.json"
VERDICT_SHA256 = "24caf46ea10321129b8bf004954bd1d174483bc0c4f31afda00272bebfa9dcbe"
MANIFEST_SHA256 = "01519e76da4a73a5429e74679e9c5585b75d183cd265745905f7fb6ac7408d8e"

BOOTSTRAP_SEED = 421
BOOTSTRAP_B = 10000
N_DOCS = 96
CONTROLS = ("markov_h64_lut4", "scalar_gain_h64_lut4", "shuffled_lag_422",
            "current_ridge_64x64", "single_slot_8bit_h64_gain")
CANDIDATE = "mz1_h64_lut4"
ARMS = ("teacher", "proj_only", "h64_only", "mz1_h64_lut4", "current_ridge_64x64",
        "markov_h64_lut4", "scalar_gain_h64_lut4", "shuffled_lag_422",
        "single_slot_8bit_h64_gain")

# Protocol constants (preregistration text, re-derived here).
WIDTH = 1536
GROUP = 64
GROUPS = WIDTH // GROUP          # 24
KEPT = GROUPS - 1                 # 23 retained groups
POSITIONS = 256
BF16 = 2
LUT4_SLOT_BYTES = 36             # 32 B payload + 4 B scale per retained group
U8_SLOT_BYTES = 68               # 64 B payload + 4 B scale per retained group

# Aggregate values published in the stage-2 GPU report, used as independent
# cross-check targets (data, not code).
REPORT_ALL_KL = {
    "teacher": 0.0, "proj_only": 0.0644583866427, "h64_only": 0.0858121454172,
    "mz1_h64_lut4": 0.13452089477, "current_ridge_64x64": 0.169791192127,
    "markov_h64_lut4": 0.148218247341, "scalar_gain_h64_lut4": 0.152657891934,
    "shuffled_lag_422": 0.212731680522, "single_slot_8bit_h64_gain": 0.0646230749165,
}
REPORT_ALL_NLL = {
    "teacher": 1.99384133487, "proj_only": 2.05416832864, "h64_only": 2.05017653853,
    "mz1_h64_lut4": 2.10262140135, "current_ridge_64x64": 2.13056059492,
    "markov_h64_lut4": 2.1137985196, "scalar_gain_h64_lut4": 2.11940172253,
    "shuffled_lag_422": 2.17864361778, "single_slot_8bit_h64_gain": 2.05422980897,
}
REPORT_ALL_MSE = {
    "teacher": 0.0, "proj_only": 0.116772774141, "h64_only": 3.21384646247,
    "mz1_h64_lut4": 3.28853212794, "current_ridge_64x64": 4.27627872924,
    "markov_h64_lut4": 3.32394664238, "scalar_gain_h64_lut4": 3.38534948726,
    "shuffled_lag_422": 3.53291236609, "single_slot_8bit_h64_gain": 0.121048391331,
}
REPORT_CORPUS_KL = {  # (first half, second half) per arm, from the report table
    "proj_only": (0.0666730655357, 0.0622437077497),
    "h64_only": (0.104583180044, 0.0670411107906),
    "mz1_h64_lut4": (0.154801404414, 0.114240385126),
    "current_ridge_64x64": (0.18464974345, 0.154932640803),
    "markov_h64_lut4": (0.168081271773, 0.128355222909),
    "scalar_gain_h64_lut4": (0.174339429165, 0.130976354703),
    "shuffled_lag_422": (0.237160779846, 0.188302581199),
    "single_slot_8bit_h64_gain": (0.0668075614764, 0.0624385883566),
}
REPORT_BYTES_PER_TOKEN = {
    "teacher": 3072, "proj_only": 3072, "h64_only": 864, "mz1_h64_lut4": 1656,
    "current_ridge_64x64": 1656, "markov_h64_lut4": 1656, "scalar_gain_h64_lut4": 1656,
    "shuffled_lag_422": 1656, "single_slot_8bit_h64_gain": 1564,
}
REPORT_FAST = {
    "21": (0.571450363928007, 0.6955495441003786, 0.8215811062993635),
    "22": (0.814097689409855, 0.922303116523898, 0.8826791049759625),
    "23": (1.0394609850601, 1.1068522722537668, 0.9391144700309058),
}
# First eight values of NumPy default_rng(421).integers(0, 96, ...), used as a
# runtime guard on the pure-Python stream reimplementation.
NUMPY_STREAM_PREFIX = [13, 17, 26, 19, 88, 25, 38, 80]

CHECKS = []


def check(name, condition, detail=""):
    CHECKS.append({"name": name, "pass": bool(condition), "detail": detail})
    if not condition:
        raise SystemExit("FAIL: " + name + (": " + detail if detail else ""))


def close(a, b, rel=1e-9, abs_=1e-12):
    return abs(a - b) <= max(abs_, rel * max(abs(a), abs(b)))


def mean(vals):
    vals = list(vals)
    return sum(vals) / len(vals)


def variance(vals):
    vals = list(vals)
    m = sum(vals) / len(vals)
    return sum((v - m) ** 2 for v in vals) / len(vals)


def percentile(sorted_vals, q):
    """Linear-interpolation percentile on sorted data (independent implementation)."""
    n = len(sorted_vals)
    if n == 1:
        return float(sorted_vals[0])
    pos = (n - 1) * (q / 100.0)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return float(sorted_vals[lo])
    frac = pos - lo
    return float(sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac)


def median(vals):
    s = sorted(float(v) for v in vals)
    n = len(s)
    if n % 2 == 1:
        return s[n // 2]
    return 0.5 * (s[n // 2 - 1] + s[n // 2])


def sign_test_p(wins, losses):
    n = wins + losses
    if n == 0:
        return 1.0
    tail = sum(math.comb(n, i) for i in range(wins, n + 1))
    return tail / 2 ** n


def holm_step_down(pairs):
    """pairs: list of (name, p). Returns {name: holm_p}."""
    ordered = sorted(pairs, key=lambda t: (t[1], t[0]))
    m = len(ordered)
    out = {}
    running = 0.0
    for i, (name, p) in enumerate(ordered):
        running = max(running, min(1.0, (m - i) * p))
        out[name] = running
    return out


# ---------------------------------------------------------------------------
# Pure-Python reimplementation of NumPy's SeedSequence + PCG64 + the buffered
# uint32 Lemire bounded-integer path, validated bit-exactly against NumPy
# 2.5.5 for default_rng(421).integers(0, 96, (10000, 96)).
# ---------------------------------------------------------------------------
MASK32 = (1 << 32) - 1
MASK64 = (1 << 64) - 1
MASK128 = (1 << 128) - 1
INIT_A = 0x43B0D7E5
MULT_A = 0x931E8875
INIT_B = 0x8B51F9DD
MULT_B = 0x58F38DED
MIX_MULT_L = 0xCA01F9DD
MIX_MULT_R = 0x4973F715
XSHIFT = 16
PCG64_MULT = 0x2360ED051FC65DA44385DF649FCCF645


def _hashmix(value, hash_const):
    value &= MASK32
    value ^= hash_const
    hash_const = (hash_const * MULT_A) & MASK32
    value = (value * hash_const) & MASK32
    value ^= value >> XSHIFT
    return value, hash_const


def _mix(x, y):
    result = (MIX_MULT_L * x - MIX_MULT_R * y) & MASK32
    result ^= result >> XSHIFT
    return result


class SeedSequence:
    def __init__(self, entropy, pool_size=4):
        self.pool = [0] * pool_size
        words = []
        e = entropy
        while e:
            words.append(e & MASK32)
            e >>= 32
        self._mix_entropy(words or [0])

    def _mix_entropy(self, entropy_array):
        mixer = self.pool
        hc = INIT_A
        for i in range(len(mixer)):
            data = entropy_array[i] if i < len(entropy_array) else 0
            mixer[i], hc = _hashmix(data, hc)
        for i_src in range(len(mixer)):
            for i_dst in range(len(mixer)):
                if i_src != i_dst:
                    h, hc = _hashmix(mixer[i_src], hc)
                    mixer[i_dst] = _mix(mixer[i_dst], h)
        for i_src in range(len(mixer), len(entropy_array)):
            for i_dst in range(len(mixer)):
                h, hc = _hashmix(entropy_array[i_src], hc)
                mixer[i_dst] = _mix(mixer[i_dst], h)

    def generate_state(self, n_words):
        state = []
        hc = INIT_B
        for i in range(n_words):
            data = self.pool[i % len(self.pool)]
            data ^= hc
            hc = (hc * MULT_B) & MASK32
            data = (data * hc) & MASK32
            data ^= data >> XSHIFT
            state.append(data & MASK32)
        return state


def _rotr64(x, r):
    r &= 63
    if r == 0:
        return x & MASK64
    return ((x >> r) | (x << (64 - r))) & MASK64


class PCG64:
    """NumPy-compatible PCG64 (XSL-RR 128/64, advance-then-output)."""

    def __init__(self, seed):
        w = SeedSequence(seed).generate_state(8)
        u = [w[2 * i] | (w[2 * i + 1] << 32) for i in range(4)]
        seed128 = (u[0] << 64) | u[1]
        seq = (u[2] << 64) | u[3]
        self.inc = ((seq << 1) | 1) & MASK128
        s = 0
        s = (s * PCG64_MULT + self.inc) & MASK128
        s = (s + seed128) & MASK128
        s = (s * PCG64_MULT + self.inc) & MASK128
        self.state = s
        self._has32 = False
        self._u32 = 0

    def next64(self):
        self.state = (self.state * PCG64_MULT + self.inc) & MASK128
        st = self.state
        return _rotr64((st >> 64) ^ (st & MASK64), st >> 122)

    def next32(self):
        if self._has32:
            self._has32 = False
            return self._u32
        x = self.next64()
        self._u32 = x >> 32
        self._has32 = True
        return x & MASK32


def bounded_indices(seed, low, high, rows, cols):
    """Reproduce default_rng(seed).integers(low, high, (rows, cols)) bit-exactly."""
    bg = PCG64(seed)
    rng = high - low
    threshold = ((1 << 32) - rng) % rng
    out = []
    for _ in range(rows):
        row = []
        for _ in range(cols):
            while True:
                x = bg.next32()
                m = x * rng
                l = m & MASK32
                if l >= rng or l >= threshold:
                    row.append(low + (m >> 32))
                    break
        out.append(row)
    return out


def main():
    raw = VERDICT_PATH.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    check("verdict_sha256", digest == VERDICT_SHA256, digest)
    rec = json.loads(raw.decode("utf-8"))

    check("verdict_field", rec["verdict"] == "STOP_KILL_GATE_TRIPPED", rec["verdict"])
    check("manifest_sha", rec["manifest_sha256"] == MANIFEST_SHA256)
    check("metric_columns", rec["metric_columns"] == ["forward_kl", "next_token_nll", "projected_mse"])
    check("nonfinite_zero", rec["nonfinite_count"] == 0)
    order = rec["test_document_order"]
    check("doc_order_96_unique", len(order) == N_DOCS and len(set(order)) == N_DOCS)

    dm = rec["document_metrics"]
    check("arms_present", sorted(dm.keys()) == sorted(ARMS), str(sorted(dm.keys())))
    for arm in ARMS:
        check("arm_96x3_" + arm, len(dm[arm]) == N_DOCS and all(len(r) == 3 for r in dm[arm]))

    # ---- per-arm distributions and aggregate cross-checks -------------------
    stats = {}
    for arm in ARMS:
        kl = [r[0] for r in dm[arm]]
        nll = [r[1] for r in dm[arm]]
        mse = [r[2] for r in dm[arm]]
        skl = sorted(kl)
        entry = {
            "kl_mean": mean(kl), "kl_std": math.sqrt(variance(kl)),
            "kl_min": skl[0], "kl_max": skl[-1],
            "kl_median": median(kl), "kl_p05": percentile(skl, 5.0),
            "kl_p95": percentile(skl, 95.0),
            "nll_mean": mean(nll), "mse_mean": mean(mse),
            "kl_half_a_mean": mean(kl[:48]), "kl_half_b_mean": mean(kl[48:]),
        }
        stats[arm] = entry
        check("report_all_kl_" + arm, close(entry["kl_mean"], REPORT_ALL_KL[arm], rel=1e-9),
              "%.12f vs %.12f" % (entry["kl_mean"], REPORT_ALL_KL[arm]))
        check("report_all_nll_" + arm, close(entry["nll_mean"], REPORT_ALL_NLL[arm], rel=1e-9))
        check("report_all_mse_" + arm, close(entry["mse_mean"], REPORT_ALL_MSE[arm], rel=1e-9))
        if arm in REPORT_CORPUS_KL:
            ha, hb = REPORT_CORPUS_KL[arm]
            check("report_corpus_kl_" + arm,
                  close(entry["kl_half_a_mean"], ha, rel=1e-9) and close(entry["kl_half_b_mean"], hb, rel=1e-9),
                  "halves %.12f / %.12f vs %.12f / %.12f" % (
                      entry["kl_half_a_mean"], entry["kl_half_b_mean"], ha, hb))

    # ---- byte budgets re-derived from the protocol --------------------------
    budgets = {
        "teacher": WIDTH * BF16,
        "proj_only": WIDTH * BF16,
        "h64_only": GROUPS * LUT4_SLOT_BYTES,
        "mz1_h64_lut4": 2 * KEPT * LUT4_SLOT_BYTES,
        "current_ridge_64x64": 2 * KEPT * LUT4_SLOT_BYTES,
        "markov_h64_lut4": 2 * KEPT * LUT4_SLOT_BYTES,
        "scalar_gain_h64_lut4": 2 * KEPT * LUT4_SLOT_BYTES,
        "shuffled_lag_422": 2 * KEPT * LUT4_SLOT_BYTES,
        "single_slot_8bit_h64_gain": KEPT * U8_SLOT_BYTES,
    }
    for arm in ARMS:
        check("budget_" + arm, budgets[arm] == REPORT_BYTES_PER_TOKEN[arm],
              "%d vs %d" % (budgets[arm], REPORT_BYTES_PER_TOKEN[arm]))
    check("budget_gap_8bit_vs_lut4", budgets["mz1_h64_lut4"] - budgets["single_slot_8bit_h64_gain"] == 92)

    # ---- distortion decomposition: projection floor vs quantization excess --
    floor = stats["proj_only"]["kl_mean"]
    proj_kl = [r[0] for r in dm["proj_only"]]
    decomp = {}
    for arm in ARMS:
        if arm in ("teacher", "proj_only"):
            continue
        arr = [r[0] for r in dm[arm]]
        excess_doc = [a - p for a, p in zip(arr, proj_kl)]
        m_arm, m_floor, m_exc = mean(arr), mean(proj_kl), mean(excess_doc)
        var_arm = variance(arr)
        var_floor = variance(proj_kl)
        var_excess = variance(excess_doc)
        cov = sum((p - m_floor) * (e - m_exc) for p, e in zip(proj_kl, excess_doc)) / N_DOCS
        decomp[arm] = {
            "bytes_per_token": budgets[arm],
            "kl_mean": m_arm,
            "projection_floor_share": floor / m_arm if m_arm > 0 else None,
            "quant_excess_mean": m_exc,
            "quant_excess_std": math.sqrt(var_excess),
            "excess_over_floor": m_exc / floor,
            "var_kl": var_arm, "var_floor": var_floor, "var_excess": var_excess,
            "cov_floor_excess": cov,
            "var_identity_residual": var_arm - (var_floor + var_excess + 2.0 * cov),
        }
        check("var_decomp_identity_" + arm, abs(decomp[arm]["var_identity_residual"]) < 1e-12)

    # ---- independent recomputation of the five paired contrasts -------------
    idx = bounded_indices(BOOTSTRAP_SEED, 0, N_DOCS, BOOTSTRAP_B, N_DOCS)
    flat_prefix = [v for row in idx[:1] for v in row][:8]
    check("pcg64_stream_prefix", flat_prefix == NUMPY_STREAM_PREFIX, str(flat_prefix))

    x_kl = [r[0] for r in dm[CANDIDATE]]
    x_nll = [r[1] for r in dm[CANDIDATE]]

    def row_sums(values):
        out = []
        ap = out.append
        for row in idx:
            s = 0.0
            for i in row:
                s += values[i]
            ap(s)
        return out

    xs_kl = row_sums(x_kl)
    xs_nll = row_sums(x_nll)
    contrasts = {}
    for name in CONTROLS:
        y_kl = [r[0] for r in dm[name]]
        y_nll = [r[1] for r in dm[name]]
        wins = sum(1 for a, b in zip(x_kl, y_kl) if a < b)
        losses = sum(1 for a, b in zip(x_kl, y_kl) if a > b)
        ties = N_DOCS - wins - losses
        p = sign_test_p(wins, losses)
        ys_kl = row_sums(y_kl)
        ratios = sorted(a / b for a, b in zip(xs_kl, ys_kl))
        ci = [percentile(ratios, 2.5), percentile(ratios, 97.5)]
        ys_nll = row_sums(y_nll)
        nd = sorted((a - b) / N_DOCS for a, b in zip(xs_nll, ys_nll))
        nll_upper = percentile(nd, 97.5)
        contrasts[name] = {
            "kl_ratio": sum(x_kl) / sum(y_kl), "kl_ratio_ci95": ci,
            "sign_p": p, "wins": wins, "losses": losses, "ties": ties,
            "nll_delta_upper95": nll_upper,
        }
    holm = holm_step_down([(n, contrasts[n]["sign_p"]) for n in CONTROLS])
    for name in CONTROLS:
        contrasts[name]["holm_sign_p"] = holm[name]
        ref = rec["contrasts"][name]
        check("contrast_ratio_" + name, close(contrasts[name]["kl_ratio"], ref["kl_ratio"], rel=1e-9))
        check("contrast_ci_" + name,
              close(contrasts[name]["kl_ratio_ci95"][0], ref["kl_ratio_ci95"][0], rel=1e-9)
              and close(contrasts[name]["kl_ratio_ci95"][1], ref["kl_ratio_ci95"][1], rel=1e-9))
        check("contrast_sign_p_" + name, close(contrasts[name]["sign_p"], ref["sign_p"], rel=1e-9))
        check("contrast_holm_" + name, close(contrasts[name]["holm_sign_p"], ref["holm_sign_p"], rel=1e-9))
        check("contrast_wlt_" + name,
              (contrasts[name]["wins"], contrasts[name]["losses"], contrasts[name]["ties"])
              == (ref["wins"], ref["losses"], ref["ties"]))
        check("contrast_nll_" + name, close(contrasts[name]["nll_delta_upper95"], ref["nll_delta_upper95"], rel=1e-9))

    # ---- gate recomputation and verdict reproduction ------------------------
    failures = []
    for name in CONTROLS:
        c = contrasts[name]
        gates = {
            "mean_kl": c["kl_ratio"] <= 0.95,
            "bootstrap_kl": c["kl_ratio_ci95"][1] < 1.0,
            "holm_sign": c["holm_sign_p"] <= 0.05,
            "nll": c["nll_delta_upper95"] <= 0.005,
        }
        for g, ok in gates.items():
            if not ok:
                failures.append(name + ":" + g)
        check("gates_match_" + name, gates == rec["contrasts"][name]["gates"], str(gates))

    fast = rec["calibration"]["fast_memory"]
    for block, row in fast.items():
        if row["flagged"]:
            failures.append("fast_memory_block_" + block)
        rd, ru, ratio = REPORT_FAST[block]
        check("fast_rms_" + block,
              close(row["rms_difference"], rd, rel=1e-12) and close(row["rms_u"], ru, rel=1e-12)
              and close(row["ratio"], ratio, rel=1e-12))
        check("fast_ratio_recompute_" + block, close(row["ratio"], row["rms_difference"] / row["rms_u"], rel=1e-12))

    timing = rec["timing"]
    med_mz1 = median(timing["samples_s"][CANDIDATE])
    med_markov = median(timing["samples_s"]["markov_h64_lut4"])
    overhead = med_mz1 / med_markov - 1.0
    check("timing_medians", close(med_mz1, timing["median_seconds"][CANDIDATE], rel=1e-12)
          and close(med_markov, timing["median_seconds"]["markov_h64_lut4"], rel=1e-12))
    check("timing_overhead", close(overhead, timing["overhead"], rel=1e-9), "%.12f" % overhead)
    if overhead > 0.20:
        failures.append("prefill_overhead")
    check("failures_match", sorted(failures) == sorted(rec["failures"]),
          str(sorted(failures)) + " vs " + str(sorted(rec["failures"])))
    check("verdict_reproduced", (rec["verdict"] == "STOP_KILL_GATE_TRIPPED") == (len(failures) > 0))

    energy_j = rec["energy_j_per_tok"] * rec["measured_tokens"]
    check("energy_counter", abs(energy_j - 402.591) < 0.01, "%.4f J" % energy_j)
    check("measured_tokens", rec["measured_tokens"] == 15360)

    # ---- calibration telemetry ----------------------------------------------
    cal = rec["calibration"]
    energy = cal["group_mean_energy"]
    check("group_energy_24", len(energy) == GROUPS)
    check("dropped_group_argmin", energy.index(min(energy)) == cal["dropped_group"] == 23)
    gains4 = cal["scalar_gains"]["scalar_gain_h64_lut4"]
    gains8 = cal["scalar_gains"]["single_slot_8bit_h64_gain"]
    check("gains_8bit_near_one", all(abs(g - 1.0) < 0.001 for g in gains8), str(gains8))
    check("ridge_lambda_min", all(l == 0.0001 for l in cal["ridge_cv"]["chosen_lambda"]))

    # ---- Mismatch A: rate-distortion crossover algebra ----------------------
    # Scalar quantization with b bits: D(b) = c * sigma^2 * 2^(-2b).
    # Single slot, B total bits:        D1 = c * sigma^2 * 2^(-2B).
    # Two slots, B/2 + B/2, predictive: D2 = c * (1 - rho^2) * sigma^2 * 2^(-B)
    # (state held at B/2-bit precision; the lag slot at best removes the
    # predictable fraction rho^2 of variance from what must be quantized).
    # D2 < D1  <=>  (1 - rho^2) < 2^(-B)  <=>  rho > rho*(B) = sqrt(1 - 2^(-B))
    #              <=>  B < b*(rho) = -log2(1 - rho^2).
    b_grid = [2, 3, 4, 6, 8, 16]
    rho_star = {str(b): math.sqrt(1.0 - 2.0 ** (-b)) for b in b_grid}
    exc = {arm: decomp[arm]["quant_excess_mean"] for arm in decomp}
    rho2_eff = 1.0 - exc[CANDIDATE] / exc["markov_h64_lut4"]
    rho_eff = math.sqrt(rho2_eff)
    b_star_measured = -math.log2(1.0 - rho2_eff)
    explosion_measured = exc[CANDIDATE] / exc["single_slot_8bit_h64_gain"]
    explosion_markov = exc["markov_h64_lut4"] / exc["single_slot_8bit_h64_gain"]
    crossover = {
        "model": "D(b) = c*sigma^2*2^(-2b); D2<D1 <=> (1-rho^2) < 2^(-B)",
        "rho_star_by_total_bits": rho_star,
        "b_star_formula": "b*(rho) = -log2(1 - rho^2); two-slot wins only if B < b*",
        "measured_rho2_effective": rho2_eff,
        "measured_rho_effective": rho_eff,
        "measured_b_star_bits": b_star_measured,
        "required_rho_at_B8": rho_star["8"],
        "required_innovation_collapse_at_B8": 2.0 ** 8,
        "measured_floor_explosion_mz1_vs_8bit": explosion_measured,
        "measured_floor_explosion_markov_vs_8bit": explosion_markov,
        "theory_floor_explosion_at_B8": 2.0 ** 8,
        "theory_with_measured_rho": (2.0 ** 8) * (1.0 - rho2_eff),
        "per_layer_rho_in_receipt": False,
        "per_layer_note": ("receipt instruments fast-memory transport ratios only for "
                           "blocks 21-23; per-block lag correlation rho_b is not recorded, "
                           "so the rho* crossing check runs at the global effective level"),
    }
    check("crossover_rho_star_B8", close(rho_star["8"], math.sqrt(255.0 / 256.0), rel=1e-15))
    check("crossover_measured_rho_below_threshold", rho_eff < rho_star["2"],
          "rho_eff=%.4f vs rho*(B=2)=%.4f" % (rho_eff, rho_star["2"]))

    # ---- Mismatch B: fast-bath telemetry ------------------------------------
    blocks = sorted(fast.keys(), key=int)
    ratios = [fast[b]["ratio"] for b in blocks]
    rms_u = [fast[b]["rms_u"] for b in blocks]
    rms_d = [fast[b]["rms_difference"] for b in blocks]
    slow_bath = {
        "instrumented_blocks": blocks,
        "instrumented_note": ("only blocks 21-23 (the compressed window) carry ratio telemetry; "
                              "blocks 0-20 and 24-27 ran uncompressed per the preregistration"),
        "ratios": ratios,
        "rms_u": rms_u,
        "rms_difference": rms_d,
        "monotonic_climb": all(ratios[i] < ratios[i + 1] for i in range(len(ratios) - 1)),
        "rms_u_growth_21_to_23": rms_u[-1] / rms_u[0],
        "rms_diff_growth_21_to_23": rms_d[-1] / rms_d[0],
        "preregistered_threshold": 0.20,
        "all_flagged": all(fast[b]["flagged"] for b in blocks),
        "min_excess_over_threshold": min(ratios) / 0.20,
    }
    check("slow_bath_monotonic", slow_bath["monotonic_climb"])
    check("slow_bath_all_fail", slow_bath["all_flagged"] and min(ratios) > 0.20)

    result = {
        "verdict_sha256": digest,
        "verdict": rec["verdict"],
        "failures_reproduced": sorted(failures),
        "n_checks": len(CHECKS),
        "n_checks_passed": sum(1 for c in CHECKS if c["pass"]),
        "per_arm_stats": stats,
        "byte_budgets": budgets,
        "distortion_decomposition": decomp,
        "contrasts_recomputed": contrasts,
        "timing": {"median_mz1": med_mz1, "median_markov": med_markov, "overhead": overhead},
        "energy_j_total": energy_j,
        "calibration": {
            "dropped_group": cal["dropped_group"],
            "min_group_energy": min(energy),
            "scalar_gains_lut4": gains4,
            "scalar_gains_8bit": gains8,
            "ridge_chosen_lambda": cal["ridge_cv"]["chosen_lambda"],
        },
        "crossover": crossover,
        "slow_bath": slow_bath,
    }
    print(json.dumps(result, sort_keys=True, indent=1))
    sys.exit(0)


main()
