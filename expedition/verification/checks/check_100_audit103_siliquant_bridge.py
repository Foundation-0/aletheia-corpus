"""Independent zero-shared-code pure-Q verifier for Track S6 (AUDIT-103R):
Moissanite-Labs/siliquant Force-Multiplier Audit & Exact Operator Bridges.

Independently verifies:
1. File SHA-256 digests and live == disk == standalone 3-mode parity.
2. Live Moissanite-Labs/siliquant git refs (main, PR #12, Draft PRs #24/#26/#27)
   and PR #12 shape/design.out SmolLM2 rows strictly read-only via git show.
3. Pillar 1: 900-vector randomized fuzz + corner tests of branchless_e8_decode_int
   against an independent brute-force E8 oracle; siliquant#16 Code.centre 25/64 & 1575/64.
4. Pillar 2: Part-E TPU v5e roofline arithmetic (819 GB/s, measured_kernel_tok_s_present=False).
5. Pillar 3: Homeostatic multiplicative invariance vs additive shift 5/36; independent
   bipartite Kirchhoff R_eff (3/5 vs 61/327 vs 73/336) vs MST blindness.
6. Pillar 4: al-Biruni 21/1 cancellation & al-Kashi 1/128 vs 6561/128 contraction.
7. Adversarial red-team suite verifying ALL 4/4 #659 defects (SQ103-BYPASS-01..03,
   SQ103-BUG-04) + fresh edge cases are closed.

Pure Python 3 stdlib only. Zero floats. Zero bare asserts. Strictly read-only.
"""

import copy
from fractions import Fraction
import hashlib
import itertools
import json
import os
import pathlib
import random
import subprocess
import sys

S6 = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/stream/track-s6-siliquant")
SQ_REPO = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliquant")

EXPECTED_FILE_SHAS = {
    "siliquant_bridge_oracle.py": "48ee9c227d103d33d22681532efea7d28dc85543d5da03e4ba0097acbb4b2454",
    "siliquant_bridge_audit.py": "8fe16434a1ac9c5aa229217d70e1462d3658b59c59959ac06517a7ef24f45b4d",
    "test_siliquant_bridge_r5.py": "ab8cddba835796d0868be821f384c5592274b8ecc8f0845c0f39720c41561195",
    "siliquant_bridge_certificate.json": "28b27e6ac33c15d6a349e9973e4512b90ef4afcd29f583657303d803bbbb24b4",
    "SILIQUANT_BRIDGE_REPORT.md": "f2bc2701c4ef8bdefedc183f086d8449ac652afe38e814956aa7654e1f6283f3",
}
EXPECTED_STANDALONE_SHA = "7417e4bcd73fc84a74cb118df98cc4ae6fbb487854f55761960daa9e5bb1b5f3"

EXPECTED_REFS = {
    "origin/main": "67b29a4e18cd5d93e1f3701a34030f2e089e7312",
    "origin/bayan/charming-gates-jlas14": "20d13d5fa9c5fb2333b8faa0360a90caa1e0a43f",
    "origin/expedition/leech-l1-hadamard-symbiosis": "d4c54e43bc9f24fd76d57a7467b0c726dd0acd1f",
    "origin/feat/magnitude-autotune-quant-bridge": "7eb484d7d5274482f4d4a73d4012277438bf3c36",
    "origin/feat/round8-inkling-loom-speculative-tomography": "8cf8d2447ab639b065c71c8edab898c66c0dfbeb",
}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_out(repo: pathlib.Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def indep_e8_min_sq(vec: list[int], shift: int) -> int:
    half = 1 << (shift - 1)
    best = None
    for off in (0, half):
        opts = [((v - off) >> shift, ((v - off) >> shift) + 1) for v in vec]
        for tup in itertools.product(*opts):
            if (sum(tup) & 1) != 0:
                continue
            d = sum((vec[i] - ((tup[i] << shift) + off)) ** 2 for i in range(8))
            if best is None or d < best:
                best = d
    return best if best is not None else -1


def dec6(f: Fraction) -> str:
    q, r = divmod(f.numerator * 1_000_000, f.denominator)
    if r * 2 >= f.denominator:
        q += 1
    w, fr = divmod(q, 1_000_000)
    return f"{w}.{fr:06d}"


def indep_bip_reff(mat: list[list[int]], ru: int, cv: int) -> Fraction:
    a, b = len(mat), len(mat[0])
    n = a + b
    lap = [[Fraction(0)] * n for _ in range(n)]
    for i in range(a):
        for j in range(b):
            w = Fraction(mat[i][j])
            if w > 0:
                u, v = i, a + j
                lap[u][u] += w
                lap[v][v] += w
                lap[u][v] -= w
                lap[v][u] -= w
    ground = a + cv
    free = [i for i in range(n) if i != ground]
    m = len(free)
    aug = [[lap[r][c] for c in free] + [Fraction(1) if r == ru else Fraction(0)] for r in free]
    for col in range(m):
        piv = next(r for r in range(col, m) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c in range(col, m + 1):
            aug[col][c] /= pv
        for r in range(m):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(col, m + 1):
                    aug[r][c] -= fac * aug[col][c]
    return aug[free.index(ru)][m]


def main() -> int:
    checks: dict[str, bool] = {}

    # 1. File SHAs & isolated standalone replay
    checks["all_5_file_shas_match"] = all(
        sha256_file(S6 / name) == exp for name, exp in EXPECTED_FILE_SHAS.items()
    )
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    p_std = subprocess.run(
        [sys.executable, "-I", "-B", "-W", "error", str(S6 / "siliquant_bridge_audit.py"), "--standalone"],
        cwd="/tmp",
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    checks["isolated_standalone_matches"] = (
        p_std.returncode == 0
        and hashlib.sha256(p_std.stdout.encode("utf-8")).hexdigest() == EXPECTED_STANDALONE_SHA
    )

    # 2. Live siliquant git refs & PR #12 shape/design.out SmolLM2 rows read-only
    checks["live_siliquant_refs_match"] = all(
        git_out(SQ_REPO, "rev-parse", "--verify", ref) == sha for ref, sha in EXPECTED_REFS.items()
    )
    design_out = git_out(SQ_REPO, "show", "20d13d5fa9c5fb2333b8faa0360a90caa1e0a43f:shape/design.out")
    design_rows = {
        ln.split("|")[0].strip(): ln.split("|")[4].strip()
        for ln in design_out.splitlines()
        if "|" in ln and len(ln.split("|")) >= 5
    }
    checks["live_pr12_design_out_smollm2_rows"] = (
        "0.0609" in design_rows.get("EBG128:b560s16", "")
        and "0.0560" in design_rows.get("ZBG128:b560s16", "")
        and "0.1183" in design_rows.get("EBG128:b504s8", "")
    )
    checks["siliquant_repo_clean"] = git_out(SQ_REPO, "status", "--porcelain") == ""

    cert = json.loads((S6 / "siliquant_bridge_certificate.json").read_text(encoding="utf-8"))

    # 3. Pillar 1-4 independent pure-Q math
    d_c = Fraction(4 * (5 - 8) ** 2 + 4 * (4 - 8) ** 2, 256)
    p1 = cert["pillar1_branchless_e8_and_zero_codeword"]
    checks["p1_centre_shift_exact"] = (
        d_c == Fraction(25, 64)
        and 63 * d_c == Fraction(1575, 64)
        and p1["centre_zero_block_sq_err_exact"] == "25/64"
        and p1["shifted_63_zero_blocks_sq_err_exact"] == "1575/64"
    )

    bw = Fraction(819_000_000_000)
    p2 = cert["pillar2_tpu_v5e_roofline_part_e"]
    checks["p2_roofline_exact_and_part_e_scoped"] = (
        p2["measured_kernel_tok_s_present"] is False
        and 1 - Fraction(9, 2) / 16 == Fraction(23, 32)
        and p2["format_ratios"]["ZBG128_b560s16"]["hbm_io_reduction_vs_fp16_exact"] == "23/32"
        and 1 - Fraction(447, 100) / 16 == Fraction(1153, 1600)
        and p2["format_ratios"]["E8_Had"]["hbm_io_reduction_vs_fp16_exact"] == "1153/1600"
        and dec6(bw / (Fraction(4_000_000_000) * Fraction(9, 2) / 8)) == "364.000000" == p2["per_model_ceilings"]["Gemma-4-E4B"]["ZBG128_b560s16"]["decode_tok_s_ceiling_dec6"]
        and dec6(bw / (Fraction(1_543_714_304) * Fraction(447, 100) / 8)) == "949.509769" == p2["per_model_ceilings"]["Qwen2.5-1.5B"]["E8_Had"]["decode_tok_s_ceiling_dec6"]
    )

    w_base = [Fraction(4), Fraction(2), Fraction(-1), Fraction(1, 2)]
    r_base = [w / w_base[0] for w in w_base[1:]]
    r_shift = [(w + Fraction(1, 2)) / (w_base[0] + Fraction(1, 2)) for w in w_base[1:]]
    p3 = cert["pillar3_nature_to_siliquant_bridges"]
    checks["p3_homeo_and_bipartite_reff_exact"] = (
        max(abs(a - b) for a, b in zip(r_base, r_shift)) == Fraction(5, 36)
        and p3["additive_shift_ratio_max_err_exact"] == "5/36"
        and indep_bip_reff([[5, 5, 0], [0, 5, 5], [0, 0, 5]], 0, 2) == Fraction(3, 5)
        and p3["reff_tree_exact"] == "3/5"
        and indep_bip_reff([[5, 5, 2], [2, 5, 5], [2, 2, 5]], 0, 2) == Fraction(61, 327)
        and p3["reff_redundant_exact"] == "61/327"
        and indep_bip_reff([[5, 5, 2], [2, 0, 5], [2, 2, 5]], 0, 2) == Fraction(73, 336)
        and p3["reff_redundant_after_cut_exact"] == "73/336"
    )

    p4 = cert["pillar4_bayt_al_hikma_quant_bounds"]
    checks["p4_biruni_kashi_exact"] = (
        p4["amplification_ratio_exact"] == "21/1"
        and p4["rel_err_cancelling_exact"] == "3/4"
        and p4["rel_err_aligned_exact"] == "1/28"
        and Fraction(2) * Fraction(1, 2) ** 8 == Fraction(1, 128)
        and p4["kashi_contracted_err_exact"] == "1/128"
        and Fraction(2) * Fraction(3, 2) ** 8 == Fraction(6561, 128)
        and p4["kashi_divergent_err_exact"] == "6561/128"
    )

    # 4. Fuzz & red-team probes on AUDIT-103R (closing ALL 4/4 #659 defects + extras)
    sys.path.insert(0, str(S6))
    import siliquant_bridge_audit as sba
    import siliquant_bridge_oracle as sbo

    fuzz_ok = True
    for shift in (2, 4, 8):
        unit = 1 << shift
        rng = random.Random(20261122 + shift)
        for _ in range(300):
            vec = [rng.randint(-4 * unit, 4 * unit) for _ in range(8)]
            y, db = sbo.branchless_e8_decode_int(vec, shift)
            if db != indep_e8_min_sq(vec, shift) or not sbo.is_valid_e8_point_scaled(y, shift):
                fuzz_ok = False
                break
        if not fuzz_ok:
            break
    checks["rt_e8_fuzz_900_exact"] = fuzz_ok

    bypasses_found = 0

    # SQ103-BYPASS-01: extreme +/- (1<<24) boundaries decode cleanly & match brute force
    b1_ok = True
    for shift in (4, 16):
        for vec in (
            [-(1 << 24), 0, 0, 0, 0, 0, 0, 0],
            [+(1 << 24), 0, 0, 0, 0, 0, 0, 0],
            [-(1 << 24)] + [1 << (shift - 1)] * 7,
        ):
            y, db = sbo.branchless_e8_decode_int(vec, shift)
            if db != indep_e8_min_sq(vec, shift) or not sbo.is_valid_e8_point_scaled(y, shift):
                b1_ok = False
    checks["rt01_bypass01_extreme_limit_boundaries"] = b1_ok
    if not b1_ok:
        bypasses_found += 1

    # SQ103-BYPASS-02: null "0"*40, "f"*40, and any duplicate branch SHAs rejected
    b2_cases = [
        ("null_0", lambda d: d.update(main_commit="0" * 40)),
        ("uniform_f", lambda d: d.update(pr12_head_commit="f" * 40)),
        ("dup_two", lambda d: d.update(draft_pr24_head=d["main_commit"])),
        ("all_dup", lambda d: d.update({k: "a" * 39 + "b" for k in ("main_commit", "pr12_head_commit", "draft_pr24_head", "draft_pr26_head", "draft_pr27_head")})),
    ]
    for label, mut in b2_cases:
        d = copy.deepcopy(sba.STANDALONE_REPO_DIAG_FIXTURE)
        mut(d)
        blocked = False
        try:
            sbo.audit_siliquant_repo_diagnostics_exact(d)
        except sbo.SiliquantBridgeError:
            blocked = True
        checks[f"rt02_bypass02_{label}"] = blocked
        if not blocked:
            bypasses_found += 1

    # SQ103-BYPASS-03: row-bound pipe-table SmolLM2 check rejects swapped/malformed rows
    swapped_table = (
        "EBG128:b560s16 | 4.5 | -25 | 0.02 | 0.04, 0.1183\n"
        "ZBG128:b560s16 | 4.5 | -24 | 0.02 | 0.05, 0.0609\n"
        "EBG128:b504s8  | 4.0 | -22 | 0.03 | 0.08, 0.0560\n"
    )
    short_cols = (
        "EBG128:b560s16 | 0.0609\n"
        "ZBG128:b560s16 | 0.0560\n"
        "EBG128:b504s8  | 0.1183\n"
    )
    b3_ok = (
        not sba._design_out_has_smollm2_fix(swapped_table)
        and not sba._design_out_has_smollm2_fix(short_cols)
        and sba._design_out_has_smollm2_fix(design_out)
    )
    checks["rt03_bypass03_row_bound_design_out"] = b3_ok
    if not b3_ok:
        bypasses_found += 1

    # SQ103-BUG-04: bipartite_mst_weights_exact excludes 0-weight absent edges
    mst_cut = sbo.bipartite_mst_weights_exact([[5, 5, 0], [0, 0, 5], [0, 0, 5]])
    mst_zero = sbo.bipartite_mst_weights_exact([[0, 0], [0, 0]])
    b4_ok = (mst_cut == [Fraction(5, 1)] * 4) and (mst_zero == [])
    checks["rt04_bug04_mst_excludes_zero_edges"] = b4_ok
    if not b4_ok:
        bypasses_found += 1

    # Extra: Pillar-5 re-derivation blocks forged passed=True
    forged_diag = copy.deepcopy(cert["live_siliquant_repo_diagnostics"])
    forged_diag["pr12_shape_tests_passed"] = False
    p5_blocked = False
    try:
        sbo.certify_siliquant_bridge_audit_exact(
            mode="standalone_fixture_replay",
            live_repo_recounted=False,
            operator_labels=sba.OPERATOR_LABELS,
            repo_diag_result=forged_diag,
            pillar1_result=copy.deepcopy(cert["pillar1_branchless_e8_and_zero_codeword"]),
            pillar2_result=copy.deepcopy(cert["pillar2_tpu_v5e_roofline_part_e"]),
            pillar3_result=copy.deepcopy(cert["pillar3_nature_to_siliquant_bridges"]),
            pillar4_result=copy.deepcopy(cert["pillar4_bayt_al_hikma_quant_bounds"]),
            five_axis_checks=copy.deepcopy(cert["five_axis_audit_checks"]),
        )
    except sbo.SiliquantBridgeError:
        p5_blocked = True
    checks["rt05_p5_rederivation_blocks_forgery"] = p5_blocked
    if not p5_blocked:
        bypasses_found += 1

    checks["pycache_zero_s6_and_siliquant"] = (
        not any(S6.rglob("__pycache__")) and not any(SQ_REPO.rglob("__pycache__"))
    )

    overall = all(checks.values()) and bypasses_found == 0
    out = {
        "check_id": "check_100_audit103_siliquant_bridge",
        "audit_id": "AUDIT-103R",
        "bypasses_found": bypasses_found,
        "checks": checks,
        "passed_count": sum(1 for v in checks.values() if v),
        "total_checks": len(checks),
        "overall_clean": overall,
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n")
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
