"""Deterministic fail-closed mutation harness for EXACT_PORTAL_OPERATORS.py."""

import ast
import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "EXACT_PORTAL_OPERATORS.py"

MUTATIONS = (
    ("polar_old_block_swapped",
     "return old_block, added_block",
     "return added_block, old_block"),
    ("polar_constant_column_removed",
     "up = tuple(row + (Q(1),) for row in u)",
     "up = tuple(row + (Q(0),) for row in u)"),
    ("polar_row_not_isometric",
     "return (Q(3, 5), Q(4, 5))",
     "return (Q(3, 5), Q(5, 5))"),
    ("outgoing_eps_removed",
     "expected = tuple(tuple(eps * outgoing[j] for j in range(len(outgoing)))",
     "expected = tuple(tuple(outgoing[j] for j in range(len(outgoing)))"),
    ("dilution_ratio_inverted",
     "ratio = Q(old_count, new_count)",
     "ratio = Q(new_count, old_count)"),
    ("compensation_multiplied",
     "corrected = (a / ratio, b / ratio, theta)",
     "corrected = (a * ratio, b * ratio, theta)"),
    ("rms_root_multiplied",
     "b_rms = b / root",
     "b_rms = b * root"),
    ("ridge_denominator_doubled",
     "return eigenvalue / (eigenvalue + wd_q)",
     "return eigenvalue / (eigenvalue + Q(2) * wd_q)"),
    ("unscaled_failure_sign",
     "expected = eigenvalue * wd_q * Q(w - 1) / ((w * eigenvalue + wd_q) * (eigenvalue + wd_q))",
     "expected = eigenvalue * wd_q * Q(1 - w) / ((w * eigenvalue + wd_q) * (eigenvalue + wd_q))"),
    ("snr_noise_inverted",
     "noise2 = Q(dimension) * sigma2 / Q(pairs)",
     "noise2 = Q(pairs) * sigma2 / Q(dimension)"),
    ("drift_cancellation_removed",
     "drift0 = gated_drift(drift_vectors, (Q(1), Q(1)))",
     "drift0 = gated_drift(drift_vectors, (Q(1), Q(0)))"),
    ("snr_separation_inverted",
     "require(snrk / snr0 == Q(17, 16), \"drift SNR separation ratio\")",
     "require(snrk / snr0 == Q(16, 17), \"drift SNR separation ratio\")"),
    ("chiasm_survival_removed",
     "correct = tuple(pi[y] * joint_likelihood[y] for y in range(3))",
     "correct = tuple(pi[y] * conditional[y] for y in range(3))"),
    ("double_charge_conditional",
     "double = tuple(survivor_prior[y] * joint_likelihood[y] for y in range(3))",
     "double = tuple(survivor_prior[y] * conditional[y] for y in range(3))"),
    ("c3_mean_denominator",
     "for mapping, row in zip(maps, rows, strict=True):\n        mean = sum(row, Q(0)) / Q(3)",
     "for mapping, row in zip(maps, rows, strict=True):\n        mean = sum(row, Q(0)) / Q(2)"),
    ("k4_sign_reversed",
     "sign = -1 if order ^ label else 1",
     "sign = 1 if order ^ label else -1"),
    ("margin_boundary_nonstrict",
     "if margin > tau:",
     "if margin >= tau:"),
    ("arxiv_exponent_max",
     "return min(Q(d - 1, 3), (Q(1) + beta) / beta)",
     "return max(Q(d - 1, 3), (Q(1) + beta) / beta)"),
    ("arxiv_normalization_multiplied",
     "normalized_eps = eps / (root_l * root_delta)",
     "normalized_eps = eps * (root_l * root_delta)"),
    ("octonion_coefficient_sign",
     "x[0] * y[1] + x[1] * y[0] + x[2] * y[3] - x[3] * y[2]",
     "x[0] * y[1] + x[1] * y[0] + x[2] * y[3] + x[3] * y[2]"),
    ("j3_diagonal_wrong_octant",
     "d1 = x[0] * y[0] + odot(x[5], y[5]) + odot(x[4], y[4])",
     "d1 = x[0] * y[0] + odot(x[5], y[5]) + odot(x[3], y[4])"),
    ("jqop_commutator_reversed",
     "return jip(c, jsub(left, right))",
     "return jip(c, jsub(right, left))"),
    ("glennie_mixing_coefficient",
     "expected = Q(1408, 15625) * s ** 2",
     "expected = Q(1408, 15626) * s ** 2"),
    ("family_sos_sign",
     "residual_a == (3 * x - 2) ** 2 * (3 * x + 1) / Q(27) >= 0",
     "residual_a == (3 * x + 2) ** 2 * (3 * x + 1) / Q(27) >= 0"),
    ("family_bound_reversed",
     "require(value ** 2 <= Q(4, 27) ** 2, \"family 4/27 obstruction\")",
     "require(value ** 2 >= Q(4, 27) ** 2, \"family 4/27 obstruction\")"),
    ("attainment_cross_square",
     "cross_sq = Q(1, 3)",
     "cross_sq = Q(1, 4)"),
    ("registry_check_removed",
     "    \"D_arxiv_normalization\",\n",
     ""),
    ("float_literal_injected",
     "eps in (Q(1, 1000), Q(-2, 7), Q(0))",
     "eps in (0.001, Q(-2, 7), Q(0))"),
    ("bare_assert_injected",
     "def require(condition, message):\n    if not condition:",
     "def require(condition, message):\n    assert condition\n    if not condition:"),
    ("result_digest_changed",
     "EXPECTED_RESULT_SHA256 = \"ee16abb2cac98866b36359eb1e778279fcdcbeeeca471679b6e692e07466e832\"",
     "EXPECTED_RESULT_SHA256 = \"0000000000000000000000000000000000000000000000000000000000000000\""),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run_script(path):
    return subprocess.run(
        [sys.executable, "-I", "-B", str(path)],
        cwd=ROOT,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        encoding="utf-8",
        timeout=120,
        check=False,
    )


def check_hygiene(paths):
    for path in paths:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        require(not any(isinstance(node, ast.Assert) for node in ast.walk(tree)),
                "bare assert in " + path.name)
        require(not any(isinstance(node, ast.Constant) and type(node.value) is float
                        for node in ast.walk(tree)), "float literal in " + path.name)


def main():
    check_hygiene((SOURCE, Path(__file__)))
    source = SOURCE.read_text(encoding="utf-8")
    baseline = run_script(SOURCE)
    require(baseline.returncode == 0, "baseline failed: " + baseline.stderr)
    killed = []
    survivors = []
    with tempfile.TemporaryDirectory(prefix=".mutation_", dir=ROOT) as temporary:
        mutant_path = Path(temporary) / SOURCE.name
        for name, old, new in MUTATIONS:
            count = source.count(old)
            require(count == 1, "mutation anchor count " + name + "=" + str(count))
            mutated = source.replace(old, new, 1)
            require(mutated != source, "empty mutation " + name)
            mutant_path.write_text(mutated, encoding="utf-8")
            completed = run_script(mutant_path)
            if completed.returncode == 0:
                survivors.append(name)
                print("SURVIVOR " + name)
            else:
                killed.append(name)
                print("KILL " + name + " rc=" + str(completed.returncode))
    require(not survivors, "mutation survivors: " + ",".join(survivors))
    require(len(killed) == len(MUTATIONS), "mutation count mismatch")
    names_digest = hashlib.sha256("\n".join(name for name, _, _ in MUTATIONS).encode("utf-8")).hexdigest()
    print("PASS MUTATIONS total=" + str(len(MUTATIONS)) + " killed=" + str(len(killed))
          + " survivors=0 names_sha256=" + names_digest)


if __name__ == "__main__":
    main()
