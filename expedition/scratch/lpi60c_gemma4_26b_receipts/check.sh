#!/usr/bin/env bash
# Offline verification gate for the Gemma-4-26B-A4B-it MoE study.
# Enforces 3x isolated Python parity (-I -B, -I -O -B, -I -B -W error),
# SHA256SUMS integrity, exact-Q USWS checks, zero-drift checks, zero bare
# asserts, 100% AST+tamper mutant kill rate, and zero __pycache__ residue.

set -euo pipefail

export CUDA_VISIBLE_DEVICES=""
export PYTHONDONTWRITEBYTECODE=1

STUDY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PREREG="${STUDY_DIR}/PREREG_LPI60C_GEMMA4_26B_A4B_DEC13.json"
RECEIPTS="${STUDY_DIR}/receipts"
VERIFIER="${STUDY_DIR}/python/verify_lpi60c_receipts.py"
MUTANTS="${STUDY_DIR}/python/test_mutants.py"

echo "=== [1/5] SHA256SUMS cryptographic check ==="
(cd "${RECEIPTS}" && sha256sum -c SHA256SUMS)

echo "=== [2/5] Compile-check all study Python files (-I -B -W error) ==="
python3 -I -B -W error - "${STUDY_DIR}" <<'PY'
import ast, pathlib, sys
root = pathlib.Path(sys.argv[1])
py_files = sorted(root.rglob("*.py"))
if not py_files:
    raise RuntimeError("No Python files found")
for pf in py_files:
    src = pf.read_text(encoding="utf-8")
    compile(src, str(pf), "exec")
    tree = ast.parse(src, filename=str(pf))
    asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    if asserts:
        raise RuntimeError(f"Bare assert(s) in {pf}: {asserts}")
print(f"AST & compile(-W error) OK across {len(py_files)} Python files (0 bare asserts).")
PY

echo "=== [3/5] 3x isolated verifier parity (-I -B / -I -O -B / -I -B -W error) ==="
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "${TMP_DIR}"' EXIT

python3 -I -B "${VERIFIER}" --receipts-dir "${RECEIPTS}" --prereg "${PREREG}" --check-ast-dir "${STUDY_DIR}" > "${TMP_DIR}/v1.json"
python3 -I -O -B "${VERIFIER}" --receipts-dir "${RECEIPTS}" --prereg "${PREREG}" --check-ast-dir "${STUDY_DIR}" > "${TMP_DIR}/v2.json"
python3 -I -B -W error "${VERIFIER}" --receipts-dir "${RECEIPTS}" --prereg "${PREREG}" --check-ast-dir "${STUDY_DIR}" > "${TMP_DIR}/v3.json"

cmp -s "${TMP_DIR}/v1.json" "${TMP_DIR}/v2.json"
cmp -s "${TMP_DIR}/v1.json" "${TMP_DIR}/v3.json"
cat "${TMP_DIR}/v1.json"

echo "=== [4/5] 3x isolated 100% AST + receipt-tamper mutant suite ==="
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  echo "--- Mutants (python3 ${flags}) ---"
  python3 ${flags} "${MUTANTS}" --receipts-dir "${RECEIPTS}" --prereg "${PREREG}" > "${TMP_DIR}/mut.json"
done
cat "${TMP_DIR}/mut.json"

echo "=== [5/5] Zero bytecode / __pycache__ residue check ==="
if find "${STUDY_DIR}" -name "__pycache__" -o -name "*.pyc" | grep -q .; then
  echo "ERROR: __pycache__ or .pyc residue found under ${STUDY_DIR}"
  exit 1
fi

echo "ALL CHECKS PASSED."
