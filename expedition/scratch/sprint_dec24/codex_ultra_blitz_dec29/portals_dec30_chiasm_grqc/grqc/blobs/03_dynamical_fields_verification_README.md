[← Back to Paper III](../README.md) · [Repository Overview](../../README.md)

# Paper III — Reproducing All Verification Checks

Commands below are written to be run from this directory (`03_dynamical_fields/verification/`).

---

## 1. Symbolic & Numerical Verification Suite (`751 / 751` Checks)

Runs [`dynamical_fields_check.py`](dynamical_fields_check.py) (5,248 lines across all 118 numbered equation blocks of [`../dynamical_fields_full.tex`](../dynamical_fields_full.tex) in manuscript order, including mandatory negative-control mutants):

```bash
uv run --python 3.12 --with sympy --with scipy --with numpy python3 dynamical_fields_check.py
```

---

## 2. Strict Backward-DAG & Equation-Order Audit

Enforces `--strict` 118-block manuscript-order equation alignment, acyclic `Derived from` DAGs, and `\label`/`\ref` integrity across all three Paper III editions using [`../../common/verification/dag_check.py`](../../common/verification/dag_check.py):

```bash
python3 ../../common/verification/dag_check.py --strict ../dynamical_fields_full.tex dynamical_fields_check.py
python3 ../../common/verification/dag_check.py ../dynamical_fields_medium.tex
python3 ../../common/verification/dag_check.py ../dynamical_fields_short.tex
```

---

## 3. Lean 4 Build & Kernel Axiom Audit (`DynamicalFields` + `PhysicsCommon`)

On a fresh clone, building `../../common/lean` first populates the single shared Mathlib4 cache (`common/lean/.lake/packages`) reused by all paper packages:

```bash
# Build shared common package (first-time Mathlib cache) and Paper III Lean 4 package
(cd ../../common/lean && lake build)
(cd ../lean && lake build)

# Verify zero sorry / admit / custom axiom declarations across Paper III and PhysicsCommon
! grep -rnE "\b(sorry|admit)\b|^\s*axiom\b" ../lean/DynamicalFields ../../common/lean/Common

# Inspect kernel axioms for flagship Paper III theorems (strictly propext, Classical.choice, Quot.sound)
tmp="$(mktemp /tmp/sgm_p3_axioms_XXXXXX.lean)"
cat > "$tmp" <<'EOF'
import DynamicalFields
#print axioms DynamicalFields.bandwidth_balance_uniquely_fixes_einstein_tensor
#print axioms DynamicalFields.spatial_curvature_and_tt_double_counting_exclusion
#print axioms DynamicalFields.unwarped_planck_substrate_and_kugelblitz_floor
#print axioms DynamicalFields.radiative_trichotomy_branch0_and_branch1
EOF
(cd ../lean && lake lean "$tmp")
rm -f "$tmp"
```

---

## 4. Building Paper III PDFs from Source

Builds `dynamical_fields_full.tex` (substitute `dynamical_fields_medium` or `dynamical_fields_short` for the other editions) using the self-contained bibliography [`../references-dynamical-fields.bib`](../references-dynamical-fields.bib):

```bash
mkdir -p /tmp/latex-build
(
  cd ..
  BIB="$PWD"
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build dynamical_fields_full.tex
  (cd /tmp/latex-build && BIBINPUTS="$BIB:" bibtex dynamical_fields_full)
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build dynamical_fields_full.tex
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build dynamical_fields_full.tex
)
```
