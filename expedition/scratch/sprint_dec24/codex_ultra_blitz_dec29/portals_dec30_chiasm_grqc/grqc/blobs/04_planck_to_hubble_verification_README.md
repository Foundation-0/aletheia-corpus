[← Back to Paper IV](../README.md) · [Repository Overview](../../README.md)

# Paper IV — Reproducing All Verification Checks

Commands below are written to be run from this directory (`04_planck_to_hubble/verification/`).

---

## 1. Symbolic & Numerical Verification Suite (`659 / 659` Checks)

Runs [`planck_to_hubble_check.py`](planck_to_hubble_check.py) (3,232 lines across all 69 numbered displays of [`../planck_to_hubble_full.tex`](../planck_to_hubble_full.tex) in manuscript order, including 220-digit `mpmath` stretched-horizon roots, empirical dataset reanalyses, and mandatory negative-control mutants):

```bash
uv run --python 3.12 --with sympy --with scipy --with numpy --with mpmath python3 planck_to_hubble_check.py
```

---

## 2. Strict Backward-DAG & Equation-Order Audit

Enforces `--strict` 69-block manuscript-order equation alignment, acyclic `Derived from` DAGs, and `\label`/`\ref` integrity across all three Paper IV editions using [`../../common/verification/dag_check.py`](../../common/verification/dag_check.py):

```bash
python3 ../../common/verification/dag_check.py --strict ../planck_to_hubble_full.tex planck_to_hubble_check.py
python3 ../../common/verification/dag_check.py ../planck_to_hubble_medium.tex
python3 ../../common/verification/dag_check.py ../planck_to_hubble_short.tex
```

---

## 3. Lean 4 Build & Kernel Axiom Audit (`PlanckToHubble` + `DynamicalFields` + `PhysicsCommon`)

On a fresh clone, building `../../common/lean` first populates the single shared Mathlib4 cache (`common/lean/.lake/packages`) reused by all paper packages:

```bash
# Build shared common package, Paper III dependency, and Paper IV Lean 4 package
(cd ../../common/lean && lake build)
(cd ../../03_dynamical_fields/lean && lake build)
(cd ../lean && lake build)

# Verify zero sorry / admit / custom axiom declarations across Paper IV and its dependencies
! grep -rnE "\b(sorry|admit)\b|^\s*axiom\b" ../lean/PlanckToHubble ../../03_dynamical_fields/lean/DynamicalFields ../../common/lean/Common

# Inspect kernel axioms for flagship Paper IV theorems (strictly propext, Classical.choice, Quot.sound)
tmp="$(mktemp /tmp/sgm_p4_axioms_XXXXXX.lean)"
cat > "$tmp" <<'EOF'
import PlanckToHubble
#print axioms PlanckToHubble.four_way_gauss_bekenstein_unification
#print axioms PlanckToHubble.mveh_quadruple_cancellation_einstein
#print axioms PlanckToHubble.h1_saturation_ratio_epoch_scaling
#print axioms PlanckToHubble.weyl_is_it_invariance_and_breaking_discriminants
#print axioms PlanckToHubble.grav_backpressure_shell_test_central_and_hawking_budget
EOF
(cd ../lean && lake lean "$tmp")
rm -f "$tmp"
```

---

## 4. Building Paper IV PDFs from Source

Builds `planck_to_hubble_full.tex` (substitute `planck_to_hubble_medium` or `planck_to_hubble_short` for the other editions) using the self-contained bibliography [`../references-planck-to-hubble.bib`](../references-planck-to-hubble.bib):

```bash
mkdir -p /tmp/latex-build
(
  cd ..
  BIB="$PWD"
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build planck_to_hubble_full.tex
  (cd /tmp/latex-build && BIBINPUTS="$BIB:" bibtex planck_to_hubble_full)
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build planck_to_hubble_full.tex
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build planck_to_hubble_full.tex
)
```
