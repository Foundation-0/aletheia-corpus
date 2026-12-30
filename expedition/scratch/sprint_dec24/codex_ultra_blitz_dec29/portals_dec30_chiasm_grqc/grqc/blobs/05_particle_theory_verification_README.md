[← Back to Paper V](../README.md) · [Repository Overview](../../README.md)

# Paper V — Reproducing All Verification Checks

Commands below are written to be run from this directory (`05_particle_theory/verification/`).

---

## 1. Symbolic & Numerical Verification Suite (`611 / 611` Checks)

Runs [`particle_theory_check.py`](particle_theory_check.py) (6,767 lines across 70 equation blocks covering [`../particle_theory_full.tex`](../particle_theory_full.tex) in manuscript order, including CODATA 2022 / PDG 2024 / Storz Bell / NV Sorkin dataset audits and mandatory negative-control mutants):

```bash
uv run --python 3.12 --with sympy --with scipy --with numpy python3 particle_theory_check.py
```

---

## 2. Backward-DAG & Equation-Order Audit

Checks 70-block manuscript-order equation alignment, acyclic `Derived from` DAGs, and `\label`/`\ref` integrity across all three Paper V editions using [`../../common/verification/dag_check.py`](../../common/verification/dag_check.py):

```bash
python3 ../../common/verification/dag_check.py ../particle_theory_full.tex particle_theory_check.py
python3 ../../common/verification/dag_check.py ../particle_theory_medium.tex
python3 ../../common/verification/dag_check.py ../particle_theory_short.tex
```

---

## 3. Lean 4 Build & Kernel Axiom Audit (`ParticleTheory` + `DynamicalFields` + `PhysicsCommon`)

On a fresh clone, building `../../common/lean` first populates the single shared Mathlib4 cache (`common/lean/.lake/packages`) reused by all paper packages:

```bash
# Build shared common package, Paper III dependency, and Paper V Lean 4 package
(cd ../../common/lean && lake build)
(cd ../../03_dynamical_fields/lean && lake build)
(cd ../lean && lake build)

# Verify zero sorry / admit / custom axiom declarations across Paper V and its dependencies
! grep -rnE "\b(sorry|admit)\b|^\s*axiom\b" ../lean/ParticleTheory ../../03_dynamical_fields/lean/DynamicalFields ../../common/lean/Common

# Inspect kernel axioms for flagship Paper V theorems (strictly propext, Classical.choice, Quot.sound)
tmp="$(mktemp /tmp/sgm_p5_axioms_XXXXXX.lean)"
cat > "$tmp" <<'EOF'
import ParticleTheory
#print axioms ParticleTheory.cl6_one_generation_16d_module
#print axioms ParticleTheory.stochastic_j3o_born_martingale_instrument
#print axioms ParticleTheory.koide_f4_deg_lt_6_slice_obstruction_and_cone_equiv
EOF
(cd ../lean && lake lean "$tmp")
rm -f "$tmp"
```

---

## 4. Building Paper V PDFs from Source

Builds `particle_theory_full.tex` (substitute `particle_theory_medium` or `particle_theory_short` for the other editions) using the self-contained bibliography [`../references-particle-theory.bib`](../references-particle-theory.bib):

```bash
mkdir -p /tmp/latex-build
(
  cd ..
  BIB="$PWD"
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build particle_theory_full.tex
  (cd /tmp/latex-build && BIBINPUTS="$BIB:" bibtex particle_theory_full)
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build particle_theory_full.tex
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build particle_theory_full.tex
)
```
