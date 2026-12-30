[← Back to Paper VI](../README.md) · [Repository Overview](../../README.md)

# Paper VI — Reproducing All Verification Checks

Commands below are written to be run from this directory (`06_octonionic_reality/verification/`).

---

## 1. Symbolic & Numerical Verification Suite (`764 / 764` Checks)

Runs [`octonionic_reality_check.py`](octonionic_reality_check.py) (pure Python standard library, zero external dependencies; 6,450 lines across 110 strictly ordered blocks — 88 exact numbered `eq:*` blocks and 22 `chk:*` blocks — covering [`../octonionic_reality_full.tex`](../octonionic_reality_full.tex) in manuscript order, including exact 3D/7D cross-product metric/orientation/frame-locking checks, MIMO-LTI $`\mathbb{C}\otimes_{\mathbb{R}}\mathbb{H}\cong M_2(\mathbb{C})`$ & intrinsic $`\mathbb{H}_0`$ Fourier convolution vs. $`\mathbb{O}`$ obstruction checks, Plancherel/$`\mathrm{DFT}_N`$ Born uniqueness checks, four-channel $`3+1`$D hypercomputation impossibility checks, exact 27D `Fraction` $`J_3(\mathbb{O})`$ Glennie, Cayley–Dickson $`\mathbb{Z}_2`$ decoupling, generic/swap-symmetric $`H_3(\mathbb{R})`$ dephasing, and $`216\times`$ TV / $`\ell_2`$ QP systematic evaluations, Storz et al. raw-count Clopper–Pearson reanalysis, exact integer Taylor Lieb–Robinson bounds, exact $`\mathbb{Q}[x,y,z]`$ quantum Pauli LRL 3-body commutator $`[\hat{\mathbf{A}}_{12}, \hat{V}_3]`$, squeezed Ehrenfest factor-of-2 cap & exact rational $`1\;\mathrm{AU}`$/Hubble mass-ratio ceilings, Section 9 draw vs. free-will mutual information, exhaustive self-map pigeonhole, bounded behavioral lookup table, finite-state periodicity/$`2^m\le N`$ cap & closed-sector vs. Born-marginal-preserving open 7D witness, and mandatory negative-control mutants):

```bash
python3 -IBS octonionic_reality_check.py
```

---

## 2. Backward-DAG & Equation-Order Audit

Checks 110-block manuscript-order alignment, acyclic `Derived from` DAGs, and `\label`/`\ref` integrity across all three Paper VI editions using [`../../common/verification/dag_check.py`](../../common/verification/dag_check.py):

```bash
python3 ../../common/verification/dag_check.py --strict ../octonionic_reality_full.tex octonionic_reality_check.py
python3 ../../common/verification/dag_check.py ../octonionic_reality_medium.tex
python3 ../../common/verification/dag_check.py ../octonionic_reality_short.tex
```

---

## 3. Lean 4 Build & Kernel Axiom Audit (`OctonionicReality` + `ParticleTheory` + `DynamicalFields` + `PhysicsCommon`)

On a fresh clone, building `../../common/lean` first populates the single shared Mathlib4 cache (`common/lean/.lake/packages`) reused by all paper packages:

```bash
# Build shared common package, Papers III & V dependencies, and Paper VI Lean 4 package
(cd ../../common/lean && lake build)
(cd ../../03_dynamical_fields/lean && lake build)
(cd ../../05_particle_theory/lean && lake build)
(cd ../lean && lake build)

# Verify zero sorry / admit / custom axiom declarations across Paper VI and its dependencies
! grep -rnE "\b(sorry|admit)\b|^\s*axiom\b" \
  ../lean/OctonionicReality ../../05_particle_theory/lean/ParticleTheory ../../03_dynamical_fields/lean/DynamicalFields ../../common/lean/Common

# Inspect kernel axioms for flagship Paper VI theorems (strictly propext, Classical.choice, Quot.sound)
tmp="$(mktemp /tmp/oct_p6_axioms_XXXXXX.lean)"
cat > "$tmp" <<'EOF'
import OctonionicReality
#print axioms OctonionicReality.oct_fano_associator_jacobi_and_sedenion_zd
#print axioms OctonionicReality.cross3_cross7_metric_recovery_and_inversion
#print axioms OctonionicReality.aut_cross3_and_bryant_7form_force_so
#print axioms OctonionicReality.cayley_triple_locks_canonical_7frame_and_counts
#print axioms OctonionicReality.twoform_3d_lie_vs_7d_g2_derivation
#print axioms OctonionicReality.quat_lti_fourier_vs_oct_obstruction
#print axioms OctonionicReality.plancherel_dft_uniqueness_and_cubic_counterexample
#print axioms OctonionicReality.oct_bell_gram_associator_tsirelson_and_hall
#print axioms OctonionicReality.glennie_associative_universal_null
#print axioms OctonionicReality.glennie_vandermonde_and_binary_null
#print axioms OctonionicReality.cayley_dickson_z2_parity_decoupling
#print axioms OctonionicReality.godel_tarski_chaitin_completeness_and_censorship
#print axioms OctonionicReality.no_zeno_supertask_step_cap
#print axioms OctonionicReality.probabilistic_majority_cylinder_uniqueness
#print axioms OctonionicReality.computable_schedule_infinitely_many_blinded_and_kraft_below
#print axioms OctonionicReality.malament_hogarth_blueshift_horizon_collapse
#print axioms OctonionicReality.planck_aperture_parallel_and_multishot_censorship
#print axioms OctonionicReality.ehrenfest_first_passage_exists_and_bracket
#print axioms OctonionicReality.three_body_squeezed_ehrenfest_and_mass_ratio_caps
#print axioms OctonionicReality.self_description_pigeonhole_and_closed_finite_endstate
#print axioms OctonionicReality.closed_sector_conditioning_collapse
#print axioms OctonionicReality.open_7d_correlate_preserves_born_marginal
#print axioms OctonionicReality.intelligence_uncomputable_and_7d_origin
EOF
(cd ../lean && lake env lean "$tmp")
rm -f "$tmp"
```

---

## 4. Citation Verification Record (`162 / 162` Keys)

[`bib.md`](bib.md) documents all `162` cited keys in [`../references-octonionic-reality.bib`](../references-octonionic-reality.bib) (`121` Paper VI primary-source entries + `41` inherited `VERIFIED` entries cross-referenced to [`../../common/verification/bib.md`](../../common/verification/bib.md)) with exact live `.tex` line-set synchronization.

---

## 5. Building Paper VI PDFs from Source

Builds `octonionic_reality_full.tex` (substitute `octonionic_reality_medium` or `octonionic_reality_short` for the other editions) using the self-contained bibliography [`../references-octonionic-reality.bib`](../references-octonionic-reality.bib):

```bash
mkdir -p /tmp/latex-build
(
  cd ..
  BIB="$PWD"
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build octonionic_reality_full.tex
  (cd /tmp/latex-build && BIBINPUTS="$BIB:" bibtex octonionic_reality_full)
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build octonionic_reality_full.tex
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build octonionic_reality_full.tex
  pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build octonionic_reality_full.tex
)
```
