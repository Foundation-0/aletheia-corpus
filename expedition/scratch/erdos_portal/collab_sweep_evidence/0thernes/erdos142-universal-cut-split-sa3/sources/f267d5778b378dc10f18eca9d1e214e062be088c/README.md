# Dyadic split losses for progression-free intervals

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-universal-cut-split-sa3](https://github.com/0thernes/erdos142-universal-cut-split-sa3)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Version 1.3.0** · Lean 4.35.0 · The standalone library uses Lean core. The [interval application](interval/README.md) also uses pinned Mathlib.

## The additive constant at coefficient 14

[Lean theorem](interval/Affine.lean) · [Paper](interval/Affine.pdf) · [LaTeX source](interval/Affine.tex) · [Replay](interval/README.md#rebuild) · [Finite witness](interval/check_small.py)

For $k\ge3$, let $r_k(n)$ be the maximum size of a subset of an interval of length $n$ containing no nonconstant $k$-term arithmetic progression. On a closed shell, $L_j$ is the largest value of $(r_k(x)+r_k(y))/r_k(x+y)-1$ for $2^j\le x+y\le2^{j+1}$. Either piece may be empty. For nonnegative integers $a,H$ set $\Delta=\log(2^H r_k(2^a)/r_k(2^{a+H}))$. Then

$$
\Delta\le\sum_{i=0}^{H-1}L_{a+i}\le\min\left\{\frac{43}{25}+\frac{168}{25}\Delta,\ \frac{81}{50}+\frac{1783}{150}\Delta\right\}.
$$

The [rounded cuts study](https://github.com/0thernes/erdos-142-frontier-dossier/tree/1f2ce09541a1b9e1afd17f9238d99274e04bd152/lab/rounded_cuts) supplies the first upper bound and the shell cap $18/25$. This release proves the second. For every $m\ge1$ and $x\ge0$, the [affine estimate](interval/Affine.lean) gives $r_k(x)\le(x/m+13/30)r_k(m)$. Applying it to each part and the unused endpoint length improves the [previous proof](interval/Forward.pdf). Use the affine bound for $\Delta<3/155$ and the rounded bound for larger drops.

When $H\ge3$ and $\Delta\le1/32$, the affine bound admits a further subtraction of $2^{3-H}/30$.

At coefficient 14, the best uniform additive constant lies in $[3/5,81/50]$. At $k=3$, the cut $(5,5)$ in the shell $[8,16]$ gives the lower bound with zero drop. The exact optimum, pointwise doubling convergence and the asymptotic equivalent remain open. No priority claim is made.

## Earlier interval application


For fixed $k\ge3$, let $r_k(n)$ be the largest size of a subset of an interval of length $n$ with no nonconstant $k$-term arithmetic progression. Optimizing two pieces separately can overestimate the answer. The worst relative overestimate $L_j$ over cuts with total length in $[2^j,2^{j+1}]$ satisfies

$$
L_j\le\frac{31}{40},\qquad
\Delta\le\sum_{i=0}^{H-1}L_{a+i}\le\frac{71}{40}+\frac{337}{50}\Delta,
\qquad \Delta=\log\frac{2^H r_k(2^a)}{r_k(2^{a+H})}.
$$

[Proof in Lean](interval/IntervalBridge.lean) · [Two-page note](interval/IntervalBridge.pdf) · [LaTeX](interval/IntervalBridge.tex) · [Rebuild](interval/README.md#rebuild) · [Dossier issue 2](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2)

The v1.1.0 application checks the hypotheses of the earlier rational certificate using the Dossier's interval definitions. It also proves the comparison with logarithmic density loss. The constants already appeared in the original study. Optimality for actual sets, the asymptotic formula and priority remain unsettled.

## Standalone library audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true CutSplitSA3/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh CutSplitSA3
```

Verbatim `#print axioms` output (`CutSplitSA3/VerifyAxioms.lean`):
```text
'CutSplitSA3.UniversalCut.doubling_mesh' depends on axioms: [propext, Quot.sound]
'CutSplitSA3.UniversalCut.universal_cut_thirty_one_fortieths' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutSplitSA3.UniversalCut.strictly_beats_pair_and_dossier2' does not depend on any axioms
'CutSplitSA3.DyadicSlopeAndTightness.phi3_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.all36_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.nonlinear_charge_bound_337_50' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.nonlinear_telescoping_337_50' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.universal_nonlinear_lower_bound_31_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.scalar_intercept_tightness' depends on axioms: [propext, Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.strict_wave3_dyadic_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CutSplitSA3.SA3AndLasserre23.sa3_refined_12triple_and_gap_exact' does not depend on any axioms
'CutSplitSA3.SA3AndLasserre23.lasserre3_z23_strict_separation' does not depend on any axioms
'CutSplitSA3.SA3AndLasserre23.wave3_dyadic_slope_and_intercept_world_records' does not depend on any axioms
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `CutSplitSA3.lean` and `CutSplitSA3/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_Universal_Cut_Split_SA3_L3.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
