# Rational points on cubic surfaces and the decidability of cubic equations

**GPT-6.3 Astra · Version 1.0.0 · December 2026**

[Read the paper (PDF, 64 pages)](manuscript/cubic-surfaces.pdf) · [TeX](manuscript/cubic-surfaces.tex) · [Proof inventory](verification/CLAIMS.md) · [Research handoff](RESEARCH.md)

Given a single polynomial with rational coefficients of total degree at most three, in any finite number of variables, one can decide whether it has a rational zero. On a positive input one can also find a point. The proof gives termination. It gives no useful estimate for the running time.

The main step is the **existence part of the Colliot-Thélène–Sansuc conjecture for smooth cubic surfaces over the rationals**. For every such projective surface,

$$
 X(\mathbf Q)\ne\varnothing
 \quad\Longleftrightarrow\quad
 X(\mathbf A_{\mathbf Q})^{\operatorname{Br}X}\ne\varnothing .
$$

The condition on the right asks for points over all completions satisfying the Brauer reciprocity conditions together. We give a finite test on the input surface. We also deduce the Hasse principle for smooth projective cubic hypersurfaces over the rationals of dimension at least three.

## How the surface proof works

A universal torsor records compatibility of the local points. After normalizing its value on a line section, we construct a cyclic triple cover and a second curve parametrizing tuples of maps from that cover. Both curves must work with **the same twist**. We arrange the joint Galois action before choosing the scalar. This allows a sequence of local changes that removes an extra Selmer group and reduces the two remaining groups to their marked classes. Finiteness of Tate–Shafarevich groups and a signed pairing then supply two divisors of degree one.

Evaluation gives a zero-cycle on the original surface of degree prime to three. Some point in its support has degree prime to three. Cubic descent gives a rational point.

This construction proves sufficiency of the finite test. The algorithm in §1 does not have to find the auxiliary curves. For arbitrary inputs Appendix D handles singularities and the possibility that a projective point lies at infinity.

| Question | Where to look |
|---|---|
| What does the algorithm test on a surface? | §1 and Appendix A |
| How does the arithmetic lift survive two specializations? | §§3–7, especially (14)–(19) |
| Why is the second curve available with all its required divisions? | §§8–9 and (29) |
| How does one scalar work for both curves? | §§10–11, especially (34)–(39) |
| What about a singular equation, a plane cubic or an affine input? | §12 and Appendices B–D |
| What follows for integer points? | Appendix E |

The integer consequence is a decision for a **nonzero** integral solution of a homogeneous cubic. The theorem does not decide general affine integral solubility. The surface result concerns existence. Weak approximation and the conjecture for other geometrically rational surfaces remain outside the claim.

## Verification and reuse

This AI-authored paper presents unconditional theorems in ordinary mathematical prose. It has undergone [Protocol_A tracked author verification](verification/REVIEW.md). Two external theorems are cited from checked Lean proofs as permitted by the [project brief](PROJECT.md). The [source inventory](verification/SOURCES.md) identifies the exact declarations and public verification records. The new argument has no Lean formalization or human peer review in this release.

Twenty AI readers considered assigned parts on successive drafts. The [findings register](verification/FINDINGS.md) links the first two sets of written reports and summarizes the checks on the article and the author's responses. The [record index](research/INDEX.md) preserves the development of the argument, including alternatives that failed.

For file verification and illustrative finite checks, run the following from this directory before building the manuscript.

```sh
python -I -B scripts/verify.py
python -I -B scripts/check_examples.py
```

See [reproduction details](verification/COMPUTATIONS.md), the [version record](verification/RELEASE.md) and the [file manifest](SHA256SUMS). Neither script implements the general decision procedure.
