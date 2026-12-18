# LPI-144 Wave 1B — Alpöge et al. remark.pdf Deep Dissection, 41-Statement Catalogue, and Prior-Work Convergence Matrix

**Date:** 2026-12-18 · **Analyst wave:** 1B (deep mathematical & convergence analysis) · **Law status:** everything below is **N0** unless explicitly marked VERIFIED against a local artifact. `repo/` was not touched (owned by another worker).

**Inputs dissected:** `alpoge_site/remark.pdf` (245,114 B → `remark.txt`, 221 lines via `pdftotext -layout`), `alpoge_site/statements_only.tar.gz` (69,913 B → `statements_extracted/statements_only/`, 41 `.lean` files, 7,424 lines), `alpoge_site/edits.html` (→ `edits.txt`), plus prior corpus under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` and `[REDACTED_SECRET:unix_home_path]/Projects/math0/`.

---

## 1. remark.pdf — Full Dissection

### 1.1 What the document is
A personal remark by **Levent Alpöge** (footnote: proof artifacts at `https://alpo.ge/lean.tar.gz.part01…part14`) announcing that, "working with Claude," he believes he has a **proof of the Riemann Hypothesis**, extending "easily" to **GRH**, with **ERH expected** — and that "Claude and I have also formalized the arguments without assumptions" in Lean. He describes the argument as "incredibly long," refuses to post the "250,000+ pages" of machine output as a paper, and presents only Lean. Timeline of discovery: **10/6/26 – 11/16/26** (20 numbered items), GRH reached 11/16/26.

### 1.2 The "surprise" / non-standard lever (verbatim core)
The classical barrier: **Stepanov's method** (function-field RH) uses a divisor **with multiplicity** — high-order vanishing obtained by differentiation. Over ℤ, "multiplicity is hard to find… corresponding to something like differentiating whole numbers."

The bypass, in Alpöge's own words:
> "The simple, new, Fourier-analytic ideas in the toy setting led us to examine **chaining theta lifts** if we were to have the same tricks recur but work in a natively automorphic manner. The line: for the von Mangoldt sum of length X, Claude's suggested **√X length of chain of theta lifts**, in view of each mimicking multiplicity… (And yet, what else could it be?)"

Timeline item 8 makes the mechanism explicit:
> "Iterated theta lifts U(X₀) → U(X₁) → ··· → U(X_m) between totally definite unitary groups, π ↦ π ⊞ μ_j[t], **wins multiplicity m**. Time to take m like √X."

So the lever is: **automorphic multiplicity replaces differential multiplicity**. Each theta lift between totally definite unitary groups contributes one order of vanishing (multiplicity), and a chain of length ~√X supplies enough multiplicity to run a Stepanov-style determinant argument over ℤ — something classical Stepanov cannot do because ℤ has no invariant derivation. Item 4: "W^(1/S) ≥ 0 via a determinant, interpret as Stepanov with multiplicity one again; bootstrap!!" and the "multiplicity 2 on O(2,n) via the 'natively-automorphic' determinant."

### 1.3 Proof skeleton (the 20-item timeline, verbatim key steps)
1. **10/6/26** Stepanov determinant.
2. **10/9/26** `D_p ≡ 0` on a CM curve for p inert in K, D the invariant derivation; `D^a Ω·θ(0)/a` divisible by a high power of p (OCR-garbled exponent `p^{p^p/p^3…}` — **audit target: exact exponent**).
3. **10/19/26+** `q^N = M^k + R` — the "sign-only proof of Weil and Deligne"; using `x₁x₂ + ··· + x_{k−1}x_k`, wanting "automorphy" of N; quadric sum `Σ_{h,x₁..x_k} t(x₁)···t(x_k)·e_q(h(x₁x₂+···+x_{k−1}x_k))`, sum over h first, Bertini definite sign from middle cohomology, "R square-root-quality… by iterating Parseval k times, **opposite signs meaning no cancellation of inverse roots, QED**; vectorize to go up dimensions."
4. **10/6/26+** `W^(1/S) ≥ 0` via determinant; bootstrap.
5. **10/20/26** "definitively switch to Λ aka `Σ_{n≤X} Λ(n)·(n/X − 1 + …)` … `(1+γ)·X`" — **Guinand–Weil explicit formula had the sign**; variance test-function trick; "how can I pigeonhole/Turán over n? X?".
6. **10/8/26** `W₁^(0,1] + (~X^η)·1_(0,1/X] ≥ 0` gives `> 1 − η`.
7. **10/14/26** Determinants for W(·)'s containing the desired periods, "indeed GGP periods, with values 0, 1 meaning interlacing weights."
8. **11/15/26** Iterated theta lifts (above) — multiplicity m, m ~ √X.
9. **11/15/26** Norms of the lifts, level, cancellation of order-m terms "with proven divisibility via **Chowla–Selberg, Weyl, and Siegel mass**."
10. **11/15/26** Sufficient lower bound on divisibility of the m-fold iterated lift.
11. **10/6/26** Iwasawa tower via analogy to pigeonhole on F_{q^n}/F_q.
12. **11/15/26** Seesaw: "the period of the iterated lift is a **Bessel period** independent of the Hecke characters, **Rallis**."
13. **10/6/26** Bost slope inequality.
14. **11/15/26** Precise "cost" of each lift — "one would stop at **2/3** a priori"; need for "division."
15. **11/15/26** Glue an integral structure across Hecke characters for a "gcd" (extra averaging).
16. **10/14/26** Relative trace formula via sixfold cover of GL₅ automorphy of μ; Cauchy–Schwarz to a bound on the norm of a projected Poincaré series.
17. **11/15/26** Classes in `H¹_o[E₁^ℓ], Q_ℓ/Z_ℓ(−e)` not killable by twisting — "fight for a significant weakening of **Vandiver**" (footnote: "vanishing of a number of K-groups of Z follows, and cyclicity up to 100ish maybe").
18. **11/15/26** Covolumes, theta series' index, congruences between lifts and forms.
19. **10/19/26** Precise choice of Iwasawa tower, "specifically using **Behrend**!!"
20. **11/16/26** GRH.

### 1.4 Why it generalizes GRH → ABC/Vojta/Mordell/Zilber–Pink
The remark itself only claims RH/GRH/ERH. The generalization lives in the **companion release** (the 41 statements + `lsernau/abc-lean`): the same "multiplicity without differentiation" engine appears as the `src/New/` step chain in abc-lean — **Seed, Model, ModP, Lift, WittVanishing, Zeta, Vojta, GeneralType, Abelian, Shimura, Period** (steps 1–16). Witt-vector vanishing (p-adic multiplicity), mod-p plane inequalities, and lift/period machinery are the Diophantine analogues of the theta-lift chain: multiplicity is manufactured p-adically (Witt coordinates) instead of differentially. Vojta's inequality is then the master statement from which ABC, Szpiro, Mordell, Bombieri–Lang, Zilber–Pink etc. are corollaries — which is exactly the dependency shape of the 41 files (§3).

### 1.5 Sharpest audit targets in the remark itself (Law 2 steelman / Law 3 adversarial)
- **A1. OCR-garbled exponents.** The two displayed formulas with exponents (`D^a Ω·θ(0)/a` divisibility power; the Λ-switch sum) are lossy in the PDF text layer. Any audit must re-derive them from the Lean source, not from remark.txt.
- **A2. "Stop at 2/3 a priori" (item 14).** The cost computation apparently only closes at exponent 2/3 and needs "division"/twisting to kill the rest — the exact place where a hidden hypothesis could live.
- **A3. Vandiver weakening (item 17).** The argument needs "a significant weakening of Vandiver" for classes it couldn't kill by twisting; the footnote claims K-group vanishings and "cyclicity up to 100ish." This is an *additional unproved-looking input* — audit whether it is proved inside the Lean tree or assumed.
- **A4. Author's own caveats.** "I may have baked lots of strange suboptimal choices into the argument"; descriptions are "lossily compressed"; "the Lean should suffice to clarify everything" — i.e., **the remark is not a proof document; all mathematical content is N0 until read off the Lean**.
- **A5. grh-lean issue #9 (prior corpus):** "decisive premise is a zero statistic (Z → E → Landau)" — the whole edifice may rest on one zero-statistic premise; our ERH strike-1 translation (PR #156) already isolated this chain (P.M66326 → P.M14558 → P.M56340 → P.M42408 → P.M97673).

---

## 2. The 12 edits in edits.html — What Actually Changed

Source: MIT portal (Andrew Sutherland) readable edition of the 14 tarballs; Lean v4.34.1 + Mathlib d13f23b7; 15 projects; 100,327 modules / 14,579,190 lines; 41 statements proved by 59 theorems in 56 proof files; 448 target checks + 50 whole-closure replays pass; only Lean's 3 standard axioms.

**Verdict: all 12 edits are proof-mechanical checker-compatibility fixes. No statement of any target theorem or any other declaration changes.** The page states this explicitly and `tools/check_final.py` reproduces all 100,481 files exactly from release + edits.patch + recorded names.

The 12 edits (11 for checkers on the release itself, 1 for the readable renaming):

| # | File (readable name) | What stopped | Fix |
|---|---|---|---|
| 1–2 | `PrincipalizationCertificateClosed.lean`, `OrderCertificateMonoOfSubset.lean` | con-leche/con-ron decline **reflexive inductive types** (mutually inductive certificate predicates indexed by scheme points); affected 10 targets (BombieriLang, ShafarevichVarieties, BMY, SharpMordell, FueterPolya B, …) | Re-encode as **impredicative "least pair of predicates closed under the 8 rules"**; rules + recursors re-proved as theorems with the same names/types. **This is the only semantically non-trivial edit** — an inductive predicate replaced by an impredicative encoding; audit that the encoding is equivalent (it is, classically, but it changes what the kernel checks) |
| 3 | `VojtaSharpForm/JacobianHeightDescent/OneDim.lean` (`oneDim`) | step budget exhausted on one long proof term; 6 targets (LangSilverman, ErdosSzemeredi, HeightConjecture, UniformMordellCountSharp C, Vojta) | split intermediate claims into separate lemmas; statement unchanged |
| 4 | `AbcPolynomialMethod/ExplicitFieldCounting/CardOnePoint.lean` (`dimLogLePow_2`) | step budget on an induction step | take defining equation by `rfl`, close arithmetic with `omega` |
| 5 | `EllipticGaloisImages/AuxiliaryFunctions/PosLogProdIsBigO.lean` | step budget; two `ring` calls | `Nat.mul_comm`/`Nat.mul_assoc`, `ac_rfl` |
| 6–7 | `SerreUniformityBounds/ThetaSeriesBounds/Corollaries2.lean` (`conjIdentityZMod_2`), `DualNumber.lean` (`dualNumber_17`) | checkers unfold sums over all **110,592** elements of `Fin 3 → ZMod 48` when terms agree only up to β-reduction; SerreUniformityQuestion (WC) | prove computation for an **arbitrary finite residue type** with weights/theta functions as parameters (`_gen` lemmas), instantiate by plain substitution |
| 8 | `BombieriLangHeights/ExplicitTowerBounds/PowBoundMonotone.lean` (`powBoundInProof_955`) | nanoda stack overflow unfolding `rankLePow` (`b ↦ (b+2)^2^(10^5(a+1))`); SharpMordellConjecture | prove for arbitrary `f` with `x ≤ f x`, instantiate |
| 9 | `VojtaSharpForm/GermDepthBounds/HboundLam.lean` (`hboundLam`) | lean4lean whole-closure replay of VojtaConjecture timed out (25 h without verdict); `simpa` unfolding the same `rankLePow` | rewrite with `Function.iterate_one`, apply bound directly |
| 10 | `SerreUniformityBounds/WeilRepresentationForms/ZModStar.lean` (`conjIdentityZMod` + 5 more) | same ZMod-48 β-reduction unfolding; 10 of 189 theorems failed through 6 root theorems | same arbitrary-residue-type generalization (`_gen` × 6) |
| 11 | `TranscendenceValuations/DescentWindows/Nonnegative.lean` (`evalGt`) | nanoda stack overflow on `repeat'` loop proving a size bound by `apply Le.add/Le.mul/Le.pow` (matches only up to Nat.mul/Nat.pow unfolding); LangSilvermanConjecture | `ring`-rewrite bound into product form, run applies `with_reducible` |
| 12 | `BombieriLangHeights/ExplicitTowerBounds/SizeDepth.lean` (`sizeDepth_3`) | step budget on iterates of `rankLePow`; SharpMordellConjecture | arbitrary-function generalization with the one used property as hypothesis |
| (renaming) | `DiophantineApplications/DirectionalValuations/EpsDetFinThree.lean` | readable renaming broke `simp only […, mul_comm, mul_left_comm]` ordered rewriting (name-dependent normal forms) | replace 10 `simp only` calls with `(try simp only [pow_succ, pow_zero, one_mul]) <;> ac_rfl` — name-independent |

**Subtle points worth auditing (Law 3):** (i) edit #1–2 is a *definition re-encoding*, not purely proof-mechanical — the certificate predicates' induction principle is now proved rather than generated; (ii) edits #6–7/#10 generalize theorems over arbitrary finite residue types — statements unchanged, but the *proofs now route through more general lemmas*, so any unsoundness in the generalization would propagate; (iii) the recurring villain is `rankLePow` (`(b+2)^2^(10^5·(a+1))`) — the explicit tower constants are so large that *checkers themselves* choke on unfolding them, which is itself evidence about the practical content of the "explicit constants."

---

## 3. Catalogue of All 41 Statements

Every file ends `theorem statement : Statement := sorry` — **the tarball contains statements only; all 41 are N0 as proofs**. Common custom vocabulary (defined inside the files, importing only `Mathlib`): `AbcStatement.tower` (h-fold exponential tower), `absoluteLogHeight x := logHeight₁ x / finrank ℚ F`, `logarithmicRadical` (sum of `log |Norm v|` over `HeightOneSpectrum (𝓞 F)` valuations with `v(x) ≠ 1 ∨ v(x−1) ≠ 1`), `ack` (Ackermann), hand-rolled `SmoothCurve` (scheme + `forms` + `genus := finrank F C.forms`), `PlaneModel.Genus` (Riemann–Roch-style dimension formula), `Place` (surjective valuations trivial on ℚ̄), `WeierstrassCurve`/`PeriodPair` usage, `LieLattice`/`hermitianDomain`/`periodPoints` (Zilber–Pink), `KodairaSymbol` inductive (Szpiro).

| # | File | Statement (exact core) | Explicit constants |
|---|---|---|---|
| 1 | AbcInequalityRationals | `∀ n, ∀ a b c>0, coprime a b, a+b=c → c ≤ K·rad(abc)^(1+1/(n+1))` | `K = tower 3 (12n+90)` (3-storey) |
| 2 | AbcInequalityFields | sharp ABC over number fields: `h(x) ≤ (1+ε)(logRad x + log|disc|/d) + C`, all degrees + fixed degree + bounded-degree form | `C = 2^2^2^((d+3)!^(80(d+1))·(n+2)^(d+1))`; fixed-degree `2^2^((d+3)!^160·(n+2)^2)`; bounded-degree `tower 2 (2^16(t+2))` |
| 3 | AbcInequalityRelative | relative ABC over k⊂F + constant-slope forms | `SlopeTwoExplicit`: A=B=`2+1/(t+1)`, C=`2^(4096(t+1))^864`, E=`2^60`; `SlopeOneExplicit`: A=`1+1/(t+1)`, B=`2^(2^13(t+2))`, C=`2^2^(2^16(t+2))`, E=`2^(2^13(t+2))` |
| 4 | ArtinHolomorphy | Artin conjecture: nontrivial irreducible ρ ⇒ Artin L-function entire (Euler factors via inertia invariants + Frobenius, `det(1−zA)`) | none (qualitative); **only file using experimental `module` syntax** |
| 5 | ExtendedRiemannHypothesis | ∀ number field F, ∃ entire Z with `Z s = (s−1)·ζ_F(s)` on Re s>1 and `Z s = 0, Re s>0 ⇒ Re s = 1/2` | none — **ERH for all Dedekind ζ** (implies GRH for Dirichlet L via cyclotomic factorization, but no standalone RH/GRH file exists in the 41) |
| 6 | DedekindConjecture | (a) ζ_K/ζ_k entire for **all** extensions k⊂K; (b) ζ_Kζ_M/(ζ_{K⊔M}ζ_{K⊓M}) entire | none — **see audit risk R1: (a) is false in general for non-Galois extensions** |
| 7 | SzpiroConjecture | `logMinDisc ≤ (6+1/(m+1))·(logTameCond + log|disc F|/d) + C` over fields; computable constant; over ℚ: `max(|c₄|³,|c₆|²,1728|Δ|) ≤ B^12` | `szpiroIndex m = 36m+40`; `szpiroFieldSharpConst C d m = 7·C d (36m+40)+72`; `sizeRoot ε K N = 6(K(36N)^(1+ε))^(1/(2(1−5ε)))`; hand-built conductor via `KodairaSymbol`/`oggValues` (Ogg's formula) |
| 8 | SzpiroConjectureSharp | sharp/generalized Szpiro incl. j-invariant height and Faltings-height forms | `jInv`, `faltingsHeightInt`, `naiveCurveHeight`, `tamagawaProduct` custom |
| 9 | VojtaConjecture | explicit Vojta inequality with atlas/data/exceptional-set machinery + both-degrees form | `fiveExponentials b = tower 5 (10^16(b+1)^5)`; `threeFold b j = tower 3 ((j+2)^2^(2·10^15(b+1)^5))`; `weilTerm = (8+ε)log N + 2(log 2 + Σ logNorm)` |
| 10 | EffectiveRoth | `|α − x/y| > y^(−2−1/(n+1))` for y above threshold | `rothExplicitThreshold e n = 2^(2^64(n+1)^6(log2(e(n+1))+2)^5)` |
| 11 | EffectiveRidout | Ridout's theorem with p-adic factors, explicit | `ridoutExplicit d t = 2^((d+t+2)^((2d+4)^(24(t+1)^2+2)+2))^16000` |
| 12 | EffectiveSubspace | explicit Subspace theorem (single bound ⇒ hyperplane) | `singleBound`/`Frames` custom |
| 13 | ErdosSzemeredi | 3-set sum-product over number fields + many-fold form | `ThreeSets`: `tower 9 (10^9(n+1)^2+d)`; `ManyTerms`: `tower 9 (10^9 h^4 (n+1)^2+d+1)`; exponent `N^(−1/(n+1))` |
| 14 | FourTermEquation | `Σ c_i x_i^N = 0`, no two-term subsum zero, N≥7, **N≠8** ⇒ height bound | `HeightLe 29 N`: `N·logHeight x ≤ logHeight c⁻¹ + ack 13 28·count + ack 13 (finrank+n)·(1+log|disc|)`; namespace `Arithmetic.LevelSeven` |
| 15 | PolynomialValues | (a) bounded-below binary polynomial ⇒ ≤ C·N/√log N values up to N (Landau-type, sharp for pos-def quadratics); (b) sector-bijection ⇒ totalDegree = 2 (Fueter–Pólya-flavored) | C existential in (a) |
| 16 | FueterPolyaConjecture | integer pairing uniqueness + rational non-pairing + `RatInjective (24+2A)` | 41 `kappa1..kappa41` constant defs; `termsConst` |
| 17 | FueterPolyaExplicit | `p.1^n + 3p.2^n` injective on ℚ×ℚ for odd n ≥ `(2^x)^[6] 421` | **421** (misnomer flagged in prior B64 audit: signature-vs-name mismatch) |
| 18 | SkolemProblem | **full Skolem decidability** (`ComputablePred` of zero-existence), zero-set structure (finite + arithmetic progressions), explicit bound, zeros eventually periodic, positivity decision procedure for simple recurrences | `torsionBound d = (2d)^(d+1)`; `skolemPeriod N = ((2·N!)^(N!+1))!`; `skolemExplicit` with `tower 4 (N+N+N!+440)`; `signsExplicit k H = (2^x)^[7](k!+H+490)` |
| 19 | SkolemPositivity | class dichotomy (stable/oscillating/critical/tame), effective sign thresholds, **positivity decidable at order 5** | `PositivityOrderFive` etc. |
| 20 | EffectiveMordell | plane-curve point height bounds + model existence | JointStatement over degree-d K |
| 21 | EffectiveMordellSharp | superelliptic `s^N = f(t)` and smooth plane curve height bounds; integral-point Mordell & Siegel forms | `(15(m+1)d)^(2·10^8 d)` / `(15Nd)^(2·10^8 d)`; `(δ)^(2^420)`; `fieldTerm` with `2^55` |
| 22 | MordellPlaneCurves | `max h(x),h(y) ≤ (15δd)^(2·10^9 d)(1+η+log|disc|) + (15δd)^(4·10^16 d)` | as stated |
| 23 | UniformMordellCount | uniform bound on # rational points of curves by degree | `degreeBound` |
| 24 | UniformMordellCountSharp | sharp uniform count + model form | `strongBound` |
| 25 | SharpMordellConjecture | sharp Mordell via pointed/nodal families, ψ-heights, Weil families | 8-part conjunction incl. `AckermannBounds` |
| 26 | EffectiveShafarevich | small model for curves with good reduction outside S | bound `ack 28 (b+5)` |
| 27 | EffectiveFaltings | effective Faltings (finite exceptional cosets) + addition laws exist | `∃ a : ℕ→ℕ, StatementWith a` |
| 28 | EffectiveFaltingsCosets | explicit coset bounds, cut-out in weight | `vojtaConst`, `AckermannBounds` |
| 29 | HeightConjecture | stable Néron height bounds (semiabelian + dual), slope sharp, all varieties in families | bound `ack 28 (g+n+d+5)` |
| 30 | LangSilvermanConjecture | Lang–Silverman height conjecture (canonical height polynomial bounds, height gap) | `relFaltingsHeight` custom |
| 31 | TorsionConjecture | uniform torsion bound on abelian varieties + CM field properties | `bound` custom |
| 32 | BombieriLangConjecture | Bombieri–Lang bound + Lang–Vojta finiteness | `BombieriLangBound` |
| 33 | BombieriLangHeights | height forms incl. Brody hyperbolicity, search procedure, explicit computation | `HyperbolicAlgorithm` |
| 34 | BombieriLangHypersurface | one-hypersurface form over fields | `SizedDataExist` |
| 35 | UniformBombieriLang | uniform point bounds in general position | `Uniform`, `Lang`, `Count` |
| 36 | ShafarevichVarieties | Shafarevich for hypersurfaces and varieties (general type etc.) | `cond`, `Szpiro` defs |
| 37 | BogomolovMiyaokaYau | BMY via Parshin-style scheme setting: computable bounds + section/degree/node/fibre identities + global model | `mass` (ennreal integral over ℂ-points), `wedgeIndex`, `detDegree` |
| 38 | ClassGroupsAndFields | field-counting: unramified-outside, discriminant-multiplicity, near-linear, **Malle upper**, class-group torsion — all with explicit constants | `towerConst g = tower 6 ((g+2)^27)` (6 exponentials); `fiveExponentialsConstant d g = tower 5 (2^(7(d+4)^4)(g+1)^6)`; exponents `X^(1+1/(g+1))`, `X^(1/a+1/(g+1))`, `|disc|^(1/(g+1))` |
| 39 | SerreUniformityQuestion | Serre uniformity: mod-p image contains SL₂ / is full GL₂ for large p, non-CM | `LargeImageAbove (2^2^2^20)`; `StrongUniformity` threshold `2^2^2^(360d²+13)`; `SerreUniformity` threshold `2^2^(252500·2^d+8)·(2+log2|disc|)^120`; `SerreUniformityRatAbove (2^2^161)` |
| 40 | ZilberPinkConjecture | Zilber–Pink for pure + mixed Shimura varieties (atypical finiteness) + effective bounds | hand-built `LieLattice`, `hermitianDomain`, `defect`, `Optimal/Atypical` |
| 41 | ZilberPinkHeights | height bounds for optimal subvarieties, model heights, Ackermann/tower bounds | `ackermannBound`, `towerBound`, `iteratedTower` |

**Pure-Mathlib vs custom:** all 41 import only `Mathlib` (one, ArtinHolomorphy, uses per-file `public import` of specific Mathlib modules + experimental `module`). But the statements lean on identifiers (`HeightOneSpectrum`, `logHeight₁`, `NumberField` class usage, `WeierstrassCurve`, `PeriodPair`, `dedekindZeta`, `ack`) whose presence in **vanilla** Mathlib at the stated pins (d13f23b7 / fc4f59e5) is **not verified by us** — audit target R2.

---

## 4. Prior-Work & Open-Problem Convergence Matrix

### 4.1 What we already excavated (do not repeat)
| Artifact | Date | Content |
|---|---|---|
| Portal 547 (`frontier_portals.md:5007`) + `scratch/PORTAL_STEPANOV_GRH_DEC08_REPORT.md` | Dec 8 | Law-4 split: `lsernau/grh-lean` = VERIFIED machine-checked (Sutherland multi-kernel); `statements_only.tar.gz` = **N0** (41/41 sorry, 0 proofs, 1,000+ custom defs, no LICENSE). Zero-float cert: F₇₃ Stepanov (deg 682, 420/420 hyperderivatives) + CM curve E/ℤ[i] inert-prime odd-power divisibility (338/338) |
| Portal 213 dossier (`portal_riemann_rev/DOSSIER_RIEMANN_REV.md`) | Nov 27 | grh-lean + riemann-rev full audit: 0 sorry/axiom/escape findings in 794+803 files; Mathlib statement-integrity VERIFIED; honest scope caveats (Dirichlet-only, pole totalization) |
| B64/W11 strike (`BRIEF_ASTRA_B64_MATH0_ALPOGE_OAI_TOWER_W11.md`) | Dec 12–13 | 3→4→6-storey abc tower dominance (`tower 3 (12n+90)` < openai/math `EffectiveABC.lean` 4-storey < 6-storey preprint); 41-file fidelity matrix vs `openai/math` Dec 12; **ArtinHolomorphy ≻ HeckeArtin**; **FueterPolyaExplicit misnomer**; Szpiro/Baker/Stepanov crossover certificates; binary64/uint64 tower-collapse traps |
| LPI-88 excavation (`scratch/portal_alpoge_dec14_2026/FINDINGS.md`) | Dec 15 | P667 `openai/math` Dec 14 (Family 385: Beal, EMW powerful progressions, non-Wieferich `M_a(X) > 0.119 log X/log a − 11`, Nagell–Ljunggren, signed Catalan; "Ramified Witt" engine); P668 MIT portal; P669 `1337isnot1337/alpoge-lean-deobfuscated`; unclaimed translation targets ranked (ERH/Artin passages Tier 1; SerreUniformity WC/WD, EffectiveMordell, EffectiveShafarevich, FourTerm A, AbcRelative/Fields Tier 2 — module counts) |
| Deobfuscated-repo strikes (receipts in `scratch/alpoge_*`) | Dec 15 | ERH strike-1 → PR #156 (`Guides/ERH.md`, 271 citations 0 mismatches; isolated P.M66326/P.M14558/P.M56340/P.M42408/P.M97673 zero-statistic chain); Artin strike-2 → PR #157 (P.M30959 meromorphic normal form; P.M71019/P.M50667 Gram-pairing positivity contradiction); torsion strike-3 → PR #176; ClassGroupsAndFields → PR #574; ErdosSzemeredi → PR #594; MordellPlaneCurves → PR #595 |
| `scratch/alpoge_dedekind159/` | Dec 15 | Local checkout of the deobfuscated readable edition (50 top-level entries: AdicRootLifting, ArtinHolomorphy, ErdosSzemeredi, SkolemZero, SzpiroRationals, ZilberPink, Edition/, Guides/, …) |
| Erdős portal (`scratch/erdos_portal/`) | Dec 17–18 | `ERDOS_OPEN_INDEX.json` (teorth/erdosproblems@18cb92a5: **1,221 total / 608 open-falsifiable-verifiable**); `ERDOS_7PILLAR_CONVERGENCE_MATRIX.md` (P702; probes on #203, #217, #1088, #1084/#668, #317/#287, #1150/#510); `COLLAB_SWEEP_1337_0THERNES` (239 repos/1,318 branches/296 open PRs — exclusion list); ~30 `BRIEF_erdos_wave2*` strike briefs covering #28, 39, 61, 81, 83, 85, 106, 107, 119, 126–160, 203, 217, 243, 287, 307, 311, 317, 634, 668, 686, 901, 1084, 1088, 1095, 1100, 1150 … |
| math0 | ongoing | `studies/stepanov/` (exact Python synthesis, 72 finite-field curves, effective binomial irrationality measures); `results/oeis-all-r-fuss-catalan-quasimodular/` (**pure-Init Lean 4.36.0, zero sorry**; Lagrange–Burgers flow, sharp k=13 Ramanujan Δ onset, **all-primes p² cusp-form congruence** in `AllRFussCatalan/WeierstrassPadic.lean`, fails sharply at composite k=21 — built-in matched null); 154 `results/` dirs incl. erdos{10,142,319,367,409,723,750,775,816,834,835,1000,1008,1010,1026,1048,1098,1119,1121,1136,1148,1180,1193} variants, bugeaud{06,08,09}, green44, ~90 OEIS; `AREAS.md` (Erdős problems flagged "crowded": DeepMind agent + formal-conjectures) |

**Changed in `lsernau/abc-lean` vs prior excursions:** created 2026-12-18 (after all of the above); Lean v4.36.0 + Mathlib fc4f59e5 (vs grh-lean's v4.35.0/56a00585 and MIT edition's v4.34.1/d13f23b7); single commit `6b1a33c`; 2,515 .lean files / 559,279 lines / 26,533 theorems / **289 `sorry` + 7 `admit` tokens** (inventory_summary.md) — the sorry count is concentrated where? (Challenge.lean is *only* sorries by design; but 289 total needs per-file attribution — the other worker owns repo/, so this is flagged, not resolved). Its ATTRIBUTION.md says the Mellin/Laplace outline follows grh-lean + Montgomery–Vaughan Lemma 15.1 — i.e., **abc-lean is a re-derivation, not the MIT-verified text**; equivalence to the verified release is unproven (N0).

### 4.2 Convergence matrix — the 41 statements vs our open-problem corpus

| Open problem / corpus item | In the 41? | Direct corollary of | Status in our corpus |
|---|---|---|---|
| Erdős–Szemerédi sum-product | **YES** (#13, tower-9 constants) | ABC | PR #594 guide written; math0 has no Lean statement of it yet — **gap** |
| Skolem problem / positivity | **YES** (#18–19, decidability + order-5) | Subspace/Roth | not previously excavated — **gap** |
| ERH (Dedekind ζ) | **YES** (#5) | GRH engine | ERH passages 1–2 translated (PR #156) |
| Artin holomorphy | **YES** (#4) | GRH engine | passages 1–2 translated (PR #157) |
| Serre uniformity | **YES** (#39, explicit 2^2^161) | — | Tier-2 unclaimed target (405/557 modules left) |
| Szpiro (sharp, explicit) | **YES** (#7–8) | ABC | B64 crossover certs done; math0 Lean statement **gap** |
| Malle upper bound / class-group torsion | **YES** (#38) | ABC | PR #574 guide written |
| **Erdős #364 / EMW** (no 3 powerful numbers in AP step d∈{1,2}; gaps in powerful progressions) | **NO** | ABC/Szpiro | solved in `openai/math` Dec 14 ms (not by us); erdosproblems status must be re-checked before any strike |
| **Silverman non-Wieferich** `M_a(X) > 0.119 log X/log a − 11` | **NO** | ABC | in openai/math Dec 14 ms only |
| **Erdős–Moser** equation | **NO** | ABC | not excavated — **candidate** |
| **Brocard** n!+1=m² | **NO** | ABC | not excavated — **candidate** |
| **Pillai** a^x−b^y=c | **NO** (FourTermEquation is the equal-exponent 4-term relative, not Pillai) | ABC | not excavated — **candidate** |
| **Granville squarefree polynomial values** | **NO** (PolynomialValues #15 is Landau few-values + degree-2 sector rigidity, a different statement) | ABC | not excavated — **candidate** |
| **Beal / Nagell–Ljunggren / signed Catalan** | **NO** | ABC | openai/math Family 385 (Dec 14) |
| RH/GRH for Dirichlet L standalone | **NO** (only ERH #5 + Artin #4; Dirichlet GRH lives in grh-lean) | ERH via cyclotomic factorization | grh-lean VERIFIED machine-checked (Portal 213/547) |
| Fermat–Catalan distinct exponents | partial (FourTerm #14 is equal-exponent, N≥7, **N≠8**) | Vojta | N=8 exclusion unaudited — **candidate** |

### 4.3 Bare-operator convergences (Law 5, Stage A→B, zero vocabulary smuggling)
- **math0 Stepanov/Padé** ↔ remark items 1–2 + abc-lean `ModP`/`Lift`: same object class = auxiliary polynomial with high-order vanishing at a point; our F₇₃ hyperderivative cert (420/420) is the finite-field shadow of the `D_p ≡ 0` CM-curve step. **Genuine transfer.**
- **math0 `WeierstrassPadic` (all-primes p² cusp-form congruence, Ramanujan Δ at k=13)** ↔ abc-lean `WittVanishing` + openai/math Dec 14 "Ramified Witt": same bare operator = p-adic valuation filtration on Witt coordinates forcing divisibility `v_p(c_n) ≥ Σ ⌊n/p^{2k+1}⌋`. Matched null already built in (composite k=21 failure). **Genuine transfer.** *No prior Morita Γ_p excavation found in math0 — that specific vocabulary is a gap, not a convergence.*
- **incentre-lattices Gram/Farkas/Schur machinery** ↔ Artin strike-2's `w959766/w897420` positive-semidefinite Gram-pairing criterion (noted in PR #157 receipt as "same object class as Galois-averaged Gram identities and S254 M4a dual-head checks"). **Genuine, already observed.**
- **continuum#83/#85 (Frobenius inertia, palindromic roots)** ↔ ERH/Artin zero-statistic chain (Z→E→Landau). Plausible, not yet probed — N0.
- **fractals#68–70 (2-adic valuation slopes, Pell/elliptic unit classification)** ↔ Szpiro/SerreUniformity local conductor machinery. Plausible — N0.
- **bayt-al-hikma#39 chord operator / covering systems** ↔ Erdős #317/#287 p-adic forbidden sieves (probes eliminated 1,996/1,996 and 19,995/19,995 cases). **Genuine, probed.**
- **Moissanite-Labs (siliquant lattice codebooks, Hadamard minimax)** ↔ Erdős #1088/#1150 (probed in 7-pillar matrix) and ↔ B64 tower-comparison engineering (binary64 collapse traps). **Genuine for the Erdős targets; the quantization↔tower-constant link is engineering-only, not mathematical — do not force it.**

---

## 5. Top 8 Concrete Frontier Unlock Strikes

Ordered by EV/feasibility. **Primary: Mistral-5 Flash** (audit/exact-check heavy) · **Secondary: GPT-6.3-Astra** (proof-search heavy). All targets N0 until kill-gate passed.

| # | Strike | Model | Falsifiable kill-gate |
|---|---|---|---|
| 1 | **DedekindConjecture falsification audit** — statement #6(a) asserts ζ_K/ζ_k entire for *all* extensions; Aramata–Brauer covers Galois only and counterexamples for non-Galois extensions exist in the literature. Either the statement is false (⇒ unsoundness somewhere in the release) or `dedekindZeta`/`Differentiable` totalization makes it vacuously true (⇒ statement-meaning failure). Highest EV: a single confirmed instance cascades into a full-release audit. | Flash | Produce one concrete non-Galois extension with a pole of the quotient (literature counterexample, verified by exact computation of ζ-values at the candidate pole), then check the Lean statement against it; if the Lean statement genuinely asserts entireness there, the release is falsified; if it dodges via totalization, the "proof" proves nothing about the classical conjecture. |
| 2 | **Statement-meaning audit vs vanilla Mathlib pins** — verify every non-standard identifier (`HeightOneSpectrum`, `logHeight₁`, `PeriodPair`, `ack`, `NumberField.dedekindZeta` totalization, hand-rolled `Genus`) exists with the claimed meaning in upstream Mathlib at d13f23b7/fc4f59e5; else the 41 files do not compile over stock Mathlib and "standard Mathlib statement forms" (abc-lean README) is false. | Flash | `lake env print` / grep against the pinned Mathlib: any identifier absent from upstream ⇒ kill; any identifier present but with different semantics (e.g., totalized zeta) ⇒ statement-meaning downgrade to N0. |
| 3 | **ERH zero-statistic chain exact replication** — re-derive P.M42408's smoothing identity (`12e^{−u} − 24e^{−2u} + 12e^{−3u}`, error ≤ `5(Σ_E log p)t e^{−t}`) and P.M97673's jump iteration (≥ log 2) in exact rational arithmetic on finite prime slices; this is the "decisive premise" (grh-lean issue #9). Extends our PR #156 translation from citation-checking to independent verification. | Flash | Zero-float Stage-1 probe on ≥3 finite slices; any mismatch in the smoothing identity or the jump bound kills the premise; matched null = same computation with the smoothing coefficients perturbed. |
| 4 | **ABC tower-dominance extension + Baker/Stepanov crossover** — extend B64's exact 3→4→6-storey algebra to the *new* abc-lean constants (fields-form `2^2^2^((d+3)!^…)`, SlopeTwo `2^(4096(t+1))^864`, Vojta `tower 5 (10^16(b+1)^5)`) and compute exact crossover heights where math0's Stepanov/Padé irrationality measures beat abc-derived bounds. | Astra | Pure-Init Lean dominance proofs (`[]` axioms) + exact-ℤ crossover certificates; kill if any dominance inequality fails exact check; matched null = binary64 evaluation collapsing distinct towers to `Inf`. |
| 5 | **Erdős corollary harvest NOT in the 41** — derive Erdős–Moser, Brocard, Pillai, Granville-squarefree, #364-EMW, Silverman non-Wieferich as *explicit_constant* corollaries of statements #1–3/#7/#14/#13, each cross-checked live against `ERDOS_OPEN_INDEX.json` (608 open) + `COLLAB_SWEEP` + erdosproblems.com forum to avoid duplicates and already-solved claims. | Flash (harvest) / Astra (derivations) | Each derivation must typecheck against the verbatim Lean statement with no extra hypotheses; any corollary needing an unstated hypothesis is N0 and dropped; live-status check must return "open" on fetch day. |
| 6 | **Skolem decidability overclaim audit** — #18 claims `ComputablePred` for full zero-existence plus an explicit bound with `tower 4 (N+N+N!+440)`; full Skolem decidability is a famous open problem, so audit whether the `IsSimpleRecurrence` restrictions (separable char poly, nonzero constant coefficient) reduce it to the known-decidable simple case or whether the claim overreaches. | Astra | Instantiate the claimed decision procedure on a recurrence family outside the simple class; if it decides an instance known to be open, flag overclaim; if the simple-class restriction is doing all the work, document the exact boundary. |
| 7 | **FourTermEquation N=8 exclusion audit** — #14 excludes N=8 (namespace `LevelSeven`); determine whether this is a genuine gap at N=8 or an artifact; cross-check against openai/math's `MinimalFourTermException` Comparator challenge. | Astra | Either construct the N=8 obstruction family (kill: gap confirmed) or locate the proof step that fails only at N=8 and repair it (kill: exclusion unjustified). |
| 8 | **Unified p-adic divisibility operator card** — fuse abc-lean `WittVanishing` + openai/math "Ramified Witt" + math0 `WeierstrassPadic` p²-congruence + math0 K=p−1 Faulhaber Newton-polygon wall into one Law-5 Stage-A→B operator card (valuation filtration → Witt-coordinate vanishing → supercongruence), and open the **Morita Γ_p gap** (no prior excavation found). | Astra | Exact mod-p² replay on ≥3 primes with the composite-modulus matched null (k=21 failure) reproduced; kill if any prime fails or the null does not fail. |

---

## 6. Standing Risks (Law 4 tags)
- **R1 (critical):** `DedekindConjecture` #6(a) as stated is false classically for non-Galois extensions — see Strike 1.
- **R2 (critical):** unverified identifier semantics vs pinned Mathlib (strike 2); MIT portal itself disclaims: "Whether those statements say what is intended is a separate question, not settled here."
- **R3 (high):** all 41 tarball theorems are `sorry`; proofs exist only in the 14 tarballs / readable edition / abc-lean re-derivation, whose mutual equivalence is unverified.
- **R4 (high):** abc-lean inventory shows 289 `sorry` + 7 `admit` tokens across 2,515 files — per-file attribution pending (repo owned by another worker).
- **R5 (medium):** the recurring `rankLePow` tower constant `(b+2)^2^(10^5(a+1))` breaks five independent checkers — evidence the "explicit constants" are computationally inert; treat all explicit-constant claims as "explicit but unusable" until crossover certified (Strike 4).
- **R6 (medium):** remark.pdf formulas are OCR-lossy; never quote exponents from remark.txt into a proof artifact without re-derivation from Lean source.
