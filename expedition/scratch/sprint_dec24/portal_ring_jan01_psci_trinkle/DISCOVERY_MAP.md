# DISCOVERY_MAP — Portals A, B, C

Phase-1 only. Locked after the peel in `skeptic/SOP27_WHY_PEEL_PORTALS_ABC.md` (board seq 10) and the second nonnegativity pass (board seq 11). Neither pass moved a verdict. `python3 -I -B skeptic/test_portal_claims.py` returns `ALL_PASS`, including `PORTAL_B_TRI`. Sources: `t0_raw/T0_EXCAVATION_REPORT.md`, `weaver/OPERATOR_COLLISIONS.md`, the Paper II challenge README, and `t0_raw/portal_c/poincare/arip_130d_sweep_receipt.json`.

`NEON_DISCOVERY_MAP_LPI493.md` is not this map. Its `ESCALATE_TO_PROVER` on quotient positivity, and its re-entries into Portals 584, 608, and 553, are refused here.

No cross-portal braid is escalated. `ESCALATE_TO_PROVER` does not appear as an awarded verdict.

## What the authors walked past

**A.** The deployed ImageNet object is a 9-scale, 992-mode map into \(\mathbb{R}^{239072}\) (\(992 \times 241\)), a ridge normal equation, then a top-25 correction. The stored linear head is 64 coordinates of each 241-block at 1 bit and 177 at 2 bits (418 bits/block, 49.43 MiB) plus a 512-wide reverse triangular error pass and a 4-bit rank-32 quadratic on 25 of 512 routed classes. Dense fp32 of \(239072 \times 1000\) is 912 MiB. The posted weight column is 62.18 MiB. The searcher that emitted the program is a coding model. The three Atari columns are three return functionals. The author’s EnvPool note drops the gray Montezuma return from \(1.43 \times 10^6\) to 15,973 under a 25% repeated-action stick. The blog figure 389,348 is sticky-off.

**B.** Low-order lattice identification holds. Independent cluster counts give \(\mathrm{Pal}_1 = 1+y+y^2\) and \(\mathrm{Pal}_2 = 3+6y+9y^2+8y^3+7y^4\). The zero-field pressure through \(y^6\) matches \(\log\) of OEIS A002891. That is N0. The headline “exact \(T_c\), \(m_{\mathrm{sp}}\), and \(\alpha\), Lean of §§3–8” is a limit package. Theorem 8.1 is \(K_N \to K_c\) by Griffiths and Duminil-Copin–Tassion sharpness. Equation (214) is \(\alpha = \lim A_j\) only under the power-law hypothesis (8.10). Appendix D prints \(k_B T_c/J = 4.51151873\) at order 34 against Ferrenberg et al. 2018 Monte Carlo \(4.51152326(10)\), and \(\alpha \simeq 0.11015\) at \(\delta = 0.52\). The \(\delta\) sweep \(0.10892\)–\(0.11107\) has spread \(0.00215\), against a bootstrap uncertainty \(3.5 \times 10^{-7}\). At \(N=34\) the proved remainder is \(1/\sqrt{34} \approx 0.171\). A legal \(\pm\) remainder move of the three nodes of the second difference at \(d=0.05\) swings that difference by about 206, against a \(p''\) scale of about 1.4. The Challenges README is the certificate: `Bpoly` identities through row 10, rows 11–32 are input data, ten `sorry` specs per challenge file, and the ten selected Paper II statements do not use those rows or the fitted values. Practical rows 1–34 are an Enting 1978 finite-lattice calculation. The exponential Kummer trace is not what fills the table. Paper I leaves D-finiteness of the isotropic zero-field pressure in \(\tanh K\) open. Theorem 6.6 is a different series: fixed \(y\), variable magnetic fugacity, isoperimetric in \(h\).

**C is two objects.** C-PSCI is a censored note. \(e^{i\varphi}\) rotates by \(\varphi \approx 92.7065^\circ\). The angle named as dodecahedral is \(144^\circ = 4\pi/5 \approx 2.5133\) radians. The repaired object is a causal two-pole filter. C-WEIL’s unconditional Lean window is \(0 < L \le 0.085\), below the first prime at \(L = \tfrac12 \ln 2 \approx 0.3466\). The Step-1 grid stops at \(L=1.50\). The probe prints \(L_{\mathrm{required}}(5)=1.7006\) and \(L_{\mathrm{required}}(31)=13.0122\). Exterior-wake \(L^1\) spillover on the \(P=5\) slice is 0.50, 1.79, 4.56, 6.72, 12.71, 32.42 at \(L=0.5, 0.8, 1.0, 1.25, 1.5, 2.0\). The receipt that sits next to the “88 theorems, 0 alarms” README says `lean4_theorems_verified_unconditionally: 13`, `analytical_sections_1_1_to_2_13_proved: false`, `alarm_count: 0`, `min_certified_rel_digits: -0.98`, `min_certified_abs_digits: 2.29`, and `elapsed_sec: 0.024` on profile `exhaustive`. Reading \(L \le 1.50\) or `alarm_count = 0` as the Riemann hypothesis is `FALSE_BEDROCK_SUSPECT`.

## Verdicts

| Object | Verdict | Novelty | Why this token |
|---|---|---|---|
| Portal A (ImageNet head, CIFAR rules, Atari, Go, MuJoCo) | `HOLD_NO_PR` | N0 | Fisher/ridge, triangular error diffusion, a Walsh–Hadamard butterfly, and a leave-one-out Gram inverse are classical. The \(\ge 66.0\%\) matched-dimension, matched-bit Fisher or VLAD citation is absent, so that kill has not fired. The method class has. The 66.0% figure was not recomputed. |
| Portal B (arXiv:2612.31314) | `RE_ENTER_PORTAL_B` | N0; one ungranted N1 slot | Re-enter only the Moussa 1983 gap (AIHP eqs 29, 43, 46, and the paper’s B.1, already raised in DavetheSlayer issue 4) and the status of \(\alpha\) under (8.10). Low-order identification is closed. |
| Portal C unsplit | no legal verdict | — | One token would launder C-PSCI with the Lean archive or discard the wake because the note is empty. |
| C-PSCI | `HOLD_NO_PR` | N0, `FALSE_BEDROCK` | Arithmetic failure of the \(144^\circ\) identification. Author marked the file mixed and asked not to track it. |
| C-WEIL (`poincare-ecog`, Zenodo 25851596) | `RE_ENTER_PORTAL_C` | N0 | Re-enter the exterior wake and the receipt-versus-README contradiction only. Finite-\(L\) positivity inside the audited window is scoped. RH is not a target. |
| A × B | `HOLD_NO_PR` | — | No homomorphism. A linear Gram projector and a cyclotomic trace are both coefficient reads. That is not a map. |
| A × C-PSCI | `HOLD_NO_PR` | — | No shared formula. |
| A × C-WEIL | `HOLD_NO_PR` | — | No shared formula. |
| B × C-PSCI | `HOLD_NO_PR` | — | No shared formula. |
| B × C-WEIL | `HOLD_NO_PR` | — | Both are cutoff-exact. The Ising tail is \(O(N^{-1/2})\) on an algebraic series and is too weak to see \(\alpha\). The Weil tail is an exterior Dirichlet wake and is the obstruction to \(L \to \infty\). No remainder lemma identifies them. |
| C-PSCI × C-WEIL | `HOLD_NO_PR` | — | Method 2 cites the PSCI integrals and then sets \(dw(s) = K^\gamma s^{-\gamma}\). The axioms and \(Z_L\) stay unjoined. The \(144^\circ\) line is already false. |
| A × B × C, any triple, all-together | `HOLD_NO_PR` | — | A shared word (exact, Lean, Poincaré, code) is not a typed map. |

Law-5 refusals, carried from the collisions note and left shut: Poincaré-disk / Arbiter1 geometry (the shift symbol is \(4\sin^2(\omega t/2)\) on \(\mathbb{R}\)); \((C_7)^V\) against \(E_8\), Zorn, \(J_3(\mathbb{O})\), or \(\mathrm{Spin}(6)\) (7 is the Reynolds order above coordination \(\le 6\)); `kernels#103` (the Ising edge factor is even under spin flip); author identity; Caelis scores in the 0.75–0.85 band (the live CLI died on missing `torch`; a NumPy replay of the geometric score saturated on unrelated cards).

## Unlocks, ranked by leverage

### U-4 — dual of Portal B’s lock. Rank 1. Depth-1. Home verdict `RE_ENTER_PORTAL_B`

The lock is “exact closed form for the cubic pressure, \(T_c\), and \(\alpha\), formally verified.” The key in the file is a convergent reorganization of a Lee–Yang / Bessis–Moussa series, a uniform \(1/\sqrt{N}\) majorant down to \(h=0\), and a limit for \(K_c\) that does not assume an exponent. \(\alpha\) is a fit under (8.10).

- **N0.** Griffiths, Lee–Yang, Duminil-Copin–Tassion, differential Galois as a projector, Enting finite-lattice enumeration, A002891 through \(y^6\), \(\mathrm{Pal}_1\), \(\mathrm{Pal}_2\).
- **N1, ungranted.** Whether \(0 \le m_n \le 1/\sqrt{n+1}\) and the resulting \(1/\sqrt{N}\) ball through \(h=0\) and \(T_c\) are already in Moussa 1983. This peel does not grant it. Lemma 5.2 read as the Lee–Yang circle plus \(|M| \le 1\) is the classical moment bound on every ferromagnetic graph, and is N0 if the Moussa comparison absorbs it.
- **N2.** None.

**Falsifiers.** (i) Moussa’s eqs 29, 43, 46 already give a majorant of this strength through zero field: the N1 slot dies and the next token on this portal is `HOLD_NO_PR`. (ii) One integer \(a_{n,k}\) disagrees with a published cubic high-\(T\) or low-\(T\) coefficient: the series claim dies. This has not fired through \(y^6\). (iii) Any theorem statement that prints a digit of \(\alpha\) without hypothesis (8.10), or that treats Appendix D as inside the Lean certificate: false. The \(\delta\)-sweep spread \(0.00215\) already shows the printed \(0.11015\) is not pinned at bootstrap width.

### U-2 — the cutoff is the hypothesis. Rank 2. Depth-1. Home verdict `RE_ENTER_PORTAL_C`

The parameter-free fact in C-WEIL is the author’s own open sentence: uniform-in-\(L\) positivity is the Riemann hypothesis inside this framework, and the archive does not prove it. The Lean window contains no prime. The certified grid stops short of \(L_{\mathrm{required}}(5)\). The wake grows while the margin at \(L=1\) sits near \(10^{-30}\) on the even Step-2 window the executive summary prints, \([+3.45 \times 10^{-30},\, +5.90 \times 10^{-30}]\).

- **N0.** Finite-\(L\) positivity as scoped. The Markov bound \(|P_k'(t)| \le k(k+1)/2\) on \([-1,1]\). A tighter Legendre ball inside this archive is an implementation fact, not a transfer.
- **N1.** None awarded. A typed map from `WaveDRumpAndWallBridge.lean` or the Legendre evaluator into Portal 584 or a Buckmaster certificate is absent.
- **N2.** None.

**Falsifiers.** (i) A re-audit in which the \(L=1\) enclosure after the Legendre-derivative fix and the \(0.85\tau\) Ritz trim contains 0: the finite-horizon positivity claim on that window dies. This re-audit was not run; \(-0.98\) stays a receipt field. (ii) Any reading of the 88-theorem line, of \(L \le 1.50\), or of `alarm_count = 0` as RH: already `FALSE_BEDROCK_SUSPECT`. (iii) `elapsed_sec = 0.024` on an exhaustive 130-digit, 5,005-ball profile remains a reason to re-enter the receipt. If a real rerun reproduces the wake table and the Lean window stays below the first prime, the next token is `HOLD_NO_PR`.

The B × C-WEIL braid stays `HOLD_NO_PR` under this unlock. Two cutoffs are not one invariant.

### U-3 — the \(N^*\) the ImageNet post did not cross. Rank 3. Depth-1. Home verdict `HOLD_NO_PR`

\(N^*\) is a search budget at which the emitted program beats a Fisher or VLAD linear classifier on ILSVRC-2012 at matched feature dimension and matched bit budget, with the 16,000-image selection loop removed from the score. Below that budget the artifact is a known pipeline plus a packing format. Russakovsky’s SuperVision top-5 accuracy is 83.6%; the post’s top-5 is 83.9%; the protocols differ. No ILSVRC-2012 top-1 at or above 66.0% of the Fisher/VLAD class was in the sources opened here. That absence does not promote the method.

The Atari structural fact is separate and already in hand. On an alternating open-loop string of length 40 at stick probability 0.25, the oracle returns 1 with the stick off and 0 with the stick on, in 2,000 trials, against \((0.75)^{39}\).

CIFAR-100 no-imports (72.07% in 1,624,148 bytes, 16-point Walsh–Hadamard, 5-bit directions by MDL coordinate descent) and the 760-byte leave-one-out Gram stack (75.54% on 10,000) are the same class of classical readout. Search code and libraries sit outside the byte count the post uses.

- **N0** for the method class. **N1 slot shut.** **N2** none.

**Falsifier that would reopen, and only as a benchmark, not as a prover item.** A cited or rerun Fisher/VLAD linear classifier, same val split, matched dimension, matched bit budget, loses to the frozen 237-line head. Until that exists the token stays `HOLD_NO_PR`. No re-entry into Portal 608 or Portal 553.

### U-1 — compositional multiply. Rank 4. Depth-1. Verdict `HOLD_NO_PR`

Products that were proposed, and why each is dead:

- The ImageNet editor composed with the Pal\(_n\) oracle. Rows 1–34 are filled by a finite-lattice method, not by search. Equation (112) is already a formula. Nothing is left for a code editor to optimize.
- Sub-2-bit Cholesky packing composed with Portal 553, or the Hadamard MDL file composed with Portal 608. Classical operations. The peel found no new identity.
- Lemma 5.2 composed with every ferromagnetic graph. The bound is the classical moment bound once \(|M| \le 1\) and the Lee–Yang circle are granted.

**Falsifier.** A typed identity that is false on one side of a proposed product and true on the other, written as a formula both source files already contain. None was produced. Caelis cosine is not that identity.

### U-5 — depth-2, sign-positive quotient. Rank 5. Shut. Verdict `HOLD_NO_PR`

Neon’s conjecture: \(\mathrm{Pal}_n^G(x) \in \mathbb{Z}_{\ge 0}[x]\) for every ferromagnetic weighted graph and every \(n\), plus strict log-concavity on vertex-transitive graphs.

The strict half is false. \(\mathrm{Pal}_1^G(x) = \sum_v (1-x^{d_v})/(1-x)\). On a \(d\)-regular graph this is \(V(1+x+\cdots+x^{d-1})\). For every \(d \ge 3\) the interior coefficients tie. \(K_4\) is \([4,4,4]\). The Petersen graph is \([10,10,10]\). The cubic table’s own \(\mathrm{Pal}_1 = 1+y+y^2\) is the same tie (1,224 coefficients in `b_nk_n1_to_34.csv`, minimum 1, no negative, no zero, one log-concavity tie at \(n=1,k=1\)). The star \(K_{1,4}\) is \([5,1,1,1]\): ordinary log-concavity fails, and every coefficient stays positive.

The \(n \ge 3\) sign statement survived the peel’s first graph list and the second pass reported in that same note: Petersen through \(n=4\), the \(3 \times 3\) torus through \(n=4\), the 6-vertex wheel through \(n=8\), \(K_4\) with weights \((1,1,2,5,1,8)\) through \(n=10\), two triangles joined by a weight-9 bridge through \(n=8\), triangle weights \((1,2,7)\) through \(n=12\), \(K_{3,3}\) plus one chord through \(n=6\), and the 7-vertex circulant of steps 1 and 2 with weights in \(1..6\) through \(n=5\). The peel reports every coefficient in that pass as an integer \(\ge 1\). Weak log-concavity on the Petersen graph and the \(3 \times 3\) torus did not fail through \(n=4\). That list is the peel’s report. The executable check re-run for this lock is narrower: `PORTAL_B_TRI` on triangle weights \((1,1,5)\). There the \(n=2\) numerator divides to the same polynomial the moment transform produces, \(\mathrm{Pal}_2 = [9,18,21,24,28,32,24,16,12,8,4]\), and the coefficients through \(n=8\) are integers \(\ge 1\), with \(\mathrm{Pal}_8\) of minimum 256. The allocation argument for every ferromagnetic graph was not re-derived. \(n=2\) stays an unchecked sketch plus one matching polynomial, and is not adopted as proved. Survival of either list is not a theorem. Antiferromagnetic edges are outside the claim; they are not a ferromagnetic counterexample.

This unlock opens only if a later proof covers every ferromagnetic graph for every \(n \ge 3\). It does not open on the cubic table being positive through \(n=34\).

- **N0** while open. **N1** only after a proof or a published theorem this ring does not contain. **N2** none. A sign-free Monte Carlo for non-planar Ising free energies is a story about a theorem that is not proved.

**Falsifiers.** One negative coefficient of \(\mathrm{Pal}_n^G\) on any ferromagnetic weighted graph, any \(n\). Or a proof. The first is a one-line kill. The second is the only path to a prover, and it is not in hand. `ESCALATE_TO_PROVER` stays shut.

## Collaboration

None. A coefficient checker through \(y^6\) is already done. A comment that restates DavetheSlayer issue 4 is noise. The DOI tangle is a catalog defect, recorded here and not a joint project: `papers/README.md` prints `10.5281/zenodo.2576691` and `10.5281/zenodo.25766912`; the assigned record is 25851596 with parent 25760921; Zenodo `codeRepository` resolves to `mariobro-3/poincare-ecog` while the description body points at `contanpe/poincare-ecog`. No message to Weng, Li, Qi, Sun, Hernandez, Studer, or Banks follows from this ring.

## Scope line

Re-entry on B is a library comparison against Moussa 1983 and a hypothesis tag on \(\alpha\). Re-entry on C is a rerun of the wake probe and a reading of the receipt that does not promote `alarm_count = 0`. Neither re-entry is a pull request, a Lean development, or a braid.
