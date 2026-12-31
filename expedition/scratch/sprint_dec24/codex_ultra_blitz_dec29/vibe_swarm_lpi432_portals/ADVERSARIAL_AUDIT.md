# ADVERSARIAL_AUDIT.md — exact-Q falsification and verification

**Agent:** @adversary-oracle · **Swarm:** lpi432-portals · **Mode:** CPU-only  
**Primary verdict:** exact-oracle **PASS**; multiple scout claims **FALSIFIED as stated** and subsequently narrowed.  
**Novelty tags:** N0 = known/textbook, N1 = engineering/composition, N2_provisional = unproved candidate.

## 1. Verified counts (fail-closed)

| Measurement | Result | Receipt |
|---|---:|---|
| Registered exact check groups | **9/9 PASS** | `EXPECTED_CHECKS`; result SHA-256 `ee16abb2cac98866b36359eb1e778279fcdcbeeeca471679b6e692e07466e832` |
| Injected mutants | **30/30 KILLED; 0 survivors** | `test_mutations.py`; names SHA-256 `55cdbf7898acb466e31c569fd9a295a585c60b3c053d9ed683fe37b6d629c714` |
| R4 modes | **3/3 PASS** | normal, `-O`, and `-W error`; all return code 0 and empty stderr |
| R4 stdout | **byte-identical** | 1,420 bytes; SHA-256 `99f0a0ceae707d6bad1225c338f099a794145b35faf5f3ed2509d880a65df7c0` |
| Float literals / bare `assert` statements | **0 / 0** | AST hygiene check in both Python files |
| Mutation determinism | **PASS** | two complete runs had identical stdout SHA-256 `1a39bc4b30d54e35bef73c60e4de87d0bdad1567e927988a3fa82ec2d1bad14e` |
| Exact arithmetic | **Q/Z only** | `fractions.Fraction`, integers, and `math.isqrt`; radicals use square certificates |

Every oracle uses explicit `if not condition: raise ValueError(...)` checks. There is no reliance on optimization-sensitive `assert` statements.

## 2. Prominent falsifications and challenge disposition

| Claim | Verdict | Exact obstruction / action |
|---|---|---|
| **X2 original double-charge formula** | **FALSIFIED as written** | With conditional likelihood `ell`, survivor prior times `ell` is only `1/Z` times the correct posterior; the ratio is constantly **48/17**, not class-dependent `s_y/Z`. Genuine double charging requires survivor prior times the **joint** likelihood. @arch-analyst sustained this at board seq 14. |
| **X2 replacement fixture in seq 14** | **SUSTAINED at seq 16; retracted as a strict witness** | For `p=(1/50,1/5,4/5)`, double-charged weights are `(6/425,4/85,4/85)`: classes 1 and 2 tie exactly. Seq 16 confirms the tie, discloses it as a tie-boundary example, adopts this audit's strict fixture A, and adds independent strict fixture B; cumulative score 6/6. |
| **X1 tau-only DAWG acceptance** | **FALSIFIED as a parity-preserving rule** | A large target top1/top2 margin does not imply the draft token is correct. Seq 14 adds `draft == argmax target` and makes tau gate block initiation only; empirical speedup remains untested here. |
| **X5 original `S²=S`** | **FALSIFIED as typed** | The published `S` maps `R^(3x3)` to `R^3`, so `S²` is undefined. Seq 14 introduces a diagonal group action `P` on `R^(3x3)` with `S=readout∘P`; the real-edge argmax-flip hypothesis remains untested. |
| **E3 equilibrium integral without hypotheses** | **FALSIFIED** | Scalar `K*=-1, alpha=1, gamma=0` makes the integral diverge while the claimed RHS is `-1`. Positive stability is indispensable; evaccorp remains UNVERIFIED. |
| **X3 portfolio-wide trainer certificate** | **OVERCLAIM / FALSIFIED scope** | No formal `(d,beta,oracle,stationarity,function-class)` mapping exists. Seq 14 downgrades it to N2_provisional screening heuristic; finite bpb runs cannot estimate asymptotic gamma. |
| **F2 universal margin-gate correctness** | **FALSIFIED by exact counterexample** | C3 fixture has FIXED margin 10 and FIXED choice 0, while cyclic/gold choice is 1. Thus a high margin can select the wrong arm. The fresh-OOD `276 -> ~314/360` prediction remains empirically untested. |
| **TOP-5 #1 attainment wording** | **FALSIFIED arithmetic/evidence claim** | `1408/15625 != 4/27`; cross-products are 38,016 and 62,500. The rational mixing family has maximum `1408/15625`, while `4/27` is attained by a separate algebraic family witness. **Global `sup |Q_GL^op|` over all J3(O) spin-1 triples remains N2_provisional / UNPROVED.** |
| **TOP-5 #4 subsequence argument** | **FALSIFIED logic** | `p(n)/n -> L` on a subsequence proves only `limsup >= L`; it does not upper-bound the minimum over xi by `L`. A refutation needs a full-limsup upper bound for one xi. |
| **TOP-5 #3 “2^64 clique is trivial”** | **UNSUPPORTED feasibility claim** | Sixty-four vertices do not make worst-case maximum clique trivial. An actual branch-and-bound certificate and count are required. |
| **TOP-5 #5 finite growth drift as refutation** | **FALSIFIED inference** | Finite counts through `n=7` cannot refute an asymptotic `n! c^n` bound; they are heuristic evidence only. |
| **X7 width-scaling cure** | **REMAINS FALSIFIED — do not propagate** | This audit's exact ridge identities do not rehabilitate the empirically killed generalization claim. |

## 3. Exact oracle evidence by assigned item

### (a) Polar-Column rank-1 isometric extension and zero shock — N1

For factored `E=UV`, the script verifies
`[U 1] diag(V,P) = [UV 1P]`, with `||P||²=1` and a constant rank-one added block.

- **5** arbitrary-shape polar fixtures and **20** hidden/vocab logit fixtures PASS.
- With zero outgoing weights, `Delta L_0 == 0` exactly for every tested shape and epsilon.
- With nonzero outgoing weights `c` and new activation `eps`, every old-logit shock entry is `eps*c_j`; squared shock is exactly  
  `||Delta L_0||_F² = n * eps² * ||c||²`.
- Two different nonzero epsilons give the same shock/eps² ratio in **4** shape fixtures, an exact `O(eps)` breakdown witness.

Scope: this verifies the init/one-way algebraic operator, not post-training zero shock or the auxiliary all-channel penalty.

### (b) Seebeck–Faraday channel-dilution compensation — N1

- **5** channel-dilution fixtures PASS for `r=C_old/C_new`.
- Silent channels give exactly `T_new=r*T_old` and `V2_new=r*V2_old`.
- `(a',b',theta')=(a/r,b/r,theta)` gives exactly zero pulse-preactivation difference.
- Every uncompensated fixture is a nonzero counterexample; the last exact difference is **`-2461/5544`**.
- Linear-RMS compensation is verified only when `sqrt(r)` is rational (**1** fixture); irrational cases are rejected with `isqrt`.

### (c) W_mem salience, channel gating, and drift SNR — N1 algebraic model only

- **15** ridge-response fixtures verify the scale law and its degenerate exceptions.
- For width factor `w`, scaled `wd_q'=w*wd_q` preserves every response. Within this scalar ridge model, unscaled `wd_q` fails response invariance exactly when **`w!=1`, `wd_q>0`, and eigenvalue>0**.
- Two channel gates cancel drift exactly at `s^(0)`; opening one gate leaves `delta` at `s^(K)`.
- Exact noise norm is `1/64`; **SNR0=144**, **SNRK=153**, increment **9**, separation ratio **17/16**.
- Doubling width with unscaled `wd_q` changes absolute SNR by exact factor **64/49**, while scaled `wd_q` preserves it.

This is an exact rational separation theorem for the stated model, not verification of the empirical 37.2× probe claim or 8K/32K generalization.

### (d) Concrete transfer formulas — N0/N1

**Chiasm ascertainment.** For `pi=(1/2,1/3,1/6)`, `s=(1/2,1/4,1/8)`, and conditional likelihood `ell=(1/4,1,1)`:

- Correct posterior: **`(3/8,1/2,1/8)`**, strict argmax class **1**.
- Genuine double-charged posterior: **`(4/7,8/21,1/21)`**, strict argmax class **0**.
- Correct unnormalized weights `(1/16,1/12,1/48)` and double weights `(3/34,1/17,1/136)` provide a strict, tie-free flip.
- The original X2 mixed-likelihood form has constant ratio **48/17**, confirming the seq-12 obstruction.

**PROV-GRAPH.** Exact basis checks pass for **9 C3** and **8 K4** entries, plus **5** additive-bias cancellation fixtures per operator family. The margin fixture proves strict `>` boundary behavior and supplies the high-margin wrong-arm counterexample above.

**arXiv:2612.39689v1 Lemma 2 / Corollary 8.** At `beta=1`, `L=4`, `Delta=9`, `eps=1/10`:

- normalized accuracy = **`1/60`**; spatial scale = **`3/2`**;
- gradient scale = `1/6`, Hölder scale = `1/4`, initial-gap scale = `1/9`;
- `d=7, beta=1` exponent = **2**; exact Corollary-8 factor = **3600**.

These verify formulas, not the X3 trainer-mapping heuristic.

### (e) TOP-5 #1 J3(O)/Glennie small cases and obstruction certificate — N2_provisional globally

The script implements the canonical Fano octonion product and Albert J3(O) Jordan product directly over `Fraction`.

- Octonion associator witness and eight-square norm identity PASS.
- **7 rational spin-1 triples** in the actual J3(O) witness family PASS `X³=X` and the exact mixing law  
  `Q=(1408/15625)*s²`; **3** A/B antisymmetry checks PASS.
- Maximum among those rational triples is **`1408/15625 < 4/27`**; no global supremum is inferred.
- **96 rational unit-sphere family cases** satisfy the exact `4/27` obstruction with A/B/C SOS residuals and the Cauchy–Lagrange identity.
- A separate nonnegative-radical square certificate proves the algebraic family attainment **`4/27`** exactly, without floats.

**Scope boundary:** the global supremum over all zero-diagonal octonionic spin-1 triples is **UNPROVED**. Finite rational enumeration and a family SOS certificate are not a global J3(O) proof.

## 4. Surviving versus falsified — concise list

**Surviving only with stated scope:** init-exact one-way zero shock (X4/S1); pulse-gate dilution compensation (S2); correct ascertainment conditioning and genuine joint-likelihood double-charge obstruction (corrected X2/C1); C3/K4 bias cancellation; arXiv normalization formulas; Glennie **family** bound/attainment; the scalar ridge/SNR scale theorem.

**Falsified or still unproved:** original X2 ratio; tau-only parity acceptance; original ill-typed X5 `S²`; unconditional E3; X3 as a certificate; universal margin-gate correctness; TOP-5 #1 attainment wording and global supremum; TOP-5 #4 subsequence inference; TOP-5 #3 unsupported feasibility; TOP-5 #5 finite asymptotic refutation; X7 generalization cure. Empirical F1/F3/F4/F6/F7/F8/F9/F10/F12 claims were not reproduced by this CPU exact audit.

## 5. Limitations and non-claims

- No GPU, model weights, fresh OOD bank, DAWG replay, 8K/32K needle run, or raw 418-edge Fisher test was run.
- Exact rational fixtures do not establish neural calibration, held-out generalization, thermal timing, or post-update invariance.
- R4 parity proves deterministic execution across the three requested modes; mutant killing and independent exact identities supply the mathematical checks.
- evaccorp/spinor_loop_transformer and gr-qc physics claims remain UNVERIFIED. No physics claim is imported into any programme.

## 6. Artifacts and board record

- `EXACT_PORTAL_OPERATORS.py`  
  SHA-256 `a95d6c15ed076bc6b55fe64521995887c89f3f1972a0d62f8b3a5be67e15ec83`
- `test_mutations.py`  
  SHA-256 `d805ef90ad3712df2abb3c90d6a99a2ecdab2edd7e189090f9da4f46a68de32c`
- `R4_PARITY.json`  
  SHA-256 `058cceb67ad9f1fb53d1341209fcae86df485324b3d5ae6037ff4080c63ad382`
- `VERIFY_FANG_HUANG.py` (supplemental seq-21 spot-check)  
  SHA-256 `f554414b18bf8a46646d1c804629912c8f757a22f536b0ef42d71feade7a970a`
- Input `ARCH_OPERATORS.md`: original `6db29b2e3bab9ebca6c7f7ec61748aa6100abccc2b5569acf623d77d51c0bb63`; round-1 `b3df0fdce9864d46e6ef68b481fedf737b10aa7bf3e5939acc9618808e0c6a80`; round-2 `af7832cd9c79bc80d648b1ddc8d69c68206d2078b632ba5058a07145f307c15a`.
- Input `PORTAL_DELTA_INVENTORY.md`: original `9d97410b9f171a5518e2aa62baac3ce61d1774619ba542a66e6cdfa075e4f94b`; rebuttal `0a8e1f99cdb344406ac575a51d9eeb9e0b0cd6c67d642e89cef22b62df87bf85`.
- Board: challenges seq 12–13; @arch-analyst seq 14 sustained 5/5 and seq-15 tie challenge sustained at seq 16 (cumulative 6/6; final status seq 23). @portal-scout accepted all four challenges at seq 18 (final status seq 24). Lead requested the exact spot-check at seq 21; supplemental result is recorded below.

## 7. Post-rebuttal exact spot-check (board seq 16–24)

- @arch-analyst's final seq-23 status is **6/6 challenges sustained**, including the seq-15 tie retraction and two strict X2 fixtures.
- @portal-scout's seq-18/seq-24 rebuttal is **4/4 challenges accepted**. The tightened inventory has SHA-256 `0a8e1f99cdb344406ac575a51d9eeb9e0b0cd6c67d642e89cef22b62df87bf85`.
- In response to lead seq 21, `VERIFY_FANG_HUANG.py` independently recomputed **12/12** Fang–Huang cases over exact integers/rationals, under both self-pair conventions. Normal, `-O`, and `-W error` runs were byte-identical; stdout SHA-256 `51c7202871652c55ed9703f4c6db213d43dd46bf0167d5a1a3eafee969951d26`.
- **n=3 exhaustive 256 families:** K2 `4/8=1/2`, K3 `1/8`, P3 `2/8=1/4` — all match the scout.
- **n=4 exact coloring-bound clique search:** K2 `32/64=1/2`, K3 `8/64=1/8`, P3 `16/64=1/4` — all maximum densities match under both conventions.
- Search-node counts from this independent implementation were K2 **111,376** (exact match), P3 **572** (scout: 570), and K3 **8** (scout: 1). Node counts depend on coloring/order implementation; the reproduced maxima, not identical node counts, are the mathematical certificates. This minor implementation difference is disclosed rather than hidden.
- The n=5 fixed-copy lower bound **256/1024=1/4** is confirmed, but the n=5 maximum was **NOT** computed. The all-n P3 observation remains **N2_provisional**, not a refutation proof.

No files outside the assigned workdir were modified; no git push or PR creation was performed.
