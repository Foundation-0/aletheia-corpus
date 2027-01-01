# Perpetual convergence ledger

This log records collaborator watches and candidate operator matches. It separates exact arithmetic evidence from claims that still need independent checking. No entry is marked as a verified convergence until the exact spot-check returns a result.

Batch time: 2027-01-01T01:01:15Z. Board sequence processed: 7. Verified convergences: C1, C2, C3. Verified arithmetic only: C4. NO_FORCED_LINK: C5, C6, C12. Pending: C7-C11.

## Candidate register

### C1. Single-pass shear and the one-way expansion ceiling

Status: VERIFIED_CONVERGENCE.

Stage A -> B: `R = [[r, s(r-t)], [0, t]]` -> `A = R^T = [[r, 0], [S, t]]`, with `S = s(r-t)`.

The determinant test is the same bare operator identity:

```text
det(I - A^T A) = (1 - r^2)(1 - t^2) - S^2
Q_R = (1 - r^2)(1 - t^2)/(r - t)^2
```

Evidence: [S01], `TWOPASS_ANALYTIC_THEOREMS.md:72-85`; [S02], `EXPANSION_NON_NORMAL_RATCHET_THEORY.md:98-134`.

The boundary wording is consistent but must be preserved. [S01] allows equality for norm one. [S02] uses a strict inequality for positive definiteness and norm below one.

Exact witness for the independent check: `(r,t) = (3/5,5/13)`, `r-t = 14/65`, `|s| = 24/7`, and `S = 48/65`. Then `S^2 = 2304/4225 = (1-r^2)(1-t^2)`, so the determinant is zero. [S01], `TWOPASS_ANALYTIC_THEOREMS.md:120`.

Scope boundary: this is a finite-dimensional rational operator match. It does not establish a nonlinear training result, a fluid result, or a physical identification.

### C2. Nilpotent trace blindness and the frozen-block trap

Status: VERIFIED_CONVERGENCE.

Stage A -> B: `W = I + tN`, with `N^2 = 0`, -> `A = I + S E21`, the frozen-block case `r_old = r_new = 1`.

Evidence: [S03], comment lines 3-5, gives `N = ((1,1),(-1,-1))`, constant `tr f(W)`, and `log W = tN`. [S02], `EXPANSION_NON_NORMAL_RATCHET_THEORY.md:186-190`, gives the zero ceiling and permanent residual when the old retention is one.

A rational canonical-form check is available. For `P = [[1,0],[-1,1]]`, direct multiplication gives `P^-1 N P = E12`. A coordinate reversal then gives `E21`. The proposed bridge is therefore rational similarity. Shared vocabulary about eigenvalues would not be evidence.

The claim to test is narrow: scalar trace data can stay constant while the nilpotent operator grows. No claim about curved geometry or nonlinear training follows.

### C3. General expansion ceiling and the resolution-masking witness

Status: VERIFIED_CONVERGENCE.

Stage A -> B: the general lower-triangular ceiling in [S02] -> the exact masking instance in [S04], `CONTINUUM_NS388_CONVERGENCE.md:41-51`.

The shared witness is:

```text
A = [[1/2, 1], [0, -1/2]]
det(I - A^T A) = (1 - 1/4)(1 - 1/4) - 1 = -7/16
```

Direct multiplication gives `I - A^T A = [[3/4,-1/2],[-1/2,-1/4]]`, whose determinant is also `-7/16`.

Evidence: [S02], `EXPANSION_NON_NORMAL_RATCHET_THEORY.md:98-151`; [S04], `CONTINUUM_NS388_CONVERGENCE.md:41-51` and `123-137`.

The masking instance has exact macro closure, macro energy factor `1/4` per step, hidden shear factor `9/4`, and total energy factor `5/4` at step one. Its eigenvalues are `1/2` and `-1/2`.

Boundary: [S04] pins this as a one-step transient and rejects a sustained-ratchet reading. The general ceiling implies norm at least one when it fails; it does not imply sustained growth.

### C4. Folded-seam return operator and the revised rate

Status: VERIFIED_RATE_ARITHMETIC_ONLY. This is a documented direct extension, not an independent convergence. The return-operator comparison and logarithmic enclosure remain unverified.

Stage A -> B: the prior enlarged return at rate `3629/6250` -> the revised enlarged return at rate `580733/1000000`.

Evidence: [S05], `STATEMENT.md:23-29` and `45-46`; [S06], `MANUSCRIPT.md:10-21`, `671-708`, and `1022-1077`.

The exact arithmetic to replay is:

```text
3629/6250 + 93/1000000 = 580733/1000000
2.5049 - 2.504481 = 0.000419
C_lim(lambda) = sqrt(8 log_2(1/lambda))
```

The prior certificate uses 3,525 ordinary intervals and 26 folded pieces. The revision uses 1,168 ordinary intervals and reports 28 exact rational polygons. [S06] already attributes the immediate comparison to the prior construction at lines 10-21. The exact replay verified the rate gain and bound drop. It did not compare the return-operator terms or verify the logarithmic enclosure.

### C5. Many-step coarse-graining bound and the exact-arithmetic boundary

Status: NO_FORCED_LINK. The sharper bound does not follow from the memory identity and involves logarithms.

Stage A -> B: `sum_t sqrt(2 m_t)` and `sqrt(2 D(P||Q))` -> the later claim `error <= sqrt(2 sum_t m_t)`.

Evidence: [S07], `CONNECTIONS.md:287-323`, defines `R = pi Phi - Phi_macro pi`, the refined one-step bound, the telescope bound, and the path-memory identity. [S08] says both many-step bounds are superseded by the single sharp bound. The cited comment does not supply a proof.

The memory identity is `D(P||Q) = sum_t m_t + sum_t I_t`. That identity alone does not prove the sharper upper bound. The independent review should derive the claim, find a counterexample, or reject the proposed link.

[S04], `CONTINUUM_NS388_CONVERGENCE.md:95-100`, marks the Pinsker square-root comparison as outside pure integer and fraction verification because logarithms and exponentials cross arithmetic types. Any result here must keep that boundary explicit.

### C6. Diagonally dominant resolvent and damped-transport determinant

Status: NO_FORCED_LINK. The hypotheses and conclusion types differ, and no bare-operator bridge was found.

Stage A -> B: entrywise nonnegativity of `A^(2n-3)(A+uI)^-1` -> `det(I+uR^*R) >= det(I+uD^2)` for `R = U^-1 D U`.

Evidence: [S09], `DOMINANCE.md:5-11` and `FORMALIZATION.md:7-15`; [S10], `NS_DEC31_BARE_OPERATOR_SPEC.md:539-542`.

The hypotheses and conclusions differ. The first concerns nonnegative diagonally dominant matrices and entrywise signs. The second concerns damped transport and a determinant inequality. Shared resolvent vocabulary is not enough.

## Peer verification receipt

Script SHA-256: `157d70c3f850b04687fe015cebf2f79d72ee583e3de8769929afb0eb714f7d22`. Output SHA-256: `90de2cbe5508c379d2b7eea417680c810c55b064aedc31b317cc83d5560175c1`.

I reproduced all three runs with exit 0, 1,412 stdout bytes, empty stderr, byte-identical output, and no bytecode cache. The normal and warnings-as-errors modes execute the assertions. The optimised mode removes them, so that run is a determinism control only.

C1 to C3 rest on the executed normal-mode checks and the source proofs. C4 is limited to rate arithmetic. The script leaves the logarithmic formula outside integer and fraction arithmetic and does not compare the return-operator terms.

### C7. Symmetric-square lift and higher symmetric powers

Status: PENDING_EXACT_SPOT_CHECK.

Stage A -> B: `M_3 = Sym^2 M_2` with `||M_3|| = ||M_2||^2` -> `Sym^m M_2` with `||M|| = ||M_2||^m`.

Evidence: [S01], `TWOPASS_ANALYTIC_THEOREMS.md:334-354`; [S18], `NS388_GR390_ANALYTIC_FRONTIER.md:177-228` and `PDE_FRONTIER_ADVERSARIAL_AUDIT.md:114-156`.

The exact ratio witnesses are `7/9` and squared `49/81` for `m = 2`, squared `115/243` at `m = 3` and `x = 64/17`, and minimum squared `3/7` at `m = 3` and `x = 6`. The new study also gives a connected six-mode chain with integer gain at `2`, `8-12`, `18-44`, and `122-207`. [S18], `NS388_GR390_ANALYTIC_FRONTIER.md:250-264`.

Boundary: the four-window example does not follow from the symmetric-square theorem alone. The audit limits scaling arguments to fixed numbers of triples and rejects a general window count from transition counts. [S18], `PDE_FRONTIER_ADVERSARIAL_AUDIT.md:206-213`.

### C8. Compressed-shear tail test and resolution-horizon energy

Status: PENDING_EXACT_SPOT_CHECK.

Stage A -> B: the compressed head `(1-g_n)I-4MM^T` -> the same head inside the resolution-horizon energy test `S_n = I-I_Y tensor 4MM^T-beta^2 g_n D_R tensor I_d`.

Evidence: [S18], `NS388_GR390_ANALYTIC_FRONTIER.md:95-163`; [S19], `CONTINUUM_EQUILIBRIUM_RESOLUTION_SYNTHESIS.md:164-270` and `279-345`.

The shared rational witness is:

```text
U = I + 4E12, Lambda = diag(1/2,1/4)
M = U^-1 Lambda U Lambda = [[4,4],[0,1]]/16
4MM^T = [[32,4],[4,1]]/64
g_2 = 10/21, g_3 = 42/85
```

Both studies report head determinant `925/112896` at depth two and `-1891/1849600` at depth three, with the same full-gap brackets. The triple `(11,4,1)` at shear `7/3` also gives first safe integer dwell 32. [S19] adds the hidden-return weights `4` and `128/31`.

Boundary: the gain is transient. The two weights test different problems, and the construction does not establish a physical bath or a continuum limit.

### C9. Corrected damping prefactors and the reopen gate

Status: PENDING_EXACT_SPOT_CHECK.

Stage A -> B: the small-time limits `Q_R -> 4ab/delta^2` and `Q_M -> 16ab/delta^2` -> the reopen gate that rejects removing a damping pass.

Evidence: [S01], `TWOPASS_ANALYTIC_THEOREMS.md:89-120`; [S20], `GRAND_META_CONVERGENCE_AUDIT.md:74-78` and `GRAND_META_CONVERGENCE_THEOREMS.md:265-278`.

At rates `1` and `3`, `delta^2 = 4` and `ab = 3`. The normalized expansions therefore give `Q_R -> 3` and `Q_M -> 12`. This is an exact check of the corrected prefactors 4 and 16.

The same gate gives energy growth from `13` to `13725/1024` at `p = 1`, `q = 3`, `s = 2`, and `e^-t = 3/4` on vector `(3,2)`. The extra right pass passes at that witness, shear 1 passes both schedules, and 4,320 rational step decisions agree with the determinant test.

Boundary: the gate identifies no general evolution equation with this plane. The result is a finite operator separation, not a PDE result.

### C10. Quotient-descent rank loss and the residual-rank theorem

Status: PENDING_FALSIFICATION.

Stage A -> B: `dim u(N) = rank u - rank(u'^* tau u)` -> `min rank(R-BP) = max{nu_-(H), rank R-r}` under the stated contraction and rank budget.

Evidence: [S21], `UNIVERSAL_DEFECT_REPORT.md:68-104`; [S20], `GRAND_META_CONVERGENCE_THEOREMS.md:15-38` and `66-74`.

Both formulas measure failure of linear descent, but their maps and metrics differ. The review should find an exact special-case substitution or reject the bridge. Shared kernel and rank vocabulary is not enough.

### C11. Journal recovery as a residual-rank special case

Status: PENDING_EXACT_SPOT_CHECK.

Stage A -> B: minimum journal measurements `k_j = dim K_j` and `k_min(w) = max_x dim ker A_L(x,w)` -> the residual-rank theorem with target `R = I` and observation map `P = A_j`.

Evidence: [S22], guarded quotient manuscript lines `7-17`, `110-161`; [S20], `GRAND_META_CONVERGENCE_THEOREMS.md:29-38` and `66-74`.

For a partial isometry `P` and `R = I`, the negative index of `P^*P-I` is `dim ker P`. The residual-rank formula then gives the minimum residual rank `max{dim ker P, dim U-r}`. Exact recovery needs the kernel measurements, matching the journal count `dim K_j`.

A general contraction can have nonzero singular values below one, so that weaker hypothesis is insufficient. The replay should test `P = I` and `P = diag(1,0)` with `R = I`, then check the rational flag whose stacked transport and records have Gram matrix `I`. [S22], manuscript lines `138-140`. The partial-isometry and metric hypotheses must remain explicit.

### C12. Rotation adapter and the prior triangular ceiling

Status: NO_FORCED_LINK.

[S23], `ENUMINOUS_MODEL_FINETUNE_THEORY.md:9-10`, `21`, and `77-81`, gives a Cayley rotation, Woodbury factors, and the familiar triangular determinant threshold. [S23], `ENUMINOUS_OPERATOR_EXCAVATION.md:37-50`, attributes that threshold to a prior depth study and marks the new Cayley and equilibrium constructions as distinct.

The determinant overlap is already C1 and has prior-package attribution. The new rotation and factorisation machinery does not appear in [S01]. The nonlinear recurrences in [S11] and [S12] supply no shared bare operator. No new convergence was opened.

## Watch log

| Surface | Head or latest activity | Scout result |
|---|---|---|
| Continuum PR 101 | `5cc964c90665`, 2026-12-30 | C2 came from the exact nilpotent comment. No newer head. |
| Continuum PR 102 | `f96a4a56d16c`, 2026-12-31 | New cascade notes are Kasner velocity reversals, not the NS388 clock. See below. |
| Continuum PR 104 | `c0f35dab73a1`, 2026-12-29 | C5 records the many-step bound and the later sharpness claim. |
| Continuum PR 107 | `2f4f7b62450b`, 2026-12-31 | Head matches the ship receipt. No comments. C3 uses its exact witness. |
| Expansion PR | `c86b4d67e346`, 2026-12-31 | Head matches the ship receipt. No comments. C1 to C3 use this head. |
| Latest receipt wave | 35 PRs, live heads checked through 2027-01-01 00:56:11 | C7 to C11 are pending and C12 is rejected. The collaborator digest carries the full index. Uncompiled formal source stays distinct from executed arithmetic checks. |
| Solved-conjectures [S17] | PR activity through 2026-12-31 23:57 | C6 is the only current operator candidate. No bare match was identified in the later graph and tableau titles. |
| Folded-seam peer repo | `42c9fdbe7077`, 2026-12-31 | Latest commit adds a DOI and citation. C4 compares the mathematics at the prior release. |
| Spinorflow | `3cb46d2b99c8`, one commit | Issue 1 gives exact counterexamples. No linear expansion-operator bridge. |
| Enuminous papers | `809424c6dba1`, 2026-12-31 | New damped-oscillator note is a scalar ODE study. No bare match. |
| Enuminous zoo audit [S16] | `12907c58c851`, 2026-11-30 | No new December convergence found in the audit repo. |

## Rejected or unresolved watch comparisons

### Kasner reversal versus the NS388 cascade clock

[S14], `CASCADE.md:19-36`, gives velocity reversals `v -> 2-v` and `v -> 1-v`, with `u` increasing by one at a curvature wall. [S04], `NS388_PAPERS345_OPERATORS.md:161-224`, gives `t_i = 1 + n^-2 t_(i+1)` and child scaling by `1/n`.

These are different state variables and different operators. The shared word cascade is not evidence. Scout result: NO_FORCED_LINK.

[S15] corrects the latest peer wording. Only A1 is quiet at the fourth bounce, the chain is finite, and the two charge errors have different locations. This correction must travel with any summary of [S14].

### Spinorflow bounds versus the expansion ceiling

[S11] reports exact counterexamples to the source comments. For the sphere denominator it gives `d = 2401/10000 < 1/4` and the sharp bound `d >= (a-||p||)^2 >= 1/16`. For the Poincare recurrence it reports a value above `0.9178` at step seven.

The cited source still says `den >= 0.25` at `ctrl_spec.h:56` and a permanent trapping ball below `0.9178` at `ctrl_spec.h:64` and `2625-2626`. The device helper repeats the trapping claim at `ctrl_gpu_evaluator.cuh:266-273`. Commit: [S12].

This is a watch finding about stale source comments, not a convergence. The nonlinear Mobius and Poincare recurrences do not instantiate the rational lower-triangular operator in [S02]. Scout result: NO_FORCED_LINK. No third-party post was made.

### Damped oscillator versus the shear and cascade theorems

[S13], `EFMW-Damped-Oscillator-Dimensionless-Invariants-2026-12-31.md:71` and `117-169`, gives `g(x) = e^-x sin(pi x)` and characteristic exponents `(-1 +/- i pi)/tau`.

That scalar underdamped ODE does not share the real triangular Gram operator in [S01] or [S02]. It also does not instantiate the symmetric-square identity at [S01], `TWOPASS_ANALYTIC_THEOREMS.md:339-354`. Scout result: NO_FORCED_LINK.

## Source register

Each public location appears once. File and line citations above resolve against these heads.

| ID | Public location |
|---|---|
| S01 | https://github.com/[REDACTED_SECRET:private_org_ref]/blob/321604cd325ade1267c5c096fa9281141131ca7f/studies/twopass-analytic-sufficiency-and-3d-cascades/TWOPASS_ANALYTIC_THEOREMS.md |
| S02 | https://github.com/Moissanite-Labs/train/blob/c86b4d67e346fba47eaf342078c7d3635af2d13b/studies/non-normal-ratchet-theory-of-capacity-expansion/EXPANSION_NON_NORMAL_RATCHET_THEORY.md |
| S03 | https://github.com/Foundation-0/continuum/pull/101#issuecomment-8229684206 |
| S04 | https://github.com/Foundation-0/continuum/pull/107 |
| S05 | https://github.com/0thernes/erdos142-folded-seam-25049/blob/v1.0.1/STATEMENT.md |
| S06 | https://github.com/Foundation-0/math0/blob/78daf2b1813fe076ca75a7c42f6d61619f291f7e/studies/three_ap_folded_seam_rate_580733_bound_2504481/MANUSCRIPT.md |
| S07 | https://github.com/Foundation-0/continuum/blob/c0f35dab73a16d5ab192cf0e0631540afb578397/studies/entropic-madelung-equilibrium/connections/CONNECTIONS.md |
| S08 | https://github.com/Foundation-0/continuum/pull/104#issuecomment-8183119255 |
| S09 | https://github.com/1337isnot1337/solved-conjectures/pull/3970 |
| S10 | https://github.com/Foundation-0/math0/blob/531433e4199ce2b4b975926d24c909f9d52448cd/studies/non-normal-contraction-ratchets-and-feedback-boundaries/NS_DEC31_BARE_OPERATOR_SPEC.md |
| S11 | https://github.com/evaccorp/spinorflow/issues/1 |
| S12 | https://github.com/evaccorp/spinorflow/commit/3cb46d2b99c83a5321d8b992242ffe33dbe2439f |
| S13 | https://github.com/enuminous/papers/blob/3bbc930f8a526a6093a6b467735605b7852d334f/EFMW-Damped-Oscillator-Dimensionless-Invariants-2026-12-31.md |
| S14 | https://github.com/Foundation-0/continuum/blob/f96a4a56d16ceaeb350e9a1917d6b0fda956b0d4/studies/entropic-madelung-equilibrium/CASCADE.md |
| S15 | https://github.com/Foundation-0/continuum/pull/102#issuecomment-8239548925 |
| S16 | https://github.com/enuminous/EFMW_Post156_Zoo_Audit/commit/12907c58c851b70be7a4d9c62547b9feacfb6bfe |
| S17 | https://github.com/1337isnot1337/solved-conjectures/pull/3975 |
| S18 | https://github.com/Foundation-0/continuum/pull/108 |
| S19 | https://github.com/Foundation-0/continuum/pull/110 |
| S20 | https://github.com/[REDACTED_SECRET:private_org_ref]/pull/71 |
| S21 | https://github.com/Foundation-0/math0/pull/589 |
| S22 | https://github.com/Foundation-0/math0/pull/613 |
| S23 | https://github.com/Moissanite-Labs/train/pull/11 |
