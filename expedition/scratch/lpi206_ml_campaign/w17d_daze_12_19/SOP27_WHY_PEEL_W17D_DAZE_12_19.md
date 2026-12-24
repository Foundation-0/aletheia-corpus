# SOP-27 · Why peel: DAZE, state production and two measures

20 December 2026. Read with the [technical report](REPORT_W17D_DAZE_12_19_PEEL.md), [verifier results](verify_w17d_daze_12_19.json), [Lean controls](LEAN_SHAPE_W17D.txt), and [SOP-19 interposition](SOP19_W17D.json). The report ends after its operator-domain section; it does not contain the full derivation of every claimed asymptotic. The archive is inspected source, not a rebuilt proof.

## Depth 1–5: Image 1

1. **Why does a fixed arithmetic rule not yet prove confinement of zeta zeros?** Let $Z(s)$ mean $\zeta(s)=0$, $K(s)$ a nonzero state in the specified full operator domain killed by the full operator, and $L(s)$ the critical-line condition. The alleged confinement is $K\Rightarrow L$. To conclude $Z\Rightarrow L$ one also needs $Z\Rightarrow K$, or an equivalent off-line contradiction. The assignment $(Z,K,L)=(1,0,0)$ satisfies confinement but not the desired conclusion; it is a logical countervaluation, not a claimed zeta zero.
2. **Why is a fixed divisor insufficient?** The scalar $b^*(s)=\zeta(s)/\zeta(s+1)$ has the zeta divisor in the open strip; the compensated totient construction and the rank-one scalar determinant are meaningful. Neither by itself identifies the determinant kernel with a state obeying every row and the domain of the independently confined operator. A bijection also needs the reverse implication and multiplicity registration.
3. **Why did Point 3 go wrong?** Assuming both $\zeta(\rho)=0$ and $\Re\rho\ne1/2$ for the same fixed zeta function is a legitimate proof by contradiction; no definition or coefficient changes. The assistant's apology treated that hypothesis as an impermissible change and invoked RH as true to reject it. That reverses the reductio and assumes the conclusion instead of deriving a contradiction. This describes the visible response, not its private motives.
4. **Why is the missing bridge concrete?** `NativeABSelbergRoot.lean` calls `occupiedFrameAgreement_of_gateZero`; in `RootCollisionAssembly.lean` lines 125–127 its attempted producer ends by restating the existential `show ∃ eta : PrimeBoundary, eta ≠ 0 ∧ allPrimeStoneFlight rho eta = allPrimeHalfDensityFlight rho hs.le eta`. It supplies neither witness nor equality. At $\delta=\Re s-1/2>0$ the two coordinate multipliers differ by at least $1-2^{-\delta}$ in norm, so approximate agreement on unit vectors also fails for a fixed strict-right parameter. The isolated Lean control confirms `show E` leaves `E` unsolved; it does not compile the DAZE archive.
5. **Why can't a finite cut or geometric drawing silently close the bridge?** The report states the PNT obstruction: the squared cut norms of the explicit `nativeABUniqueOccupiedMode` coordinates are unbounded for each fixed $1/2<\Re s<1$, regardless of whether $s$ is a zero. Thus the uniform boundedness condition appearing in `NativeABHamiltonian.lean` 4498–4505 cannot be discharged for those coordinates in that region. The report does not supply the full PNT derivation, and the verifier's symbolic primitive check is not an independent proof of that asymptotic. Separately, the PDF's weighted angular average is a projected trace, whereas a literal 2D point interaction requires a singular-domain construction and mixes angular modes. The third-mode test gives $\langle\phi_3,\phi_1\rangle=0$ but $\phi_3(0)\phi_1(0)=1/\pi$: the traces are different.

## Depth 1–5: Image 2

1. **Why do two plausible half-power stories differ?** Specify the measure. Uniform angle yields $V=\cos^2\theta\sim\mathrm{Beta}(1/2,1/2)$ with density $dv/(\pi\sqrt{v(1-v)})$; uniform $U\in[0,1]$ gives $V=U^2$ with density $dv/(2\sqrt v)$.
2. **Why does that matter for Pascal moments?** Their moments are respectively $\binom{2n}{n}/4^n$ and $1/(2n+1)$. Already at $n=1$ they are $1/2$ and $1/3$, a gap of $1/6$; at $n=2$ they are $3/8$ and $1/5$, gap $7/40$. The exact rational checks cover $0\le n\le128$; the symbolic identities explain the general formulas.
3. **Why do their transforms differ?** For $t>0$, the arcsine transform is $e^{-t/2}I_0(t/2)$, while the uniform-square transform is $\sqrt\pi\,\operatorname{erf}(\sqrt t)/(2\sqrt t)$. Both equal one at $t=0$ by continuation. At $t=1$, the recorded values are approximately $0.64503527044915$ and $0.74682413281243$, respectively. A Bessel expression requires the arcsine measure, not the uniform-square measure.
4. **Why do $1/2$ and $\sqrt\pi$ recur?** The Gaussian integral gives $\Gamma(1/2)=\sqrt\pi$. Theta inversion $\vartheta(t)=t^{-1/2}\vartheta(1/t)$ and the Mellin weight $t^{s/2-1}$ produce the reflection $s\leftrightarrow1-s$, centered at $1/2$. These are related through Gaussian scaling, but $\Gamma(s/2)$ at the reflection center is $\Gamma(1/4)$, not $\Gamma(1/2)$; the half-gamma value cannot simply be substituted there. Reflection alone locates a symmetry axis, not the zeros.
5. **Why is the artwork's curvature an independent exact layer?** With $G=\sqrt{r^2+a^2}$, the helicoid and catenoid share $dr^2+G^2d\vartheta^2$, hence $K=-G''/G=-a^2/(r^2+a^2)^2<0$. For $a=e^{-\pi}$ the neck curvature is $-e^{2\pi}\approx-535.4916555$. This geometric identity does not establish a point-interaction domain or a zeta-to-state correspondence.

## T1–T4 false-bedrock sieve

Tags apply to the *stated proposition*, not an entire research program. `CERTIFIED_BEDROCK` means the limited identity or control is supported by the listed evidence; `FALSE_BEDROCK_SUSPECT` means the advertised inference is unsupported or contradicted in the stated form; `OPEN_BOUNDARY` identifies an unproved bridge or unavailable source.

| Test | Proposition and evidence | Strict Law-4 tag |
|---|---|---|
| T1 — propositional load | $K\Rightarrow L$ alone entails $Z\Rightarrow L$: Lean's axiom-free `counter` and the verifier's unique $(1,0,0)$ countervaluation refute this inference; `enough` checks composition when $Z\Rightarrow K$ is supplied. | `FALSE_BEDROCK_SUSPECT` |
| T2 — measure identity | Central-binomial moments belong to arcsine, while uniform square has $1/(2n+1)$; exact first moments $1/2$ vs $1/3$, and the two $t=1$ transforms differ. Symbolic and finite checks certify these specific identities. | `CERTIFIED_BEDROCK` |
| T3 — local geometry and domain | The curvature formula is symbolically checked; the report's explicit third-mode test separates point evaluation from angular projection. These facts do not construct the infinite singular operator. | `CERTIFIED_BEDROCK` |
| T4 — closure and cross-transfer | The producer ends at an unsolved existential; the report asserts unbounded native cut norms on $1/2<\Re s<1$. The precise missing TeX ranges, named meridional theorem, infinite-domain construction, and transferable cross-project bridge remain unverified. The recorded 1,183 checks are scoped and do not replay DAZE or prove RH. | `OPEN_BOUNDARY` |

## Puzzle-artwork synthesis and SOP-19 cross-pollination

The artwork joins arithmetic, Gaussian scaling, geometry and spectral confinement. The seams are the point: matching a scalar divisor to a full-domain state, and matching the measure to its transform. Exact pieces can be retained while the global closure remains open. The SOP-19 interposition reports 4 of 7 pillar matches and treats hits as candidates requiring exact operator transfer or obstruction, not as proofs of transfer.

| Candidate | Honest verdict and required bridge |
|---|---|
| `continuum` | `OPEN_BOUNDARY`: the common Gaussian, scaling and $\pi$ vocabulary suggests a comparison, but no exact map from its objects to the DAZE state/domain is established in these artifacts. |
| `lsernau/abc-lean` | `OPEN_BOUNDARY`: no replay or theorem-level transfer is recorded; identify the exact source, hypotheses, and a type-correct map before claiming a result. |
| `lsernau/grh-lean` `IsCutBessel` | `OPEN_BOUNDARY`: a named cut-Bessel framework is a candidate, not a uniform bound for these DAZE prime coordinates. The report's PNT obstruction specifically blocks that bound for this representation; it does not refute GRH or every alternative representation. No GRH project was replayed. |
| `math0` | `OPEN_BOUNDARY`: SOP-19 finds formal-math/spectral-inertia candidates, but matching terms do not identify a common operator, domain, or theorem. No transfer has been verified. |

## Constructive Feedback for the DAZE Peer

The fixed arithmetic family, the scalar continuation and divisor, the Pascal identities, the Gaussian normalization, and the negative curvature calculation are sharp pieces worth preserving. The distinction between a projected trace and a surface point also gives a productive way to compare the PDF and image models without conflating them.

Please keep the two pushforward measures separate: $dv/(2\sqrt v)$ yields the error-function transform, while the arcsine density $dv/(\pi\sqrt{v(1-v)})$ yields $e^{-t/2}I_0(t/2)$. Your assistant's Point-3 apology rejected a valid same-function reductio; the task is to prove the contradiction, not to rule out the assumption by invoking the desired conclusion.

For the current native coordinates, the report's PNT analysis says $\|\texttt{nativeABPrimeSection}\|^2$ is unbounded as the cut grows for every fixed $1/2<\Re s<1$. That is an obstruction to the exact uniform cut-norm condition in `nativeABUniqueOccupiedMode`, not a statement about all possible state representations. A reviewable closure test would supply the missing TeX edition and `DAZEConcordanceMeridionalRestriction.lean`, restore the archive's absent `DAZE.lean` root, and compile the actual declarations. In `RootCollisionAssembly.lean`, provide a nonzero witness and prove the full flight equality from the zero under explicit hypotheses, or give another rigorously defined full-domain zero-to-state map with its remaining rows and multiplicity registration. State the norm and domain estimates for the chosen representation, and explain how they avoid the displayed native-coordinate obstruction.

## Evidence boundary

The pinned `daze-core-2026-12-19.tar.gz` has SHA-256 `e2d4de138acc5447b6a61ef664445bc5c733d6bc952fcdf18950def735aa06d8`: 236 entries, 115 ordinary files, 100 DAZE modules plus `lakefile.lean`. The requested TeX edition and named Lean file/theorem are absent; the report says the configured root `daze/DAZE.lean` is absent. The 53-page 12-18 PDF is a different identified edition. No DAZE, abc or GRH build/replay, infinite-operator proof, RH proof, or validation of the missing edition is claimed. [Receipt](RECEIPT_W17D_DAZE_12_19.md).
