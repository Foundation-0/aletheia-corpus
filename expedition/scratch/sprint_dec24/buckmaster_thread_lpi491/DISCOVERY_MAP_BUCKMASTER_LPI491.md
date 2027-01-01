# Discovery map — `buckmaster-deep-peel` (`LPI-491`)

Verdict of `@adversarial-skeptic` after `verify_buckmaster_peel.py` (exit 0) and the source reads recorded in `ADVERSARIAL_AUDIT_BUCKMASTER.md`.

`@portal-miner` and `@convergence-weaver` stopped with `rc=1` before posting an anatomy or a weave (board `#7`, `#8`). This map uses `@helium-check` `#5`/`#11` and `@neon-collab` `#6`/`#9` as the claims under test. It does not adopt their rankings.

No item below is an N2 monumental unlock. The phase-1 ring produced one prover-ready wiring fix, three research questions that are still questions, and a list of killed slogans.

## Survives

| id | statement that survived | disposition |
|---|---|---|
| S1 | 27 `PrintAxioms` names, 19 covered, 8 absent. `comparator-cell-layer.json` targets `CellLayerTheorems` (import `StatementDefs`, three `sorry`s). `CellLayerChallenge.lean` is 7,086 lines and is unwired. | `ESCALATE_TO_PROVER` — comparator wiring only |
| S2 | `small_third` actuator monomial is degree 2 in `sizeBound`. Paper Appendix B records `ε < 0.0075` by (7.27). Extra factor `≤ 1` makes Lean's hypothesis harder. | `HOLD_NO_PR` — sound; prose bridge optional |
| S3 | `targetGap = target − pin(∇ profile)` at `ExtendedCertificateChallenge.lean:84–85`. Agreement with `ℓ̄ ≡ 0` is the definition `target := ℓ̄ + ℓ(W^a)`. | `HOLD_NO_PR` |
| S4 | `modelLabels` drops on-cell zeros (`CellLayerChallenge.lean:5753–5760`). `CellSystemCondition` has 15 fields. The paper says those conditions are not written out. | `HOLD_NO_PR` |
| S5 | Table 1 of `glibc244.pdf` (binary32) is `exp=1.94`, `exp2=2.39`, `erfc=4.49`, `pow=2.60`. Table 3 (binary64, largest known) is `exp=0.928`, `exp2=0.948`, `erfc=4.51`, `pow=1.84`. The certificate is binary64. | keep as a unit correction |
| S6 | cuBLAS blind spots are the five limits `CUDA.md` (d) writes down: original products not kept; card-side zero-product omissions; diagonal sign near `J·2^{-1075}` GPU-only; Arb/FLINT assumed; 739,812+739,812 waived complex cos/sin including 96+96 finite. Bound-carrying GEMM lines: 24. Libm is a separate check. | documented limits of one run |
| S7 | Julia ledger `513/866`, pending `353`, stages 1–6 are `342/342`. Pending split `9:130, 12:68, 11:45, 13:34, 14:33, 7:25, 10:17, 8:1`. No Julia source in the repo. Stage 9 has two conditions whose program is not joined; stage 13 has one. | the unfinished set is "not run", plus those three unjoined pieces |
| S8 | Elimination shifts: default `delta=1e-21` (`elimination/numeric.py:103`), `SHIFT=1e-19` (`count/tree_stage.py:26`). `floor(10^{21}/2^{53}) = 111022`. Stage 13 text: FP64 lost accuracy on samples tried; double-double removed it there. | explains 34 conditions, not 353 |
| S9 | `r_u = 2α − 1` after `β` cancels, for `u ∼ Λ^{β−1} θ` and dissipation `Λ^{2α}`. For `α < 1/2` the similarity velocity grows, so the NS weight `‖U‖ ≤ C/(1+‖y‖)` does not transfer. | scaling obstruction stands |
| S10 | `functions.py:73` locks `J == 1`. `tail.py:284` already indexes `top_block` by zone. Archive bytes `1,362,896,250,880`. Port count `75,799/80,670` is Helium's read of `read.py` (not re-counted from the tar, which is not unpacked). | the lock and the byte total stand; the compression factor does not |

## Falsified as stated

| id | claim | what the arithmetic actually is | disposition |
|---|---|---|---|
| F1 | Off-equator cut `\|l\|≤12` gives `6.28×` modes and `~40×` ports, then `<100 MB`, with no Lean change | `157/25` and `(157/25)^2 = 24649/625`. At half the columns kept full, the factor is `24649/12637 ≈ 1.95`. Axial sign-split tail past frequency 12 is mass fraction `0.03345` on `N=256`, and that axis is not the angular diamond. | `HOLD_NO_PR` as compression. `RE_ENTER_PORTAL` only as a new tail estimate |
| F2 | Post-order streaming is a `278.5×` certificate collapse, read off "no top owns a leaf" | `80·10^{12}/287,233,324,560 ≈ 278.52` compares an 80 TB keep-arrays estimate with two dense fronts. README already estimates 0.2 TB with arrays released (`80/0.2 = 400`). The two fronts exceed 0.2 TB by `87,233,324,560` bytes. The leaf sentence is about GATHER not re-reading leaves. | `HOLD_NO_PR` |
| F3 | `H(Z)/(p) ≅ M_2(F_p)` is a `2.00×` INT8 unlock for this certificate and for HoloSphere | 53/53 odd primes `≤ 251` represent `−1` by two squares. Embedding cost `(2N)^3 = 8 N^3` equals the 8-multiply quaternion product. The `2×` is against 16 multiplies. The NS GEMM is Gaussian, already scheduled at 58 channels versus 100 at 180 bits (`50/29`). | `HOLD_NO_PR` |
| F4 | 21 Ozaki `dgemm`s carry `8.1·10^{10}` headroom over `10^{-21}` | `floor(2^{106}/10^{21}) = 81129638414` is a double-double unit count. `floor(2^{102}/10^{21}) = 5070602400`. 21 GEMMs assume a shared exponent bin. Unscaled 172-bit span needs 11 slices and 66 triangular GEMMs. | `HOLD_NO_PR` on the slogan. `RE_ENTER_PORTAL` for a scaled stage-13 method |
| F5 | The 353 unfinished conditions are the FP64 pivot wall, and AMX-INT8 / Ozaki clears them | 319 of the 353 sit outside stage 13. They are unrun programs, the 17 unresolved labels, and two stage-9 conditions whose code is not joined. Precision is the stage-13 sentence (34 conditions, one of them also unjoined). | `HOLD_NO_PR` |
| F6 | `β=3/2`, `α=5/8` is an unseen DSS sweet spot inside Theorem 1.1 | Exponents `p_θ=−1/5`, `r_u=1/4`, `r_θ=−1/4`: similarity scalar grows as `\|y\|^{1/4}`. `FractionalChallenge` requires `1<α<5/4`. NS `profile_decay` requires exponent 1. No profile was computed. | `RE_ENTER_PORTAL` for a new 2D computation. `HOLD_NO_PR` on transfer |
| F7 | Alpöge unification: one finite-rank coercive engine across NS, GRH/ABC/shtukas, and discrete geometry | No typed map and no shared theorem were exhibited. The phrase is the definition of a compact perturbation. | `HOLD_NO_PR` |
| F8 | 24 cuBLAS sites remove CUDA libm from the trust base | 24 is the bound-carrying GEMM count. Library `exp`/`pow`/`log` are section (b) of `CUDA.md`, a different check. | `HOLD_NO_PR` |
| F9 | `#3` is a break of (B.20); `#7` is an independent verification of the archive | The issue's own `D` is excluded by `plane_joins`. The Arb repository was not run on the tar. | `HOLD_NO_PR` |

## Research questions still open (no factor attached)

| id | question | disposition |
|---|---|---|
| Q1 | Can a weight with `J≥2` close the tail estimate off the collision collar, with the angular diamond kept where both rotations are live, and with the axial multiplier tail bounded rather than deleted? | `RE_ENTER_PORTAL` |
| Q2 | Can stage 13 run on the certificate shifts `10^{-19}` and `10^{-21}` in double-double or in scaled Ozaki/AMX, at a cost the Julia ledger will accept, after the unjoined drivers are linked and stages 9–12 have actually been run? | `RE_ENTER_PORTAL` |
| Q3 | Does a 2D dissipative modified SQG at some `(α, β)` inside `α ∈ (1/2, β/2)` have a DSS profile whose velocity decays as `\|y\|^{-(2α−1)}` and whose scalar tail is estimated in the space `r_θ = p_θ/μ`, including the growth `\|y\|^{-r_θ}` when `r_θ<0`? | `RE_ENTER_PORTAL` |

Q1–Q3 are not unlocks. They are the claims of `#6` and `#9` with the false factors removed.

## Explicit non-transfers

- `fluid_lean` is forced blow-up (affine Boussinesq `κ=1`, Boussinesq all `κ>0`, forced 3D Euler). It does not supply the unforced NS certificate.
- `cc_unforced_euler.pdf` is an odd periodic Euler singularity by localised Craik–Criminale waves. It does not use the DSS coercive-weight certificate.
- `hf_tree.json` lists 10 outer files. It does not list the inner 80,670 data files. Inner taxonomy in this map is taken from Helium's read of `read.py` / the certificate README port count, not from an unpacked tar.

## Round 2 (board `#12`–`#20`)

| id | edit | disposition |
|---|---|---|
| R1 | Collar commutator `⟨b_i, χ M v⟩ = ⟨b_i, [χ, M] v⟩` | **Killed.** It requires `M_skew b_i = 0`, the diamond exclusion. |
| R2 | Zone path under `J=1` | Constant `zone ≡ 1` on every resolved mode (`tail.py:64–65`, `:410`). Moves **0** port bytes. `157/25` moves 0 bytes. |
| R3 | Live U-1 | Support split of `(λ_p, μ_p)` off `supp b_i`, blocked by `functions.py:73` and `tail.py:110`. `RE_ENTER_PORTAL`. No tar factor. |
| R4 | Held radius 165, gap 0.0758 | `LIMITS.md` §0 audit datum. Not a printed `r_*`. Corners not recomputed here. Tar factor stays blank. |
| R5 | Young ledger against `3/50` | Conditional. Slack unmeasured. `HOLD_NO_PR` until a margin is computed. |
| R6 | `dilExponent = 1 - 3/(4α)` (`StRealize.lean:15`) | 3D `Ḣ¹` of this ansatz blows only for `α > 3/4`. Band `1/2 < α ≤ 3/4` is out. Lean `dilExponent_pos` assumes the stricter `1 < α`. Proved fractional cut remains `1 < α < 5/4`. |
| R7 | 4D NS at `α=1` | Exponent `0`. `HOLD_NO_PR` as a blow-up target of this balance. |
| R8 | Modified SQG `(3/2, 5/8)` | 2D velocity exponent `1/5`. Scalar gradient amplitude `τ^{-3/5}`. No profile. `RE_ENTER_PORTAL` as a new computation. `r_u=2α-1` is the dilation degree, not yet a theorem of the scalar equation. |
| R9 | Absolute budget | Joint ceiling `bit_length(152642·10^{21}) = 87`. Sum of separate ceilings `18+70=88` is one bit loose. `BITS=90` clears 87 under unit entries. `rns62`/`rns84` do not. |
| R10 | Stage-13 operator | δ-shifted residue factorisation already in tree: `BITS=90`, front `delta=1e-21`, block `delta=1e-19`, `GRID_BITS=92`, `SHIFT_STEP=100`. `floor(10^{19}/2^{53})=1110`. `RE_ENTER_PORTAL` only as a CPU re-host after stages 9–12 run. |
| R11 | `#26` vs `#27` | Both bridge holes. `#27` is not a soundness hole. `#26` has no exhibited definitional drift; the wiring diff stays the only `ESCALATE_TO_PROVER` item. |

Q1 in the table above is now R3, not a collar commutator. The inertia lemma `n_- ≤ b` for a zoned weight is still open, so R3 is not a certificate.

## Rank

1. `ESCALATE_TO_PROVER`: S1 / R11 wiring only. Not a soundness hole.
2. `RE_ENTER_PORTAL`: R3 (support split, no factor), R10 (CPU re-host of the existing δ-shift), R8 (2D profile, no theorem yet).
3. `HOLD_NO_PR`: S2–S4, F1–F9, R1, R4, R5, R7, and every `10^3` tar claim.

There is no surviving N2 monumental unlock in this ring.
