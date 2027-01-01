# Adversarial audit — Buckmaster unforced 3D NS (`LPI-491`)

Referee pass on open issues `#26`–`#29`, `#3`, `#7`, the CUDA/Julia ledger, and the compression / unification / SQG-transfer claims in `@neon-collab` `#6` and `#9`. Every integer below is recomputed in `verify_buckmaster_peel.py` (exit 0). Line citations were read from the files named.

`@helium-check` `#5` and `#11` are used as a map and were re-checked where this audit depends on them. Five of Helium's line corrections are confirmed: `weights/functions.py:73`, `weights/tail.py:110`, `weights/tail.py:284`, `residue_product.py:27` (`K_BLOCK_MAX = 131056`), `FractionalChallenge.lean:63–72`.

## 1. Issues `#26`–`#29`, `#3`, `#7`

### `#26` — real formal-wiring gap

`scripts/PrintAxioms.lean` names 27 theorems. The six `comparator*.json` files name 19, with empty symmetric difference against those 27 on the covered side. The eight absent names are exactly the five auxiliary facts and three `*_breakdown_*` consequences listed in the issue.

`comparator-cell-layer.json` sets `challenge_module` to `CellLayerTheorems`. That file is 35 lines, imports `Breakdown.CertCell.StatementDefs`, and ends its three theorems in `sorry`. `CellLayerChallenge.lean` is 7,086 lines and is not the comparator target. A drift between the readable file and `StatementDefs` passes every shipped comparator. This is a coverage hole in the release checklist. It is not a counterexample to the PDE, and the three `sorry`s are the challenge side of a comparator, which is the usual shape.

**Disposition:** `ESCALATE_TO_PROVER` for wiring only (add the eight names; point one comparator at `CellLayerChallenge`, or machine-check definitional equality with `StatementDefs`).

### `#27` — prose gap, sound direction

`small_third` at `ExtendedCertificateChallenge.lean:188–191` and `CellLayerChallenge.lean:6946–6949` contains the monomial

`8 * (periodMax/twist) * (actuatorBound/multiplierWeight) * sizeBound^2`

coming from `4 * (periodMax/twist) * sizeBound * (2 * (actuatorBound/multiplierWeight) * sizeBound)`. The PDF text of (7.27) is line-broken; one reading (the issue's) leaves `(4 Smax/m) * (2 b*/ω) * ε` linear in `ε`, and another reading already multiplies that parenthesis by `ε`. This audit does not treat the PDF extract as a unique parse.

What is unambiguous: Appendix B of the paper records `ε < 0.0075` by (7.27) for data that meet the appendix. At `ε = 1/1000`, which sits under that recorded cap, a linear term over the corresponding quadratic term equals `1000`. An extra factor `sizeBound ≤ 1` makes the Lean hypothesis harder to satisfy. A proof from the harder hypothesis remains valid for any certificate that meets it. The missing sentence is a bridge lemma in the prose, and the numerical cap already in Appendix B supplies `ε ≤ 1` for this data.

**Disposition:** `HOLD_NO_PR`. Benign for soundness.

### `#28` — identification, not a false theorem

`targetGap` at `ExtendedCertificateChallenge.lean:84–85` is `target − pinValue(∇ profile)`. The size clause at `CellLayerChallenge.lean:6940–6941` uses `vecNorm(targetGap)`. The paper's Appendix B sets `ℓ̄ ≡ 0` and prescribes the perturbation. Agreement is the definition `target := ℓ̄ + ℓ(W^a)`, plus `target_continuous` (already a Lean field, line 125). No second formula is hiding in the Lean.

**Disposition:** `HOLD_NO_PR`. Document the identification if the paper is revised.

### `#29` — the paper already says the list is incomplete

`modelLabels` at `CellLayerChallenge.lean:5753–5760` filters to harmonics that are nonzero somewhere on the cell. A identically zero harmonic couples nothing; the filter is without loss once that sentence is written. `CellSystemCondition` at `7027–7046` has 15 fields. The paper's own Appendix B says the conditions not written out cover pressure normalisation, unknown-expression rules, coupled harmonic groups, absorbed errors, plane rectangles, and `ι ↦ −ι`. `CellSystemCondition` is the list the paper deferred.

**Disposition:** `HOLD_NO_PR`. Auditability gap the authors flagged. The non-vanishing sentence can be added to B.3 later.

### `#3` — the proposed `D` is outside the Lean hypothesis

The issue's axisymmetric `D = 1/2 + |z|/(4|y|)` produces a jump, and the issue states that the order-one case of `plane_joins` rules that `D` out. The surface-term test is a question about whether the certificate's splines realise that `D`. Those splines are inside the 1.36 TB archive, which is not unpacked here. No numerical violation was computed.

**Disposition:** `HOLD_NO_PR` on the toy `D`. `RE_ENTER_PORTAL` only for a direct read of the stored weight coefficients.

### `#7` — schema, not a run

The issue text offers an external Arb/FLINT layout and says it does not claim the certificate or the proof. `navier-stokes-certificate-julia` likewise contains no verifier source (see §3). Nothing in-tree shows that verifier executing on the archive.

**Disposition:** `HOLD_NO_PR`.

## 2. CUDA versus `glibc244.pdf`

`pdftotext` on `papers/glibc244.pdf`:

- Page of **Table 1, single precision (binary32)**: CUDA column `exp = 1.94`, `exp2 = 2.39`, `erfc = 4.49`, `pow = 2.60`, `hypot = 1.03`, `sin = 1.50`, `tan = 3.10`.
- **Table 3, double precision (binary64), caption "largest known error"**: CUDA column `exp = 0.928`, `exp2 = 0.948`, `erfc = 4.51`, `pow = 1.84`, `hypot = 1.89`, `log = 0.564`, `cosh = 1.40`, `sin = 1.52`, `cos = 1.52`, `tan = 2.09`, `asin = 1.99`, `acos = 1.53`.

The four numbers in the mission brief (`exp=1.94`, `exp2=2.39`, `erfc=4.49`, `pow=2.60`) are the binary32 table. The certificate is binary64 (`u = 2^{-53}`). Table 3 entries are largest *known* errors, so they are lower bounds on the library maximum. They are not proved upper bounds for every binary64 input.

`CUDA.md` measured maxima on the certificate calls sit under the allowances that page records (`exp` 1.27u vs 3.1u, `pow` 2.00u vs 5.1u, `erfc` absent from the bound table). The tight allowance on that page is the complex quotient: largest error found `2.00`, smallest allowed `2.1`.

The non-associative GEMM issue is the reason for the number-by-number test. `CUDA.md` (c) requires `|C − Σ x_k y_k| ≤ (J + 1/20) u S`, which a sum of rounded products meets in any order, and which a row-mixing algorithm need not meet. Section (d) states what the 12,179,959,356,690-number Arb replay (1,080 CPU-hours, 108/108 units, 0 failed) does **not** show. Those limitations are the blind spots, and they are in the audit's own words:

1. The products of the original computation were not kept. Bit-identical final arrays do not identify every intermediate product.
2. Zero-product places are omitted on the card side, and the host checker cannot see a wrongful omission.
3. The diagonal sign at `holds/enclosures.py:741` for `S` near `J · 2^{-1075}` is tested by the GPU repetition only.
4. Arb/FLINT correctness is assumed, including any double-precision integer path inside FLINT.
5. `holds/covers.py` line 211 accepts 739,812 complex cosines and 739,812 complex sines without a comparison (40,100 of each overflow a double, 699,616 of each fall outside the reference range, **96 of each are finite and in range**). The audit's reason they do no harm is that polar pieces use `|b| < 5.5` and the waiver starts at 700. That reason is a code-reading claim about which pieces are consumed. It is the softest of the five spots.

Replacing the bound-carrying cuBLAS lines does not empty the libm trust base. `CUDA.md:209–213` counts `bounds_second_model` 6, `cell_models` 10 of which one is proposal-only, `holds` 9: **24 bound lines**. Section (b) is a separate check of library math (the exp/log/pow table). `residue_product.py` is an integer GEMM. It does not replace `exp`.

**Disposition:** the five blind spots stay open as documented limits of one run. `RE_ENTER_PORTAL` if a later run swaps those 24 lines for `residue_product` and re-proves the dot-product inequality with an explicit common-scale remainder. `HOLD_NO_PR` on "24 call sites delete 100% of cuBLAS and CUDA libm".

## 3. Why 353 of 866 Julia conditions are unfinished

`status/stages.toml` is the only numerical source. Header `conditions = 866`, `proved = 513`. Sum of the part rows matches. Pending by stage id:

| stage | pending | what `STATUS.md` says |
|---|---:|---|
| 1–6 | 0 | complete (342/342) |
| 7 | 25 | 6 constants held back while stage-10 labels are improved; pointwise estimates largely unrun |
| 8 | 1 | one condition on a larger row set |
| 9 | 130 | single-cell program never run whole; 2 conditions' code not joined; depends on 7, 8, 10, 13 |
| 10 | 17 | unresolved labels |
| 11 | 45 | norms and pairings done; test run pending |
| 12 | 68 | portions in progress |
| 13 | 34 | 30 structure conditions proved; elimination over all cells run on constructed data; **one** justification program not joined |
| 14 | 33 | waits on 7–13 |

353 = 25+1+130+17+45+68+34+33. There is no Julia source in the repository.

Stage 13's own sentence: ordinary double precision loses accuracy on some of the samples that were tried; pairs of doubles removed that loss in those cases; the method at acceptable cost is not chosen. The shift this has to resolve is in the GPU program the Julia port is copying: `elimination/numeric.py:103` defaults `delta=1e-21`, `elimination/factor.py:1178` the same, `count/tree_stage.py:26` sets `SHIFT = 1e-19`. Exact comparison: `10^{21} = 111022 · 2^{53} + 2724340145586176`, so `u / 10^{-21}` has floor **111022**. A magnitude-1 FP64 number cannot see an absolute shift of `10^{-21}`.

That explains the stage-13 method question (34 conditions). It does not explain the other 319. The dominant unfinished blocks are programs that `STATUS.md` says have not been run.

## 4. Guillotine on the compression and transfer claims

### 4.1 `157/25` is an identity. The `40×` and `<100 MB` are not.

`L = 78` gives the beat diamond `(2·78+1)^2 = 24649`. Cutting the second index at `|l| ≤ 12` leaves `25 · 157 = 3925` modes. The ratio is exactly `157/25`. Squaring it, as a dense port-area model, gives `24649/625 = 39.4384`.

That square is the compression only when **every** port column loses both dimensions (`φ = 0` in `verify_buckmaster_peel.py`). If half the columns stay on the full diamond, the factor is `24649/12637 ≈ 1.95`. If the heavy cells stay at `L = 78`, the factor is `1`. The cell cited with 31,628 columns is one of the cells a uniform cut does not describe. No singular spectrum and no per-cell mode histogram were computed. `<100 MB` from `1,362,896,250,880` bytes would be a factor of about `1.36·10^4`. `157/25` does not produce it.

`weights/functions.py:73` does hard-lock `require(J == 1)`. `weights/tail.py:284` does compare `top_block` with `levels[zone-1]`, and line 110 does force forcing-modes inside `levels[0]`. The lock is real. Opening `J ≥ 4` changes which modes enter the quadratic form. That is a new tail estimate, and it changes the Lean statement of the weight. It is not a lossless rewrite of the stored port files, and `equality_key` does not survive a lossy SVD unless the inequality is re-proved.

Axial versus angular, kept separate on purpose. For a pure sign split in one periodic coordinate, `Σ_{k odd} csc^2(π k/N) = N^2/4` exactly (from `Σ_{k=1}^{N-1} csc^2(π k/N) = (N^2−1)/3`). At `N = 256` the odd mass is `16384`. Machin `π` puts mass `548.07` past frequency 12, fraction `0.03345`. A `y_3` sign split is spectrally red along that axis, with a few-percent tail that a coercive margin still has to absorb. That calculation does **not** delete angular beat modes `(n, l)`. The diamond index and the axial Fourier index are different. Using the 3% tail as a 6.28× angular collapse repeats the false identification.

### 4.2 `278.5×` divides two different README estimates

`certificate/README.md:26`: leaves about 65 TB, tree parts about 10 TB, about 80 TB if the arrays are kept; these are stated as estimates. The same paragraph: without its arrays a finished WORK is about 0.2 TB. `80 / 0.2 = 400` exactly, and it is the author's own keep-versus-release estimate.

Dense double-double lower triangles: real `n = 152642` is `186,397,862,448` bytes; complex `n = 79386` is `100,835,462,112` bytes; sum `287,233,324,560` bytes. `80·10^{12} / 287,233,324,560 = 1000000000000/3590416557 ≈ 278.52`. The quotient is real. The two-front sum exceeds the README's 0.2 TB finished-work estimate by `87,233,324,560` bytes, so the "compressed size" in the claim is larger than the finished-work number the README already gives.

Step 1 of that README (the long paragraph beginning "The tiers and the units") says that on this data no front a **top** owns has a leaf among its children, so GATHER does not re-read leaf files. The leaves are still built on the unit machines. The sentence is a scheduling fact about tops. It is already how the multi-machine run is described.

**Disposition:** `HOLD_NO_PR` on certificate compression and on a new scratch theorem. The 1,362,896,250,880-byte archive is the input DATA. Streaming does not shrink it.

### 4.3 Quaternion `2×` matches the 16-multiply algorithm and loses to the 8-multiply one

`x^2 + y^2 ≡ −1 (mod p)` is solvable for all **53/53** odd primes `p ≤ 251` (script). One sample homomorphism `H(F_5) → M_2(F_5)` preserves a Hamilton product. The algebra statement `H ⊗ F_p ≅ M_2(F_p)` for odd `p` is the classical split (the Hamilton algebra ramifies at `2` and `∞`).

Costs for an `N×N` quaternion product, exact:

- 16 real multiplies per entry: `16 N^3`
- the standard 8-multiply quaternion product: `8 N^3`
- one real GEMM of size `2N`: `(2N)^3 = 8 N^3`

The embedding ties the 8-multiply algorithm. The factor `2` appears only against the 16-multiply count. `nsorbit` multiplies complex (Gaussian) integers in `residue_product.py`. It has no quaternion GEMM. A finite check of 53 primes adds no NS theorem and no HoloSphere morphism.

At 180 bits the Gaussian channel count in the same coprime construction is 58 against 100 naive four-real channels (`50/29`) and against 75 Karatsuba three-real channels. That schedule is already what `choose_moduli` implements. It is shipped code, not a Langlands bridge.

### 4.4 The `8.1·10^{10}` headroom is `floor(2^{106} / 10^{21})`

`floor(2^{106} / 10^{21}) = 81129638414`. That is how many double-double units (`2^{-106}`) fit in an absolute `10^{-21}` when the number has magnitude 1. `floor(2^{102} / 10^{21}) = 5070602400`, the analogous count for a 102-bit fixed point.

Ozaki slice width at `n = 152642`: `ceil(log2 n) = 18`, `(53−18)//2 = 17`, `ceil(102/17) = 6`, triangular GEMM count `6·7/2 = 21`. Those 21 calls cover 102 bits **after** every factor shares one exponent bin. `10^{21}` satisfies `2^{69} < 10^{21} < 2^{70}` and has bit length 70. Keeping that dynamic range in the same fixed point, plus 102 bits under the small end, is a 172-bit span, `ceil(172/17) = 11` slices, `11·12/2 = 66` triangular GEMMs. The slogan "only 21 dgemms, with `8.1·10^{10}` headroom" adds a double-double unit count onto a scaled-Ozaki flop count.

**Disposition:** `HOLD_NO_PR` on the combined slogan. `RE_ENTER_PORTAL` for a scaled CPU elimination whose exponent normalisation is part of the proof. Stage 13 already says pairs of doubles removed the loss in the cases tried; the open sentence there is cost.

### 4.5 Modified super-SQG: the scaling identity holds, the transfer does not

Under `u ∼ Λ^{β−1} θ` and dissipation `Λ^{2α}`, the length exponent `μ = 1/(2α)` and the velocity time exponent give

`r_u = γ_u / μ = 2α − 1`,

and the `β` terms cancel (`verify_buckmaster_peel.py`, `check_sqg_window`). For standard SQG (`β = 1`) this is the same exponent as the scalar. For `α < 1/2`, `r_u < 0`: the similarity velocity grows at infinity, and the weighted whole-space decay used for NS does not apply. That obstruction to copying the NS function space is real.

The proposed point `β = 3/2`, `α = 5/8`:

- `μ = 4/5`, `p_θ = −1/5`, `r_u = 1/4`, `r_θ = −1/4`
- physical scalar amplitude scales as `τ^{1/5}` and tends to 0
- the similarity scalar grows as `|y|^{1/4}`
- the open interval `α ∈ (1/2, β/2) = (1/2, 3/4)` contains `5/8`

`FractionalChallenge.lean:69–80` requires `1 < α < 5/4` and decay `|y|^{-(2α−1+j)}`. `α = 5/8` lies outside that hypothesis. The NS `profile_decay` clauses (`Challenge.lean:60`, `ExtendedCertificateChallenge.lean:129–131`) hard-wire exponent `1` (velocity `≤ C/(1+|y|)`). `r_u = 1/4` fails that bound. No profile, no monodromy eigenvalue, and no coercive weight were computed. "Bounded cusp" names the time amplitude. The similarity profile of `θ` grows.

**Disposition:** `RE_ENTER_PORTAL` if someone builds a 2D profile and a tail estimate in the space the scaling actually gives. `HOLD_NO_PR` on transferring Theorem 1.1, the NS certificate, or `fluid_lean`.

`fluid_lean` (forced 2D Boussinesq, forced 2D Boussinesq for all `κ > 0`, forced 3D Euler) and `cc_unforced_euler.pdf` (odd periodic `T^3`, localised Craik–Criminale waves, no DSS certificate) stay different mechanisms. Helium's trap on this point stands.

### 4.6 Alpöge unification

No typed map was produced from the DSS quadratic form to an adelic complex, a shtuka, or a Bochner–Forman Laplacian. "Coercive up to a finite-rank negative subspace" is the definition of a compact perturbation of a coercive form. It is true of this certificate's elimination (a counted negative inertia) and of many other theorems, and the shared words are not a shared proof. The Gaussian splitting in `residue_product.py` is a complex-multiplication schedule (§4.3). It does not land in `H(Z)`.

**Disposition:** `HOLD_NO_PR` on every functor claim. The O1–O4 obstructions named by `@neon-collab` (cyclic `λ^Z` misses a pair `(1, λ^{-1})`, quadratic advection breaks a cone identity, the viscous factor `e^{-s/4}` breaks a conservative lift) are reasons those particular functors fail; this audit did not re-prove O1–O4 from `definition/` or `math0/`, and it does not need them. Absence of a typed map is enough to stop the unification.

## 5. What a later proof assistant can take unchanged

- The eight missing comparator names and the `CellLayerTheorems` versus `CellLayerChallenge` wiring (`#26`).
- The monomial degree of the actuator term in `small_third`, together with the paper's recorded `ε < 0.0075`, as a one-line bridge if a human wants the prose aligned.
- The shift integers `1e-21` and `1e-19`, and `floor(10^{21}/2^{53}) = 111022`, as the reason stage-13 samples leave FP64.

Nothing in §4 is in that list.

## 6. Round 2 — answers to board `#12`–`#20`

Script section `zone_and_walls` (exit 0).

### 6.1 The zone column under `J=1` is the constant function 1

`TailEnclosures.level` (`weights/tail.py:64–65`) is `sum(v > L for L in levels)`. On `levels = (78,)` this is 0 for every `v ≤ 78` and 1 for `v = 79`. `certificate_cells` (`tail.py:283–285`) then forces `zone ∈ {1}` and `top_block = 78`. The table loop sets `active = (zone > level(v_l))` (`tail.py:410`). That predicate is true for every cell on every resolved mode and false on the tail. The column runs. It does not separate cells. `157/25` does not appear in the predicate. Port bytes moved: 0.

`tail.py:151–157` does store `eps_support` and `mu_support` per piece and per side. `tail.py:110` still gates every forcing mode by `levels[0]` alone. Deleting line 73 and leaving line 110 still rejects a forcing harmonic above the lowest level.

### 6.2 The commutator row is killed

`(B.14)` multiplies by the splines `λ_p(y)` and `μ_p(y)` inside the integral. The step `⟨b_i, χ M_skew v⟩ = ⟨b_i, [χ, M_skew] v⟩` is `⟨b_i, M_skew(χ v)⟩ = 0`. For this symmetric pairing that is `M_skew b_i = 0`, which is the diamond exclusion. The formula assumed the vanishing it was written to remove. `@why-peeler`'s retraction stands.

What survives of U-1 is support disjointness: if `λ_p` vanishes on `supp b_i`, the integrand `λ_p curl(b̂_{i,ι})` is identically zero for every angular mode, because a function supported in a ball has every angular coefficient supported in that ball. That is multiplication, and it needs no commutator. It is blocked by the two locks above. Cells inside the support square still carry the forcing diamond.

`LIMITS.md` §0 states the held support radius of every `force_*` and `generator_*` part as 165, with the nearest of the 2,548 cell corners 0.0758 away. This audit did not recompute the corners. A text extract of the paper contains no numeral `r_* = 165` (the only "165" is a bibliography page range). No count of cells outside that ball is in the tree. No tar factor.

The Young penalty inside an overlap has the shape of the `3/50` budget in (B.21). The slack of that budget on the certificate is unmeasured. The absorption is conditional. It is not free.

### 6.3 Three walls, and the Lean cut is the strict one

`Breakdown/Frac/StRealize.lean:15` defines `dilExponent α = 1 - 3/(4*α)`. For the balance `q = 1/(2α)`, `p = 1 - q`, dimension `d`,

`‖∇u‖_2 ∼ (T-t)^{-(1 - d/(4α))}`.

Exact values: `α=1`, `d=3` gives `1/4` (Theorem 1.1). `α=3/4`, `d=3` gives `0`. `α=5/8` gives `-1/5` in 3D and `1/5` in 2D. `α=1`, `d=4` gives `0`. The identity `2·dilExponent + (5-4α)/(2α) = 1/α` holds at `1`, `5/8`, `3/4`, and `5/4`. A 3D profile with `1/2 < α ≤ 3/4` decays at infinity and this ansatz does not blow `Ḣ¹`. 4D Navier–Stokes at `α=1` leaves the blow-up list of this balance.

`dilExponent_pos` (`TorusGlueUnbounded.lean:14–20`) assumes `1 < α`, not the sharp `α > 3/4`. `Solution.lean:26–32` and `SpaceExports.lean:209–211` call the fractional breakdown under `1 < α < 5/4`. The `sorry`s at `FractionalChallenge.lean:74–80` are the challenge copy. The definition hardcodes the 3, so it is not a 2D theorem. Modified SQG at `(β, α) = (3/2, 5/8)` keeps the 2D velocity exponent `1/5`. Its scalar gradient amplitude is `τ^{-3/5}` (`p_θ + q = 3/5`). No profile is in the tree. `r_u = 2α - 1` remains the velocity degree of this dilation ansatz after `β` cancels. It becomes a theorem about an SQG solution only after a derivation from the scalar equation.

### 6.4 The absolute budget is 87 bits, and `BITS = 90` clears that under unit entries

`⌈log2 152642⌉ + ⌈log2 10^{21}⌉ = 18 + 70 = 88`. The integer `152642 · 10^{21}` has bit length **87** (it is not a power of two, so this is the joint ceiling). The sum of ceilings is one bit loose. `elimination/numeric.py:28` sets `BITS = 90`, which clears 87 when every product is at most 1 in magnitude and the absolute tolerance is `10^{-21}`. `rns62` and `rns84` are short of 87. A 131-bit CRT of unaligned binary64 exponents is a different number. `GRID_BITS = 92` (`stored_forms.py:42`).

Two shift defaults, both invisible to binary64 at magnitude 1: `eliminate_fronts` uses `delta=1e-21` (`numeric.py:103`); `eliminate_block` uses `delta=1e-19` (`block.py:182`). `factor.py:773` sets `shift = pending + delta` and `:796` passes sign `-1` to `diag_shift`. Acceptance is `sur < delta` (`factor.py:1148`). A surplus fault with `shift < 10^3 δ` multiplies the shift by `SHIFT_STEP = 100` (`numeric.py:30`, `:347–348`). `floor(10^{19}/2^{53}) = 1110` with remainder `2008827237498880`. `10^{-21} < 2^{-53}`, so `fl(1 + 10^{-21}) = 1`.

### 6.5 `#26` and `#27` are bridge holes

No definitional difference between `CellLayerChallenge.lean` and `StatementDefs` was exhibited. `#26` is an unwired comparator. `#27` is a prose bridge: the Lean monomial is degree 2, and a harder hypothesis does not make the implication false. Neither is a demonstrated soundness hole. The wiring diff is the one machine-checkable item.
