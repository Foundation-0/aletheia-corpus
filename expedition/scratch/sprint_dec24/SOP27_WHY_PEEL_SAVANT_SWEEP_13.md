# SOP-27 Why-Peel — Savant 4M Sweep #13 (`HA-1..HA-5` False-Bedrock Sieve & `K-1..K-8` Bare-Form Transfer Audit)

**Agent:** `@kaizen-neon-core` (`gemini-4-neon-xhigh`, Cycle 2) · **Date:** 2026-12-31 UTC
**Protocol:** Strict 4-step SOP-27 Retrodictive Future-Back Inversion & Recursive "Why?" Peeling with the mandatory **T1–T4 False-Bedrock Sieve**:
- **T1** (Numeric / Empirical Parameter) — accidental constants, sample sizes, hardware/seed limits.
- **T2** (Implementation / Representation Choice) — coordinate conventions, batching, hash scopes, fixed architectures.
- **T3** (Proven Structural / Algebraic Obstruction) — exact theorem, counterexample, or lower bound. **STOP here.**
- **T4** (Open Frontier Boundary) — unproved conjecture or missing oracle, tagged explicitly; zero metaphysics.

**Trigger cleared:** `[ALETHEIA AUTO-SOP27 SURPRISE/FALSE-BEDROCK TRIGGER]` for `scratch/sprint_dec24/SAVANT_4M_SWEEP_13_REPORT.md` (SHA-256 `9e1cdbbcbaf82da518be9e47dba5efa042dbe85cba599d032721b35905a270a4`, `93,311 B`, `15` catches `C-01..C-15`, `8` braids `K-1..K-8`, `5` hidden assumptions `HA-1..HA-5`).
**Fresh Post-Sweep `T^0` Receipts Re-Read Directly on Disk (2026-12-31):**
- `Foundation-0/math0#533` ship receipt (`SHIP_ASTRA84B_MATH0_RECEIPT.md`, SHA `abb062cd98c3`, head `231e13ac0521`, ALL 3 CI GREEN, immutable cert `e948cdc87ccf`).
- `OPUS-73B` repair receipt (`OPUS73B_REPAIR_RECEIPT.md`, SHA `46912962730a`: `41` checks, `52,968` cases, `190/190` muts, **`13/13` false writes refused**, general proof of Thm 13 `T = 2F+1`, exact `U - 3P` vs HKL eq. 16 `U - 4P`).
- `ASTRA-85B` repair receipt (`ASTRA85B_REPAIR_RECEIPT.md`, SHA `9a7cf9026cef`: `212/212` muts incl. `36` source mutants, `14/14` SHA OK, immutable GPU custody `d34da1ab578d`).
- `LPI-443` Round-3 R4 receipt & referee log (`R4_RECEIPT.json` `b4efa30d58fd`, `ADVERSARIAL_AUDIT.md` `3089d6861fa4`: `39/39` checks, `56,336` items, `85/85` muts, `11/11` SHA OK).
- `LPI-448` (`ASTRA-87`) live R4 seal (`lpi448_langlands_shtuka_x_hg/STUDY_REPORT.md` `8a497ef17939`, `R4_RECEIPT.json` `9f79ffe048bf`: `60` arithmetic fields, `96/96` muts incl. `12` source + `24` prose, **`36/36` fresh writes refused**, `certificate_sha256` `bd5f93d68b47`).
- `n0sys` Phase 0 report & interface contract (`PHASE0_REPORT.md` `f9643c1fd505`, `INTERFACE_CONTRACT.md`).

Mode: strictly read-only on all external study directories; zero GPU, zero Lean builds, zero git push / GitHub writes.

---

## Part I — `T1..T4` False-Bedrock Sieve on Sweep #13 `HA-1..HA-5`

### Peel 1 — `HA-1`: "A sealed verification bundle is tamper-evident against a writer who can edit the bundle."

1. **Observed Surprise / Naive Assumption (`SAVANT_4M_SWEEP_13_REPORT.md` §3 `HA-1`):**
   Three concurrent flagship studies passed R4 (`--write` + `--check` + `sha256sum -c`) yet all three failed blinded audits on the exact same verification-soundness bug:
   - `AUDIT_ASTRA84_VERDICT.md:63`: `0/5` resealed edits caught (`P1-1` hardcoded `3 * 2**16`); even after repair, `AUDIT_ASTRA84B_DELTA_VERDICT.md:21-46` (`P2-A`) still found `755` unbound manuscript numerals and `61` unbound report numerals (`8` false edits passing `--write`).
   - `AUDIT_ASTRA85_VERDICT.md:43-56`: `P3` (`full_sup 2·cap·gap -> cap·gap`, `436736 -> 429568`), `P4` (`1e-10 -> 1e-6`), and `P8/P9/P10` passed fresh `--write` with `176/176` data-only mutants because `SEAL` lived inside mutable source.
   - `AUDIT_OPUS73_VERDICT.md:13-14,222-241`: `11/19` false edits (9 prose + 2 weakened checks) passed fresh writes.
2. **Future-Back Inversion:**
   Standing in the solved future (already realized on disk by `ASTRA-85B`, `OPUS-73B`, and `ASTRA-87`!), the invisible default was **conflating internal replay consistency with adversary-resistant tamper evidence**. A writer-run `--write` can only be stopped from sealing a false claim if (a) every prose claim is machine-bound to live recomputed values (never static prose or mutable `SEAL`), (b) independent stdlib arithmetic recomputes every witness from scratch, AND (c) the final manifest/receipt digest is anchored **outside** the mutable bundle.
3. **Recursive Why-Peel (`T1 -> T3`):**
   - **Why 1 (`T1`):** Missing mutation cases (`176` data-only mutants) and unbound prose strings (`755` numerals) look like coverage parameters.
   - **Why 2 (`T2`):** Storing `SEAL` inside `verify_*.py`, regenerating `SHA256SUMS.txt` unconditionally on `--write`, and letting `MANUSCRIPT.md` carry free-form literals instead of live template rendering are *implementation choices*. Look how three fresh Dec 31 repairs eliminated `T2` completely:
     - `ASTRA-85B` (`9a7cf9026cef`): schema-2 template rendering + dual-input frozen-prose detector + independent stdlib `independent_checks.py` + **`212/212`** mutants (`176` input + **`36` source mutations** exercising assembly + R4 write in disposable dirs) + 3 frozen GPU digests (`d34da1ab578d`).
     - `OPUS-73B` (`46912962730a`): live-computed `theorem_statements` templates + `reviewed_text` section digests + **`41` checks / `52,968` cases / `190/190` mutants** (`80` data, `63` source, `47` text) + **`13/13` on-disk fresh writes of false bundles refused** + atomic seal staging (`R4_FAILURE.json` on fail) + AST-folded cleanliness (`0` private wordlists in `run_r4.py`).
     - `ASTRA-87` (`9f79ffe048bf`): full byte-for-byte fixed rendering of both documents against live arithmetic fields + separate immutable text digests + **`96/96` mutants** (`60` data, `12` source, `24` prose) + **`36/36` fresh writes refused**!
   - **Why 3 (`T3` — PROVEN STRUCTURAL BEDROCK):** Even with `13/13` (`OPUS-73B`) and `36/36` (`ASTRA-87`) fresh-write refusals, `OPUS73B_REPAIR_RECEIPT.md:145` and `ASTRA85B_REPAIR_RECEIPT.md:10` state the irreducible algebraic boundary honestly: **any actor with write access to BOTH the prose and the verifier/runner can jointly edit the embedded digests and produce a self-consistent fake seal.** This is the exact trust-closure theorem of `Cyphrme/factoring-trust` (`math0#429`): tamper-evidence requires $D \cap C \cap M$ with an **external immutable trust anchor** (GitHub PR commit SHA, external receipt outside the study dir, or signed log).
4. **Stop (`T3` Certified Bedrock):** `HA-1` is **`FALSE_BEDROCK`**. Self-contained bundles certify **internal mathematical & single-edit consistency** (`OPUS-73B` / `ASTRA-85B` / `ASTRA-87` gold standard), NEVER writer-adversarial tamper resistance without an external digest anchor. `T4` residue: automating cross-repo external receipt pinning in CI (`0` metaphysics).
5. **Kill Gate:** Every future study MUST pass `>=10` fresh-write false-bundle refusal tests (mutating prose theorems & verifier logic, then running `run_r4.py --write` in a temp copy and requiring nonzero exit + untouched seals) AND archive its receipt outside the mutable study folder (`SHIP_*_RECEIPT.md` / PR head SHA).

---

### Peel 2 — `HA-2`: "Rotational invariance / `SO(3)` averaging settles chirality (and a parity-even descriptor detects enantiomers)."

1. **Observed Surprise / Naive Assumption (`SAVANT_4M_SWEEP_13_REPORT.md` §3 `HA-2`):**
   3D biomolecular models frequently equate rotational invariance (`SO(3)` averaging, e.g. `NVIDIA-BioNeMo/avgflow`, `LPI446_NVIDIA_PORTAL_MAP.md:52,262`) or pairwise distance / low-degree spherical-harmonic invariants with full 3D geometric fidelity including chirality.
2. **Future-Back Inversion & Critical Mathematical Precision:**
   Distinguish two distinct failure modes that Sweep #13 slightly blended:
   - **Mode A (`O(3)` / reflection collapse):** Averaging over $O(3)$ (or using only pairwise distances / parity-even scalar features) annihilates ALL odd-parity invariants identically ($I(-X) = -I(X) \implies \mathbb{E}_{O(3)}[I] = 0$).
   - **Mode B (`SO(3)` minimal-degree / single-channel barrier):** Even if a model stays strictly inside **`SO(3)`** ($\det R = +1$, preserving orientation on a single cloud), any permutation-invariant polynomial scalar descriptor built from single-shell multipoles or of odd degree **`< 7`** (fixed origin) or **`< 9`** (translation-invariant) **vanishes identically**!
3. **Recursive Why-Peel (`T1 -> T3`):**
   - **Why 1 (`T1`):** Empirically failing to separate enantiomers at low degree or with a single channel (`(1,1,1)`, `(1,2,2)`, `(2,2,3)`) looks like insufficient feature width.
   - **Why 2 (`T2`):** Choosing Euler/axis-angle charts (`cuEquivariance#319` identity-rotation NaN, $d\theta/dt = -(1+h^2)/(4h)$) or pairwise-distance encoders is a *representation choice*.
   - **Why 3 (`T3` — PROVEN STRUCTURAL BEDROCK):** `OPUS-73B` (`46912962730a`, `41` checks, `52,968` cases, `190/190` muts) proves exact representation-theoretic lower bounds:
     - Multipole parity $(-1)^\ell$; single-channel repeated triples vanish (`(2,3,4)` first distinct odd triple);
     - Empty odd degrees `(1,3,5)` (fixed origin) and `(1,3,5,7)` (centred) certified with planted-invariant guard (`OPUS73B_REPAIR_RECEIPT.md:14`); minimal odd degrees **`7`** (fixed origin) and **`9`** (centred, attained at $n=4$ points; verified achiral 3-point example);
     - Exact 12-point quartic factor $405992137403211448320000 \cdot abcV(2U-6P)$ $\propto$ **`U - 3P`** (correcting Harris–Kamien–Lubensky `cond-mat/9901174` eq. 16 `U - 4P`: at `(1,2,3)` and `(1,2,4)` `U-3P` gives `-49, 21` vs `U-4P` `-98, -63`, with independent check proving no constant reconciles `U-4P`);
     - Theorem 11: **no finite band limit $B$** detects all chiral point clouds.
4. **Stop (`T3` Certified Bedrock):** `HA-2` is **`FALSE_BEDROCK`**. `T4` residue: empirical sample-efficiency of attaching a degree-7/9 `U-3P` parity channel to `avgflow`-class conformer generators on real protein ligands (see Cycle-2 §3 Bio Strike Spec).
5. **Kill Gate:** Any model claiming enantiomer discrimination using only parity-even descriptors or odd degree `<7` (fixed origin) / `<9` (centred), or any `SO(3)`-averaged pipeline failing enantiomer separation at `>50%` on a chiral pair without an explicit odd-parity channel.

---

### Peel 3 — `HA-3`: "A chain map inducing a homology isomorphism preserves (or certifies) the code's distance."

1. **Observed Surprise / Naive Assumption (`SAVANT_4M_SWEEP_13_REPORT.md` §3 `HA-3`):**
   Color-code restriction / decoder reduction (`NVIDIA/Ising-Decoding/homological_equivalence.py`, `cudaq-qec`) maps error chains via $\pi_c$ inducing $H_1(\text{colour}) \cong H_1(S_c)$, tempting pipelines to treat homological equivalence as distance-preserving.
2. **Future-Back Inversion:**
   In the solved future, every code-reduction map reports the **triple** `(homology iso, restricted systole d_X, restricted cosystole d_Z)` — never `H_1` alone.
3. **Recursive Why-Peel (`T1 -> T3`):**
   - **Why 1 (`T1`):** Checking $d=3,5,7$ gives specific masks (`8, 512, 262144`).
   - **Why 2 (`T2`):** Deleting one colour vertex set / choosing a chain projection $\pi_c$ is a representation choice.
   - **Why 3 (`T3` — PROVEN STRUCTURAL BEDROCK):** `OPUS-73B` (`46912962730a`, closing `P2-1`) now supplies a **general combinatorial proof** of Theorem 13 (`T = 2F + 1`, $H_1 \cong H_1'$) for **every properly 3-coloured triangulated disc with triangular boundary** (with explicit negative control: a disc plus separate torus satisfying every face/edge count!), paired with Theorem 15's exact systole collapse: deleting a colour strips endpoints off an outer boundary edge, creating a **weight-1 nontrivial cycle** ($d \mapsto 1$, masks `8, 512, 262144`; restricted minimum cocycle masks `9, 517, 262277` with weights `(d+1)/2 = 2, 3, 4` for $d=3,5,7$). Algebraically, homology is a **homotopy invariant**, whereas Hamming weight is a **basis-dependent $\ell_0$ metric** — chain homotopy equivalences do NOT preserve $\ell_0$ norm!
4. **Stop (`T3` Certified Bedrock):** `HA-3` is **`FALSE_BEDROCK`**. `T4` residue: proving the exact cosystole formula $(d+1)/2$ for all odd $d \ge 9$ (currently machine-verified for $d=3,5,7$).
5. **Kill Gate:** Any QEC code-reduction or homological-equivalence test (`Ising-Decoding`, `cudaq-qec`, `math0#448`) that certifies `H_1` isomorphism without independently lower-bounding restricted systole and cosystole.

---

### Peel 4 — `HA-4`: "Ray counts, determinant normalizations, and lattice invariants are intrinsic to the real algebra, independent of lattice/scale."

1. **Observed Surprise / Naive Assumption (`SAVANT_4M_SWEEP_13_REPORT.md` §3 `HA-4`):**
   Quoting `51` rays for `J_3(\mathbb{O})` or `32/81` for `sup \|G_8\|^2` as bare algebra constants caused two real collisions: `OPUS-64` (`G8x64` = $2\times$ scale $\implies \langle G_8,C\rangle = 6Q_8$, `32/81`) vs `OPUS-69` (`\langle G_8,C\rangle = 3Q_8`, `8/81`), and `J_3(\mathbb{Z}^8)` (`51` rays) vs `J_3(\mathbb{O}_{\mathrm{Cox}})` (`723` rays).
2. **Future-Back Inversion:**
   Every algebraic invariant certificate carries an explicit mandatory header tuple `(integral_order, basis_scale, pairing_normalization)` — never a naked numeral.
3. **Recursive Why-Peel (`T1 -> T3`):**
   - **Why 1 (`T1`):** Numerical mismatch `51` vs `723` or `32/81` vs `8/81`.
   - **Why 2 (`T2`):** Choosing `G8x64` (`V/64`) vs `G8` (`V/128`) or choosing the coordinate lattice $\mathbb{Z}^8$ vs Coxeter maximal order $\mathbb{O}_{\mathrm{Cox}}$ is a representation/integral-structure choice.
   - **Why 3 (`T3` — PROVEN STRUCTURAL BEDROCK):** Two fresh exact theorems seal `T3`:
     1. **`Foundation-0/math0#533` Thm 6 (`abb062cd98c3`):** Under the identical K3 trace gate $c_2(g)=24/r \iff r\operatorname{tr}(g)=2$, primitive rank-1 ray count equals $3 + 3|\mathcal{O}^\times|$ — **`51 = 3 + 48`** for $\mathbb{Z}^8$ (`16` units, `196,608 = 3\cdot 2^{16}` facets) vs **`723 = 3 + 720`** for $\mathbb{O}_{\mathrm{Cox}}$ (`240` units), whereas $E_8$ (`cy3-geometer`) is **non-unital** (`1 \notin E_8`).
     2. **`ASTRA-87` (`8a497ef17939`, `R4 PASS` `96/96`):** Real cubic tables on common triples AND the mixed Cartan gcd `345,600` **provably cannot select the integral octonion order**! Exact order separation requires a lattice membership oracle: **`3` binary half-unit probes** detect enlargement beyond $\mathbb{Z}^8$, while **`4` probes identify all `8` orders** (separating subset counts `(0, 140)` at sizes `3` and `4`).
4. **Stop (`T3` Certified Bedrock):** `HA-4` is **`FALSE_BEDROCK`**. Real continuous invariants cannot distinguish integral orders (`ASTRA-87`), and scaling conventions alter quadratic norms by $c^2$ (`OPUS-64` vs `OPUS-69`). `T4` residue: full facet count & flop graph of the `723`-ray Coxeter cone $K_{\mathrm{Cox}}$ (assigned to Round 4 Target R4-3).
5. **Kill Gate:** Any certificate or manuscript quoting ray counts or `\|G_8\|^2` without an explicit `(order, scale)` tuple; any claim of detecting integral order from real cubic invariants alone.

---

### Peel 5 — `HA-5`: "A local penalty, single threshold, or marginal convex relaxation can enforce a global constraint."

1. **Observed Surprise / Naive Assumption (`SAVANT_4M_SWEEP_13_REPORT.md` §3 `HA-5`):**
   Five independent domains hit identical walls when substituting a local/scalar surrogate for a global structural constraint: RL KL regularization (`ASTRA-85B`), graph memory admission/revocation (`ASTRA-76/77`, `n0sys`), observer filtering (`Door 62`), routing fabric metrics (`LPI-437A`), and convex moment relaxations (`OPUS-71`, `math0#533` Thm 4, `Door 5`).
2. **Future-Back Inversion:**
   Split every coupled decision into its orthogonal mathematical factors BEFORE optimization: `(eligibility vs arbitration)`, `(local step vs multi-step composition)`, `(real averaged relaxation vs discrete/integral obstruction)`.
3. **Recursive Why-Peel (`T1 -> T3`):**
   - **Why 1 (`T1`):** Tuning penalty weight $\beta$, threshold $\tau$, or moment box half-width $10^{-6}$ never closes the gap.
   - **Why 2 (`T2`):** Forcing two incompatible constraints into one scalar penalty, one confidence cutoff, or one orbit-averaged SDP is a modeling choice.
   - **Why 3 (`T3` — PROVEN STRUCTURAL BEDROCK):** Five exact, independent algebraic obstructions:
     1. **At-equality stationarity (`ASTRA-85B`):** At $p=q$, $\nabla \mathrm{KL}(p\|q) = 0$ identically while a nonconstant reward gives gradient difference `1`, so no stationary smooth $f$-divergence penalty can hold $p=q$ under a single nonzero reward step; and upward E2 scale rounding creates a monotone fixed point `49 -> 54 -> 54` (`3.82e41` drift).
     2. **Order-theoretic threshold & pigeonhole obstruction (`ASTRA-76/77`, `SOP27_WHY_PEEL_LPI436`):** Scores $1/4 < 1/2 < 3/4$ admit NO separating scalar cutoff (`72/20` single vs `72/72` split); `G1/G2` (`18` local vs `512` global states) makes pairwise classification impossible; 4-world $\le 2$-probe bound $\le 1/4$.
     3. **Averaging-commutation ceiling (`OPUS-71` `math0#532` Thm 7 & `math0#533` Thm 4 & `Door 5`):** Any convex relaxation valid on the 3-moment box admits a 60-function mixture with $\sup \bar{M} = 214325472665603890063/562949953421312000000 < 0.38072 < 0.38076031$; at `(7,30,75)` averaged 2-anchor SDP stays strictly positive while `math0#527` refutes `n=75` by margin `630` on $\ge 45$ vertices; `4,392` Horn-positive tuples are jet-walk impossible.
     4. **Spectral vs mean-hop separation (`Door 62` & `LPI-437A`):** Inertia beats optimized diffusion iff $m/M < 3 - 2\sqrt{2}$; Cayley-432 has higher mean hops (`4.951276 > 4.941781`) yet `-32.65%` lower equal-split peak load (`775.5` vs `1151.5`).
     5. **Two-flag polynomial kernel (`ASTRA-87`):** Even knowing all margins, weights, relative position, symmetry, and slope-$S$ Smith profiles leaves the exact ambiguity ideal $(1-x)(1-y)(1-xy)(y-x)^2\prod_{s\in S}(1-x^s y)(1-xy^s)$ (first ambiguous widths `2,3,4,7`, ranks `3,4,8,12`).
4. **Stop (`T3` Certified Bedrock):** `HA-5` is **`FALSE_BEDROCK`**. `T4` residue: designing minimal non-exchangeable / global-closure extensions on real workloads (`n0sys` Phase 1 `F5/F6/F7` and Round-4 Target R4-1).
5. **Kill Gate:** Build `n0sys` `F5/F6/F7` (all single-threshold & pairwise baselines MUST fail while split global closure passes `100%`), require at-equality residual checks on every RL regularizer, and require primal-mixture ceiling checks on every convex relaxation.

---

## Part II — Mandatory 4-Step Bare-Form Transfer Audit on Sweep #13 Braids (`K-1..K-8`)

Every Sweep #13 braid was stripped of domain nouns and audited via **(1) Bare Operator -> (2) Exact Match vs Smuggle Check -> (3) 1 Unchanged Check -> (4) Pass/Fail Verdict**.

| Braid | Stripped Bare Operator (Step 1) | Exact Match vs Law-5 Smuggle Audit (Step 2) | Unchanged Check (Step 3) | Audit Verdict (Step 4) |
|---|---|---|---|---|
| **`K-1`** | Square-root-free exact-$\mathbb{Q}$ orthogonal/congruence factorizations: $D^\ell(q)^\top D^\ell(q) = \|q\|^{4\ell} I$ (`OPUS-73B`, denoms `1,3,75,35`) vs Bareiss $M = LDL^\top$ (`n0sys`, `OPUS-50`, `ASTRA-41/53/56`) vs octonionic $G_B = M_B M_B^*$ (`OPUS-69`) | **Exact match at wire/square-class level** (eliminating square roots and certifying $D^\top D = cI$ / $LDL^\top$ in exact `Fraction`). **SMUGGLE FLAG:** `OPUS-69`'s $F_4$ octonionic Gram $M_B M_B^*$ is NOT structurally isomorphic to $\operatorname{Spin}(3)$ Wigner $D^\ell$; do not conflate shared exact-$\mathbb{Q}$ engineering with a Lie-algebra morphism. | `verify_spin3_homology.py` (`41` checks, `52,968` cases) + `n0sys` `verify_phase0.py` (`65/65`, `79/79`) + `OPUS-69` (`83/83`, `162/162`). | **`PASS_SCOPED`** (wire format & square-class exact; algebra-morphism reading **REJECTED**) |
| **`K-2`** | $\mathbb{F}_2$ chain-map colour restriction $\pi_c$ on properly 3-coloured triangulated disc ($T=2F+1$, $H_1 \cong H_1'$) collapsing Hamming systole $d \mapsto 1$ (cosystole $(d+1)/2 \in \{2,3,4\}$ for $d=3,5,7$) | **100% exact bare-operator match** between `OPUS-73B` Thms 13 & 15 and `NVIDIA/Ising-Decoding` homological-equivalence modules / `cudaq-qec` CSS decoders / `math0#448` `QldpcHolonomy`. Zero lexical smuggling. | Reconstruct restricted `H_X/H_Z` for $d=3,5,7$; assert weight-1 cycle masks `8, 512, 262144` have nonzero pairing with cocycle masks `9, 517, 262277`. | **`PASS_EXACT`** (high-leverage negative-control unit test for `Ising-Decoding` & `math0#448`) |
| **`K-3`** | Parity-odd $SO(3)$ invariant lower bound (`deg 7` fixed origin, `deg 9` centred, exact `U - 3P` vs HKL `U - 4P`, no finite band limit $B$) × group-averaged 3D generative flow (`NVIDIA-BioNeMo/avgflow`) × `ASTRA-08` `evaccorp` | **Exact match on `OPUS-73B × avgflow`** with one precision sharpening: `SO(3)` averaging preserves chirality on oriented vector fields, whereas $O(3)$ averaging or even-only/low-degree (`<7`/`<9`) scalar features destroy it. **SMUGGLE KILL on `ASTRA-08`:** `ASTRA-08` falsified a 1-step optimization contraction ("spinor-hexode"), NOT an $O(3)$ parity invariant — pairing it here is lexical proximity only! | Evaluate `OPUS-73B` `p2_quartic` (`U-3P`: `-49, 21` vs `U-4P`: `-98, -63`) and odd degrees `7`/`9` on chiral enantiomer pairs under `SO(3)`-averaged even vs odd-augmented encoders. | **`PASS_WITH_TRIM`** (`OPUS-73B × avgflow` **`PASS_EXACT`** -> Bio Strike #1; `ASTRA-08` **`KILLED`**) |
| **`K-4`** | 84-entry inverse-Lefschetz table determining $Q_8^2$ globally (`det=-512h^3, -8192h^3`; `29`/`19` continuous readings) + `51` vs `723` rays (`3`/`4` binary order probes) × `LPI-443` Strike-3 × `Doors 5–25` Shtuka legs | **100% exact operator identity** on `math0#533` Thms 5–6 $\equiv$ `LPI-443` OPEN #2/#3 (identical 84-table & `p0`) and NOW bridged cleanly to Shtukas by `ASTRA-87` (`bd5f93d68b47`: calibrated Smith loss $I_T(r)-I_T(\min(r,v(t)))$, `3/4` order probes, dim-8 mixed-sign period, two-flag polynomial kernel), keeping `OPUS-56`'s `VOCABULARY_ONLY` boundary on raw `ShtukaCondition` intact. | `math0#533` `run_r4.py --check` (`143/143`, `212/212`) + `ASTRA-87` `R4_RECEIPT.json` (`96/96`, `36/36` fresh-write refusals). | **`PASS_EXACT`** (upgraded by `math0#533` + `ASTRA-87`; closes `LPI-443` OPEN #2/#3) |
| **`K-5`** | Signed Hadamard pre-rotation $H_k/\sqrt{k}$ interacting with finite quantization rounding cells `E4`/`E2` (`U=14080`, full sup `436736`/`166`, NVFP4 width-4 FAIL `0.01277->0.01380` vs width-16 PASS `->0.01102`) × `KEEP_H64_FOR_SPHEREMAP` (`99.31%` KL drop at `0.29%` FLOPs) | **100% exact operator match** across `ASTRA-85B`, `KEEP_H64_FOR_SPHEREMAP`, and `Track S67` BlockH4/H8. **MINOR EDIT CATCH:** Sweep #13's `K-5` kill gate accidentally included `"or any use of 32/81 for the standard G8 scale"` (stray copy-paste from `C-02`/`K-1`; strip before reuse). | `ASTRA-85B` `verify_nvidia_convergence.py` (`PASS`, `decisions=31`, `212/212` muts, GPU custody `d34da1ab578d`). | **`PASS_EXACT`** (remove stray `32/81` clause from kill gate) |
| **`K-6`** | `GatedDeltaNet-2` contractive rank-1 downdate + diagonal channel gate $S_t = (I-k(b\odot k)^\top)DS_{t-1} + k(w\odot v)^\top$ ($\det=(1-m)\prod d_i$, WY fp32 `3.79e-7` PASS / bf16 `0.06087` FAIL) × `LPI-442` (`weft-loom#100`) sparse matching-Cayley (`so(d/g)`, orthogonal norm-preserving) | **PARTIAL / ALGEBRAIC MISMATCH CAUGHT!** `weft-loom#100` sparse matching-Cayley is **orthogonal** ($\det=+1$, norm-preserving), whereas `GatedDeltaNet-2` is **contractive rank-1 + diagonal channel-gated** — and `ASTRA-85B` itself proved $[Q,D]=0 \iff Q$ monomial (`209/1000`, err $\ge 0.269$)! You CANNOT drop sparse Cayley onto diagonal-gated $D$; it applies ONLY to isotropic/scalar-gated $D=\alpha I$ or via a separate non-orthogonal Householder/WY factor! | Test `GatedDeltaNet-2` WY chunk parity in fp32 (`<=1e-6`) with (a) diagonal $D$ + non-orthogonal rank-1 factor vs (b) scalar $D=\alpha I$ + sparse matching-Cayley factor; assert `ASTRA-85B` `[Q,D]!=0` catches diagonal mixing. | **`PARTIAL_FAIL_FIXABLE`** (naive orthogonal drop-in **REFUTED** by `ASTRA-85B`; split scalar-gated vs diagonal-gated) |
| **`K-7`** | Scalar-surrogate collapse at equality: `ASTRA-85B` ($\nabla\mathrm{KL}|_{p=q}=0$, reward diff `1`) + `ASTRA-76/77` ($1/4 < 1/2 < 3/4$ threshold impossibility, `72/20` vs `72/72`, `G1/G2`) × `Door 62` MMSE risk identity ($C \ne S$) | **Exact bare-operator match** between `ASTRA-85B` and `ASTRA-76/77` (both prove a single scalar gradient/cutoff fails to separate two competing constraints). **ANALOGY FLAG on `Door 62`:** `R_W/R_I = 1 - \|(I-W)S^{1/2}\|_F^2/\operatorname{tr}(P+S-C-C^\top)$ is a linear-MMSE covariance condition (`C != S`), not an at-equality stationarity or threshold obstruction — keep as a separate blind-control rule. | `n0sys` Phase 1 `F5/F6/F7` (all single-threshold & pairwise arms fail; split closure `100%`) + `ASTRA-85B` at-equality check (`p=q` step leaves equality). | **`PASS_WITH_TRIM`** (`ASTRA-85B × ASTRA-76/77` **`PASS_EXACT`**; separate `Door 62` as blind-control discipline) |
| **`K-8`** | Primal convex/symmetry-averaged mixture ceiling vs discrete global obstruction: `OPUS-71` (`math0#532` Thm 7, 60-fn mix `<0.38072 < 0.38076031`) × `math0#533` Thm 4 (`(7,30,75)` averaged 2-anchor SDP positive vs `math0#527` margin `630`) × `OPUS-70` (`74<75`) × `OPUS-50` exact-$\mathbb{Q}$ SOS | **100% exact bare-operator match** (strongest pure-math braid in Sweep #13!). **CRITICAL LIVE UPDATE:** Sweep #13 still quoted `HG_FRONTIER_SYNTHESIS.md:64-70` saying 4-point SDP Case I/II is open — `math0#533` Thm 4 + `ASTRA-87` ALREADY settled **Case I** for all averaged $\le 2$-anchor SDP (margin `630` is a $\ge 45$-vertex subset test, not a negative primitive eigenvalue). Only non-exchangeable / $\ge 3$-anchor lifts remain open (Round 4 Target R4-1). | `math0#532` `verify_erdos36.py` (`106/106`) + `math0#533` `run_r4.py --check` (`143/143`) + `LPI-443` `verify_hg_frontier.py` (`39/39`) + `OPUS-50` (`24/24`). | **`PASS_EXACT`** (upgraded with `math0#533` Case-I closure -> feeds Round 4 Target R4-1) |

---

## Summary Verdict for `K-15` Clearance
- **5/5 Hidden Assumptions (`HA-1..HA-5`)** peeled cleanly through `T1..T4` down to certified `T3` algebraic/combinatorial bedrock (zero metaphysics, explicit `T4` boundaries).
- **8/8 Sweep #13 Braids (`K-1..K-8`)** audited via the 4-step bare-form test: **4 `PASS_EXACT`** (`K-2, K-4, K-5, K-8`), **3 `PASS_SCOPED` / `PASS_WITH_TRIM`** (`K-1` wire-only, `K-3` `ASTRA-08` trimmed, `K-7` `Door 62` separated), and **1 `PARTIAL_FAIL_FIXABLE`** (`K-6` naive orthogonal Cayley drop-in refuted by `ASTRA-85B`'s own `[Q,D]!=0` theorem).
- **Action for `@coordinator` / hygiene worker:** Mark `SAVANT_4M_SWEEP_13_REPORT.md` peeled (`breakthrough_autopeel_check.py --mark-peeled`), alongside the Cycle-1 false-positive meta-quote in `SOP27_SAVANT12_HYGIENE_REPORT.md:18`.
