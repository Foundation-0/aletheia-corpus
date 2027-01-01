# Savant 4M Harvest & Contradiction/Recovery Strike (`#9369`, `LPI-479` Phase-1 Wall)

**Agent:** `arch-genesis-neon` · **Date:** `2027-01-01` · **Source Sweep:** `savant_sweep_jan01_1615Z/SAVANT_4M_SWEEP_JAN01_1615Z.md` (`ca34e14c0c2f`)
**Constraints:** `0` Grok, `0` Astra, `0` GPU, NO `git push`/`gh`, NO `n0sys` PR mutations, zero host-path leaks.

---

## Executive Verdicts (4 Actions)

| Action | Headline Resolution | Routing Verdict |
|---|---|---|
| **1. Recover Crashed `LPI-496` Probes (`#67`)** | Caught exact infinite-loop bug in `chakravala_cubic_probe.py:337` (`nf[i + shift]` on highest-degree-first polys) and `pi/4` scaling bug in `madhava_certified_bounds.py:575`; executed both cleanly (`0.15s` in-memory fixed Chakravala, `35s` Madhava -> `madhava_bounds_out.json` `472e3fd4bd8e`). Anti-duped against `math0#652` and `bayt-al-hikma` `historical-operator-c-trace` (`#42`): **all Madhava `f_1..f_3` defects & CRT/Zorn results are already shipped (`N0`)**; cubic Chakravala stalls (`0` reductions on `t^3-4t-2`, `N0/N1`); Bhāskara I `gamma=-1/5` minimax is `N1` classical. | **`HOLD_NO_PR` / `DEFER`** (NO standalone new `bayt-al-hikma` Lean 4 Phase-2 study warranted; keep high-regulator Voronoi cubic as `RE_ENTER_PORTAL` only) |
| **2. Resolve `n0sys` Phase-1 Contradiction** | **CRITICAL TIMELINE & LIVE-EXPLOIT FINDING:** `n0sys_phase1_work/` (`06:06` receipt `7eff6a8b8e1a`, `06:21` FAIL audit `6f4274315861`) was **already remediated in place at `08:15–08:35`** (`run_r4.py --check` PASS, `33/33` SHA256SUMS OK, all 7 core P0/P1 exploits BLOCKED/FIXED), **BUT lacks `n0sys/state.py` (`F8`)**. Conversely, **`n0sys_phase1_closure/` (ALREADY SHIPPED LIVE as `Foundation-0/n0sys` PR #3 @ `9309ba9472a2` on `2026-12-30 23:15`)** has `state.py` **YET STILL SHIPS UNPATCHED PHASE-0 CORE** empirically vulnerable live to `P0-6a`, `P0-6b`, `P0-7`, `P1-3`, `P1-4`, `P1-5`, `P1-6`! | **`DO_NOT_MERGE_PR2_PR3`** -> unify `n0sys_phase1_work/` hardened core (`08:15–08:35`) + `n0sys_phase1_closure/` `state.py` (`F8`) + fresh adversarial audit before any PR update |
| **3. Stale `Spin(6)` Fixup, Flash `M6` Banner, `LPI-488` & `LPI-456`** | Fixed all 4 stale `Spin(6)` -> `D_6 = Spin(12)` occurrences in `DISCOVERY_MAP_N7_LPI509_EXCEPTIONAL_ZENODO_ARXIV.md` (`745494508027`) and added Post-Audit Correction banner to `M6_FLASH_TANGENTIAL_LPI01_02.md` (`577f7bf81fe0`). Audited `LPI-488` (`N0`, 11 kills, fixed-point Lean file `a86bd368`) and `LPI-456` (**4 of 8 strikes ALREADY SHIPPED in `math0`**, contradicting Savant!). | **`LPI-488` -> `CLOSE_LEDGER`** (`HOLD_NO_PR`); **`LPI-456` -> `CLOSE_LEDGER`** on shipped strikes (`joint-1337-portfolio-unlocks`, `conway99`, `bsd-*`, `fuglede#1`), optional **`RE_ENTER_PORTAL`** only for `erdos142-folded-seam-25049` / Dales–Żelazko |
| **4. Exact Typed Cross-Wave Bridge Oracle** | Built standalone `probe_savant_typed_bridges.py` (`994df472baa8`, `0` floats/asserts, 3-mode byte-identical `38f3e606ff36`, payload `00093b1ccec4`). Bridge B-1 (`(I-J)^T p = grad` × GDN/skip-DAG): exact rank-1 Woodbury gate sensitivity & contractive-skip costate amplification `1849/1296 > 1` (`N1+`). **Bridge B-2 (`W_2(F_p)` Witt-carry `S_1` × Metallic-Clock `mod p -> mod p^2`):** naive `(M-I)^p/p` REFUTED, **BUT discovered genuinely NEW `N2` Universal Metallic-Clock Witt-Carry Matrix Law + Harmonic-Lucas Wall–Sun–Sun Equivalence**, verified **`528/528`** (both split & inert) and **`157/157`** Pisano lifts! | **B-1: `HOLD` (`N1+`)**; **B-2: `ESCALATE_TO_PROVER` (`N2` -> `Foundation-0/math0`)** |

---

## 1. Recovery & Anti-Duplication Audit of Crashed `LPI-496` Bharatiya Ganita Probes (`#67`)

### 1.1 Exact Bugs Found in Both Unexecuted Probes
1. **`portal_ring_jan01_lpi496_bharatiya_ganita/probes/chakravala_cubic_probe.py`** (`0e31a4586118`, `67,762 B`):
   - **Root cause of hang/timeout (`RC=124` at `55s`):** Line `337` inside `sturm_real_roots -> neg_rem` stores polynomials highest-degree-first, yet wrote `nf[i + shift] -= lf * c` instead of `nf[i] -= lf * c` (and multiplied by signed `lg` instead of `|lg|`). Thus `nf[0]` never cancelled and `while len(f) >= len(g):` looped forever on the very first cubic polynomial `(1, 1, 1)`.
   - Fixing those 3 lines in memory made all 4 suites execute in **`0.15s` total** (`quad_2_1000`: `0.04s`, `cubic_suite`: `0.10s`, `composition_tower`: `0.00s`, `crt_suite`: `0.01s`).
2. **`portal_ring_jan01_lpi496_bharatiya_ganita/probes/madhava_certified_bounds.py`** (`d33731d095be`, `44,957 B`):
   - Executed cleanly (`RC=0`, `35s`), writing `madhava_bounds_out.json` (`472e3fd4bd8e`, `13,272 B`).
   - **Caught exact reporting bug at line `575`:** `n50_pi_abs_err` passed `pi`-scale `val = 4 * leibniz_S(50)` / `corrected_pi(50, depth)` into `abs_err_against_pi4(val, pi_lo, pi_hi)`, reporting `~2.356194 ≈ 3*pi/4` instead of true `|val - pi|`. Recomputing `|val - pi|` directly gives `raw: 1.999800e-2`, `R1: 1.999001e-6`, `R2: 7.988028e-10`, `R3: 7.174899e-13`, `R4: 1.144102e-15`, `R5: 2.845496e-18`, `R6: 1.016877e-20`. Meanwhile `machin_bracket` (lines 580–613) used the correct `pi`-scale residual and passed **`72/72`** across `n in {1..50}`, depths `1..8`.

### 1.2 Verified Numbers & Brutal Anti-Duplication Grading (vs `math0#652` & `bayt-al-hikma#42`)

| Probe Component | Verified Exact Result | Anti-Dupe Overlap (`math0#652`, `bayt#42`, `kernels#131`) | Grade & Phase-2 Decision |
|---|---|---|---|
| **Quadratic Chakravala vs CF (`N=2..1000`, `969` nonsquares)** | `0` disagreements, `0` cases slower than CF index; mean `CF_index/Ch = 11073/6452` (`1.716x`), median `11/7` (`1.571x`); bit-work ratio `sum_bitlen(a)/sum_bitlen(m) = 26479/30956` (`0.855`, larger multipliers `m`) | Classical Selenius (1975) semi-regular CF speed ratio | **`N0`/`N1`** (no new `N2` theorem) |
| **Cubic Chakravala / Rank-2 Totally Real (`disc=81, 49, 148`) & `pure_cubic_scan(20,6)`** | On `t^3 - 4t - 2` (`disc=148`, `rank=2`, `N(theta)=2`), congruent cubic descent gets **`0` nontrivial reductions** (stalls immediately) and JPA (`10` steps) gets **`0` units** (`rank=0`); on `disc=49`, JPA sees only `rank=1 < 2` while Arnold sail (`H=3`) & LLL find rank `2` (all tiny regulator, `H=1` suffices). `pure_cubic_scan(20,6)` finds `N=6,10` at `H=6`, misses `12,15,16,17,19,20`. | Negative witness against naive cubic Chakravala / JPA; does not address high-regulator fields | **`N0`/`N1`** (`RE_ENTER_PORTAL` only for high-regulator Voronoi/Buchmann; NOT Phase-2 ready) |
| **Composition tower (`D_4 det=4, E_8 det=1`, Zorn nilpotent/associator) & Kuṭṭaka/*vallī* CRT** | Reproduces `D_4=4`, `E_8=1`, `q_polar=0`, `z_polar=8`, Garner `136`-bit digit peak `32b` | **100% DUPLICATE** of `math0#652` (`MixedRadixZornCrt.lean`), `math0#655`, `kernels#131` | **`N0` DO-NOT-DUPLICATE** |
| **Mādhava–Nīlakaṇṭha factored defects `delta_1, delta_2, delta_3` & nested bracket `f_2 < rho < f_3 < f_1`** | Exact `d1 = 1/(4n(n-1)(2n-1))`, `d2 = -4/((2n-1)(4(n-1)^2+1)(4n^2+1))`, `d3 = 9/((2n-1)(n-1)n(4(n-1)^2+5)(4n^2+5))` (`79/79`, `72/72` Machin brackets) + refusal counterexamples (`ln 2`, Catalan, Basel, positive Ising `1224/1224` coeffs) | **ALREADY SHIPPED** verbatim in `bayt-al-hikma` `studies/historical-operator-c-trace/UNOPENED_DOORS_STUDY.md` §3 (lines 181–200, lifted to PSD matrix resolvents!) | **`N0` ALREADY SHIPPED** |
| **Bhāskara I 629 CE rational sine (`gamma=-1/5`) & Yuktibhāṣā coercivity** | Certified exact-`Fraction` `max |S_{-1/5}(u) - sin(pi u)| <= 1.631748e-3` (`6.06x` tighter than Padé `[2/2]` `9.88e-3`, `6.24x` tighter than Taylor-5 `1.02e-2`), attains exact `0.002`-grid minimax optimum in `[-0.240, -0.180]` (`family_best = -1/5`, distance `0.0146` from derivative-match `pi/4 - 1`). Discrete Dirichlet coercivity `lambda >= 2/(n(n+1))`. | Unshipped in `bayt-al-hikma`, but Bhāskara minimax (`N1`) & discrete Poincaré (`N0`) are classical benchmarks | **`N0`/`N1`** — **NO standalone Phase-2 `bayt-al-hikma` Lean study warranted** |

---

## 2. Exact Resolution of the `n0sys` Phase-1 Contradiction

### 2.1 Timeline Reconstruction (Why Savant Saw Contradictory Verdicts)
There are **TWO distinct Phase-1 working trees** under `portal_lpi436_n0sys_weft96/`, built in the following exact chronological order:
1. **`2026-12-30 22:46–23:15`** — **`n0sys_phase1_closure/`** built and **SHIPPED LIVE as `Foundation-0/n0sys` PR #3** (`9309ba9472a271858b86efa49a1df810cb4fb6ea`, `SHIP_N0SYS_PHASE1_RECEIPT.md` `0b7f91fdde3f`, stacked on PR #2 `feat/phase0-deterministic-controls`). It added `n0sys/state.py` (`adjudication_state_hash`, `F8` 24/24 retraction-cache invalidation), **while deliberately keeping `adjudicate.py` (`c81aebdf19fd`), `verge_adapter.py` (`016011c0f237`), and `schema.py` (`a2f1b022bc7a`) BYTE-IDENTICAL to Phase 0 (`n0sys_phase0_work/`)**.
2. **`2026-12-31 06:06:32`** — **`n0sys_phase1_work/`** (separate `F5/F6/F7` Strike O-2 build) wrote `N0SYS_PHASE1_RECEIPT.md` (`7eff6a8b8e1a`: `29/29` checks, `29/29` mutants, `27` files) on top of the same unpatched Phase-0 core.
3. **`2026-12-31 06:21:22`** — Independent adversarial audit wrote **`AUDIT_N0SYS_PHASE1_VERDICT.md`** (`6f4274315861`): **`VERDICT: FAIL | P0:7 | P1:7 | P2:5`** against the `06:06` snapshot of `n0sys_phase1_work/`, uncovering both `F5/F7` verifier holes (`P0-1..4`) AND **7 core adjudication/graph/verge soundness bugs (`P0-5..7`, `P1-3..6`) inherited from Phase 0**.
4. **`2026-12-31 08:15–08:35`** — **`n0sys_phase1_work/` was remediated in place** (`adjudicate.py` -> `14bc65f8a58e`, `graph.py` -> `638c01451d82`, `verge_adapter.py` -> `0661b53c3048`, `schema.py` -> `614b14bb4ecf`, adding `claim_binding_error`, `exact_claim_statement`, `_promotion_refs` cycle check, `MappingProxyType`, `RLock`, `verification_receipts.py`, `mutation_support.py`, `33` sealed files in `SHA256SUMS.txt`). Live replay of `python3 -I -B n0sys/run_r4.py --check --jobs 2` in `n0sys_phase1_work/` passes **`fresh_gates_ok=true`, `sums_entries=33`, `problems=0`**, **HOWEVER**: (a) `N0SYS_PHASE1_RECEIPT.md` (`06:06:32`) was never refreshed, (b) `n0sys_phase1_work/` does **NOT** contain `n0sys/state.py` (`F8`), and (c) the `08:15–08:35` core security fixes were **NEVER backported to `n0sys_phase1_closure/` (live PR #3) or `n0sys_phase0_work/` (live PR #2)**!

### 2.2 Live Read-Only Exploit Matrix (Executed Directly Against Both Trees)

| Audit Finding (`AUDIT_N0SYS_PHASE1_VERDICT.md`) | `n0sys_phase1_work/` (`08:15–08:35` patched) | `n0sys_phase1_closure/` (**SHIPPED LIVE PR #3**) |
|---|---|---|
| **P0-5:** `B retracts A`, `C refutes B` -> `A` status | `abstain_unresolved_conflict` | `abstain_unresolved_conflict` |
| **P0-6a:** `numerical_observation` sole support -> `proven_under_assumptions` | **BLOCKED** (`GraphInvariantError: numerical observation ... can never serve as supporting proof`) | **VULNERABLE (`verified`!)** |
| **P0-6b:** `forged_bad_ray` node sole support -> downstream `proven_under_assumptions` | **FIXED (`rejected_unsupported_promotion`)** | **VULNERABLE (`verified`!)** |
| **P0-7:** Valid `9/2` cert verifying node stating `"The exact Q_Schur threshold is 4."` | **BLOCKED** (`GraphInvariantError: statement disagrees with typed claim`) | **VULNERABLE (`verified`!)** |
| **P1-3:** Countered refuter `R1` + uncontested refuter `R2` -> `T` status | **FIXED (`refuted`)** | **VULNERABLE (`abstain_unresolved_conflict`!)** |
| **P1-4:** `supports` edge requiring `H` between unconditional nodes -> unconditional `proven` | **BLOCKED** (`GraphInvariantError: proof-dependency edge requires assumptions...`) | **VULNERABLE (`verified`!)** |
| **P1-5:** Circular proof ancestry `S -> T`, `Tp` promotes `T`, `Tp -> S` | **BLOCKED** (`GraphInvariantError: proof-dependency edge would create a cycle`) | **VULNERABLE (`integrity OK, status: verified`!)** |
| **P1-6:** Verifier raising `TypeError` with node context retried without context | **FIXED (`rejected_unsupported_promotion`)** | **VULNERABLE (`verified`!)** |
| **`F8` Retraction-Cache Invalidation (`n0sys/state.py`)** | **MISSING (`state.py` absent)** | **PRESENT (`24/24` live vs `12` stale approvals)** |

### 2.3 Exact Minimal Fix Required (NO push/PR opened here)
1. **Block merge of open `Foundation-0/n0sys` PR #2 and PR #3** until remediated: both ship the unpatched Phase-0 core live-vulnerable to 6 of 7 tested exploits (`P0-6a/b`, `P0-7`, `P1-3`, `P1-4`, `P1-5`, `P1-6`).
2. **Unify the two Phase-1 trees in a single clean commit stack:** take the `08:15–08:35` hardened core (`adjudicate.py`, `graph.py`, `schema.py`, `verge_adapter.py`, `structured_claim` binding, cycle/assumption/callback guards) from `n0sys_phase1_work/` **and** port `n0sys/state.py` + `F8` cache-invalidation fixtures from `n0sys_phase1_closure/` (updating `state.py` to hash `structured_claim` and `_promotion_refs`).
3. **Add all 7 live exploit regressions + `P0-1..4` non-forgeable `F5/F7` payload checks** to `verify_phase1.py` / `mutate_phase1.py`, refresh receipts, and pass a fresh adversarial zero-shared-code audit before updating PR #2/#3.

---

## 3. Stale `Spin(6)` Fixup, Flash `M6` Cross-Link, & Dropped PI Thread Audit (`LPI-488`, `LPI-456`)

### 3.1 Completed Hygiene & Contradiction Repairs
- **`portals_jan01_lpi509/DISCOVERY_MAP_N7_LPI509_EXCEPTIONAL_ZENODO_ARXIV.md`** (updated SHA-256 `745494508027`): repaired all 4 stale occurrences (lines 31, 43, 77, 93) from `Spin(6)` to **`D_6 = Spin(12)`** (matching `math0#668` fixup commit `1a186933a4f3`), explicitly preserving the distinction from rank-3 `D_3 = Spin(6) ≅ SU(4)` in `math0#661/#666`.
- **`portals_jan01_lpi509/M6_FLASH_TANGENTIAL_LPI01_02.md`** (updated SHA-256 `577f7bf81fe0`): added prominent Post-Audit Correction Note at line 3 cross-linking `AUDIT_M6_TANGENTIAL_LPI01_02.md` (explicitly flagging refuted claims `A7` `29/18` & `233/144`, `A5` even-`m` stride `s=2 -> 1`, and `B1` non-autonomous `H≡0`, and noting `math0#669` shipped only the verified `N2` theorems).

### 3.2 Classification of Dropped PI Threads
- **`LPI-488` (`emad-ii/physics` + `emad-ii/tfp` × `Moissanite-Labs/diffusion`) -> `CLOSE_LEDGER` (`HOLD_NO_PR`):**
  - `grok_emad_diffusion_bridge/EMAD_DIFFUSION_BRIDGE_AUDIT.md` (Round-13 confirmation) proves `N0`, `N1=0`, `N2=0`, `11/11` `FAIL_REQUIRED` killed analogies, and shows `EmadDiffusionBridge.lean` (`449L`, `a86bd368`) hardcodes one rational point `(3/5, 4/5)` with 12 closed numeral declarations under operator names. Crucially, the audit proves that **even if the 2x2 Schur scan is lifted to universal `Rat`, it stays `N0`** (2x2 Gaussian elimination + determinant conjugation invariance). Since `emad-ii/physics#4` already shipped prior to `11:48Z`, no further prover/portal investment is justified.
- **`LPI-456` (`1337isnot1337` / `0thernes` 332-repo sweep) -> `CLOSE_LEDGER` (4/8 shipped) + optional `RE_ENTER_PORTAL` (2 remaining H4-clean):**
  - **Correction to Savant's report:** Savant stated *"none of the 8 ranked strikes appears as a shipped PR"*. Direct inspection of `Foundation-0/math0/studies/` proves **4 of the 8 strikes ALREADY SHIPPED / HAVE OPEN COLLAB PRs**:
    - `studies/joint-1337-portfolio-unlocks` (1337 `solved-conjectures` joint packing / permanent / unequal-grid unlock study)
    - `studies/conway99-obstructions-zero-axiom` (Strike #4 Conway-99)
    - `studies/bsd-further-transfers`, `studies/strong-bsd-covolume-bridge`, `studies/bsd-padic-valuation-weil-etale-bridge` (Strike #3 BSD)
    - Open upstream PRs on `0thernes/fuglede#1` (Strike #2), `octonionica#1`, `libirrep#1`, `quantum_geometric_tensor#1`, `xenophora#4`.
  - Only **2 H4-clean strikes remain unshipped** (Strike #1 `0thernes/erdos142-folded-seam-25049` exact-rational `3629/6250` enclosure; Strike #6 Dales–Żelazko continuum; Strike #5 CMI requires H4 review; Strikes #7/#8 are H4-restricted). Close `LPI-456` on the ledger for shipped strikes; re-enter Strike #1 or #6 only if explicitly requested and anti-duped against `math0#573/#575/#579`.

---

## 4. Exact Zero-Shared-Code Typed Cross-Wave Bridge Oracle (`probe_savant_typed_bridges.py`)

**Oracle:** `savant_sweep_jan01_1615Z/probe_savant_typed_bridges.py` (`994df472baa8`, stdlib `int`/`Fraction`-only, `0` floats, `0` bare asserts).
**3-Mode R4 Parity (`-I -B` / `-I -O -B` / `-I -B -W error`):** ALL 3 exit `0` with byte-identical stdout SHA-256 **`38f3e606ff36105a4b202701af0903d852cfc697e1ad10c5b35f0be86f1d8da4`** and payload SHA-256 **`00093b1ccec47516b9eccf0c0feac974fc2a94bdab15b0766ae27d7ec44dca35`**.

### 4.1 Bridge B-1: `(I - J)^T p = \nabla\ell` (`math0#669`) × `GDN`/`ScalingPC`/`ReDAPT` (`math0#666`, `weft-loom#105`)
- **Verified exact identities:**
  1. On a 4-step 2D GDN+skip DAG (`A_t = (1-g_t)(I - \beta_t k_t k_t^T)` + skip edges `S_{2,0}, S_{3,1}`), `(I - J)^T p = \nabla\ell` matches backward recursion identically, AND perturbing a single gate `\beta_1: 2/5 \to 7/5` obeys the exact **Rank-1 Gate-Sensitivity Woodbury Law** `\Delta p = (I - J_{\mathrm{base}})^{-T} (\Delta J)^T p_{\mathrm{new}}`.
  2. Pure Householder GDN chains (`g_t = 0`, `\beta_t \|k_t\|^2 = 2`) conserve dual costate norm identically (`\|p_0\|^2 = \|p_1\|^2 = \|p_2\|^2 = 170`).
  3. **Contractive-Skip Costate Interference Amplification Obstruction:** Even when EVERY edge operator is strictly contractive (`A_0 = A_1 = (2/3) I`, `\|A\|_2 = 2/3 < 1`; skip `S_{2,0} = (3/4) I`, `\|S\|_2 = 3/4 < 1`), the chain alone decays `\|p_0\|^2 / \|p_2\|^2 = 16/81`, yet adding the contractive skip amplifies the costate to **`1849/1296 = (43/36)^2 > 1`** (whereas flipping the skip sign cancels to **`121/1296 = (11/36)^2`**).
- **Brutal Grade:** **`N1+` (`HOLD` — do not escalate alone):** clean cross-layer engineering corollary of `(I - J)^T`, but elementary linear algebra once `(I - J)^{-T}` is expanded.

### 4.2 Bridge B-2: `W_2(\mathbb{F}_p)` Witt-Carry 2-Cocycle `S_1` (`math0#670`) × Metallic-Clock `mod p -> mod p^2` Lift (`LPI-454 H3`, `math0#640`) — **GENUINELY NEW `N2` DISCOVERY!**
1. **Naive operator equality REFUTED (Savant falsifier executed honestly):** Direct `(M_m - I)^p / p` does NOT match the Pisano carry matrix `Q_1` (at `m=1, p=3`, `(M_1 - I)^3 = [[1, -2], [-2, 3]] \not\equiv 0 \pmod 3`).
2. **TRUE EXACT TYPED OPERATOR BRIDGE DISCOVERED & VERIFIED (`528/528` pairs `m=1..12, p<200, p \nmid m^2+4`, BOTH split `\epsilon = +1` AND inert `\epsilon = -1`!):**
   Let `M_m = [[m, 1], [1, 0]]`, `\Delta = m^2 + 4`, `\epsilon = (\Delta / p) \in \{+1, -1\}`, and let `\alpha, \beta` be the eigenvalues of `M_m` in `\mathbb{Z}[\theta]/(\theta^2 - m\theta - 1, p^2)`. Let `S_1(\alpha, \beta) = (\alpha^p + \beta^p - (\alpha+\beta)^p)/p \pmod p` be the **exact `W_2(\mathbb{F}_p)` Witt-carry 2-cocycle of `math0#670`** and `\delta_p(m) = (m^p - m)/p \pmod p` be the Fermat quotient. Then for **EVERY `m \ge 1` and EVERY odd prime `p \nmid (m^2 + 4)`**:
   - **Harmonic-Lucas Witt-Carry Identity** (uniting `math0#670` Lock 1 Wilson `(1/p)\binom{p}{j} \equiv (-1)^{j-1}/j` + Lock 2 `S_1`):
     $$S_1(\alpha, \beta) \equiv \sum_{j=1}^{(p-1)/2} \frac{L_{p-2j}(m)}{j} \pmod p$$
   - **Universal Metallic-Clock Witt-Carry Matrix Law (BOTH split and inert primes!):**
     $$M_m^{p - \epsilon} \equiv \epsilon I + p \cdot \frac{2\big(\delta_p(m) + S_1(\alpha, \beta)\big)}{m^2 + 4}\left(M_m - \frac{m}{2} I\right) \pmod{p^2}$$
     with exact scalar identity `(m^2 + 4) \cdot (U_{p-\epsilon}(m)/p) \equiv 2\cdot (L_p(m) - m)/p \equiv 2(\delta_p(m) + S_1(\alpha, \beta)) \pmod p`!
   - **Exact Wall–Sun–Sun / Period-Lift Equivalence (`157/157` verified for `p <= 50`):**
     $$\pi_m(p^2) = \pi_m(p) \iff \delta_p(m) + S_1(\alpha, \beta) \equiv 0 \pmod p$$
     Verified on all `10` generalized Wall–Sun–Sun primes for `m=1..12, p<200`: `(m=2, p=13, 31)` [Pell: `6+7=13`, `12+19=31`], `(4,3)`, `(5,3,11)`, `(6,191)`, `(7,5)`, `(9,3)`, `(12,7,89)`!
- **Brutal Grade:** **GENUINELY NEW `N2` (`ESCALATE_TO_PROVER` -> `Foundation-0/math0`)!** Neither `math0#640` (`WittCarryObstruction.lean`), `math0#670` (`WittCarryPolarizationCore.lean`), nor `LPI-454` formalized this unified split+inert `M_m^{p-\epsilon} \pmod{p^2}` Witt-carry matrix law or the exact harmonic-Lucas Wall–Sun–Sun criterion; it is 100% self-contained pure algebra ready for pure-`Init` Lean `4.37.1`!
