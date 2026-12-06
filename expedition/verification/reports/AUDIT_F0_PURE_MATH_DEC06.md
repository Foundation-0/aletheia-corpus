# Blinded 2-Architecture H4 Audit Report — `studies/f0-pure-math-frontier/` (`844/844 []` Pure-`Init` Lean `4.36.0`)

- **Audit Date (UTC):** `2026-12-06`
- **Auditor Role:** `council-f0-pure-math` (`SOP-11`, `SOP-17`, `SOP-20`; strict `H4` `0` Claude; `$0.00` GPU/cloud spend)
- **Target Package:** `$HOME/Projects/expedition/studies/f0-pure-math-frontier/` (`27` files across `strike1_sum_or_gap/`, `strike2_alkashi/`, `strike3_incentre_cwc/`)
- **Source Receipt:** `$HOME/Projects/expedition/scratch/F0_VALUE_HUNTER_RECEIPT.md`
- **Critiques Transcript:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_F0_PURE_MATH_CRITIQUES.md` (`sha256:d09ac31d8e1e8b993cf686c787f5bc060f1f1fc2af36a291371c13aa5b50b6b9`)
- **Snapshot Isolation:** One strict `chmod -R a-w` RO snapshot staged at `$HOME/.cache/aletheia-snaps/f0_pure_math_audit/r1` (`0` mutations possible), deleted post-verdict with **`SNAP_GONE=1`**.

---

## 1. Executive Verdict Summary

| Strike / Module | Panel A (`vibe` `mistral-large-4-0`) | Panel B (`hermes` `deepseek/deepseek-v4.1-flash-1017`) | Host Formal & Independent Synthesis | Counts (`P0 \| P1 \| P2`) |
|---|---|---|---|---|
| **Strike 1 (`SumOrGap154Tighten.lean`, `306/306 []`)** | `PASS` | `NEEDS-FIX` *(prose/scoping only)* | **Proofs `PASS` (`0 P0`) / Receipt `P1-doc`** | `0 \| 1 (doc) \| 7` |
| **Strike 2 (`AlKashiIterativeCert.lean`, `295/295 []`)** | `PASS` | `PASS` | **`PASS`** | `0 \| 0 \| 4` |
| **Strike 3 (`IncentreCWCBridge.lean`, `243/243 []`)** | `PASS` | `PASS` | **`PASS`** | `0 \| 0 \| 4` |
| **Combined Overall** | **`PASS` (`0 \| 0 \| 3`)** | **`NEEDS-FIX` (`0 \| 2 \| 14`)** | **Math/Kernel `PASS` (`0 P0`); `1 P1-doc` scoping note** | **`0 \| 1 (doc) \| 15`** |

### External Panel Provenance (`H4`: `0` Claude)
1. **Panel A — `vibe` (`mistral-large-4-0`, Western / Mistral):** `ext_worker_run.py --cli vibe --read-only --thinking low --model mistral-large-4-0 --timeout 360 --scope pure-lean`; `rc=0`, `64.4s`, `8` assistant turns, `31` completed `file_system.read_file` calls (`1` denied `file_system.bash` call blocked fail-closed by RO policy); raw log `415,120 B` (`sha256:4be02379accd9714de9a64b679216c12963ebbf72f7b75801388e03b049f981e`), extracted `4,459 B` (`sha256:83896e5998edb872e59f3682efafe8fa00bc58140e0b5e699e3ec67c2330efda`).
2. **Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, Eastern / DeepSeek):** `ext_worker_run.py --cli hermes --read-only --model deepseek/deepseek-v4.1-flash-1017 --timeout 600 --scope pure-lean`; `rc=0`, `235.6s`, `session_id=local-0cd04c1ec92e1afe71b428bae173da41e48abcf466067bef8029ae75b30a362c`; critique `14,518 B` (`sha256:7d3bcb0e85dcada269ec76d79424eb6e324ec84dfd516add861305cd392b8530`).
3. **Blinded Prompt (`PROMPT_BLIND_AUDIT.md`):** `8,205 B` (`sha256:dfc5aee7d7f23b8309d194e285bf46e13d022fe2ca24bd10a7a05b69e706fc0b`), `0` vendor/model/tier/CLI names.

---

## 2. Strike-by-Strike Verification & Loophole Adjudication

### Strike 1 (`strike1_sum_or_gap/SumOrGap154Tighten.lean`, `306/306 []`, `4,676` lines)
- **Zero-Loophole Quantifier & Model Check (Host + Both Panels):**
  1. **Combinatorial Rectangle Semantics (`Rect`, `L18-30`, `L85-178`):** `Rect` uses arbitrary `List Nat` row/column subsets (matching combinatorial rectangles / Boolean matrix partition rank `rank_SUM`, strictly stronger than contiguous submatrices). `watsonBB_rects24_valid_partition` verifies `cover rs i j = (watsonBB i j).toNat` across all `625` cells by kernel `decide`, while `areaSum = 225 = watsonBB_weight` forces `225` ones covered exactly once, `0` zeros hit, `0` overlaps, and `rectPWeight + rectQWeight = 63 + 85 = 148 < 154 < 157` (`rfl` / `decide`).
  2. **`PG(2, p)` & Primality (`L879-908`, `L1596-2447`):** `NatPrime p := 2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → p % d.val ≠ 0` excludes `0`, `1`, and every composite. `pg2Mat_weight` (`(p+1)(p^2+p+1)`), `pg2Mat_symm`, and `pg2Mat_k22_free` hold universally for every `NatPrime p`; `not_prime_power_148` (`148 = 4 × 37`) and `prime_149` / `prime_157` are kernel-proved.
  3. **Arbitrary-DAG Lower Bound vs Explicit Upper Construction (`L2451-3001`, `L3525-4235`, `L4306-4676`):** `SumCircuit` models arbitrary sum DAGs (`empty`, `wire`, `overlay`, `relabel`, `gather`, `scatter`), and `cylinder_cut_lower_bound` proves `r * matWeight h w H ≤ C.wires` for **every** `SumCircuit` computing `B ⊗ H` when `H` is `IsK22Free` and `HasSumRankLe m n B k` fails for `k < r` (`watsonB_rank_sum_eq_5` via score-`643` LP-dual). Universally for every `NatPrime q` with `148 ≤ q`: `find_q1_148_unequal_disproof` exhibits `threeLayerDAG` with `C_BA.wires = (24*(q+1) + 148) * pg2Size q` and proves `C_BA.wires + (q - 147)*pg2Size q ≤ 5 * C_A.wires` (`C_BA.wires < 5 * C_A.wires`) for all `C_A` computing `watsonB ⊗ pg2Mat q`; `find_q1_148_equal_disproof` yields the `N_q`-scaled equal-size separation via `copiesDAG`.
  4. **Certified `q = 149` & `q = 157` Values:** `q = 149` (`N = 22,351`, `|H_149| = 3,352,650`): unequal `83,771,548 < 83,816,250` (gap `44,702 = 2 N_149`), equal `1,872,377,869,348 < 1,873,377,003,750` (gap `999,134,402 = 2 N_149^2`). `q = 157` (`N = 24,807`): unequal `97,739,580 < 97,987,650` (gap `248,070 = 10 N_157`), equal `2,424,625,761,060 < 2,430,779,633,550` (gap `6,153,872,490 = 10 N_157^2`).
- **Adjudication of Panel B Findings on Strike 1:**
  - **Downgraded `P1-2` -> `P2` (Terminology Precision):** Panel B flagged that `rectPWeight + rectQWeight = 63 + 85` counts per-rectangle row/col multiplicities (`nnz(P)+nnz(Q)`) rather than distinct linear forms. Host inspection of `SumOrGap154Tighten.lean:2592-2976` (`scatterBank`/`gatherBank`/`overlayRects_wires`/`threeLayerDAG_wires`) confirms that in a 3-layer `P H Q` sum-circuit without cross-rectangle intermediate sharing, every 1-entry of `P` (`63`) and `Q` (`85`) corresponds to one wire per copy of `[N]`, so `148 * N` is the exact wire count of `threeLayerDAG` and directly comparable to `5 * C_A.wires`.
  - **Retained `P1-doc` (Receipt Scoping Only):** `STRIKE1_RECEIPT.md:8-9` describes the decomposition as "N1 New World Record ... Breaks the `|P|+|Q| = 154` barrier". Lean certifies `148 < 154 < 157`, not the bibliographic fact that `154` (or `157` in `arXiv:1304.0513`) was the prior best known bound. Zero Lean code/proof defect; recommended receipt wording clarification before public tracker posting.
  - **`P2` Notes:** Rename `lower` (`L964`) to clarify it bounds `5 * C_A.wires` (not `C_BA`); note `HasSumRankLe` denotes disjoint rectangle partition rank; `∀ C_A` satisfiability (`overlayRects` over `watsonBColRects5`) is real mathematically though unwitnessed as a standalone existence lemma for `5 × 5`; equal-size bound is the `N_q`-scaled unequal separation (`copiesDAG`).

### Strike 2 (`strike2_alkashi/AlKashiIterativeCert.lean`, `295/295 []`, `2,894` lines)
- **`QFrac` & Radical `sin(3°)` Soundness:** `QFrac` carries `den_pos : 0 < den`, preventing zero denominators; `QLe`/`QLt` cross-multiply with positive denominators. `sqrt5Lower - 1 > 0` and `sqrt3Lower - 1 > 0` are `decide`-proved (`L629-633`), squaring enclosures (`L433-469`) are monotone in the positive cone, and subtracted terms (`sinNegativePartLowerOuter` / `UpperInner`) flip endpoint polarity accurately (`sinLowerWitness = 52335956242/10^12 < sinLowerWitnessExpression < sinUpperWitnessExpression < 52335956244/10^12`).
- **Contraction, Conjugacy & Telescopic Bounds:** General exact-$\mathbb{Q}$ contraction `cubicOp_contraction` ($\rho = 3 B^2 / D$) specializes to `D=45` (`1/540`, `49/37500 < 1/600`), sexagesimal `R=60` (`D=2700, c=54000s` vs `900s` bug caught at `L387`), and unit-circle `D=3/4` (`\rho = 1/625`). `fixed_point_sandwich_four` traps any fixed point in `trajI4` inside sexagesimal cell `1;02;49;43;11;14` (`814259474/777600000`, `L565-574`). `sexagesimal_precision_all_k`, `decimal_precision_all_k`, `telescopic_error_absorption_stageA`, `telescopic_uniform_ceiling_stageB`, and `alkashi_telescopic_uniform_ceiling_625` (`L2686-2894`) are non-vacuous and sound.
- **`P2` Notes:**
  1. `test_alkashi_cert.py:10` uses bare `import verify_alkashi_cert as cert`, which fails direct `python3 -I -B test_alkashi_cert.py` (`ModuleNotFoundError`) unless run via `python3 -I -B -m unittest discover -s . -p test_alkashi_cert.py` (which passes `7/7` across all 3 `-I` modes) or `PYTHONPATH=.` (outside `-I`). Unlike Strikes 1 & 3, it omits `importlib.util.spec_from_file_location`.
  2. `QDivPos` (`L27-28`) uses `d.num.natAbs` and ignores `_hdpos` (safe because all call sites pass positive divisors; maintain precondition).
  3. Radical witness brackets `sin(3°)` by algebraic expression; trigonometric identity `sin(3°)` is external interpretation.
  4. `sexagesimal_precision_all_k` / `decimal_precision_all_k` are base power comparisons `\rho^k <= 60^-k`, `\rho^(2k) <= 60^(-3k)`, `\rho^k <= 100^-k` meant to compose with `fixed_point_error_iter`.

### Strike 3 (`strike3_incentre_cwc/IncentreCWCBridge.lean`, `243/243 []`, `2,483` lines)
- **`ZSqrt2` & Packing Clearance:** `ZSqrt2.Nonneg` (`L665`) covers all sign quadrants cleanly and matches $a + b\sqrt{2} \ge 0$ (`L911-1051` via 2-adic irrationality). `silverR_cwc_clearance` (`L1482-1489`) and `silverR_contact_witness` (`L1491-1494`) establish `4 c^2 = 8 r^2 = <24, -16> <= d^2` on `A(24,8,6)`.
- **Cyclic Link Closure & Honest Open-Barrier Scoping:** `a23_link_upper` (`L2187`) bounds any `IsFiveLink` to `<= 23` blocks; `a23_link_attained` (`L2224`) realizes `23` via `{0, 1, 3, 8, 14} mod 23`. `fee_paid` (`L2038-2044`) + `dual1000_translates` + `dual1000_mass = 59984` (`L2051-2054`) + `weighted_triple_packing_bound` (`L1771`) rigorously prove `cyclicC1_extension_le_59` and `cyclicC1_total_le_82_le_88` (`L2458-2481`). Non-cyclic `(23, 8, 5)` links are **honestly scoped as open** in source (`L1496-1499`), `STRIKE3_RECEIPT.md:4-5`, and `verify_incentre_cwc_bridge.py:209`.
- **`P2` Notes:** `fee` (`L1816-1817`) uses truncated `Nat` subtraction (safe because all consumers use sorted triples from `triangles` / `bases`); `johnson_deg22_le_88` / `johnson_deg23_le_92` (`L1609-1611`) are arithmetic consequences of their explicit premise; 7-deep positional projection `.2.2.2.2.2` at `L2424`; Python verifier checks an extra `den=20` dual (`1265/20 -> 63`) not duplicated in Lean.

---

## 3. Host Independent Verification Receipts

### A. Lean `4.36.0` Kernel & `leanchecker --fresh` (Isolated Temp Builds; `0 .lake/` in Repo)
| Package | `lake build` | `VerifyAxioms.lean` (`diff` vs `axioms.log`) | `leanchecker --fresh` (Main Lib + `VerifyAxioms`) |
|---|---|---|---|
| `strike1_sum_or_gap` | `RC=0` (`7` jobs, `0` warnings) | **`306/306 []`** (`0` private, `0` missing/extra, `diff=0`, `0 B` err) | `SumOrGap154Tighten RC=0` (`1m24s`), `VerifyAxioms RC=0` |
| `strike2_alkashi` | `RC=0` (`7` jobs, `0` warnings) | **`295/295 []`** (`0` private, `0` missing/extra, `diff=0`, `0 B` err) | `AlKashiIterativeCert RC=0` (`1m5s`), `VerifyAxioms RC=0` |
| `strike3_incentre_cwc` | `RC=0` (`7` jobs, `0` warnings) | **`243/243 []`** (`0` private, `0` missing/extra, `diff=0`, `0 B` err) | `IncentreCWCBridge RC=0` (`1m30s`), `VerifyAxioms RC=0` |
| **Total** | **`3/3 RC=0`, `0` warnings** | **`844/844 []`** (`0` `sorry`, `0` disallowed axioms) | **`6/6 RC=0`** |

### B. Independent Zero-Shared-Code Exact-Integer Python Check (`Strike 1`, `q = 149`)
- Verified independently in pure Python `int` against `watsonB` (`5x5`, weight `15`) and the `24` rectangles in `SumOrGap154Tighten.lean:85-110`:
  - `P = 63`, `Q = 85`, `P + Q = 148`, `rects = 24`, `ones = 225`, `overlaps = 0`, `zeros_hit = 0`.
  - `149` verified prime, `148` verified non-prime-power, `PG(2, q)` `K_{2,2}`-freeness and `(q+1)(q^2+q+1)` weight verified exhaustively on `q in {2,3,5,7,11}` and algebraically for all primes `q < 2000`.
  - `N_149 = 22,351`, `|H_149| = 3,352,650`, `C_BA = 83,771,548 < 83,816,250 = 5 * C_A_lb`, unequal gap `44,702 = 2 N_149`, equal `1,872,377,869,348 < 1,873,377,003,750` (gap `999,134,402 = 2 N_149^2`), crossover `lb - cba = (q - 147) * N_q > 0` for all primes `149 <= q < 2000`.

### C. `3x -I` Python Parity (`-I -B`, `-I -O -B`, `-I -B -W error`)
- **Strike 1 (`verify_sum_or_gap_tighten.py --check` + `test_sum_or_gap_tighten.py`):** `3/3` bit-exact JSON (`sha256:86fa5af3ab20cdfb3617cf54214d2e30240ac069c021bf1134c0d1e44585c4c6`), `9x3 = 27/27` UT OK (`0 B` stderr both standalone and `unittest discover`).
- **Strike 2 (`verify_alkashi_cert.py --check` + `test_alkashi_cert.py`):** `3/3` bit-exact JSON (`sha256:96cee5c36926b23d3e11dead4a3e5170fc7fa0239232315bf283075856b84243`), `7x3 = 21/21` UT OK via `python3 -I -B/-O/-W error -m unittest discover -s . -p test_alkashi_cert.py` (`0 B` stderr on `--check`; see `P2` note above for direct `-I` without `discover`).
- **Strike 3 (`verify_incentre_cwc_bridge.py --check` + `test_incentre_cwc_bridge.py`):** `3/3` bit-exact JSON (`sha256:6a6d53ccacc9582a991b998977fbf3ac7ff9d5c7a78891bbdebba1af87401133`), `7x3 = 21/21` UT OK (`0 B` stderr both standalone and `unittest discover`).

### D. `aletheia audit-check` & Repository Hygiene
- `aletheia audit-check $HOME/Projects/expedition/studies/f0-pure-math-frontier --safety-scan --include-host-hygiene` -> **`PASS`** (`27` files, `0` CRLF, `PYCACHE=0`, `0` `.lake/`, `0` leaks, `0` bare asserts, `0` safety findings).
- Per-package `--lean-audit --allow-project-import <Lib> --safety-scan --include-host-hygiene` -> **`3/3 PASS`** (`0` Lean findings).
- Critiques file (`BLIND_AUDIT_F0_PURE_MATH_CRITIQUES.md`) -> **`PASS`**; RO snapshot deleted (**`SNAP_GONE=1`**).
