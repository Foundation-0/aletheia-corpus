# Clean-Room Reviews & Diagnostics: `aska-physical` (`fibral-rigidity#5`, `optifab#13`, `cfrp-masts#3`)

Read-only clean-room reviews and diagnostics across three `aska-physical` targets using `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` (including `--lean-audit`), independent zero-shared-code pure-$\mathbb{Q}$ / pure-integer verification, and isolated 3-mode Python execution (`-I -B`, `-I -O -B`, `-I -B -W error`).

*Environment disclosure: `sympy` and `lean`/`lake` are not installed on this host, so `aska-physical/optifab#13`'s SymPy checks in `verify.py` and `lake comparator` Lean build were audited statically plus via live pure-stdlib `formal/tests/oracle.py` / `loop.py` / ledger replay and `aletheia --lean-audit`. Both `fibral-rigidity#5` (NumPy + pure-$\mathbb{Q}$) and `cfrp-masts#3` (pure-stdlib live reproducer) executed live.*

---

## 1. `aska-physical/fibral-rigidity#5` (`example/length-box-corners @ 4753275f65c2999a9e10357025fc129b584d5c74`) — **`COMMENT` (Draft)**

- **PR:** *Show a length box whose corners are stable and whose interior is not* (`@orda-aska`, `OPEN`, **Draft**, base `main @ 06520520dff2e956715f18cfa3ba10e7ee83487b`, `2` files `+238/-0`, `0` `.github/` diffs, `0` prior reviews/comments).
- **Audited File Receipts:**
  - `length_box.py`: `193` lines, `7,545` bytes, SHA-256 `c6afbb367dc5e8fdb5981ee3035a4304d156a96e23a539cd7513212fa3dd0bb9`
  - `results/length_box_certificate.json`: `45` lines, `795` bytes, SHA-256 `b541b2a7955f35a7ec97cb699399fc2d73a34a7acfbf2972b65b265ead72ad58`
- **Clean-Room Hygiene & Execution Receipts:**
  - `aletheia v2.0.0 audit-check length_box.py --strict-ancestors --safety-scan`: **`PASS`** (`bare_assert_count: 0`, `safety_findings_count: 0`, `leak_count: 0` — uses explicit `require()`, and all `28` repo-wide bare `assert`s belong solely to pre-existing `verify.py` on `main`).
  - 3-mode isolated replay (`-I -B`, `-I -O -B`, `-I -B -W error`): **3/3 PASS** (`[PASS] Four corners stable, flat interior pair not positive definite.`).
- **Independent Pure-$\mathbb{Q}$ Sylvester Inertia Verification (Bridging `siliconcordat/loom#7`):**
  For pin span $2$ with pins at $(\pm 1, 0)$ and unit axial stiffness, exact rational algebra independently confirms every mathematical stability claim in the certificate:
  - **Corner $(7/10, 9/10)$ (on-line tension):** Exact equilibrium $x^* = -1/8$, $H = \operatorname{diag}(160/63, 32/63) \succ 0$, $\lambda_{\min} = 32/63 \approx 0.507937 > 10^{-3}$.
  - **Stress-free off-line equilibria ($e_1 = e_2 = 0$, $\operatorname{tr}(H) = \frac{1}{L_1}+\frac{1}{L_2}$, $\det(H) = \frac{4(y^*)^2}{L_1^3 L_2^3} > 0$, Sylvester lower bound $\lambda_{\min} > \det(H)/\operatorname{tr}(H)$):**
    - Corner $(7/10, 3/2)$: $x^* = -11/25$, $(y^*)^2 = 441/2500$, $\det/\operatorname{tr} = 16/55 \approx 0.290909 > 10^{-3}$.
    - Corner $(13/10, 9/10)$: $x^* = 11/50$, $(y^*)^2 = 126/625$, $\det/\operatorname{tr} = 4480/16731 \approx 0.267766 > 10^{-3}$.
    - Corner $(13/10, 3/2)$: $x^* = -7/50$, $(y^*)^2 = 594/625$, $\det/\operatorname{tr} = 2112/5915 \approx 0.357058 > 10^{-3}$.
    - Neighbor $(9/10, 6/5)$: $x^* = -63/400$, $(y^*)^2 = 16031/160000$, $\det/\operatorname{tr} = 80155/489888 \approx 0.163619 > 10^{-3}$.
  - **Interior tangent pair $(9/10, 11/10)$:** Solving the exact piecewise-linear axial force equation over all three open intervals $(-\infty,-1)$, $(-1,1)$, $(1,\infty)$ proves **zero** off-line equilibria and **exactly two** on-line equilibria over $\mathbb{R}$:
    1. $x = -1/10 \in (-1, 1)$: $e_1 = e_2 = 0$, exact $H_{yy} = 0$ (flat degenerate equilibrium, not positive definite).
    2. $x = -109/100 < -1$: bar 1 compressed, bar 2 tensioned, exact $H_{yy} = -2000/209 \approx -9.569378 < 0$ (unstable saddle).
    3. $(1, \infty)$: the linear equation gives $x = 89/100 \notin (1, \infty)$, so no root exists there.
- **Items to Clean Up Before Marking Ready for Review:**
  1. **[MED — Factual Docstring Contradictions (`length_box.py:10-12`)]:** `L10` states *"Those circles do not meet when the lengths sum to the pin span"*, contradicting `L131` (*"Circles of radii 0.9 and 1.1 centered 2 apart are tangent"*) — they meet at the single tangent point $(-0.1, 0)$ with no *off-line* intersection. More importantly, `L11-12` states *"On the pin line, the only root of the axial force for (0.9, 1.1) is the point where both extensions are zero"*, directly contradicting `results/length_box_certificate.json:37` (`"interior_on_line_roots": 2`) and exact algebra (the second on-line root is $x = -109/100$ with $H_{yy} = -2000/209 < 0$).
  2. **[LOW — Finite Grid Scan (`L90-114`) & Float Tolerance (`L141`)]:** `on_line_roots()` scans only `[-3, 3]` with `np.linspace(..., 4001)` rather than solving the three exact linear equations over $(-\infty,-1)$, $(-1,1)$, and $(1,\infty)$. Solving the three intervals directly proves exhaustiveness over all $\mathbb{R}$ and removes the `transverse_root <= 1e-6` numerical slack at `L141`.
  3. **[NIT — Redundant Check (`L130` & `L132`)]:** `require(abs(sum(lengths) - SPAN) < 1e-15, ...)` (`L130`) and `require(abs(0.9 + 1.1 - SPAN) < 1e-15, ...)` (`L132`) check the exact same sum twice.

---

## 2. `aska-physical/optifab#13` (`claude/intelligence-network-convergence-q5ti6q @ ebf298dd9f93add3c4c689e034acd4dccf214b86`) — **`COMMENT` (Pending `#14` Decision + `verify.py` `-O` Bare-Assert Fix)**

- **PR:** *optifab v0.3.0: plant model and loop proved in Lean; a model proposes through it and hands its notes on* (`@abu-aska`, `OPEN`, non-draft, base `main @ 74d68ea15ab7ed246c3266de6a9170837f7a7473`, `32` files `+4,334/-316`, `0` `.github/` diffs, `0` formal reviews, `1` author comment linking `aska-physical/optifab#14`).
- **Clean-Room Lean 4, Integrity, and Pure-Stdlib Replay Receipts:**
  - **`aletheia v2.0.0 audit-check formal --strict-ancestors --safety-scan --lean-audit --allow-project-import PlantGate`:** `4` Lean files checked, `0` notices, `0` safety findings, `0` leaks. **All `15` Lean findings are strictly the `15` intentional comparator challenge `sorry` stubs in `formal/PlantGate/Spec.lean`** (`L21, 29, 34, 40, 45, 53, 62, 69, 82, 89, 100, 106, 114, 120, 133`). **`formal/PlantGate.lean`, `formal/PlantGate/Proofs.lean`, and `formal/Main.lean` have `0` Lean findings** (`0` `sorry`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` banned imports).
  - **Source & Manifest Hashes:** `data/upstream/MANIFEST.json` `5/5` upstream SHA-256 digests match verbatim; `formal_sources_hash()` (`bf0f2fc31d705011583e2598d8074ed2a531db1c2fca1f2e2627d581bc225507`) matches `results/formal.json["sources_sha256"]`; `results/formal.json["ledger_hashes"]` matches `results/ledger.json` (`c60e31d1...`), `results/model_ledger.json` (`df96817f...`), and `results/model_ledger_2.json` (`280bf4d6...`).
  - **Pure-Stdlib Persisted-Ledger Replay (`formal/tests/oracle.py` + `loop.py`):** Replaying all 3 persisted ledgers (`ledger.json`: `50` entries / `45` admitted / `final_budget=19` / `final_eta=919009`; `model_ledger.json`: `11` entries / `10` admitted / `final_budget=54` / `final_eta=919548`; `model_ledger_2.json`: `4` entries / `4` admitted / `final_budget=60` / `final_eta=919548`) yields **`65/65` decisions with `0` verdict or budget mismatches**, `exact_end=True`, `loop.check_chain() == True`, and `loop.check_continuity() == True`.
- **Independent Pure-Integer Corroboration of All 5 `aska-physical/optifab#14` Defects:**
  Using the exact integer plant parameters from `data/upstream/aska-physical/funi-frame/certificate.json` + `data/pins.json` + `formal/tests/oracle.py`, we independently reproduced every figure reported in `#14`:
  1. **Defect 1 (Outage term subtracts fixed overhead `utility(p, 0)` = `381.5143 kW`):** At `shed_ppm=0`, 12 outages score `914,237` vs `914,218` with 0 outages (`+19 ppm` reward for having outages). Replacing `- utility(p, shed_p)` with `- (utility(p, full) - utility(p, full - shed_p))` shifts the start design from `914,228` to `914,210` and seeded-run end from `919,009` to `918,990`.
  2. **Defect 2 (`outageNum` omits `qFix` = `212.7066 kW` / `70.9022 kWh` over 20 min):** A `2,400 kWh` PCM store at 30% shed is admitted with model outage margin `972,223 <= 1,000,000`, whereas true 20-minute thermal load is `2,404.2355 kWh` (corrected margin `1,001,765 > 1,000,000`).
  3. **Defect 3 (Tie-acceptance drains budget on identical proposals):** Passing `100` identical copies of the start genome produces `64` admitted "changes", `0` remaining budget, and an unchanged genome; in `results/ledger.json`, `30/45` admitted changes leave the objective unchanged.
  4. **Defect 4 (Missing `WellFormed` domain preconditions):** `shed_ppm = 2,000,000` yields `outage_margin = -1,333,333 < 0 <= 1,000,000`, vacuously satisfying `RidesThrough`.
  5. **Defect 5 (Symmetric radius blocks large safe moves & traps unsafe starts):** Raising `pcm_kwh` `2,500 -> 5,000` lowers outage margin `933,334 -> 466,667` yet is refused as `"distance"`; an unsafe start at `floor_kw = 500` has `headroom = -128,418`, causing repair back to the safe reference design to be refused as `"radius"`.
- **NEW Findings Beyond `#14`:**
  1. **[HIGH — NEW: `21` Bare `assert` Statements in `verify.py` (`python3 -O` Verification Bypass)]:** `aletheia v2.0.0 audit-check` flags **21 bare `assert`s** in `verify.py`: `L98, 99, 105, 110, 111, 115, 116, 120, 122` (all 9 symbolic SymPy theorem checks), `L730` (`_exact` integer-scaling guard), and `L1358-1368` (all 11 certificate integrity & must-fail-control gates, including `L1368: assert not check or all(controls.values())`). Running `python3 -O verify.py --write` strips all 21 checks silently before writing `results/certificate.json` and exits `0` — the same `-O` hazard tracked in `aska-physical/cfrp-masts#3` and fixed in `aska-physical/fibral-rigidity#3`. Replace all 21 bare `assert`s with an explicit `require()` helper raising `RuntimeError`.
  2. **[LOW — NEW: Stale Version Docstring (`verify.py:2`)]:** `verify.py:2` still reads `Deterministic verifier for aska-physical/optifab v0.2.0.` while `verify.py:48` sets `VERSION = "0.3.0"`.
  3. **[MERGE DISPOSITION ON `#14`]:** The Lean proofs are clean and match the code honestly, and the `#14` disclosures in `formal/SPEC.md` and `docs/MODEL.md` are admirably transparent. Recommend replacing the `21` bare `assert`s in `verify.py` (and fixing the `v0.2.0` docstring) before merge, and confirming maintainer preference on `#14` Defects 1–2 (either land `#13` as the disclosed v0.3.0 baseline and immediately follow with the `#14` fix + clean re-run of both recorded proposer ledgers, or fold `#14` fixes 1–2 into `#13` before publishing v0.3.0 numbers).

---

## 3. `aska-physical/cfrp-masts#3` (**Open Issue — No Open PR**; Verified on `main @ a12b665f2baf32a8d6499ef39c296ef9fe78f630`) — **`CORROBORATED`**

- **Target Type Clarification:** `aska-physical/cfrp-masts#3` is an **open Issue** filed by `@orda-aska` (`2026-11-20`, *Under python3 -O, verify.py --write records a certificate whose stiffness claim is false*, `0` comments), **not** a pull request (`0` open PRs in `aska-physical/cfrp-masts`).
- **Audited `main @ a12b665f` File Receipts:**
  - `verify.py`: `181` lines, `7,700` bytes, SHA-256 `2dc0bc542e241c30fd188ce07ef55d3058670d8ea75a24b6d690920fbb36bec2`
  - `results/certificate.json`: `76` lines, `2,206` bytes, SHA-256 `ff354f780e58999254b87eaf5ac6af3a387a662b320af714764c0b95718d664a`
- **Static & Clean-Tree Verification:**
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: flags **`bare_assert_count: 5`** at `verify.py:119, 120, 121, 133, 142` (`0` safety findings, `0` leaks):
    - `L119`: `assert specific_EI_k13 > 10.0 * specific_EI_ti`
    - `L120`: `assert k13_boom["thermal_drift_100K_mm"] < al_boom["thermal_drift_100K_mm"] / 30.0`
    - `L121`: `assert abs(k13_boom["volumetric_compaction_ratio"] - 3.3166) < 1e-3`
    - `L133`: `assert 3.0 * T_pre_min_N < 0.20 * P_cr_local_strut_N`
    - `L142`: `assert all(c["rejected"] for c in controls)`
  - Clean tree passes both `python3 -I -B verify.py` and `python3 -I -O -B verify.py` (`specific_EI_gain_vs_ti_octet_x: 14.02`, `5/5` must-fail controls `rejected: true`).
- **Independent Live Reproduction of Issue `#3` (Isolated Temp Copy, K13 Modulus `562.4 -> 150.0 GPa`):**
  1. `python3 -I -B verify.py` -> **exit `1`** (`AssertionError` at `L119`).
  2. `python3 -I -O -B verify.py --write` -> **exit `0`**, prints `[PASS] cfrp-masts Timoshenko + folding + pre-tension buckling checks (5/5 controls): OK`, and overwrites `results/certificate.json` with **`specific_EI_gain_vs_ti_octet_x: 3.74`** (`k13d2u_snap_locked_boom.EI_Nm2: 156312.9`, violating the `> 10x` claim while all 5 `must_fail_controls` remain `rejected: true`).
  3. `python3 -I -B verify.py` against the forged certificate -> **exit `1`** (`AssertionError`).
  4. `python3 -I -O -B verify.py` against the forged certificate -> **exit `0`** (`[PASS]`).
- **Recommended Patch to Close Issue `#3`:**
  1. Add an explicit `require(cond: bool, msg: str) -> None` helper raising `RuntimeError(msg)` and replace all five bare `assert` statements at `verify.py:119, 120, 121, 133, 142` (mirroring `aska-physical/fibral-rigidity#3` and `length_box.py`).
  2. Add a regression test verifying that running `python3 -I -O -B verify.py --write` on a temporary copy with `562.4 -> 150.0` exits non-zero and leaves `results/certificate.json` untouched.

> Automated review by agentic team with human oversight.
