# Staged Companion Issue Comment & Draft PR Body (`aska-physical/optifab`, bridging `#14`)

- **Governance Compliance (`aska-physical/dock#8 @ 59294c76` & Zero-Collision Policy):**
  1. **One issue before code:** Bridges open Issue `#14` (Defects #1 & #2 in `loop.py:42-75`, plus `MODEL.md` §2–§4 and `data/unit.json` `G1`/`G2`/`L7`) with a scoped companion comment below before opening the Draft PR.
  2. **Receiving-side pass/fail checker:** Ships a zero-float, zero-bare-`assert` (`-O`-safe) pure-Python-stdlib checker under `studies/cycle-thermal-contraction-audit/` that catches bad designs and passes valid designs.
  3. **Strict claim labeling (`dock#8`):** Explicitly labeled **`MODEL` / `CHECKER`** (exact pure-$\mathbb{Z}/\mathbb{Q}$ algebra anchored to pinned upstream literals) — zero physical plant measurement claims.
  4. **Zero collision:** Strictly add-only under `studies/cycle-thermal-contraction-audit/` (`4` files added, `+1,203/-0`, `0` edits to `verify.py`, `loop.py`, `formal/`, `results/`, or `.github/`, zero overlap with open PRs `#12` / `#13`).

---

## 1A. Ready-to-Post Companion Comment on `aska-physical/optifab#14`

> Complementing `#14` (Defects #1 & #2) without modifying `verify.py`, `loop.py`, `formal/`, or `results/` while `#13` is open, we staged a standalone, zero-float, zero-bare-`assert` (`-O`-safe) pure-$\mathbb{Z}/\mathbb{Q}$ receiving-side **`MODEL` / `CHECKER`** study under `studies/cycle-thermal-contraction-audit/`:
> 1. **Exact-$\mathbb{Q}$ Verification of Defect #2 (`qFix` omitted from `outage_ride_through`, `loop.py:58`):** From the pinned `funi-frame` literals (`P_it = 10,000 kW`, `U_roof = 1234/10000`, `A_roof = 2500 m²`, `U_wall = 132/1000`, `A_wall = 2476 m²`, `ΔT = 20 K`, `other_kw = 200 kW`), exact fixed heat is $q_{\text{fix}} = 2658833/12500\text{ kW}$ ($\approx 212.71\text{ kW}$), adding `2658833/37500 ≈ 70.90 kWh_th` during a `20`-min outage. On `#14`'s `2,400 kWh` / `30%` shed case, IT-only margin is exact `972,223 ppm <= 1,000,000` (false **`PASS`**) while corrected total energy `90158833/37500 ≈ 2,404.24 kWh_th` yields exact `1,001,765 ppm > 1,000,000` (**`FAIL`**); the `2,500 kWh` start design passes (`961,695 ppm`).
> 2. **Exact-$\mathbb{Q}$ Verification of Defect #1 (`loop.py:73`) & Second-Law Ceiling (`MODEL.md` §2):** Exact zero-load utility offset `utility(0) = 13353/35 ≈ 381.51 kW` makes `12` zero-shed outages artificially raise `eta_ppm` from `914,218` to `914,237`, whereas `utility(P) - utility((1 - shed) P)` keeps zero-shed `eta_ppm = 914,218` identically invariant. Exact rational Second-Law ceiling (`T_h = 58 °C`, `T_c = 18 °C`, `COP = 62/100`) is `20582334/496463 ≈ 41.458 °C` (`30 °C` PASS, `42 °C` FAIL).
> 3. **Transient Surge Contraction & `G2` Passive Multi-Sink Manifold Closure (`data/unit.json` `G1`/`G2`/`L7`):** Certifies exact $K$-stage leaky-buffer peak attenuation (`1/2 > 1/4 > 5/32 > 429/4096`, `2048/429 ≈ 4.77x` for $K=1\to 8$, plus honest non-monotone fixed-capacity control and contractive choke vs positive-feedback runaway) and exact Kirchhoff passive thermosyphon closure proving why `G2`'s `3`-sink parallel manifold (`aquifer + energy piles + sky-cooling roof`, $\beta_1 = 3$) achieves positive zero-pump circulation (`3/5` trunk, `1/5` per sink), `100%` single-pipe survival, and `6/7` double-pipe survival vs `0` circulation on a tree header ($\beta_1 = 0$) or isothermal coboundary loop.
>
> *(Strictly labeled `MODEL` / `CHECKER` — no plant measurement claims.)*

---

## 1B. Ready-to-Post Draft PR Body (`studies/cycle-thermal-contraction-audit @ 0966cdd6`)

**Title:** `studies: add exact-Q optifab #14 outage, cascade surge, and passive sink-loop audit`

**Body:**
> Add-only companion **`MODEL` / `CHECKER`** study under `studies/cycle-thermal-contraction-audit/` bridging Issue `#14`, `MODEL.md` §2–§4, and `data/unit.json` `G1`/`G2`/`L7` (`4` files added, `+1,203/-0`, `0` existing files touched, `0` overlap with `#12`/`#13`, `0` `.github/` diffs; base `main @ 74d68ea15ab7ed24`, head `0966cdd6bf9269d31497e74b86e881837ea9ee0a`).
>
> ### What This Study Certifies (Pure Python Stdlib Exact $\mathbb{Z}/\mathbb{Q}$, Zero Floats, Zero Bare `assert`s)
> - **Part A — Exact-$\mathbb{Q}$ `optifab#14` Defects #1 & #2 + Second-Law Ceiling:**
>   - `defect2_2400kwh_30pct_shed_false_pass_caught`: exact `q_fix = 2658833/12500 kW`, `e_total = 90158833/37500 kWh_th` ($\approx 2,404.24\text{ kWh}_{\text{th}}$), catches buggy IT-only admission (`972,223 ppm <= 1,000,000`) against true corrected overrun (`1,001,765 ppm > 1,000,000`, **`FAIL`**); `2,500 kWh` start design passes (`961,695 ppm`, **`PASS`**).
>   - `defect1_zero_outages_30c_recooling_passes` vs `defect1_12_outages_42c_recooling_fails`: exact `utility(0) = 13353/35 kW` raises buggy `eta_ppm` (`914,218 -> 914,237`) while corrected `eta_fixed_ppm = 914,218` stays invariant; exact Second-Law ceiling `20582334/496463 °C` (`30 °C` **`PASS`**, `42 °C` **`FAIL`**).
> - **Part B — Op 2 $K$-Stage Thermal-Buffer Surge Contraction & Choke vs. Runaway (`G1`/`L7`):**
>   - Exact recurrence matches negative-binomial closed form (`K = 1, 2, 4, 8`, $\alpha = 1/2$), strict peak contraction `1/2 > 1/4 > 5/32 > 429/4096` (`2048/429 ≈ 4.77x`), exact energy conservation, honest non-monotone fixed-capacity control (`K = 1, 2, 3`), and `6`-step contractive flow choke (**`PASS`**) vs positive-feedback runaway (**`FAIL`**).
> - **Part C — Op 3 $\beta_1 \ge 1$ Passive Multi-Sink Manifold Closure & Redundancy (`G2`):**
>   - Exact Kirchhoff solver (`B q = 0`, Tellegen $\eta^\top q = q^\top G^{-1} q$, diurnal sign reversal): dead-end tree ($\beta_1 = 0$, `0` flow, `0` 1-pipe survival, **`FAIL`**), coboundary isothermal loop (`0` flow, **`FAIL`**), single buoyancy loop (`1/4` power, `1` 1-pipe survival, `0` 2-pipe survival), and `G2` `3`-sink parallel manifold (`5` nodes, `7` edges, $\beta_1 = 3$, `3/5` trunk / `1/5` per sink, `1` 1-pipe survival, `6/7` 2-pipe survival, **`PASS`**).
>
> ### Verification Receipts
> - **4-mode isolated `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`):** `--standalone --json` bit-identical SHA-256 `0909b143baa908e39812756c8b6f54d9751ea61232f6ce543736b06a2dadb2e2` (`cmp -s` exact vs `optifab_bio_thermal_certificate.json`); `--check` `OK` (`payload_sha256=bc864504b4815d7b...`, `certificate_sha256=2e40efa12e5d8a24...`); `test_optifab_bio_thermal_r5.py` `3/3 OK` (`0` skipped) in all 4 modes.
> - **Mutation & hygiene gates:** `aletheia v2.0.0 mutate --max-mutants 0 --add-cwd`: **`62/62` (`100.0%`) KILLED** (`0` survived, `truncated=False`); exhaustive AST `BoolOp` sweep: **`6/6` (`100.0%`) KILLED**; `aletheia v2.0.0 audit-check studies/cycle-thermal-contraction-audit --strict-ancestors --safety-scan PASS` (`4` files, `2/2` R4, `0` bare asserts/CRLF/leaks/pycache/safety; includes `bit_length() <= 1329`, strict 64-lowercase-ASCII-hex check before `hmac.compare_digest`, and non-str root-key rejection before `sorted(cert.keys())`).
> - **Evidence label (`dock#8`):** Strictly `MODEL` / `CHECKER` (not a physical plant measurement).
