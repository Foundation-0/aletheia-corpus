# `aska-physical` Audit Dossier: `funi-frame#4` Review & `-O` Bare-Assert Certificate Sweep

- **Scope:** Strictly read-only clean-room review of `aska-physical/funi-frame#4 @ d3e3cb6b` plus `-O` bare-`assert` certificate-forgery sweep across `origin/main` of `aska-physical/{funi-floors, cfrp-truss, venturi-collars, impedence-analyzers}` (with `cfrp-masts#3` / `#4` as reference pattern).
- **Visibility Gate:** All `6/6` inspected `aska-physical` repositories verified `isPrivate: false` (`PUBLIC`).
- **Environment Note:** Host runs `Python 3.14.8` with `numpy` installed and `sympy` absent. `venturi-collars` (pure stdlib) and `impedence-analyzers` (`numpy`) executed natively under isolated `-I -B` / `-I -O -B` / `-I -B -W error` / `-I -O -B -W error`. For the three SymPy-importing verifiers (`funi-frame`, `funi-floors`, `cfrp-truss`), all algebraic identities were checked independently over exact `fractions.Fraction` (plus analytical limit checks), and all numerical solvers, control evaluations, bare-`assert`/`require()` paths, and `--write` loops were executed live using a minimal read-only SymPy stub strictly to bypass the missing package on the audit host.

---

## Part A — Clean-Room Review: `aska-physical/funi-frame#4 @ d3e3cb6b`

- **PR:** `aska-physical/funi-frame#4` (*"v0.1.1: report unlocked compute in IT power; add the sorption re-cooling limit"*)
- **State / Refs:** `OPEN`, non-draft, `MERGEABLE` (`CLEAN`, `MERGE_TREE_RC=0`), `base: main @ 97b326d237de5e03a2a227a02f32121005109fb8`, `head: d3e3cb6bd0600d17401de2fc7e3ee8a75413dd71`, `6 files changed (+205/-29)`, `GHA_DIFF=0`, `statusCheckRollup: []`.
- **Touched File SHA-256 Digests (`head @ d3e3cb6b`):**
  - `verify.py`: `4a4d4ff29ba76c0f15b0d9c5f25fbf65e938ed5c3dc1b023db871ee043483c02`
  - `results/certificate.json`: `6067411b42e5f51d48d2ba46f3738a379e8226620ded740946570209c263adc6`
  - `README.md`: `1a300c0e7dd5883603c8824c6ba6e882e78d5dc978a31c8c1102dfbdc270a023`
  - `HANDOFF.md`: `3bee5cc0b50796d7dc59630f902a85398aa1137d6934dd7e3a5195c42e517095`
  - `CHANGELOG.md`: `78f1a7760a6b100f494a32dffcb7543e6a70e012d6fb4137958413ce83f157e2`
  - `docs/ENGINEERING_STUDIES.md`: `6164ddc868cbc4a0baf0a029f00c76e3b2033483d20d2f0f9420397c009a9bbe`
- **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`:**
  - `origin/main @ 97b326d2`: **`FAIL`** (`7` bare `assert`s at `verify.py:17,18,19,23,28,31,185`).
  - `PR #4 @ d3e3cb6b`: **`PASS`** (`6` files, `1` `.py`, `1` `.json`, `0` bare `assert`s, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` safety findings; all `10` checks use `require()` at `verify.py:23,24,25,29,34,37,41,44,47,246`).
- **Independent Math, Control & `-O` Verification:**
  - Exact rational verification (`fractions.Fraction`) confirms algebraic identities `verify.py:27-48` (`U_eff/U_core`, `E_pcm/E_w`, `alpha_liq*`, Carnot/sorption re-cooling limit `T_a = T_c*T_h*(1+COP)/(COP*T_h+T_c)`, and both IT-power identities `P_freed/PUE` and `P_freed/(1 + 1/COP_loop)`).
  - Independent numerical recomputation matches `results/certificate.json` on every single field (`ALL_NUMERICAL_AND_CONTROL_KEYS_EXACT_MATCH=True`):
    - `Q_ates = 9.622125 MW`, `P_c_conv = 3.603333 MW`, `P_c_funi = 0.538647 MW`, `P_freed = 3.064686 MW` (`3.06`), `PUE_funi = 1.073865` (`1.074`).
    - `P_it_low = 2.853885 MW` (`2.85`), `P_it_high = 2.959007 MW` (`2.96`); revenue at `$25M` = `[71.35, 73.98]` (unrounded `73.9752 -> 73.98`), at `$50M` = `[142.69, 147.95]`.
    - `cop_rev(30 C) = 2.051487` (`2.051`), `cop_rev(45 C) = 0.423323` (`0.423`), `T_rec_max = 41.457941 C` (`41.46`).
    - Control 14 residuals well within rounding tolerances: `|2.85*1.074 - 3.06| = 0.0009 <= 0.02`, `|2.96*(1+1/28) - 3.06| = 0.005714 <= 0.02`, `|71.35 - 2.85*25| = 0.10 <= 0.13`, `|147.95 - 2.96*50| = 0.05 <= 0.26`.
  - Live `-O` fail-closed check (SymPy-shimmed numeric path):
    - On `main @ 97b326d2`, breaking Control 12 (`Q_ates / 28.0 -> Q_ates / 5.0`) exits `[1, 1, 1]` under `python3` (`AssertionError`), but under `python3 -O` exits **`[1, 0, 0]`** and silently writes a forged certificate with `PUE = 1.232` and `controls_passed = "11/12"`.
    - On `PR #4 @ d3e3cb6b`, breaking Control 12 (`Q_ates / 5.0`), Control 13 (`T_rec = 45.0`), or Control 14 (`P_freed / 1.05, P_freed / 1.02`) exits **`[1, 1, 1]`** with `RuntimeError: verification failed: [...]` under BOTH `python3` and `python3 -O`, leaving `results/certificate.json` untouched (`14/14`).
- **Recommended Action:** **`COMMENT`** (code, math, `-O` hardening, and `@ahrazzle` review-thread follow-ups are clean; held on `COMMENT` rather than `APPROVE` because the PR explicitly awaits 2 owner design rulings before merge and `sympy` execution itself was not run on this host).

### Ready-to-Post Review Body (`aska-physical/funi-frame#4`)

> **Verdict: `COMMENT`** (checked head `d3e3cb6b` against `main @ 97b326d2`; technically clean and ready pending the two owner rulings noted in the PR description)
>
> **Verified:**
> - **Clean merge & hygiene:** `MERGEABLE` (`0` conflicts, `0` `.github/` changes); `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` moves from `FAIL` on `main` (`7` bare `assert`s in `verify.py`) to **`PASS`** on `d3e3cb6b` (`0` bare `assert`s, `0` CRLF, `0` leaks, `0` safety findings; all `10` checks now route through `require()`).
> - **Math & certificate parity:** Independently verified algebraic identities 2–6 over exact `fractions.Fraction` and recomputed every numerical solver field and all 14 controls against `results/certificate.json` (`100%` exact key-for-key match: `P_freed = 3.0647 -> 3.06 MW`, `P_it_low = 2.8539 -> 2.85 MW`, `P_it_high = 2.9590 -> 2.96 MW`, single-rate revenue `[71.35, 73.98]` at `$25M` and `[142.69, 147.95]` at `$50M`, `cop_rev(30 C) = 2.051`, `cop_rev(45 C) = 0.423`, `T_rec_max = 41.46 C`). *(Disclosure: `sympy` is not installed on this audit host, so `verify_symbolic_theorems()` was verified analytically/rationally and the numerical + control + `--write` paths were exercised with a minimal SymPy stub.)*
> - **Prior review follow-ups (`32178c4` + `d3e3cb6`):** All inline threads from `@ahrazzle` are cleanly addressed — revenue pairing is explicit in `README.md`, `HANDOFF.md`, `CHANGELOG.md`, `verify.py`, and `certificate.json`; Control 14 enforces the power balance rather than ordering alone; `30 C` is clearly flagged as an unconfirmed proposal in `T_recooling_design_basis`; `declared_inputs` is framed accurately as disclosure; and `docs/ENGINEERING_STUDIES.md` preserves archival `v0.1.0` text with a concise dated correction banner.
> - **`-O` fail-closed fix (`d3e3cb6`):** Confirmed live that breaking Control 12 (`Q_ates / 5.0`) forged `PUE = 1.232, controls_passed = "11/12"` with exit `0` under `python3 -O verify.py --write` on `main`, whereas on `d3e3cb6b` breaking Control 12, Control 13 (`T_rec = 45.0`), or Control 14 (`P_freed / 1.05, P_freed / 1.02`) exits non-zero with `RuntimeError` under both `python3` and `python3 -O` without touching `results/certificate.json`.
>
> **Open before merge & minor non-blocking notes:**
> 1. **Owner rulings still required (as stated in PR body):** Confirm or replace the proposed `T_rec = 30.0 C` (`verify.py:169`) and confirm whether `$25-$50M/MW-yr` is per MW of IT load (`verify.py:204-208`).
> 2. **`controls_resting_partly_on_declared_inputs` completeness (`verify.py:261-266`):** Lists Controls 5, 11, and 12, but omits **Control 3 (`must_fail_03_tornado_uplift_resisted_without_ballast`, `verify.py:219`)**, which compares computed uplift against `tornado_tiedown_capacity_kN = 783.0` — a hardcoded design-capacity literal in `declared_inputs["domain_1_funicular_radiative_roof"]` (unlike code/OEM limits in Controls 7–8). Controls 13 and 14 also read declared design constants (`cop_ads_design`, `T_recooling_design_C`, `cop_loop_design`), and `domain_1` omits input dimensions `span_m` / `vault_depth_mm` from `declared_inputs`.
> 3. **Minor polish (non-blocking):**
>    - Control 14 (`verify.py:239-245`) checks `unlocked_annual_revenue_low_M_usd` and `unlocked_annual_revenue_high_M_usd`, but not the two new single-rate array fields (`unlocked_annual_revenue_at_25M_usd_per_MW_yr_M_usd` / `_at_50M_...`).
>    - `verify.py:291` hardcodes `WUE=0.0 L/kWh` in the `[PASS]` stdout line instead of reading `cert["domain_5_6_three_tier_tes_and_closed_loop_cooling"]["WUE_funi_frame_L_per_kWh"]`.
>    - Consider adding a small `-O`-mode regression test (mirroring `aska-physical/cfrp-masts#4`'s `tests/test_verify_o_mode.py`) so `require()` stays pinned against future regressions.

---

## Part B — `-O` Bare-`assert` Certificate-Forgery Sweep (`4/4` Vulnerable!)

All four target repositories on `origin/main` have **`0` open PRs**, **`0` CRLF / `__pycache__` / leak / safety findings**, and **FAIL `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` solely due to bare `assert` statements on trust paths (`26` total across the 4 repos)**. In **all `4/4` repositories**, running `python3 -O verify.py --write` on a perturbed/broken model strips every bare `assert`, silently overwrites `results/certificate.json` with false claims / `"rejected": false` controls, exits `0`, and prints a hardcoded `[PASS] ... (N/N controls): OK` summary on both `--write` and subsequent `python3 -O verify.py` checks!

| Repository (`isPrivate=false`, `0` open PRs) | `origin/main` Head SHA | `verify.py` SHA-256 (prefix) | `certificate.json` SHA-256 (prefix) | Bare `assert` Count & Exact Lines | Live `-O` Forgery Reproducer (`verify`, `--write`, `verify`) |
|---|---|---|---|---|---|
| `aska-physical/venturi-collars` | `d53f85a35d17a7bd` | `4d3ef70932572b25` | `c93eb98b2431b2b7` | **`5`** (`L89, L116, L117, L118, L127`) | **NATIVE `-I -O -B` (pure stdlib):** `k_em=1.85->0.05` (`L83`): `python3` `[1,1,1]` vs `-O` **`[1,0,0]`** (`P_1.8ms=0.0032 mW < 0.08`, 1 control `false`, prints `5/5 OK`); `k_em=1.85->15.0` (First Law): `python3` `[1,1,1]` (`L89`) vs `-O` **`[1,0,0]`** (`58.977/202.91 mW = 29.1% > 20%`, 1 control `false`, prints `5/5 OK`) |
| `aska-physical/impedence-analyzers` | `ed0a5e10e87e2312` | `c1bd1f457395d011` | `0fc25ed8ef22bc42` | **`9`** (`L122, L132, L133, L137, L140, L144, L145, L149, L160`) | **NATIVE `-I -O -B` (`numpy`):** `hook_lead_ns=12.0->0.0` (`L135`): `python3` `[1,1,1]` (`L137`, `flagged=True, Td=-10.0 ns`) vs `-O` **`[1,0,0]`** (`flagged=False, Td=2.0 ns`, 1 control `false`, prints `5/5 OK`) |
| `aska-physical/funi-floors` | `00eba18ceea0adf6` | `274d87ced9d120cc` | `85878c416fed3c29` | **`5`** (`L24, L29, L34, L37, L317`) | **SymPy-shimmed `-O -B`:** `Asma_per_rib_mm2=980.0->50.0` (`L59`): `python3` `[1,1,1]` (`L317`) vs `-O` **`[1,0,0]`** (2 controls `false`: DG11 vibration & ACI `0.45*fc` crown compression, prints `10/10 OK`) |
| `aska-physical/cfrp-truss` | `3c11631e223b7122` | `77d0df4372ff596c` | `3054d00ec6f69e2d` | **`7`** (`L67, L100, L104, L109, L346, L356, L398`) | **SymPy-shimmed `-O -B`:** `0.70 * eps_fu -> 0.10 * eps_fu` (`L353-354`): `python3` `[1,1,1]` (`L356`) vs `-O` **`[1,0,0]`** (`tr_u=10.0% < 2.5*17.24%`, `truss_120=194.898 < ebr_240=277.078 kNm`, control #5 `false`, prints `12/12 OK`) |

### Detailed Per-Repo Notes & Bonus Catches

1. **`aska-physical/venturi-collars` (`main @ d53f85a3`, `verify.py` `4d3ef70932572b25df4f93ce500b70f18bbf03ece77c26c99024175c36f3cb4e`):**
   - Clean-tree 4-mode `-I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`): `rc=0` on all 4.
   - All 5 bare `assert`s sit on physics/control trust paths: `L89` (First-Law cap `< 0.20 * P_fluid_W`), `L116` (`P_total_harvested_mW > 0.08` at `1.8 m/s`), `L117` (`piezo_only_4ms < 0.08`), `L118` (`dP_total_Pa < 6.0` at `4 m/s`), and `L127` (`all(c["rejected"] for c in controls)`).
   - **#1 Fastest Zero-Dep Surgical Fix PR Target:** Pure stdlib (`0` third-party dependencies, `0` open PRs) — can mirror `cfrp-masts#4` (`CheckFailure` + `require()` + `tests/test_verify_o_mode.py`) and be fully tested under 3-mode `-I` with `100%` `aletheia mutate` immediately.
2. **`aska-physical/impedence-analyzers` (`main @ ed0a5e10`, `verify.py` `c1bd1f457395d0118da812ff1424021335056fe908698c72860d63ebca749637`):**
   - Clean-tree 4-mode `-I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`): `rc=0` on all 4 (`numpy` present on host).
   - All 9 bare `assert`s sit on accuracy/artifact/control trust paths: `L122` (point-charge cell constant identity), `L132-133` (clinical guarded BIA), `L137` (negative-`Td` hook artifact), `L140` (`45 pF` shunt artifact), `L144-145` (structural NDT), `L149` (Fisher conditioning ratio `< 1.25`), and `L160` (`all(c["rejected"] for c in controls)`).
   - **Bonus Code Bug Found (`verify.py:154`):** Control 1 is named `"unguarded_45pF_stray_capacitance_passes_without_negative_Td_flag"` yet tests `fit_clin_corrupt["parasitic_artifact_flagged"]` (`C_stray_pF=0.0, hook_lead_ns=12.0`, negative `Td`) instead of `fit_clin_shunt["parasitic_artifact_flagged"]` (`C_stray_pF=45.0, Td > 10.0 ns`).
   - **#2 Fastest Fix PR Target:** Runs natively on host (`numpy`), `0` open PRs.
3. **`aska-physical/funi-floors` (`main @ 00eba18c`, `verify.py` `274d87ced9d120cc331938a3a58b5cfc18265d624c2bc3d8f6d0c3ee5b517461`):**
   - 5 bare `assert`s: `L24, L29, L34, L37` (4 SymPy symbolic theorems) + `L317` (`all(c["rejected"] for c in controls)`).
   - Note: `verify.py:12` imports `sympy`, so full native execution requires `sympy` installed.
4. **`aska-physical/cfrp-truss` (`main @ 3c11631e`, `verify.py` `77d0df4372ff596c3d80b1cd1d6fd41bacfde3c9ba3da1202f49d5f55f790c32`):**
   - 7 bare `assert`s: **`L67` (`assert abs(f_res) < 1.0` numerical equilibrium residual inside `solve_cracked_serviceability`)**, `L100, L104, L109` (3 SymPy symbolic identities), `L346` (`assert verify_symbolic_identities()`), `L356` (`tr_u > 2.5 * ebr_u and truss_120["phi_Mn_kNm"] > ebr_240["phi_Mn_kNm"]`), and `L398` (serviceability gates + all 12 controls).
   - Note: `verify.py:9` imports `sympy`; in addition to certificate forgery, `L67` means an unconverged bisection solver silently succeeds under `-O`.
5. **Cross-Cutting Stdout Bug Across All `4/4` Sweep Repos:** Every one of `funi-floors/verify.py:343`, `cfrp-truss/verify.py:450`, `venturi-collars/verify.py:151`, and `impedence-analyzers/verify.py:191` hardcodes `(10/10 controls)`, `(12/12 controls)`, `(5/5 controls)`, and `(5/5 controls)` in its `[PASS]` line instead of computing `sum(c["rejected"] for c in cert["must_fail_controls"])` — compounding the `-O` forgery by printing `OK` with a false control tally.
