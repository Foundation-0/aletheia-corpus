# Staged `aska-physical` Issue Proposals & Draft PR Bodies (Rank #1 `cfrp-truss` & Rank #2 `fibral-rigidity`)

- **Governance Compliance (`aska-physical/dock#8 @ 59294c76`):**
  1. **One issue before code:** Both receiving repositories receive a dedicated scoped issue proposal below before opening the corresponding Draft PR.
  2. **Receiving-side pass/fail checker:** Both add-only studies include zero-float, zero-bare-`assert` (`-O`-safe) standalone checkers that fail bad cases and pass valid cases.
  3. **Strict claim labeling:** Every output is explicitly labeled **`MODEL` / `CHECKER`** (exact pure-$\mathbb{Q}$ algebra) — zero bench measurement claims.
  4. **Zero collision:** Both branches are strictly add-only under `studies/` (`0` edits to `verify.py`, `length_box.py`, `PROOF.md`, `results/certificate.json`, or `.github/`).

---

## 1. Rank #1 — `aska-physical/cfrp-truss` (`origin/main @ 3c11631e223b7122`)

### 1A. Ready-to-Post Issue Proposal (`aska-physical/cfrp-truss`, per `dock#8` "one issue before code")

**Title:** `Model gap: uniform dowel load sharing (T_sus / n_anchors) omits discrete Volkersen shear-lag peaking & perforation-tear optimum across the 6-row end anchorage`

**Body:**
> In `verify.py:278,282-283` (`evaluate_aci318_ch17_anchor_group`, `3c11631e`), the `12`-anchor (`6` longitudinal rows $\times$ `2` across width, `s_long = 220 mm`, `L_zone = 1,100 mm`, `12 mm` drilled holes) end-prestress anchorage divides sustained and ultimate tension uniformly across all `12` anchors (`sus_1 = T_sus / 12 = 12.66 kN <= 16.14 kN` ACI 318-19 §17.5.2.2 epoxy creep cap).
>
> Under elastic shear-lag compatibility between the CFRP chord and concrete substrate (`-T_{i-1} + (2 + (1+r)\lambda_i) T_i - T_{i+1} = \lambda_i W`), lead-row dowels absorb strictly more than `1/6` of total load (`\eta_{\text{peak}} = 6 F_1 / W > 1`):
> - At modest rigid-concrete shear-lag stiffness (`r = 0`, `\alpha = 1/4`), uniform `220 mm` spacing raises lead-anchor sustained load from `12.66 kN` to `17.71 kN` (`\eta \approx 1.399x`), exceeding the `16.14 kN` creep cap (`FAIL`), whereas front-dense graded spacing `[100, 150, 200, 250, 400] mm` over the same `1,100 mm` zone and `12` anchors reduces lead load to `16.08 kN <= 16.14 kN` (`PASS`, zero extra holes).
> - At stiff shear-lag (`\alpha = 6`), uniform spacing peaks at `349/153 ≈ 2.281x` (symmetric `r = 1`) and `434171/111496 ≈ 3.894x` (rigid-concrete `r = 0`).
>
> **Proposed add-only receiving-side study:** Add a pure-stdlib exact-$\mathbb{Q}$ (`0` floats, `0` bare `assert`s) companion checker under `studies/volkersen-anchor-audit/` verifying these model/checker bounds plus an interior perforation-tear optimum $m^*$ and excessive-perforation must-fail controls, leaving `verify.py` and `results/certificate.json` untouched. *(All outputs remain strictly labeled `MODEL` / `CHECKER` pending physical pull-out bench tests.)*

### 1B. Ready-to-Post Draft PR Body (`studies/volkersen-anchor-shear-lag-audit @ 689351fe`)

**Title:** `studies: add exact-Q Volkersen anchor shear-lag & perforation-tear audit`

**Body:**
> Add-only companion `MODEL` / `CHECKER` study under `studies/volkersen-anchor-audit/` (`4` files added, `0` existing files touched, `0` `.github/` diffs; base `main @ 3c11631e223b7122`, head `689351feea346f540b77630d308c658f0a9a06e9`).
>
> ### What This Study Certifies (Pure Python Stdlib Exact $\mathbb{Q}$, Zero Floats, Zero Bare `assert`s)
> - **Receiving-side PASS/FAIL controls anchored to `verify.py:278,369-371` (`L_zone = 1,100 mm`, `6` rows $\times$ `2` anchors, `12 mm` holes, `T_sus = 151.92 kN`, `cap = 16.14 kN`):**
>   - `rigid_rc_uniform_alpha_1_4_fails`: uniform `220 mm` pitch peaks at `17.714 kN > 16.14 kN` (**`FAIL`** despite passing uniform `12.66 kN`).
>   - `rigid_rc_front_dense_graded_alpha_1_4_passes`: front-dense `[100, 150, 200, 250, 400] mm` pitch cuts lead load to `16.078 kN <= 16.14 kN` (**`PASS`**, zero extra holes).
>   - `sym_lap_uniform_alpha_3_4_fails` (`17.618 kN > 16.14 kN`, **`FAIL`**) vs. `sym_lap_end_dense_graded_alpha_3_4_passes` (`[110, 165, 550, 165, 110] mm` $\to$ `15.646 kN <= 16.14 kN`, **`PASS`**).
>   - `over_perforated_10rows_ligament_fails`: `10` rows of `12 mm` holes in `1,100 mm` drops net ligament ratio to `49/55 ≈ 89.09% < 90%` (**`FAIL`**).
> - **High shear-lag peaking benchmark (`\alpha = 6`):** exact `\eta_{\text{peak}} = 349/153` (`r = 1`) and `434171/111496` (`r = 0`), with graded spacing cutting peak load by `626/3839` (`r = 1`, exact forces `[7/22, 3/22, 1/22, 1/22, 3/22, 7/22]`) and `17.98%` (`r = 0`).
> - **Exact perforation-tear interior optima $m^*$** for both `r = 0` and `r = 1`, with zero tridiagonal residuals.
>
> ### Verification Receipts
> - **4-mode isolated `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`):** `--standalone --json` bit-identical SHA-256 `15bc1afdf8e2abbf90fa21ee90f61cee21a632d514bd9c518a504b9869095416` (`cmp -s` exact vs `volkersen_anchor_certificate.json`); `--check` `OK` (`payload_sha256=bbd883dae0bd7d4e...`, `certificate_sha256=310e5851f1b02a39...`); `test_volkersen_anchor_r5.py` `3/3 OK` (`0` skipped) in all 4 modes.
> - **Mutation & hygiene gates:** `aletheia v2.0.0 mutate --max-mutants 0 --add-cwd`: **`55/55` (`100.0%`) KILLED** (`0` survived, `truncated=False`); exhaustive AST `BoolOp` sweep: **`3/3` (`100.0%`) KILLED**; `aletheia v2.0.0 audit-check studies/volkersen-anchor-audit --strict-ancestors --safety-scan PASS` (`4` files, `2/2` R4, `0` bare asserts/CRLF/leaks/pycache/safety).
> - **Evidence label (`dock#8`):** Strictly `MODEL` / `CHECKER` (not a bench measurement).

---

## 2. Rank #2 — `aska-physical/fibral-rigidity` (`origin/main @ 06520520dff2e956`)

### 2A. Ready-to-Post Issue Proposal (`aska-physical/fibral-rigidity`, per `dock#8` "one issue before code")

**Title:** `Model study: exact-Q unilateral prestress certificate (Omega >= 0), half-density orthogonal F_3 octagonal-pore bracing (C44/tie parity, C14 = 0), and Sherman-Morrison bar-cut localization`

**Body:**
> Three concrete exact-$\mathbb{Q}$ model/checker upgrades complement `fibral-rigidity @ 06520520` without overlapping draft PRs `#3` (`verify.py`) or `#5` (`length_box.py`):
> 1. **Unilateral prestress (`PROOF.md:75`):** `PROOF.md:75` states in prose that pre-tensioned octagonal-pore ties avoid compressive microbuckling, with no machine-checked positive-semidefinite stress matrix certificate $\Omega(\omega) \succeq 0$ ($\omega_e > 0$). An exact rational Bunch–Kaufman $P L D L^\top P^\top$ Sylvester inertia gate certifies strictly PD interior stress matrices under positive tension (`(7,0,0)`) and rejects compression (`(0,7,0)`).
> 2. **Half-density vs. full octagonal-pore bracing (`verify.py:43-53`, `PROOF.md:73`):** Exact rational periodic Schur-complement homogenization of the `F_3(t = 3/5)` cell (`k_intra = k_cross = k_tie = 1`) proves:
>    - `none` (`0` ties): `C11 = 2/9`, `C12 = 1/18`, `C44 = 0` (rank `3/6`).
>    - `one_per_plane` (`3` ties): `C44 = 34/253 > 0` but introduces parasitic axial-shear coupling `C14 = -26/253 != 0`.
>    - **`half_2_opp` (`6` ties = exact half of `full_4`'s `12` ties, orthogonal $\pm 45^\circ$ pair per plane):** restores full `6/6` macroscopic rank (`C_cell` inertia `(6,0,0)`), exact **`C44 = C55 = C66 = 1/4 > 0`**, **zero parasitic coupling `C14 = 0`**, and identical shear stiffness per tie (`C44 / n_ties = 1/24`) to `full_4` (`12` ties, `C44 = 1/2`)!
>    - Also verifies the Bolker–Crapo parity obstruction on pin-jointed cylindrical checkerboard bracing (1 exact zigzag mode closed by `+1` parity bridge or minimal `7`-diagonal tree).
> 3. **Exact bar-cut redistribution (`verify.py:367-368`, `PROOF.md:15-22`):** Certifies exact `F_3` cross-bar `idx=12` cut asymmetry (`C11 != C22`) in $\mathbb{Q}$ plus exact Sherman–Morrison rank-1 load redistribution $\Delta f_{e'}/f_e(\lambda)$ cross-checked by direct post-cut re-solve across stiffness grading $\lambda = k_2/k_1 \in \{1, 10, 100\}$ (`>22.5x` remote tie redistribution drop at $\lambda = 100$).
>
> **Proposed add-only receiving-side study:** Add a pure-stdlib exact-$\mathbb{Q}$ (`0` floats, `0` bare `assert`s) study under `studies/prestress-bracing-audit/`, strictly labeled `MODEL` / `CHECKER`.

### 2B. Ready-to-Post Draft PR Body (`studies/prestress-checkerboard-localization-audit @ 287a97d0`)

**Title:** `studies: add exact-Q unilateral prestress, F3 bracing & bar-cut localization audit`

**Body:**
> Add-only companion `MODEL` / `CHECKER` study under `studies/prestress-bracing-audit/` (`4` files added, `0` existing files touched, zero conflict with draft PRs `#3`/`#5`, `0` `.github/` diffs; base `main @ 06520520dff2e956`, head `287a97d058f846cfd490426a751b22a2cac4882e`).
>
> ### What This Study Certifies (Pure Python Stdlib Exact $\mathbb{Q}$, Zero Floats, Zero Bare `assert`s)
> - **Part A — Unilateral tension-only prestress gate (`PROOF.md:75`):** Anchored 6-spoke integer-eigenvector cable unit certifies exact zero force residual, strictly PD interior stress matrix $\Omega_{\mathrm{int}}(\omega)$ `(7, 0, 0)`, and PSD full matrix `(12, 0, 1)` (`PASS`) vs. compression control `(0, 7, 0)` (`FAIL`).
> - **Part B — Real `F_3(t = 3/5)` periodic homogenization (`verify.py:22-54,367-368`) & cylindrical checkerboard Maxwell–Calladine:**
>   - `none`: `C11 = 2/9`, `C12 = 1/18`, `C44 = 0`, rank `3/6`.
>   - `one_per_plane` (`3` ties): `C44 = 34/253 > 0`, parasitic coupling `C14 = -26/253 != 0`.
>   - `half_2_opp` (`6` ties = half of `full_4`): full rank `6/6`, PD `(6,0,0)`, exact `C44 = 1/4`, `C14 = 0`, matching `full_4` (`C44 = 1/2`, `12` ties) on exact shear-per-tie efficiency `1/24`.
>   - Cross-bar `idx=12` deletion (`verify.py:367-368`) verified in exact $\mathbb{Q}$ (`C11 != C22`).
>   - Cylindrical $4\times 4$ checkerboard comparison certifies exact Bolker–Crapo parity obstruction (`checker_1` / `checker_x` block global torsion yet retain `1` zigzag mode; `+1` bridge and `7`-diagonal tree reach `0` floppy modes).
> - **Part C — Exact Sherman–Morrison rank-1 bar-cut localization (`PROOF.md:15-22`):** Zero-residual agreement with direct post-cut re-solve across $\lambda \in \{1, 10, 100\}$; remote tie max LODF drops by `70835025156751/3147372856747` ($\approx 22.51\times$).
>
> ### Verification Receipts
> - **4-mode isolated `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`):** `--standalone --json` bit-identical SHA-256 `9bad21ea0c0281bdc3a6a505671f3b17851a9a91217e71e8ed96e4b0d20a3097` (`cmp -s` exact vs `prestress_localization_certificate.json`); `--check` `OK` (`payload_sha256=dabf2972f4bc65b8...`, `certificate_sha256=450fc4557cb0bf3e...`); `test_prestress_localization_r5.py` `3/3 OK` (`0` skipped) in all 4 modes.
> - **Mutation & hygiene gates:** `aletheia v2.0.0 mutate --max-mutants 0 --add-cwd`: **`62/62` (`100.0%`) KILLED** (`0` survived, `truncated=False`); exhaustive AST `BoolOp` sweep: **`13/13` (`100.0%`) KILLED**; `aletheia v2.0.0 audit-check studies/prestress-bracing-audit --strict-ancestors --safety-scan PASS` (`4` files, `2/2` R4, `0` bare asserts/CRLF/leaks/pycache/safety).
> - **Evidence label (`dock#8`):** Strictly `MODEL` / `CHECKER` (not a bench measurement).
