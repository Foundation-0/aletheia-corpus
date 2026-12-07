# Staged Governance Issue & Add-Only Draft PR Body — `aska-physical/impedence-analyzers` (`dock#8` Thread `P5` + Issue `#2`)

> **Governance Reminder (`aska-physical/dock#8`):** *"One issue in the target repository before any code change. One pull request per change. The author does not merge. A model number stays a model number until a bench measurement exists."*  
> Post Part A as an Issue in `aska-physical/impedence-analyzers` first, then open Part B as an add-only Draft PR referencing that issue number (zero edits to `verify.py`, zero conflict with any `-O` bare-assert cleanup PR).

---

## Part A — Ready-to-Post Receiving-Repo Issue Proposal (`aska-physical/impedence-analyzers`)

**Title:** `dock#8 P5: Pure-Q receiving-side checker for Cole 5-parameter span identifiability split and 2-layer Kelvin rank-1 Delta R_eff`

**Body:**

Per [`aska-physical/dock#8`](https://github.com/aska-physical/dock/issues/8) Thread **P5** (*"On the impedance checker, name the parameters a fit can move. Show one injected defect inside that span that the residual misses, and one outside it that the residual catches"*) and bridging [`aska-physical/impedence-analyzers#2`](https://github.com/aska-physical/impedence-analyzers/issues/2) (two-layer epoxy-over-concrete square Kelvin patch), this issue tracks adding a self-contained, add-only pure-$\mathbb{Z}/\mathbb{Q}$ receiving-side checker under `studies/ndt-rank1-identifiability-audit/` (without modifying `verify.py`).

### Scope & Claim Discipline (`model` / `checker` only — no bench measurement)
1. **Explicitly name the 5 fittable parameters in `verify.py:40-99`:** `R_inf_ohm`, `R0_ohm`, `fc_Hz`, `alpha`, `Td_ns` (with `C_stray_pF` and `hook_lead_ns` fixed/unmodeled during fit at `verify.py:58`).
2. **Pillar 1 (2-Layer Kelvin Rank-1 $\Delta R_{\text{eff}}$ — bridges `#2`):** Exact-$\mathbb{Q}$ conductance-Laplacian Sherman–Morrison rank-1 bond/fiber cut $\Delta R_{\text{eff}}$ and 4-wire transfer shift $\Delta R_{4\text{w}}$ cross-checked bit-for-bit against direct post-cut re-solves on both 1-layer (`9` nodes, `12` edges) and 2-layer epoxy-over-concrete (`18` nodes, `33` edges) square Kelvin patches, including an exact mirror-symmetry blind spot (`0/1` on centerline bondline via `(4, 13)`) vs. strictly positive off-center via delamination (`+6.33%` on `(0, 9)`) and a fail-closed bridge-disconnection control.
3. **Pillar 2 (`dock#8` `P5` In-Span vs. Out-of-Span Identifiability Split):** Exact-$\mathbb{Q}$ verification over `verify.py:128`'s 7 structural NDT frequencies (`5..600 kHz`) and `verify.py:142`'s baseline (`R_inf = 240 ohm`, `R0 = 1850 ohm`, `fc = 18 kHz`):
   - **In-span defect (missed by residual gate, caught by baseline shift gate):** Pure series fiber-cut shift $+\Delta R_{\text{eff}} \approx +98.70\,\Omega$ lands inside the 5-parameter Cole span with **exact zero residual (`0/1`)** and `0/35` collinearity obstructions (also exact `0/1` on fractional $\alpha = 1/2$), so a residual-only gate misses it while a `5%` baseline-shift gate rejects it (`+41.12%` on `R_inf`, `+5.33%` on `R0`).
   - **Out-of-span defect (caught by residual / manifold obstruction gate):** Parallel parasitic shunt $Y_p(u) = j\beta u$ ($\beta = 1/2000\,\text{S}$) breaks collinearity on **all `35/35` frequency triples** with exact global least-squares `mean_rel_residual_sq = 0.09396878` ($\approx 30.65\%$ RMS $\gg 1\%$ gate threshold).
4. **Receiving-Side Gate Discipline:** Pure Python 3 stdlib (`int`/`Fraction`), zero floats, zero bare `assert`s (passes identically under `python3 -I -O -B`), explicit pass/fail controls, and `100.0%` mutation-tested fail-closed `--check` certificate verification.

---

## Part B — Ready-to-Post Add-Only Draft PR Description

**Branch:** `studies/ndt-rank1-identifiability-audit` (add-only off `main @ ed0a5e10e87e2312`)  
**Title:** `studies: add pure-Z/Q NDT rank-1 Delta R_eff & Cole 5-parameter span identifiability checker (dock#8 P5)`

**Body:**

### Summary

Implements [`aska-physical/dock#8`](https://github.com/aska-physical/dock/issues/8) Thread **P5** and bridges [`aska-physical/impedence-analyzers#2`](https://github.com/aska-physical/impedence-analyzers/issues/2) via a strictly **add-only** pure-Python-stdlib study under `studies/ndt-rank1-identifiability-audit/` (zero edits to `verify.py`, `results/certificate.json`, or `.github/`).

> **Claim Label (`dock#8`):** All numbers produced by this study are **`model` / `checker`** results only. No bench measurement is claimed or attached.

### Files Added (`4` files, add-only)
- `studies/ndt-rank1-identifiability-audit/ndt_rank1_identifiability_audit.py` — Pure-$\mathbb{Z}/\mathbb{Q}$ (`int`/`Fraction`, zero floats, zero bare `assert`s) standalone & fail-closed `--check` receiving-side checker.
- `studies/ndt-rank1-identifiability-audit/test_ndt_rank1_identifiability_r5.py` — Assertion-free R5 test suite (`3/3 OK` in `~0.2s` under `python3 -I -O -B -W error`).
- `studies/ndt-rank1-identifiability-audit/ndt_rank1_identifiability_certificate.json` — Pinned canonical JSON proof receipt (`payload_sha256: b77d3af2ce6deff4a9746850b81311f25af961c282335193db7d2e7b536a6441`).
- `studies/ndt-rank1-identifiability-audit/README.md` — Model/checker documentation and offline reproduction commands.

### Key Verified Mathematical Results (Exact $\mathbb{Q}$, Zero Floats)
1. **5 Fittable Parameters (`verify.py:40-99`) Explicitly Named:** `R_inf_ohm`, `R0_ohm`, `fc_Hz`, `alpha`, `Td_ns` (`C_stray_pF` and `hook_lead_ns` fixed/unmodeled in fit at `verify.py:58`).
2. **Pillar 1 — Exact-$\mathbb{Q}$ 1-Layer & 2-Layer Square Kelvin Rank-1 $\Delta R_{\text{eff}}$ (Issue `#2`):**
   - Exact Sherman–Morrison rank-1 $\Delta R_{\text{eff}}$ and 4-wire transfer shift $\Delta R_{4\text{w}}$ match independent direct post-cut Laplacian re-solves bit-for-bit across all 6 tested cuts:
     - 1-layer boundary `(0, 1)`: `75/56` (`+107.1429%`); interior `(4, 5)`: `3/20` (`+12.0000%`).
     - 2-layer epoxy-over-concrete (`g_top=1`, `g_sub=1/4`, `g_via=1/2`): surface boundary `(0, 1)` drops via substrate shunting to `149791675/182124306` (`+75.2628%`); interior `(4, 5)` is `202521/2192008` (`+8.4545%`); centerline bondline via `(4, 13)` is **exact `0/1`** (mirror-symmetry blind spot motivating $90^\circ$ rotated excitation); off-center bondline via `(0, 9)` is `1687675/24404562` (`+6.3282%`).
   - Bridge-cut disconnection guard ($1 - \Delta g\, b_e^\top L_g^+ b_e = 0$) fails closed with `NDTIdentifiabilityError`.
3. **Pillar 2 — `dock#8` `P5` In-Span vs. Out-of-Span Identifiability Split (7 Structural NDT Frequencies `5..600 kHz`, `R_inf=240`, `R0=1850`, `fc=18 kHz`):**
   - **Intact baseline:** `0/35` collinearity obstructions, `mean_rel_res_sq = 0/1`, `0%` baseline shift -> **`PASS`**.
   - **In-span defect** ($+\Delta R_{\text{eff}} = 2995833500/30354051 \approx +98.6963\,\Omega$): **`0/35` collinearity obstructions**, **exact `0/1` residual** (also exact `0/1` on $\alpha = 1/2$ fractional Cole branch) -> **missed by residual gate**, **caught by baseline shift gate** (`+41.1235%` on `R_inf`, `+5.3349%` on `R0`) -> **`REJECT`**.
   - **Out-of-span defect** (parallel shunt $Y_p(u) = j\beta u$, $\beta = 1/2000\,\text{S}$): **`35/35` collinearity obstructions**, exact global least-squares `mean_rel_res_sq = 0.09396878` ($\approx 30.65\%$ RMS $\gg 1\%$ gate) -> **caught by residual / manifold obstruction gate** -> **`REJECT`**.

### Verification Receipts
- **4-Mode `-I` Parity (`-I -B`, `-I -O -B`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -I -B`):** Bit-identical certificate SHA-256 `d876949cfabe92cef5a18a74ad9be4d405e5a8689907fffd3865de737f66b3ff`, `--check` `valid: true`.
- **Mutation & AST `BoolOp` Testing:** `59/59` (`100.0%`) `aletheia v2.0.0 mutate --max-mutants 0` KILLED + `13/13` (`100.0%`) AST `BoolOp` KILLED (`0` survived, `0` truncated) under `-I -O -B -W error`.
- **Hygiene & Governance:** `aletheia v2.0.0 audit-check studies/ndt-rank1-identifiability-audit --strict-ancestors --safety-scan PASS` (`0` bare asserts, `0` leaks, `0` CRLF, `0` pycache, `0` safety findings); strictly add-only under `studies/ndt-rank1-identifiability-audit/` (`0` edits to `verify.py` or `.github/`).
