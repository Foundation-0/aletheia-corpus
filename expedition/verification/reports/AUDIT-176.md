# AUDIT-176 — Independent Clean-Room Audit of Frozen `Track S76` (`track-s76-circular-pc-loop-schur-holonomy/`)

- **Target Track:** `Track S76` (Circular Predictive Coding `arXiv:2611.27610` + Live `rel-int/CircularEP` `best.json` `300/300` Puzzles + `19/19` Pure-`Init` `Lean 4.36.0` Theorems)
- **Frozen Source Pin:** `10/10` files matching `#2292` SHA-256s verbatim (`SRC_10_OF_10_UNTOUCHED=True`, `SNAPS_DELETED=OK`, `0` GPU touch, `0` GitHub writes, `AUDIT_LOG.md` untouched)
- **Verdict:** **`PARTIAL / FRAGILE`** — **ALL `100.0%` of the pure-$\mathbb{Z}/\mathbb{Q}$ mathematics, live `best.json` anchor cross-checks, `19/19` live universal `Lean 4.36.0` theorems (`CircularPCLoopSchur.lean`), `82/82` genuine 4-surface v2.1 ZBF, `258/258` `aletheia-fast-mutate`, and `202/202` AST `BoolOp` gates are VERIFIED (`0` math/Lean-artifact/ZBF/mutation defects);** **`1` HIGH blocking verifier soundness defect (`S76-VER-01`) + `1` LOW co-fixable doc precision note (`S76-NOTE-01`)** found live in `verify_s76_circular_pc.py` and `REPORT.md`.

> **Surgical R2 Guidance:** Fixing `S76-VER-01` (and co-fixing `S76-NOTE-01`) touches ONLY `verify_s76_circular_pc.py`, `test_s76_circular_pc_r5.py`, and `REPORT.md` — keep all **`7/7`** core files (`CircularPCLoopSchur.lean`, `lakefile.toml`, `lean-toolchain`, `s76_circular_pc_tomography.py`, `s76_live_anchor_capture.py`, `s76_circularep_live_anchor.json`, `s76_circular_pc_certificate.json`) **`100.0%` bit-identical (`cmp -s`)** for an instant R2 delta sign-off!

---

## 1. Independently Verified `100.0%` Sound (`0` Math / Lean-Artifact / ZBF / Mutation Defects)

1. **Freeze, Hygiene & Official Dual Gates (`PASS`):**
   - `10/10` frozen file SHA-256s and modes (`0o644` ×8, `0o600` ×2 JSONs) match `#2292` verbatim (`FILES=10, DIRS=0, PYC=0, LAKE=0, ELF=0, CRLF=0, LEAKS=0, BARE_ASSERTS=0, PROD_FLOATS=0`).
   - Dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --scripts verify_s76_circular_pc.py test_s76_circular_pc_r5.py` (`publish/aletheia-fix-lean-gates-v2` & `publish/aletheia-fast-mutate`): **`PASS ×2`** (`10/10` files, `2/2` R4 scripts, `1/1` Lean `f=0, n=0`, `0` leaks/asserts/safety).
2. **Independent Pure-$\mathbb{Z}/\mathbb{Q}$ & Live `best.json` Anchor Recompute (Zero Shared Code, `100.0%` Bit-Exact):**
   - **Pillar 1 (`L=2, 3` non-commuting Loop-Schur):** Independent exact Gaussian elimination + Bunch–Kaufman inertia confirms $S_{\text{direct}} = (I - M_{\mathrm{loop}})^\top G_{\mathrm{loop}}^{-1}(I - M_{\mathrm{loop}}) \ne (I - M_{\mathrm{loop}})^\top(I - M_{\mathrm{loop}})$, exact adjoint $G_{\mathrm{loop}}$ cancellation, `det(G) = 599/360 (1.6639)` / `222271/144000 (1.5435)`, `det(H) = det(I-M)^2`, inertias `[2,0,0]` / `[4,0,0]` / `[6,0,0]`, and cyclic `tr`/`det` holonomy invariance (`119/240, 221/3600` & `113/600, 2431/216000`).
   - **Pillar 2 (EP Bias & Truncated-Phase $O(r/\beta)$ Pole):** All `6/6` exact + truncated rows match bit-exact (`g_IFT = 27/4`, `g_free = -301/15000`, centered `9/400` invariant across `beta ∈ {1/50, 1/500, 1/5000}`).
   - **Pillar 3 (Krein / Bifurcation / GD Cliff / Non-Normal / Curl):** Independent inertia confirms Krein `[2,2,0] -> [1,1,2]` (`det = 1/4 -> 0`), GD cliff `lambda_max = 9/4 > 2` (`eta_crit = 8/9`), bifurcation shadow, non-normal overshoot `t1..t3 > 1` -> `t10 < 1`, and elliptic curl bracket `1/4 < 73/100 < 53/20`.
   - **Pillar 4 (`s76_circularep_live_anchor.json` vs `REPORT.md` `Decimal ROUND_HALF_UP`):** Confirmed exact match on solved/wrong separation (`+21.34%` med / `+22.99%` mean), `39/300` complex-curl power-iteration blowup (`2,912,360,064x` = `2.912e+9x`), `176/176` Euler cliff, and all `test-0016` / `test-0065` `5x` step ratios (`4.58x/4.91x`, `25.55x/25.02x`, `4.63x/4.92x`, `25.18x/25.01x`) and truncated gains (`1201.9x/2276024.9x`, `3.8x/6794.0x`, `2330.1x/4716934.4x`, `15.7x/21629.1x`).
3. **Live `Lean 4.36.0` (`CircularPCLoopSchur.lean`, `PASS`):**
   - Direct `lean` (`rc=0, stderr=0B, 19 lines`) + scratch `lake build` (`rc=0, 4 jobs, 0 warnings`): **`19/19` non-vacuous universal `∀` theorems**, `0` external imports, `18` `[propext, Quot.sound]` + `1` `[propext]` (`ep_truncated_pole_nonzero`), `0` banned axioms; mocked wrapped multi-line `[propext,\n Quot.sound]` stdout parsed cleanly (`theorems_verified=19`).
4. **6-Mode Parity, Genuine 4-Surface ZBF, Official Mutation & Whole-File `BoolOp` (`PASS`):**
   - `test_s76_circular_pc_r5.py`: **`19/19 OK ×6`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`, `umask 077`, simulated CI `chmod 644 *.json`); 4-way bit-identical `--standalone` (`d30805fc...`) & `--check --json` (`31941995...`).
   - **Genuine 4-Surface v2.1 ZBF:** **`82/82 PASS`** (`CLI 25/25`, `FR1 19/19`, `FR0 19/19`, `SEC 19/19` direct on `payload`; `byp=0, cr=0`).
   - **Official `aletheia-fast-mutate --guards require_ok --timeout 180 --max-mutants 0`:** **`258/258 (100.0%, survived=0, truncated=False, null=passed ×2)`** (`s76_circular_pc_tomography.py = 65/65`, `verify_s76_circular_pc.py = 193/193`).
   - **Null-Checked Whole-File DFS AST `BoolOp`:** **`202/202 (100.0%, survived=0, timeouts=0)`** (`s76_circular_pc_tomography.py = 56/56`, `verify_s76_circular_pc.py = 146/146`).

---

## 2. Confirmed Live Defect & Doc Precision Note

### `S76-VER-01` [HIGH — Blocking Verifier Soundness]: Multi-Flag `decide ... +native` Live End-to-End Lean `4.36.0` Bypass (`verify_s76_circular_pc.py:157`)
- **Root Cause:** `_LEAN4_BANNED_RE` (`verify_s76_circular_pc.py:157`) checks only `\bdecide\s*\+\s*native\b|\bnative\s*:=\s*(?!false\b)`. It requires `+native` to follow `decide` immediately, with no intervening tactic option flag (such as `-revert` or `+revert`).
- **Confirmed Live End-to-End `Lean 4.36.0` Bypasses (`2` distinct payloads appended to `CircularPCLoopSchur.lean`):**
  1. `private theorem _e_multi : 1 = 1 := by decide -revert +native` -> **`lean_rc=0`**, `static_gate_lean4_source` -> **`PASS`**, `verify_lean4_file_live` -> **`PASS` (`theorems_verified=19`)**!
  2. `private theorem _e_plus : 1 = 1 := by decide +revert +native` -> **`lean_rc=0`**, `static_gate_lean4_source` -> **`PASS`**, `verify_lean4_file_live` -> **`PASS` (`theorems_verified=19`)**!
- *(All other 23 live probes — `def _q1 : Char := '"'`, `r#"""#`, `import Std`, `debug.skipKernelTC`, `debug.byAsSorry`, `@[csimp]`, `initialize`, `dbg_trace`, `syntax "foo!" interpolatedStr`, `decide (native := !false/(true))`, `decide+native`, `@[extern]`/`@[implemented_by]`, `duplicate_print_axioms` — were cleanly BLOCKED.)*
- **Surgical Fix:** In `_LEAN4_BANNED_RE` (`verify_s76_circular_pc.py:156–157`), ban `(?<!\w)\+\s*native\b`, `\bDecide(?:Config|\.Config)\b`, and `\bdecide\s*\(\s*config\b` (and drop the line-start anchor on `partial\s+(?:def|instance|abbrev)` to `(?<!\.)\bpartial\s+(?:def|instance|abbrev)\b`), and add live regression tests for `decide -revert +native` and `decide +revert +native` in `test_s76_circular_pc_r5.py`.

### `S76-NOTE-01` [LOW — Co-Fixable Doc Precision Polish in `REPORT.md`]
1. **`REPORT.md:138–139` (§4 Table Rows 1–2):** Prints `(I - a*b)^2 / (1 + a^2)` and `1 + a^2 > 1 for every nonzero feedback a`, whereas `CircularPCLoopSchur.lean:45–49, 79–80` parameterizes the closing edge as **`b`** (`g := 1 + b * b`, `1 < 1 + b * b` for `b ≠ 0`).
2. **`REPORT.md:21, 175`:** Describes `G_loop^{-1}` as *"softening readout curvature by `19.53%` to `42.06%` (`lambda_max(G_loop) in [1.195321, 1.420610]`)"*. Strictly, `G_loop` exceeds `I` by `+19.53%` to `+42.06%` (`lambda_max(G_loop) ∈ [1.195321, 1.420610]`), reducing readout curvature (`1 - 1 / lambda_max(G_loop)`) by `16.34%` to `29.61%`.
