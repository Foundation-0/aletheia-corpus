You are an independent blinded auditor running a crisp, fast 7-gate verification + SOP-27 recursive Why-Peel on a pure-mathematics Lean 4.37.1 (`Init`-only) deliverable (`DiophantineReciprocity`).

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- Treat `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/deliverable/` as STRICTLY READ-ONLY! Do NOT edit any file inside it.
- NEVER call `self.wait` or background subshells! Execute synchronously in 4-5 consolidated bash commands so the entire audit finishes cleanly in <5 minutes!
- Copy `deliverable/` to `/tmp/audit_v38_sync`, run all Lean builds, `leanchecker`, and Python checks there, and DELETE `/tmp/audit_v38_sync` before exiting.
- Keep your verdict and Why-Peel completely blinded: ZERO model/vendor/CLI/agent names.

TARGET:
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/deliverable/`
- Companion report (read-only consistency check): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/OPUS56_V38_REPORT.md`

RUN ALL 7 GATES INDEPENDENTLY:

1. **Gate 1 — Manifest & Hygiene:**
   - `rm -rf /tmp/audit_v38_sync && cp -r [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/deliverable /tmp/audit_v38_sync`
   - Run `cd /tmp/audit_v38_sync && sha256sum -c --status SHA256SUMS` (`29/29` OK).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, ELF binaries, weights, `/home/` paths, internal tracking IDs (`OPUS56*`, `V38`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`), vendor/agent names, em dashes (`—`), or `.log` files in `SHA256SUMS`.
   - Scan all `.lean` files for word-boundary `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `extern`, `native_decide` (`0`).

2. **Gate 2 & Gate 3 — Clean Lean 4.37.1 Build (`Init`-only) + `leanchecker --fresh` + Full `#print axioms`:**
   - Confirm `lean/lean-toolchain` = `leanprover/lean4:v4.37.1`, `lean/lakefile.toml` & `lean/lake-manifest.json` have ZERO external packages.
   - Run `cd /tmp/audit_v38_sync/lean && lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh -v DiophantineReciprocity && lake env lean PrintAxioms.lean > /tmp/audit_v38_sync/axioms_live.txt`.
   - Independently count ALL public `theorem`/`lemma` declarations across `lean/DiophantineReciprocity/*.lean` (and confirm `352`), verify every source theorem appears in `axioms_live.txt` with ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or none) — ZERO forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

3. **Gate 4 & Gate 5 — Python AST/Security + 3-Mode Verifier + Concise Zero-Shared-Code Spot Checks:**
   - AST-scan ALL `.py` files in `/tmp/audit_v38_sync/src/`: confirm `0` bare `assert`s, `0` floats, `0` shadowed nested loop variables, `0` `shell=True`/`pickle`/`eval`/`exec`/`yaml.load`, `0` bare `except:`.
   - Run `src/verify.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) -> confirm exit 0, byte-identical stdout SHA-256 (`6e865f5b...ffa1`), `0` `__pycache__`, and confirm `1,343/1,343` kernel==Python parity across `143` stored + `1,200` random mutants!
   - Run ONE short (`<= 60` lines) independent zero-shared-code Python spot check verifying from scratch:
     (a) `d = 61`: `29718^2 - 61 * 3805^2 == -1`, `1766319049^2 - 61 * 226153980^2 == 1`, and no `1 <= y <= 3804` satisfies `61*y^2 - 1` being a perfect square;
     (b) `d = 34`: passes `not (4 | d)` and no prime `q = 3 (mod 4)` divides `34`, yet has period `4` (even!) so `x^2 - 34*y^2 = -1` has no solution (and check `35^2 - 34*6^2 = 1`);
     (c) Quadratic reciprocity `(p/q)(q/p) = (-1)^((p-1)/2 * (q-1)/2)` holds across all pairs of distinct odd primes `p, q < 100` AND matches Eisenstein lattice sum parity;
     (d) Two-square & Loeschian criteria + `4^a(8b+7)` 3-square obstruction on all `n <= 200`.

4. **Gate 6 — Mandatory `apros` Prose Gate + Cleanup:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/audit_v38_sync/README.md --dupes --strict` and on `FINDINGS.md` (`0` errors, `0` warnings).
   - Delete `/tmp/audit_v38_sync` completely (`rm -rf /tmp/audit_v38_sync`).

5. **Gate 7 — SOP-27 Recursive Why-Peel (T1–T4 False-Bedrock Sieve):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/SOP27_WHY_PEEL_OPUS56_V38.md` (`<= 85` lines, blinded):
   - Strip labels (`Stage A -> B`) to bare mathematical operators and peel ALL 4 key mechanisms + brief corrections through T1–T4:
     1. Why `d = 34` (`2 · 17`) evades both congruence obstructions (`4 ∤ d` and all odd prime factors `≡ 1 mod 4`) yet STILL has no negative-Pell solution (exact structural gap: genus theory / 2-torsion in the narrow class group vs local quadratic residue conditions!).
     2. Why `d = 61` positive minimality (`y = 226,153,980`) is certified by scanning only `3,804` values (exact algebraic lift via Brahmagupta squaring from minimal negative Pell `y_- = 3,805` — compressing search cost by `59,436×`!).
     3. Why Euclidean division in $\mathbb{Z}[i]$ (`N(r) <= N(b)/2`) and $\mathbb{Z}[\omega]$ (`N(r) <= 3 N(b)/4`) + Quadratic Reciprocity (`(-1/p)` and `(-3/p)`) completely determine prime splitting, while failing at $d = -5$ (non-UFD wall!).
     4. Why naive `n = 0` continued-fraction inequalities (`q_{n+1} > q_n`, `s > q_n`) fail (`a_1 = 1`, `x = 2/3`), isolating the exact `2s > q_{n+1}` barrier.
   - Tag every layer `CERTIFIED` vs `OPEN_BOUNDARY` and propose 2 concrete next-wave formalizations (e.g., universal Pell existence for all nonsquare $d$ via Dirichlet pigeonhole + narrow class group / Rédei matrix characterization of negative Pell!).

OUTPUTS:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/SOP27_WHY_PEEL_OPUS56_V38.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/AUDIT_FLASH_OPUS56_V38_VERDICT.md` (`<= 45` lines, blinded: `VERDICT: PASS` or `VERDICT: FAIL`, exact `R1`/`R2`/`R3` defects if any, compact 7-gate table, and `Shipping recommendation`).
