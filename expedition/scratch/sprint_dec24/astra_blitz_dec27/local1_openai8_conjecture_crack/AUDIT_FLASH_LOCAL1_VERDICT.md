# Blinded Pre-PR Verification Audit — Quadratic Gluing of Integral Character Tables

- **Deliverable under audit:** `scratch/sprint_dec24/astra_blitz_dec27/local1_openai8_conjecture_crack/deliverable/`
- **Audit workspace (temp copy):** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local1_cubeglue/` (removed after audit)
- **Environment:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`)
- **Auditor role:** independent adversarial verifier; no file inside the source `deliverable/` was mutated (all work done on a copied tree).

## Verdict summary

| # | Check | Result |
|---|-------|--------|
| 1 | Integrity & Hygiene | PASS |
| 2 | Lean 4.37.1 fresh build + kernel check + `#print axioms` + leanchecker | PASS |
| 3 | Python verifier replay (3 modes) + AST inspection | PASS |
| 4 | Zero-shared-code independent spot oracle | PASS |
| 5 | Claim-to-theorem audit (anti-vacuity / Law 4) | PASS |
| 6 | External prose gate (apros) | PASS |
| 7 | Target PR repo readiness | PASS |

**VERDICT: PASS (7/7)**

No defects found. Two scope notes are recorded below (Check 4 exhaustive-radius and Check 6 gate-script path); neither is a failure.

---

## Check 1 — Integrity & Hygiene: PASS

- `sha256sum -c SHA256SUMS` in the **source** directory: all 12 files `OK`, RC=0.
- `sha256sum -c SHA256SUMS` in the **temp copy**: all 12 files `OK`, RC=0.
- Forbidden artifacts (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`): **0** found.
- Host paths (`/home/`): **0** occurrences across all files.
- Internal tracking tags (`TODO|FIXME|XXX|HACK|INTERNAL|TRACKING|ticket|jira|asana`): **0**.
- Secrets (`password|secret|api_key|token|BEGIN ... PRIVATE KEY`): **0**.

File inventory (12 files): `README.md`, `FINDINGS.md`, `REPORT.md`, `SHA256SUMS`, `replay.sh`, `lean/{CubeGlue.lean, check.sh, lakefile.toml, lake-manifest.json, lean-toolchain}`, `python/{verify.py, check.py, mode_checks.json}`.

## Check 2 — Lean 4.37.1 fresh build + kernel check: PASS

- Toolchain: `Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d...)` (matches `lean-toolchain` = `leanprover/lean4:v4.37.1`).
- Completely fresh `lake build --wfail` in a clean directory: **RC=0**, build succeeded.
- `import` statements: exactly **1**, `import Init`. **0** Mathlib, **0** external imports.
- `sorry`/`admit`/`axiom`: **0** occurrences.
- Named theorems: **132** (matches `grep -c '^theorem '`, unique names, and `grep -Ewc 'theorem|lemma'`).
- `#print axioms` on **every** one of the 132 theorems: **132/132** report `does not depend on any axioms` (0 depend on `propext`/`Classical.choice`/`Quot.sound` or any axiom). Claimed `132/132` axiom-free count **confirmed**.
- `$HOME/.local/bin/leanchecker --fresh -v CubeGlue`: **RC=0** (`replaying CubeGlue with --fresh`).

## Check 3 — Python verifier replay (R4 parity): PASS

- Three modes run with `python3 -I`:
  - `python3 -I -B verify.py` → RC=0
  - `python3 -I -O -B verify.py` → RC=0
  - `python3 -I -B -W error verify.py` → RC=0
- stdout **byte-identical** across all three modes; sha256 =
  `60823a68ada58c6e404a7f8253ff826524e171a084288e15cda0170267a7868b` (matches the sealed `python/mode_checks.json`).
- stderr: **0 bytes** in all three modes.
- Total checks reported: **267,270**, `status: pass`.
- AST inspection (independent re-parse of both files): `verify.py` and `check.py` each have **0** bare `assert`, **0** float literals, **0** true divisions (`ast.Div`).
- `python3 -I -B -W error python/check.py` (sealed-report comparison): **RC=0**, prints `267270 checks per mode, three identical outputs, zero bare assertions`.

## Check 4 — Zero-shared-code independent spot oracle: PASS

Wrote `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local1_cubeglue/spot_oracle.py` from scratch (pure Python, no numpy available; shares no code with the deliverable). **11,445 checks, all passed, RC=0** (2.3 s).

**Core equivalence** `(∀r, 2^(n+k) | H_v(r)-H_u(r)) ⟺ (∀S, 2^(|S|+k) | P_v(S)-P_u(S))` for odd integral `u`, odd `v`, checked via an exact equivalence-class method (Walsh-signature classes vs face-product-signature classes compared for every integral reference):

- **n=2, exhaustive:** all odd entries mod 16 (4,096 tables; 2,048 integral), k=0,1,2 → **0 violations**.
- **n=3, exhaustive (k=0):** all odd entries mod 8 (65,536 tables; 2,048 integral) → **0 violations**.
- **n=3, exhaustive on the normalised domain (k=0,1):** all entries ≡1 mod 4 mod 16 (65,536 tables; 32,768 integral) → **0 violations**.
- **n=4 and n=5, random:** 150 trials each, k=0..3, random odd integral `u` (built by inverse Walsh transform) vs random odd `v` → **0 violations**.
- Non-vacuity confirmed by census (integral-table counts above are non-zero) and by a **positive control**: on even entries `{0,2}` at n=2 the oracle **detects** a violation (the equivalence genuinely fails without oddness), proving the oracle is not vacuously passing.

**Sharp colouring count `2^(2^n - n - 1)`:**

- n=3 → **16** colours: realised all 16 by an independent successive-division construction, and independently confirmed by full census of normalised integral tables mod 16 (32,768 integral tables, exactly 16 distinct colour vectors, every fibre exactly 2,048).
- n=4 → **2,048** colours: all 2,048 bit-patterns realised by construction (each verified normalised, integral, with the prescribed shade bits); upper bound spot-checked (shade bits are false at `|S|<2`).
- Active-slot counts match `2^n - n - 1` (n=3: 4; n=4: 11).

**Sharpness perturbations (n=2,3,4,5):**

- `+2^n` at a single position: half stays integral and normalised, but the join **breaks** (verified at every position for n≤4, sampled for n=5).
- `+4` everywhere: half stays integral and normalised, the join **survives**, and every residue shifts mod `2^(n+1)`.

*Scope note:* n=3 at k=1 was exhausted over the normalised (≡1 mod 4) domain mod 16 (65,536 tables); full all-odd mod-16 enumeration at n=3 (16.7M tables) is infeasible in pure Python without numpy and was not attempted. n=2 is fully exhaustive over all odd tables for k=0,1,2; n=3 k=0 is fully exhaustive over all odd tables.

## Check 5 — Claim-to-theorem audit (anti-vacuity / Law 4): PASS

Every quantitative claim in `README.md`, `FINDINGS.md`, `REPORT.md` was cross-checked against the Lean statements and, where numeric, recomputed independently:

- **Relative product theorem** matches `relativeWalsh` exactly, including hypotheses (u integral, u odd, v odd, any k≥0). No quantifier inflation; no omitted hypotheses.
- **Absolute test** matches `productCriterion` (odd v). **Joining rule** matches `joinColour`/`joinNormalized` (both halves integral + normalised). **Colour minimum** `2^(2^n-n-1)` follows from `sharpCount` + `shadeOnto` + `optimalColour` + `joinColour`; REPORT honestly labels the final numeric conversion and the old-residue count as "written deductions" (not single Lean theorems), which is accurate.
- All **23 theorem names** cited in REPORT's coverage table exist in `CubeGlue.lean` (verified by grep).
- Numeric spot-claims recomputed and confirmed: degree-16 example (full product 65≡1 mod 16, triple face 5≢1 mod 8, not integral); even-square example (`9·5^7−5 ≡ 16 mod 32`, u not integral, Walsh side passes at k=2); FINDINGS join examples (constant coefficient exactly 12/8 for `(1,1,1,1)+(5,1,1,1)`; coefficients 3,−2 for `+(5,5,5,5)`; the two second halves agree mod 4); residue-table counts `2^((n+2)(2^(n-1)-1))` = 1, 16, 32768 at n=1,2,3 (match FINDINGS table and independent enumeration); colour counts 1, 2, 16, 2048 and bit counts 0, 1, 4, 11.
- **N0/N1/N2 attribution is honest:** prior test labelled N0, all-rank product form N1, relative theorem + sharp colouring labelled "N2 candidate" with "priority unconfirmed/unverified" throughout. Slot counts `2^n-n-1` / `2^n-1` / `2^n` match `sharpCount`/`linearSlots`/`allSlots`.
- **No overclaim on abelian-variety realisation:** FINDINGS states "Which character tables come from abelian varieties remains a separate question"; REPORT states "The proof makes no claim that arbitrary input tables arise in a fixed tower"; README notes "a particular arithmetic tower may use fewer colours."
- Necessary-hypothesis counterexamples (even tables, non-integral reference) are included in REPORT and match the deliverable's own controls.

*Boundary note:* REPORT's line-reference table (lines 14299–14717) cites an external manuscript ("Artin twists and the equivariant BSD conjecture", rev `0364b3e...`) that was not provided to this audit; those specific line numbers are unverifiable here but are explicitly attributed to "the source" and are not load-bearing for the proved Lean statements.

## Check 6 — External prose gate (apros): PASS

- The task-specified path `~/.agents/skills/apros/scripts/verify_apros_gate.py` does **not** exist on this machine (the `~/.agents/skills/apros` symlink targets a skill dir containing only `SKILL.md` + `references/`). The apros `SKILL.md` itself documents the gate at `$HOME/Projects/expedition/scripts/verify_apros_gate.py`, which is the script used.
- Ran `python3 -I -B .../verify_apros_gate.py <file> --dupes --strict` on each of `README.md`, `FINDINGS.md`, `REPORT.md`:
  - `README.md`: **PASS**, 0 failures, 0 warnings, RC=0
  - `FINDINGS.md`: **PASS**, 0 failures, 0 warnings, RC=0
  - `REPORT.md`: **PASS**, 0 failures, 0 warnings, RC=0

## Check 7 — Target PR repo readiness: PASS

- Target repo identified: `https://github.com/Foundation-0/math0.git` (local mirror `repos/math0`, a clean git repository, `git status` empty).
- Target path `studies/quadratic-gluing-character-tables/`: **does not exist** in the mirror → **zero name collision**. No similarly-named study (no `quadratic`/`gluing`/`character`/`cube` under `studies/`).
- `CubeGlue*`: **0** occurrences anywhere in `repos/math0` (excluding `.git`) → no collision with `lean/CubeGlue.lean`.
- Existing `verify.py` files in other studies live in unrelated subdirectories; the deliverable's `python/verify.py` + `python/check.py` sit under the new target dir → no collision.
- File permissions clean: data/config files `644`, scripts (`replay.sh`, `lean/check.sh`) `755`; nothing world-writable or setuid.
- **Self-contained replay verified end-to-end:** a pristine copy of the deliverable was unpacked to a fresh directory and `./replay.sh` run — inventory OK, fresh Lean 4.37.1 build, 132/132 axioms clean, leanchecker `--fresh` OK, 267,270 Python checks in three identical modes, final inventory OK → **RC=0**. The deliverable replays from any unpack location with no external state.

---

## Defects found

None.

## Scope notes (non-blocking)

1. **Check 4 radius:** n=3 k=1 exhaustiveness is over the normalised domain mod 16 (65,536 tables), not all-odd mod 16 (16.7M, infeasible in pure Python here). n=2 (k=0,1,2) and n=3 k=0 are fully exhaustive over all odd tables; n=4,5 are random.
2. **Check 6 path:** the audit used the apros Skill-documented gate script at `~/Projects/expedition/scripts/verify_apros_gate.py` because the task-stated `~/.agents/skills/apros/scripts/verify_apros_gate.py` path is absent on this machine.
3. **Check 5 boundary:** external manuscript line references in REPORT could not be independently confirmed (source not provided); they are attributed to the source and do not affect the proved statements.

## Final verdict

**VERDICT: PASS (7/7)**
