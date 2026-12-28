# FLASH AUDIT — OPUS56 V39 COMBINATORIAL GAMES — VERDICT

```
VERDICT: PASS
```

| Defect class | Count |
|---|---|
| R1_critical | 0 |
| R2_major | 0 |
| R3_minor | 0 |

Audited object (read-only source):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v39_combinatorial_games/deliverable/`
All build/execution happened in a disposable copy at `/tmp/audit_v39_sandbox`
(deleted after the audit). The source deliverable was re-verified byte-identical
after teardown (`sha256sum -c SHA256SUMS`: 22/22 OK; zero `.lake`, `__pycache__`,
`.olean` leaked into the source).

---

## Gate 1 — Manifest & cleanliness: PASS

- `sha256sum -c SHA256SUMS`: **22/22 OK**, exit 0 (exact file count 22).
- Zero `.lake/` directories, zero `__pycache__`, zero `.log` entries in
  `SHA256SUMS`, zero `/home/` host paths, zero internal IDs
  (`OPUS56_*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), zero
  model/vendor names, zero secrets (grep over all deliverable files).
- `verify_apros_gate.py README.md --dupes --strict`: **0 failures, 0 warnings** (exit 0).
- `verify_apros_gate.py FINDINGS.md --dupes --strict`: **0 failures, 0 warnings** (exit 0).

## Gate 2 — Lean 4.37.1 clean rebuild & independent kernel check: PASS

- `lean-toolchain` = `leanprover/lean4:v4.37.1`; `lakefile.toml`/`lake-manifest.json`:
  **zero external dependencies** (empty `packages` list, single `lean_lib`).
- Forbidden-construct scan over all `.lean` files (`sorry`, `admit`, `axiom`,
  `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`,
  `implemented_by`, `extern`): **0 hits**.
- `lake build --wfail` (clean sandbox copy): **exit 0**, 19 jobs, 0 warnings.
- `lake env leanchecker --fresh -v CombinatorialGames`: **exit 0**
  ("replaying CombinatorialGames with --fresh").
- `lake env lean AxiomAudit.lean`: **exit 0**; exactly **422** `#print axioms`
  results (claim: 422 — exact match); **30** axiom-free; **392** depend only on
  subsets of `{propext, Classical.choice, Quot.sound}` (distinct sets:
  378× all three, 6× `{propext}`, 6× `{propext, Classical.choice}`,
  2× `{propext, Quot.sound}`); **0 forbidden axioms**. Output matches the
  shipped `lean_axioms_receipt.txt` (422 lines).

## Gate 3 — 3-mode Python verifier parity & static hygiene: PASS

- Three modes, all **exit 0**, zero stderr, **byte-identical stdout**:
  - `python3 -I -B verify_independent.py`
  - `python3 -I -O -B verify_independent.py`
  - `python3 -I -B -W error verify_independent.py`
  - stdout SHA-256 (all three): `982b883ea6dd0c2231c7d36f22e03d45ff1e24a39f48ed30d2cb22a0f772e7b1`
    — identical to the shipped `verifier_receipt.txt` (byte-for-byte `diff` clean).
- Output reports `RESULT PASS` with all 8 check lines PASS, including
  "824 rows are identical in the Lean module, and Lean printed the same codes".
- `lake env lean PrintVerdicts.lean`: exit 0, **824** lines, byte-identical to
  shipped `lean_verdicts.txt`.
- Independent parity re-parse (audit script, bracket-matching parser):
  `ParityData.lean` = **824 rows**; `lean_verdicts.txt` = **824** codes;
  **0 positional mismatches**; all 104 certificates + 720 mutants present in
  `ParityData.lean` with matching codes (**0 missing, 0 code mismatches**);
  mutants python==lean **720/720**; 657 refused / 63 still-true (matches receipt);
  27 distinct codes overall, 26 nonzero fault codes (receipt's "26 codes seen"
  = `len(seen)-1`, and the verifier asserts `seen == set(FAULTS)` — consistent).
- `verify_independent.py` hygiene (AST analysis): **0** bare `assert`
  statements; **0** shadowed nested loop variables (loop and comprehension
  shadowing checks); imports = `json, math, os, sys, fractions` — **stdlib only,
  0 third-party**.

## Gate 4 — Zero-shared-code mathematical spot-checks: PASS

Independent throwaway script (since deleted), no import of
`verify_independent.py`, first-principles `mex` recursion:

- **Nim-multiplication** (exhaustive 64×64 table from the raw mex rule):
  `2⊗2=3`, `2⊗4=8`, `4⊗4=6`, `16⊗16=24`; `F⊗F = F ⊕ F/2` for `F ∈ {2,4,16}` — all PASS.
- **Closure classification** for `m = 0..6`: closed exponents exactly
  `{0,1,2,4}`; explicit escape pairs for non-closed `m`: `m=3: 2⊗4=8`,
  `m=5: 2⊗16=32`, `m=6: 4⊗16=64` — matching FINDINGS.md's `block_not_closed`.
- **Field axioms** (full associativity/commutativity/distributivity/identity/
  characteristic-2/inverse checks): `GF(2)`, `GF(4)`, `GF(16)` are fields;
  `{0..7}`, `{0..31}`, `{0..63}` are not — all PASS.
- **Wythoff/Beatty** (`n = 0..40`, greedy `mex` generation): sequence
  `0,1,3,4,6,8,9,11,12,14,16,...`; `b_n = a_n + n`; exact integer inequalities
  `a_n² - a_n·n - n² ≤ 0` (all n), **strict `< 0` for n > 0**,
  `(a_n+1)² - (a_n+1)·n - n² > 0` (all n); `n=0` boundary is non-strict
  (`a_0 = 0` gives `= 0`) — confirming the delivered correction;
  `a_n = (n + isqrt(5n²))//2` (floor(nφ)) exactly; A/B disjoint and
  partitioning (verified on 41- and 201-term prefixes: disjoint, 80/400
  distinct values, contiguous coverage, every gap exactly a later `a_n`).
- **Subtraction games** (minimal preperiod+period, 500-term tables):
  `{1..k} → n mod (k+1)` for k=1..12; `{1,3,4} → 0+7`; `{2,5} → 0+7`;
  `{1,3,6} → 0+9` (minimal); `{2,4,7} →` preperiod **8** + period **3**
  (minimal). All match the deliverable's receipts exactly.
  - Note: the *audit prompt* claimed `{1,3,6}` has "period 5" — that claim is
    **wrong**; the deliverable's `0+9` is correct (independently verified).
    Prompt error, not a deliverable defect.
- **Lean statement non-vacuity** (inspected directly):
  - `sprague_grundy (G : IGame) : G ≈ nim (grundy G)` — universal, plus
    `sprague_grundy_unique`.
  - `two_pow_block_closed_iff (m : Nat) : (∀ a < 2^m, ∀ b < 2^m, a⊗b < 2^m) ↔ m = 0 ∨ ∃ k, m = 2^k`
    and `isFieldBlock_iff (n : Nat) : IsFieldBlock n ↔ ∃ k, n = fermat k`
    (`fermat k = 2^(2^k)`) — exact all-`Nat` classifications, not bounded.
  - `isFieldBlock_fermat (k : Nat)` — field laws for **all** `k` (unbounded tower).
  - `wythoff_theorem (x y : Nat) : PPos (wythoff x y) ↔ Cold x y` with
    `wythoffReply_spec` providing an explicit legal cold reply move.
  - Partizan: `dyadic_le_iff`/`dyadic_lt_iff`/`dyadic_add` (order + additive
    embedding), `simplicity`, `number_avoidance`,
    `allSmall_lt_dyadic {G} (hG : AllSmall G) (n : Nat) : G < dyadic 1 n`
    (every all-small game below every `1/2^n`, for ALL n).
  - `check_sound {c : Cert} (h : check c = none) : Claim c` — checker `.ok`
    connected to mathematical validity.
  - **Correction 1 (switches)**: `switch_fuzzy_iff` proves the confusion
    interval is the *closed* interval `-x ≤ y ≤ x` (endpoints included);
    `switch_not_strictly_between` refutes `-x < ±x < x`; `switch_le_dyadic`/
    `switch_bounds_iff` prove boundedness by all strictly larger numbers.
    Accurately proved, matches FINDINGS.md.
  - **Correction 2 (Beatty n=0)**: `no_strict_phi_floor_zero (a : Nat) : ¬ goldenForm a 0 < 0`
    and `beattyPhi_strict {n} (hn : 0 < n)` recovering strictness for `n > 0`;
    `IsPhiFloor` uses `≤`. Accurately proved, matches FINDINGS.md and the
    independent recomputation.

## Gate 5 — Negative controls & tamper resistance: PASS

- Stored certificates: 104 = 63 accepted + 28 tampered + 13 malformed; all
  tampered/malformed carry nonzero fault codes in the parity data (verified
  row-by-row against `ParityData.lean`).
- 720 seeded random corruptions: 657 refused, 63 still-true accepted;
  Python and Lean codes agree 720/720.
- Independent in-kernel negative controls (audit-written `NegativeControl.lean`
  in the sandbox, since deleted), all exactly as recorded:
  - tampered nim cert C064 → code **10** (xorMismatch); malformed C092 → **1**
    (unknownKind); valid control → **0**.
  - switch certs: accepted C058 → **0**; tampered C089 → **81**
    (switchMismatch); tampered C091 → **80** (switchNotPositive); malformed
    C104 → **3** (badShape).
  - kernel computes `2⊗4=8`, `4⊗4=6`, `2⊗2=3`, `beattyPhi 1,2,3 = 1,3,4`;
    refutes false claim `4⊗4=7` (`decide` → false).
- Observation (not a defect): raw kernel `#eval` of large `nimMul` values is
  impractically slow (unmemoized mex recursion); no deliverable claim depends
  on it — universal statements are proved structurally (`BlockData` induction)
  and computational cross-checks run in Python with kernel parity on the
  824 certificate rows.

## Gate 6 — SOP-27 retrodictive inversion & why-peel: DONE

Written to `SOP27_WHY_PEEL_OPUS56_V39.md` (SHA-256
`39efeade1211ececf54ecfb1203b57d04692ff0d8c3cdfedf09178965ec2df86`):
Stage A→B bare-operator extraction table; future-back inversion (5 parochial
assumptions identified); 5-layer recursive why-peels for the Fermat tower,
`±x` order failure, all-small infinitesimal bound, and checker trust; explicit
T1–T4 false-bedrock sieve (0/4 survive); cross-pillar transfer test
(6 pass / 3 fail / 1 conditional, with the failures marking where finite-tree
and integer-exactness vocabulary is load-bearing).

## Gate 7 — Teardown: DONE

- `/tmp/audit_v39_sandbox` and `/tmp/audit_v39_zsc.py` (plus all auxiliary
  audit scripts and outputs in `/tmp`) **removed**; verified absent.
- Source deliverable re-verified after teardown: `sha256sum -c SHA256SUMS`
  22/22 OK; zero build artifacts in the source tree.

---

## Command receipts (abridged)

```
cd <deliverable> && sha256sum -c SHA256SUMS                  # 22/22 OK, exit 0
python3 -I -B scripts/verify_apros_gate.py README.md  --dupes --strict   # 0/0, exit 0
python3 -I -B scripts/verify_apros_gate.py FINDINGS.md --dupes --strict  # 0/0, exit 0
grep -rnE "sorry|admit|axiom|native_decide|..." --include="*.lean"       # 0 hits
cd /tmp/audit_v39_sandbox && lake build --wfail              # exit 0, 19 jobs
lake env ~/.local/bin/leanchecker --fresh -v CombinatorialGames          # exit 0
lake env lean AxiomAudit.lean                                # exit 0, 422 theorems, 0 forbidden
python3 -I [-O] [-W error] -B verify_independent.py (×3)     # exit 0 ×3, identical SHA-256
lake env lean PrintVerdicts.lean                             # exit 0, 824 lines == lean_verdicts.txt
lake env lean NegativeControl.lean (audit-written)           # exit 0, all refusals exact
```

## Key digests

| Item | SHA-256 |
|---|---|
| Python verifier stdout (all 3 modes) = `verifier_receipt.txt` | `982b883ea6dd0c2231c7d36f22e03d45ff1e24a39f48ed30d2cb22a0f772e7b1` |
| `verify_independent.py` (per SHA256SUMS) | `0ced7eba178b50d7de98050b2eb1b2d5dabb398343c409d8dd6b9372720403a0` |
| `SOP27_WHY_PEEL_OPUS56_V39.md` (this audit's output) | `39efeade1211ececf54ecfb1203b57d04692ff0d8c3cdfedf09178965ec2df86` |

## Observations (non-defect)

1. The audit prompt's claim "`{1,3,6}` (period 5)" is incorrect; the true
   minimal period is 9 (preperiod 0), as the deliverable states. Verified
   independently. Prompt-side error only.
2. Kernel `#eval` of large nim-products is slow (unmemoized recursion) — no
   deliverable claim relies on it; noted for future auditors writing
   in-kernel spot checks.
3. Declared limits in FINDINGS.md (finite games only, no completeness theorem
   for the checker, Left-only number avoidance, dyadic-only switches,
   824-row parity scope) are accurate and honestly stated; none contradicts
   any verified claim.
