# AUDIT FLASH — OPUS56 V41 — FINAL VERDICT

**VERDICT: PASS**

Blinded independent audit of
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v41_order_lattices_dilworth_hall/deliverable/`
(read-only source; all builds and runs executed in a copied sandbox at
`/tmp/audit_v41_sandbox`, since deleted). All seven gates performed and passed.

## Defect counts

| Severity | Count | Detail |
|---|---|---|
| R1_critical | 0 | none |
| R2_major | 0 | none |
| R3_minor | 0 | none |

One observation (not a defect): the only matches for the forbidden-construct regex
(`axiom`/`unsafe`/`extern`) in the whole package are inside `AxiomAudit.lean`'s own
reflection-audit log strings — the auditing script describing what it scans for. The
library `OrderLatticeCombinatorics*` itself has zero matches.

## Gate receipts

### Gate 1 — Manifest, cleanliness, apros: PASS
- `sha256sum -c SHA256SUMS` in source deliverable: **33/33 OK**, exit 0.
- Zero `.lake/`/`__pycache__`/`.pyc`/`.log` entries in `SHA256SUMS`; zero `/home/` host
  paths; zero internal IDs (`OPUS56_*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`);
  zero model/vendor names; zero secrets — all greps empty across the entire deliverable.
- `python3 -I -B .../scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict`:
  `PASS README.md`, `PASS RESULTS.md`, `summary: 0 failure(s), 0 warning(s)`, exit 0 (0/0).
- Post-audit re-check: source deliverable still 33/33 OK, zero build artifacts leaked
  into the source tree (all builds ran in the sandbox copy).

### Gate 2 — Lean 4.37.1 clean rebuild, kernel check, axiom audit: PASS
- `lean-toolchain` = `leanprover/lean4:v4.37.1`; `lake-manifest.json` has `"packages": []`
  (zero external dependencies); `OrderLatticeCombinatorics` imports only its own modules
  (strictly Init-only); `AxiomAudit.lean` imports `Lean` for reflection only, as claimed.
- Forbidden-construct scan (`sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`,
  `trustCompiler`, `unsafe`, `implemented_by`, `extern`) over
  `OrderLatticeCombinatorics.lean` + `OrderLatticeCombinatorics/`: **0 matches**.
- `lake build --wfail` in sandbox: **exit 0, 39 jobs, zero warnings** (~15 s).
- `lake env ~/.local/bin/leanchecker --fresh -v OrderLatticeCombinatorics`: **exit 0**
  (`replaying OrderLatticeCombinatorics with --fresh`).
- `lake env lean AxiomAudit.lean`: **exit 0**; output **byte-identical** to stored
  `axiom_audit.txt` (diff empty): 329 public theorems (290 theorems + 39 proof fields),
  117 axiom-free, 1542 constants scanned, **0 forbidden axioms** (forbidden = anything
  beyond `propext`/`Classical.choice`/`Quot.sound`), 0 axiom/unsafe/extern declarations.

### Gate 3 — 3-mode Python, verdict parity, CodeQL hygiene: PASS
- All three modes exit 0 with **byte-identical** output, SHA-256
  `28cdb8db42deecde00194d7e23667472ef928a52a095e2ff968e8285501dd17e` (matches claimed
  `28cdb8db...` prefix), and byte-identical to the stored `verifier_receipt.txt`:
  - `python3 -I -B src/verify.py`
  - `python3 -I -O -B src/verify.py`
  - `python3 -I -B -W error src/verify.py`
- Output confirms: 170 stored certificates (122 accepted, 48 tampered refused with
  expected code); 1000 random mutants (949 refused, 51 still true); **1170/1170**
  Lean==Python verdict and fault-code parity; **41/41** fault codes hit; **7/7** tampered
  packages refused; 173 accepted statements recomputed by other methods.
- Independent cross-check of `lean_verdicts.txt` (1170 lines): 997 nonzero (refused) +
  173 zero = exactly Python's 949+48 refused and 51+122 true; 41 distinct nonzero codes;
  sum of Python's per-code mutant counts = 949. Consistent.
- `lake env lean PrintVerdicts.lean`: exit 0, output **byte-identical** to stored
  `lean_verdicts.txt` (SHA-256 `5fa05490...` both).
- AST scan of `src/verify.py`: **0** bare `assert`s, **0** float literals, **0** shadowed
  nested loop variables (for/comprehension targets vs enclosing scopes), imports
  stdlib-only (`fractions, itertools, json, math, pathlib, sys`).

### Gate 4 — Zero-shared-code spot-checks and non-vacuity: PASS
Throwaway script `/tmp/audit_v41_zsc.py` (written from first principles, shares no code
with the deliverable, deleted after the run): **57/57 checks PASS**, including:
- `M3` (5-element diamond) modular: yes; distributive: no. `J(M3) = {a,b,c}`;
  `|O(J(M3))| = 8 != 5 = |M3|`; Birkhoff map on `M3` injective and misses the downset
  `{a,b}` (which is a genuine downset of `J(M3)`); `|O(C_4)| = 5` downsets.
- `N5` not modular, with explicit witness `x <= z` yet
  `x v (y ^ z) = x != z = (x v y) ^ z`.
- Paw graph (triangle + pendant, 4 vertices): non-bipartite, `ν = τ = 2` (exhaustive
  search). Odd cycles `C_3, C_5, C_7`: `ν = k < k+1 = τ`, all non-bipartite.
- LYM integer bound `sum |A|!(n-|A|)! <= n!` verified on all antichains for `n <= 3`
  (exhaustive) and on layer-union extremal families for `n = 4..6`; Sperner bound
  `C(n, n/2)` holds and is sharp on the middle layer for `n = 1..6`.
- Kleene bound: on the `n`-element chain, the cap-successor map needs exactly `n-1`
  iterations (sharp, `n = 1..7`), and EVERY monotone self-map on the `n`-chain reaches a
  fixed point within `n-1` iterations (exhaustive over all monotone maps, `n = 1..6`).
- Non-vacuity by signature inspection: `dilworth`/`mirsky` quantify over all finite
  posets; `konig` over all finite bipartite graphs; `hall`/`hall_deficiency` over all
  `E : L → R → Prop`; `birkhoff_von_neumann` over all `k` and all natural matrices with
  line sums `k`; `odd_cycle` for all `k >= 1`; `lym`/`sperner` over all finite types;
  `knaster_tarski` over all monotone maps on all complete lattices (with `Fix(F)` a
  complete lattice and `fix_join_not_ambient` showing the fixed-point join differs from
  the ambient join); `modular_iff_no_n5`, `distributive_iff_no_m3`,
  `distributive_iff_no_n5_m3`, `birkhoff_representation`/`birkhoffMap_surjective_iff`,
  `minimal_obstruction_size`, `erdos_szekeres` (+ `_sharp`), `gallai`, `one_factorization`,
  `check_sound`. **No size caps anywhere** (the only bounded object is the certificate
  checker's input limit of 32, disclosed in RESULTS.md Limits).

### Gate 5 — Negative controls: PASS
- `lake env lean NegativeControls.lean` in sandbox: **exit 0, zero bytes of output** —
  all 9 `#guard_msgs` blocks matched their recorded kernel errors exactly (9/9 false
  claims genuinely refused by the kernel: fixed-point-free negation, `M3`
  distributivity, `N5` modularity, `size M3 <= 4`, three malformed certificates, Sperner
  violation `7 <= choose 4 2`, and unsound `Valid` from a refused certificate), and the
  one true control (`true1`) was accepted silently.
- Non-vacuity proof: a throwaway copy with one expected error string corrupted
  (`is false` -> `is true`) fails with exit 1 and a "Docstring on `#guard_msgs` does not
  match" error — the guards genuinely discriminate. (Copy deleted.)
- Tampered-package refusals in Python: 7/7 (Gate 3 output) plus 48/48 stored tampered
  certificates refused with the expected fault codes.

### Gate 6 — SOP-27 retrodictive inversion and why-peel: PASS (document written)
- Written to `SOP27_WHY_PEEL_OPUS56_V41.md` (sibling of this file): Stage A->B
  bare-operator extraction (O1 fixed-point closure, O2 forbidden-substructure
  obstruction, O3 chain-antichain min-max spine, O4 weighted double-counting, O5
  certificate/fault taxonomy); future-back inversion (four textbook separations that
  look artificial from the unified view); 5-layer recursive why-peel answering the
  Dilworth=>König=>Hall=>BvN collapse, the `|L| = 5` minimal obstruction threshold vs
  never-failing Birkhoff injectivity (only surjectivity fails), paw vs `C_{2k+1}` scope
  of König; T1-T4 false-bedrock sieve (all four candidate false bedrocks refuted in the
  package and re-verified by ZSC); bare-operator transfer matrix across the four pillars
  with explicit PASS/FAIL (O1->graphs FAIL, O4->general posets FAIL, O2-for-Dilworth
  FAIL — none of which the package claims).

### Gate 7 — Teardown: PASS
- `/tmp/audit_v41_sandbox` deleted; `/tmp/audit_v41_zsc.py` deleted; all temporary audit
  outputs in `/tmp` deleted (`REMAINING=0`).
- Source deliverable verified untouched after the audit: 33/33 OK, zero `.lake/`,
  `__pycache__/`, `.pyc`, `.log` inside it.

## SHA-256 digests (key artifacts)

| Artifact | SHA-256 |
|---|---|
| `SHA256SUMS` (manifest) | `2a0a47687fc08d79037d7ef6113ef2cf281151535a63ccc2a5a880d131ec886f` |
| `src/verify.py` | `1ef7fe6a39b0e4998e492653d50240bc70284b1c1ed6b9ac0b9bb4c79b33a891` |
| `lean_verdicts.txt` | `5fa054907132c097974ab4adccde977655767b06d41a1fdbc6ca5dcc3b382c0f` |
| `axiom_audit.txt` | `ae74c3f094741faa49764ad708c88f427ac32d895aec2a978e3f1ac9c8ddb9ad` |
| `certificates.json` | `7dfabc2061d253f1712fb32e1d1b86d3c79d3a66452a9f7b927c3226d2b64f5f` |
| `mutants.json` | `31cd1e132051357a2b5e61aaa265ea88eaf76ece5d8b0cc2029ceebebded6482` |
| `README.md` | `7fc4f2f005290d01fb677239b19c27a9fca3275335017c5259e9af11830a7fb0` |
| `RESULTS.md` | `cb1d11ca287090d254a782ac13bc63f6ca442beb0e7ba70469b989093ddc3bb5` |
| Fresh 3-mode Python output (all modes, = `verifier_receipt.txt`) | `28cdb8db42deecde00194d7e23667472ef928a52a095e2ff968e8285501dd17e` |
| Fresh `PrintVerdicts.lean` output (= `lean_verdicts.txt`) | `5fa054907132c097974ab4adccde977655767b06d41a1fdbc6ca5dcc3b382c0f` |
| Fresh `AxiomAudit.lean` output (= `axiom_audit.txt`) | `ae74c3f094741faa49764ad708c88f427ac32d895aec2a978e3f1ac9c8ddb9ad` |

## Exact command receipts

```sh
# Gate 1 (source deliverable, read-only)
cd <deliverable> && sha256sum -c SHA256SUMS                       # 33/33 OK, exit 0
grep -E '\.lake|__pycache__|\.pyc|\.log' SHA256SUMS               # empty
grep -rniE 'OPUS56_|EXP-Q|SOP-|LPI-|CS-|Track S|/home/|opus|claude|anthropic|openai|gpt|gemini|mistral|llama|api[_-]?key|secret|token|password' <deliverable>   # empty
python3 -I -B <repo>/scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict   # 0/0, exit 0

# Gate 2 (sandbox copy)
rm -rf /tmp/audit_v41_sandbox && cp -a <deliverable> /tmp/audit_v41_sandbox
cd /tmp/audit_v41_sandbox
grep -rnE '\bsorry\b|\badmit\b|\baxiom\b|native_decide|ofReduceBool|trustCompiler|\bunsafe\b|implemented_by|\bextern\b' OrderLatticeCombinatorics.lean OrderLatticeCombinatorics/   # 0 matches
lake build --wfail                                                 # exit 0, 39 jobs, 0 warnings
lake env "$HOME/.local/bin/leanchecker" --fresh -v OrderLatticeCombinatorics              # exit 0
lake env lean AxiomAudit.lean | diff - axiom_audit.txt             # identical; 329/117/0

# Gate 3 (sandbox copy)
PYTHONDONTWRITEBYTECODE=1 python3 -I -B src/verify.py              # exit 0
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B src/verify.py            # exit 0, identical
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error src/verify.py      # exit 0, identical
# all three SHA-256 28cdb8db42deecde00194d7e23667472ef928a52a095e2ff968e8285501dd17e
lake env lean PrintVerdicts.lean | diff - lean_verdicts.txt         # identical (1170 lines)
# AST scan: 0 asserts, 0 floats, 0 shadowed loop vars, stdlib-only imports

# Gate 4
PYTHONDONTWRITEBYTECODE=1 python3 -I -B /tmp/audit_v41_zsc.py       # 57/57 PASS, exit 0

# Gate 5 (sandbox copy)
lake env lean NegativeControls.lean                                # exit 0, 0 bytes output (9/9 refused)
# corrupted-copy control: exit 1 with guard_msgs mismatch (guards discriminate)

# Gate 7
rm -rf /tmp/audit_v41_sandbox /tmp/audit_v41_zsc.py /tmp/audit_v41_*.txt   # REMAINING=0
cd <deliverable> && sha256sum -c SHA256SUMS                        # still 33/33 OK
```

## ZSC results summary

57/57 independent first-principles checks passed: M3 modular/not-distributive with
injective-but-non-surjective Birkhoff map missing `{a,b}` (`|O(J(M3))| = 8 vs |M3| = 5`);
`|O(C_4)| = 5`; N5 modularity witness `x v (y^z) = x != z = (x v y)^z` under `x <= z`;
paw non-bipartite with `ν = τ = 2`; `C_3/C_5/C_7` with `ν = k < k+1 = τ`; LYM integer
bound and Sperner `C(n, n/2)` sharpness for `n = 1..6`; Kleene `n-1` bound sharp and
universal over all monotone maps on `n`-chains for `n = 1..6/7`.

## Auditor's statement

Every quantitative claim in the deliverable's README/RESULTS was reproduced independently:
the manifest (33/33), the warning-free Init-only rebuild, the independent kernel replay,
the axiom audit (329/117/0, byte-identical), the 3-mode byte-identical Python run
(`28cdb8db...`), the 1170/1170 Lean-Python verdict parity with all 41 fault codes, the
7/7 tampered-package rejections, the 9/9 kernel-refused negative controls (proven
non-vacuous by a corruption control), and every concrete mathematical spot-check via
zero-shared-code recomputation. No discrepancy, no hidden dependency, no forbidden
construct, no vacuous theorem signature, and no leaked host path or identifier was found.

**VERDICT: PASS** — R1_critical: 0, R2_major: 0, R3_minor: 0.
