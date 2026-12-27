# Audit Verdict — 34-Point Line-All-Even Set (Kalmanovich–Nivasch, arXiv:2612.11566 Problem 5.1)

**Verdict: PASS_WITH_PRE_SHIP_FIX**

All mathematical and verification evidence passes: the manifest, the deliverable suite, the
three-flag byte-identical independent verifier (411,444 checks, 19/19 negative controls
rejected, 0 failures), the isolated Lean compile with fresh `leanchecker` kernel replay
(axioms exactly `{propext, Classical.choice, Quot.sound}`), and a fresh independent pure-`int`
recheck of the 34 points performed for this report. Shipping is blocked only by pre-ship
hygiene/remediation items: unguarded bare `assert` statements that silently pass under direct
`python3 -O` invocation (R4 `-I -O -B` parity), and one `apros` gate failure in
`PROOF_AND_THEOREM.md`. No re-run of `lean`, `leanchecker`, or `run_audit.sh` was performed;
all heavy evidence below is synthesized from the completed logs in `audit/logs/` and
`audit/lean_replay/`.

---

## 1. Evidence table (completed logs)

| # | Check | Source log | Result |
|---|-------|-----------|--------|
| 1 | SHA-256 manifest, 26 files | `logs/sha256sum_c.log` | 26/26 `OK` |
| 2 | Deliverable suite `python3 -I -B run_all.py` | `logs/run_all.log` | "All finite checks passed"; grid minimum 34, exactly 2 minimizers; 4095 caps, 9992 middle layers; 145/145 `directions.tsv` rows matched; perturbation negative control correctly rejected |
| 3 | Independent verifier, flags `-I -B` | `logs/verifier_1.log` | 411,444 checks, 19 negative controls rejected, 0 failures; "VERDICT INPUT: all independent checks passed" |
| 4 | Independent verifier, flags `-I -O -B` | `logs/verifier_2.log` | Byte-identical to run 1 (md5 `df4d2f429f0797b5ad204766747c0baa` ×3) — R4 parity of the audit verifier itself confirmed |
| 5 | Independent verifier, flags `-I -B -W error` | `logs/verifier_3.log` | Byte-identical to run 1 |
| 6 | Verifier stderr | `logs/verifier_{1,2,3}.err` | All empty |
| 7 | Isolated Lean compile (Lean 4.36.0) | `logs/lean_compile.log`, `lean_replay/lean_compile.log` | `upper_bound` and `minimum_le_34` depend on axioms exactly `[propext, Classical.choice, Quot.sound]` — no `sorryAx` |
| 8 | Fresh kernel replay | `logs/leanchecker.log` ("replaying LineEven34 with --fresh"), `logs/leanchecker_paranoid.log`, `lean_replay/LineEven34.olean` (888,816 bytes) | Replay executed; exit-0 evidence recorded in deliverable `LEAN_AUDIT.txt` ("Both processes exited 0", source SHA256 `8fa378ed…`, olean SHA256 `289bd7e6…`) — see caveat C1 |
| 9 | R4 parity, guarded main verifier | `logs/r4_verify_1.log` (pass), `r4_verify_2.log` (`RuntimeError: Assertions must be enabled` — the `__debug__` guard at `verify_conjecture_result.py:216-217` correctly refuses `-O`), `r4_verify_3.log` (pass) | Guard works as designed: refuses loudly instead of silently passing |
| 10 | R4 parity, unguarded sub-verifiers under `-O` | `logs/r4_unguarded_{check_minors,check_structure,direction_table,layers}.py.log` | Each exits 0 printing normal-looking output having checked nothing (asserts stripped) — confirms finding P2-1; see §4 |
| 11 | Lean source static audit | `verifier_1.log` §K | No `sorry`/`axiom`/`native_decide`/`unsafe`; all decisions kernel-checked |
| 12 | Primary-source provenance | `verifier_1.log` §M, `audit/primary/` | Upstream archived at `google-deepmind/formal-conjectures@d3dbc6f0`; 38-point seed coordinate-identical to `patators-commits/line-all-even-r3-record-38@e006342e` |
| 13 | Tampered negative controls | `verifier_1.log` §J | 19/19 rejected (J01–J19), incl. definition control J18 |

Verifier `.time` files record `/usr/bin/time: No such file or directory` — cosmetic
instrumentation failure only; does not affect any verdict input.

---

## 2. Fast independent recheck (pure `int`, performed for this report)

Points parsed directly from `LineEven34.lean` `def data` and cross-checked against the
`seeds.json` lift (A at heights −1/+1, B at 0): **identical up to the documented z+1
translation** (Lean list places A at z=0,2 and B at z=1).

| Check | Result |
|-------|--------|
| Distinct points | 34/34 |
| Affine rank (general 3D span) | rank 3; witness determinant 16 (points idx 0,1,2,3) |
| Secant pairs checked | 561/561 |
| Occupied parallel lines per secant direction even (upstream `IsLineAllEven` claim) | **0 violations** — all 145 directions even |
| Distinct secant directions | 145 (matches `directions.tsv`) |
| Per-direction occupied-line histogram | `{10:1, 16:1, 20:1, 22:2, 24:2, 26:2, 28:6, 30:46, 32:84}` — exact match to audit claim |
| Nonsecant directions, primitive sweep \|coords\|≤9 | 2,881 directions total, 2,736 nonsecant, all give 34 occupied lines (even); 0 odd |

**Definition-control note (important).** The checklist phrase "every line through any 2 of the
34 points contains an even number of points" is the *fiber* reading (points per line), which is
a different property from the upstream claim. The upstream definition (archived
`upstream/LineAllEvenSets.lean.txt`) is: "*line-all-even* if, in every direction, an even
number of parallel **lines** meet S" (`lineCount` = number of occupied parallel lines; the
deliverable README states the same: "every direction has an even number of occupied parallel
lines"). Under the fiber reading the set does **not** qualify: 66 of the 561 secant pairs lie
on lines containing an odd number of points (e.g. the z-axis line through (0,0,0),(0,0,1),(0,0,2)
contains 3 points). This is not a defect — it is precisely the distinction the audit documents
as definition control (verifier log §D and control J18: "'every line meets S evenly' is FALSE
here; upstream counts occupied lines"). The claim being shipped is the occupied-lines reading,
and it passes every check above, including the Lean kernel proof `line_even : IsLineAllEven S`.

---

## 3. Hygiene scan (`../deliverable/`, recursive)

| Pattern | Hits |
|---------|------|
| `/home/`, `shahid` | 0 |
| `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q` | 0 |
| Em-dash (U+2014) | 0 |
| En-dash (U+2013) — informational, not on the checklist | 12, all in `LEAN4_BLUEPRINT.md` line-range references (lines 77, 87–97, e.g. "lines 14–19") |

---

## 4. Pre-ship remediation items

### 4.1 PRE_SHIP_BLOCKER — bare `assert` statements (R4 `-I -O -B` parity)

**56 bare `assert` statements total across 6 files.** Under `python3 -O` all `assert`
statements are stripped. Exact locations:

| File | Count | Line numbers | Guarded? |
|------|-------|--------------|----------|
| `check_minors.py` | 9 | 13, 24, 34, 40, 41, 58, 64, 67, 78 | **No — PRE_SHIP_BLOCKER** |
| `check_structure.py` | 15 | 25, 27, 29, 30, 36, 43, 44, 50, 60, 64, 65, 68, 69, 70, 71 | **No — PRE_SHIP_BLOCKER** |
| `direction_table.py` | 3 | 24, 28, 37 | **No — PRE_SHIP_BLOCKER** |
| `layers.py` | 4 | 93, 114, 116, 120 | **No — PRE_SHIP_BLOCKER** |
| `verify_conjecture_result.py` | 24 | 35, 36, 42, 51, 53, 67, 70, 75, 82, 84, 87, 90, 91, 102, 103, 105, 159, 176, 178, 179, 182, 198, 211, 223 | Yes — `__debug__` guard at lines 216–217 raises `RuntimeError` under `-O` (evidenced by `r4_verify_2.log`); parity-safe, but convert to explicit checks for defense in depth |
| `exploration/reflection_sat.py` | 1 | 14 | No — optional exploration probe, not in the verification path; fix or document |
| `run_all.py` | 0 | — | Clean; note it hardcodes `-I -B` when spawning sub-verifiers, so the documented entry point is not itself exposed |

**Evidence of impact:** `logs/r4_unguarded_*.log` show `check_minors.py`,
`check_structure.py`, `direction_table.py`, and `layers.py` each exiting 0 under `-O` with
normal-looking output while performing zero checks (audit finding P2-1). Direct invocation
`python3 -I -O -B <script>` silently "passes". Remediation: replace every bare `assert` in the
four core sub-verifiers with explicit `if not cond: raise RuntimeError(...)` checks (the pattern
`run_all.py` already uses), or add the same `__debug__` guard used in
`verify_conjecture_result.py`. Re-run the R4 three-flag parity after fixing.

### 4.2 apros gate (`verify_apros_gate.py <file> --dupes --strict`, run with `python3 -I -B`)

| File | Result | Detail |
|------|--------|--------|
| `README.md` | PASS | 0 failures, 0 warnings |
| `FINDINGS.md` | PASS | 1 warning: A8 line 5, paragraph 2060 chars (limit 420) |
| `PROOF_AND_THEOREM.md` | **FAIL** | **1 failure: A4 line 43, `frame:action-frame`** ("Here is the full finite calculation in pseudocode…"); plus 9 A8 paragraph-too-long warnings (lines 9, 60, 74, 84, 99, 109, 122, 158, 162) |
| `DIMENSION_LOWER_BOUND.md` | PASS | 10 A8 warnings (lines 52, 60, 62, 71, …) |
| `LEAN4_BLUEPRINT.md` | PASS | 2 A8 warnings (lines 7, 77) |

Remediation: fix the A4 frame violation at `PROOF_AND_THEOREM.md:43` (blocking for external
publishing per the apros discipline); optionally split the A8 over-long paragraphs.

### 4.3 Recommended before the `google-deepmind/formal-conjectures` PR

1. Fix §4.1 (unguarded asserts) and §4.2 (A4 failure) — both are pre-ship blockers.
2. Re-run `sha256sum -c SHA256SUMS` after any edit; the manifest covers 26 files and every
   remediation edit invalidates it.
3. Note for the PR text: state the claim in the upstream occupied-lines wording ("in every
   direction, an even number of parallel lines meet S") to avoid the fiber-reading
   misreading documented in §2.

---

## 5. Caveats

- **C1.** `logs/leanchecker.log` and `logs/leanchecker_paranoid.log` contain only the replay
  banner line ("replaying LineEven34 with --fresh" / "replaying LineEven34"); the explicit
  exit-0 and hash evidence lives in the deliverable's `LEAN_AUDIT.txt` (itself
  SHA-256-manifest-verified) and in the presence of the freshly built
  `lean_replay/LineEven34.olean`. The compile log's axiom printout independently confirms no
  `sorryAx`. If desired, re-run `leanchecker --fresh -v` capturing full output before shipping.
- **C2.** Verifier `.time` files failed (`/usr/bin/time` absent) — cosmetic only.
- **C3.** This report synthesizes completed logs; no Lean kernel replay or audit re-run was
  performed, per instructions. The only new executions were the fast static scans and the
  pure-`int` independent recheck in §2.

---

## 6. Bottom line

The 34-point construction, its Lean kernel proof, the exhaustive grid search (minimum 34,
exactly 2 minimizers), the higher-dimensional bounds, and all 411,444 independent audit checks
are verified and reproducible, and my independent pure-`int` recheck reproduces every headline
number exactly. **Do not ship yet:** clear the 32 unguarded bare asserts in the four core
sub-verifiers (R4 `-O` silent-pass), fix the `apros` A4 failure at `PROOF_AND_THEOREM.md:43`,
refresh `SHA256SUMS`, and then the package is ready for `Foundation-0/math0` and the upstream
`google-deepmind/formal-conjectures` PR.
