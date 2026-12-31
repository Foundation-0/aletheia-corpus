# Wave C surgical final repair — closure report

Scope: close all 7 items of `REAUDIT_OPUS66B_VERDICT.md` in this directory.
All work replayed and verified; no files outside this directory were touched.

## Closure status

| Item | Status | What was done |
|---|---|---|
| B2 / D2 | CLOSED | Strict subprocess judging in `mutate_szz_powers.py` (KILLED requires rc==1 AND JSON object with status FAIL AND expected first_failure AND kind-matching detail channel; exit-0-with-FAIL, exit-1-with-missing-status, non-object JSON, invalid UTF-8 are INCONSISTENT/CRASHED, never KILLED; bytes captured, strict UTF-8 decode caught). `run_r4.py` requires rc==0 AND empty stderr AND strict UTF-8 AND exact JSON key/type/pinned-count schema AND explicit status PASS. Self-tests in all three harness files exercise the synthetic edge cases every run; kind counts pinned in both `mutate_szz_powers.py` and `run_r4.py`. |
| B3 / D1 | CLOSED | Proposition 9 rewritten with the refined branch-count proof: encoding (forest, A, L, m:L→A) gives \|(S_l)_N\| <= 4^N (N+1)^(N-1) max_a a^floor((N-a)/l); elementary split at a = N/M, M = 108^l, using only (1+1/n)^n <= 3, N^N <= 3^N N!, (N+1)^(N-1) <= 3N^(N-1) — proves \|(S_l)_N\| <= (N!)^(1+1/l) for all N >= N0(l), hence O((N!)^(1+1/l)) with zero Stirling and zero exponential residue. New verifier check `branch_split` verifies every link in exact integer arithmetic plus small-N direct generation. |
| D3 / D5 | CLOSED | Report renamed to neutral `SUMMARY.md`; old report file removed; inventory corrected to the true counts (below); no model/vendor/CLI/internal identifiers remain in any manifest file. |
| D4 | CLOSED | `dyadic_sum` non-dyadic test now checks the correct sufficient inequality (k+2)^48 <= 2^(256+k) for all k <= 2000 (was the wrong y^3 exponent). |
| D6 | CLOSED | `closure` now proves genuine degree-one non-redundancy via an explicit collision pair (same partition and phi, different B1-maps) plus factor-effectiveness at N = 4, 6, 7, 8; docstring states exactly what is and is not proved. |
| W1 | CLOSED | Feasibility guard (b > C(a,2) discarded) moved immediately before equation (1), before X is introduced; Case 2 text adjusted. |
| W3 | CLOSED | `fixed_r_threshold` tautologies replaced by genuine checks over all graphs on <= 5 vertices: deletion-minimal realizations, essentiality, rigidity via unique path position (automorphism fixing), nonterminal bound s <= (r-1)b with tight witnesses (237 found, 0 violations). `case_two` docstring now states exact coverage without overclaiming the gamma/C1/C2 chain. |

## Verifier counts (exact, pinned)

20 checks, 513841 cases, all PASS. Changed/new: closure 59, dyadic_sum 4005,
fixed_r_threshold 21943, branch_split 257036 (new), subprocess_rules 18 (new);
case_two 3091 unchanged; all other checks unchanged.

## Mutation inventory (exact, pinned in mutate and run_r4)

| Kind | Count |
|---|---:|
| semantic | 53 |
| pinned_count | 20 |
| manifest | 1 |
| total | 74 |

74 killed, 0 survived, 0 misattributed, 0 crashed, 0 bad anchors, 0 inconsistent.
Every one of the 20 checks has semantic coverage. The verdict's three fresh
adversarial mutations (auxiliary d<i; closure a^b1 removal; (r-2)b bound) were
re-run externally: all three now FAIL at their assigned check (previously 2 survived).

## Replay verification (all clean)

- `python3 -I -B verify_szz_powers.py` rc=0 — 20 checks, 513841 cases
- `python3 -I -B mutate_szz_powers.py` rc=0 — 74/74 killed
- `python3 -I -B run_r4.py --check` rc=0 — runs PASS, receipt match True, sums match True
- `sha256sum -c SHA256SUMS.txt` rc=0 — all 6 entries OK
- 6 invalid/mixed CLI probes (--bogus, -h --bogus x 3 scripts): all exit 2, empty stderr, usage on stdout
- All 11 synthetic subprocess edge cases from verdict Section 5 injected externally
  into all three harnesses: 29/29 checks OK, zero uncaught exceptions
- Read-only copy test: manifest files + sources/ copied to /tmp/szz_ro_test_c,
  chmod -R a-w, all 4 replay commands rc=0 inside, no __pycache__ created; directory removed
- Leak scan (opus/astra/claude/codex/gemini/mistral/vibe/qwen/aletheia/LPI-/EXP-/SOP-/KG-/AUDIT-/home/, case-insensitive) on all 7 manifest files: 0 hits
- AST hygiene: 0 float literals, 0 float()/complex, 0 bare asserts, 0 arithmetic division
  (8 Div binops total, all legitimate `HERE /` pathlib joins; verifier has 0)
- 0 __pycache__ / *.pyc in the working directory

## SHA-256 of manifest files (from SHA256SUMS.txt)

```
50cf58f9f68a9a5c56fe5008676625f72e67c32f4e8e29946c54c7c5e9ec7f2f  MANUSCRIPT.md
9fdbf119d33084c2b1faa9bba645c1840d223364dbb99dc8fbdf4e9abfb676b2  R4_RECEIPT.json
9c325c6214d27a8455a839f38e183e9290517faa783a6f9888336c527eb61182  SUMMARY.md
34db440b3f947007ce4b334303eca8745e17428446c8f39040e15bcc62c7606a  mutate_szz_powers.py
e49e2ebb72e6836f7ba3971bb7fd2a5fe3f12d4d38842aad4165b3b4e39573c5  run_r4.py
38ddd199f32372ba7b87dd4a89fa42f75b98d93c0501d802779f9cdf6b078aa6  verify_szz_powers.py
```

SHA256SUMS.txt itself is generated by `run_r4.py --write` and verified by `--check`.

## Notes and assumptions

- The Prop 9 proof uses the integer constant 3 (any constant > e works) instead of e,
  so every inequality is an exact integer inequality verifiable without irrational
  arithmetic; the split constant is M = 108^l >= (4e^3)^l.
- The asymptotic tail of the branch split (N >= 108^(M*l)) is inherently non-finite;
  the verifier checks every per-N link exactly and the manuscript carries the tail,
  consistent with the package's stated policy that finite checks do not prove
  asymptotic statements.
- B1, W2, W4, W5 were already CLOSED in the re-audit and were not modified.
