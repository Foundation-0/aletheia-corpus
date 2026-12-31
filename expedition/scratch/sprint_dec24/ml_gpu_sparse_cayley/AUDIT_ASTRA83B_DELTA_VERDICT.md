VERDICT: PASS_WITH_FIXES
P0: 0 | P1: 1 | P2: 0

# Independent Blinded Delta Re-Audit — Sparse Matching-Cayley GPU Study (5 P1 + 5 P2 Closure)

Auditor role: independent adversarial mathematical / kernel / ML-empirical delta re-audit.
CPU-only throughout (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `LC_ALL=C`,
`python3 -I -B`); snapshot never modified; all scratch scripts lived in `/tmp/audit_delta`
and were deleted before this verdict was written (see Custody). torch/triton are not
installed on this box (Python 3.14.8), so kernel-file items were verified by exact
pure-Python re-implementation plus line-level review, as noted per item.

All ten prior findings are closed. One NEW surviving adversarial mutant was found on a
repaired check (new P1, impact annotated inconsequential/redundant) — hence
PASS_WITH_FIXES rather than PASS.

---

## 1. Snapshot integrity, data custody & independent R4 replay — PASS

- `sha256sum -c SHA256SUMS.txt` BEFORE testing: **15/15 OK** (exit 0). AFTER all testing:
  **15/15 OK** (exit 0). Directory remained `dr-xr-xr-x` with original timestamps;
  `find . -name __pycache__ -o -name "*.pyc"` = **0** before and after.
- The four custody files match their prior SHA-256 digests **byte-identically**, before
  and after testing:
  `GROUP_OOD_GPU.json` = `9ebe1557e1ac...`, `LM_RACE_GPU.json` = `fd0f5600c4fa...`,
  `TRITON_GPU_BENCH.json` = `da9c6a3f59ba...`, `curves.svg` = `a02582687f9f...`.
- Independent replay inside the read-only snapshot:
  `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2`
  → `checks 183728 killed 49 usage 9 PYCACHE=0`, **EXIT=0**. Because `--check` internally
  enforces every claimed property (receipt byte-comparison, `total==killed>=49`,
  mode-stdout equality across the 3 interpreter modes `[-I -B]`, `[-I -O -B]`,
  `[-I -B -W error]`, 9 usage trials, zero bytecode, manifest equality), exit 0 confirms:
  **183,728 checks; 49/49 mutants killed at the predicted first invariant; 0 survivors;
  0 misattributed; 0 exception-only; 3 interpreter modes byte-identical; PYCACHE=0.**
- Receipt independently re-verified: `R4_RECEIPT.json` by_tag sums to exactly **183,728**
  (re-summed by this auditor); all 49 trials have `expected==observed`; survivors /
  misattributed / exception_only = 0/0/0; `byte_identical=true`, `usage_checks=9`,
  `cache_directories=0`. Key counts independently re-derived from first principles and
  matched: pass_count 64 (Σ d//2, d=2..16), 764 subsets (Σ 2^(d//2)), 56 m≥3 commutator
  loops, 815 orthogonal pairs (Σ d(d+1)/2), 144,000 homomorphism pairs (120²+360²),
  480 signed-basis checks, 74 character-Gram cells (7²+5²). A standalone
  `verify_matching_cayley.py` run produced output byte-identical to the receipt's
  verify section. A second full `--check` replay from a `/tmp` copy (different ROOT)
  also exited 0 with identical output — the harness is path-independent.

---

## 2. Prior P1 closure table (all 5 CLOSED — each mutant now fails inside the verifier itself)

Each prior surviving mutation was independently reproduced on a `/tmp` copy of
`verify_matching_cayley.py` and run two ways: (a) mutator-style section execution
(first failed invariant), and (b) full-script subprocess run (proves failure inside
`verify_matching_cayley.py` itself, including the new `check_total` guard at line 361).

| Item | Prior mutation | Repair (verified in source) | Independent result |
|---|---|---|---|
| P1-1 | `range(2,17)`→`range(2,16)` in `graphs()` (line 109) | `graph_coverage` (line 139) pins `tuple(dimensions)==DIMENSIONS` (line 15) **and** exact per-tag counts | **CLOSED** — section: `Rejected: graph_coverage`; full script: exit 1, `graph_coverage` |
| P1-2 | `for n in [5,6]:`→`[5]` (line 278) | `representation_coverage` (line 349) pins `groups==[5,6]` **and** per-tag counts (incl. homomorphism=144,000) | **CLOSED** — section: `representation_coverage`; full: exit 1 |
| P1-3 | `range(-8,9)`→`range(-8,8)` (line 208) | `rational_coverage` (line 209) pins `len(parameters)==79` | **CLOSED** — section: `rational_coverage`; full: exit 1 (dropping i=8 removes exactly {8, 8/3, 8/5, 8/7} → 75≠79, hand-verified) |
| P1-4 | `bracket(e,f)`→`bracket(f,e)` in `pooled` (line 96) | new signed identity `pooled_sign` (line 107): `[F₀₁+F₂₃, F₁₂] = F₀₂−F₁₃` | **CLOSED** — section: `pooled_sign`; full: exit 1. Identity hand-re-derived term-by-term; `square_cancellation` is sign-invariant (negation of 0 is 0) so `pooled_sign` is correctly the first invariant to fire |
| P1-5 | `degree>n-2`→`degree>n-3` (line 340) | `obstruction` (line 341) now two-conjunct: `exceeds_block(first) and not exceeds_block(first-1)`, pinning first == n−1 | **CLOSED** — section: `obstruction`; full: exit 1 (with n−3, `exceeds_block(first-1)` becomes true → conjunct fails) |

All five are also shipped as mutator cases 45–49 and killed at the predicted invariants
(receipt + independent replay). The new end-to-end `check_total` guard
(`sum(counts.values())!=183728` → `Rejected`, line 361) adds a second net under the
per-section pins.

---

## 3. Prior P2 closure table (all 5 CLOSED)

| Item | Repair (verified) | Independent verification result |
|---|---|---|
| P2-1 | Explicit novelty tags in both texts | **CLOSED.** MANUSCRIPT.md:11 and STUDY_GPU_REPORT.md:8 both label established results `N0` and the study-specific combination `N1_prov` (provisional); `N2_prov` appears exactly once per text, only inside "We claim zero `N2_prov` results" disclaimers; both texts state nothing has been refereed ("None of this study has been refereed" / "Nothing in this study has been refereed"). |
| P2-2 | `bench_triton_cayley.py:25` — `top = tl.where(M==2, tl.load(A+lo), 0.) - tl.load(A+lo+M-1)`, `bottom = -top` | **CLOSED — mathematically fixed, not merely guarded.** See §5: exact CPU verification of the m=2 (I−B) solve passed 104/104 exact rational tests. Manuscript §3 documents the contacts (a₀−a₁ / a₁−a₀); §4 discloses the correction was added after timing. GPU benchmarks ran m ≥ 16 (re-verified from `TRITON_GPU_BENCH.json`: sweep widths 64–1024 × shifts 1–4 → all m ∈ {16,…,1024}; width-16 correctness runs use matching/eager only; `Cycle`/`solve_cycle` appear only in `bench_triton_cayley.py`'s `sweep()`). |
| P2-3 | `triton_matching_cayley.py:74` `validate_schedule`, called first in `Matching.forward` (line 99, before any dispatch) | **CLOSED.** See §6: perfect-matching property now enforced (per-pass sorted endpoints == 0..d−1) plus shape/dtype/contiguity/d-parity gates; device cache keyed on `(data_ptr, _version, d)` with inference tensors always revalidated. 11 valid `schedule()` outputs accepted with explicitly disjoint pairs; 8 odd-m / m<2 configurations raise in `schedule()`; 13 synthetic invalid schedules all rejected. |
| P2-4 | `run_r4.py:20-47` LEAK regex + scan of all `.py`/`.md` files (incl. itself, via split-string obfuscation) at line 85-87, before both `--write` and `--check`; AST hygiene scan in `suite()` (line 49) | **CLOSED** (one residual pattern note, §8). See §7: 38/39 synthetic host-path / tracking-ID / tool-name leaks caught by the clean-room scan itself (fast fail, correct filename); zero false positives on benign technical strings; all AST probes (bare assert, float literal, non-stdlib import, `float()` call) caught. |
| P2-5 | Provenance wording in MANUSCRIPT.md | **CLOSED.** Environment/harness figures are explicitly attributed to logs and their absence from the JSONs is stated: torch 2.15.0 + idle-device/10 GiB/900-s guards → "environment log"/"host harness", "The three GPU JSON files omit the torch version and these guard settings" (line 95); 12,490 parquet rows → "corpus inspection log", "The language JSON … omits the original row count" (line 232); 2 MiB final device reading → "run harness", "absent from the three GPU JSON files" (line 291; also STUDY_GPU_REPORT.md:46); seed-831 pool class counts → "checked separately on CPU", "The group JSON does not record which labels occurred in the minibatches" (line 157). Verified the three JSONs genuinely lack these fields (only substring hits were float digits and the pre-existing "No idle subtraction" power disclaimer). |

---

## 4. Independent /tmp mutation campaign (prior 5 + 10 fresh boundary mutants + 4 characterization probes)

All mutations applied to a `/tmp` copy of `verify_matching_cayley.py`; snapshot untouched.
Each mutant was run section-style (first failed invariant) and as a full script.

**Prior 5 (P1-1..P1-5):** all now FAIL inside the verifier at the predicted first
invariant (table in §2). 5/5 closed.

**Fresh boundary mutations on the newly added checks — 9 caught, 1 SURVIVOR:**

| Mutant | Target | Result |
|---|---|---|
| F1 `range(-8,9)`→`range(-7,9)` (drop i=−8) | rational_coverage | Caught: `rational_coverage` (75≠79) |
| F2 `range(-8,9)`→`range(-8,10)` (add i=9) | rational_coverage | Caught: `rational_coverage` (84≠79) — pin is sensitive on both sides |
| F3 `range(2,17)`→`range(3,17)` (drop d=2) | graph_coverage | Caught: `graph_coverage` |
| F4 `range(2,17)`→`range(2,18)` (add d=17) | graph_coverage | Caught: `graph_coverage` |
| F5 `pooled([(0,1),(2,3)],[(1,2)])`→`pooled([(1,2)],[(0,1),(2,3)])` | pooled_sign | Caught: `pooled_sign` (sign sensitivity from the other side) |
| F7 compound: `range(2,17)`→`range(2,16)` **and** `DIMENSIONS`→`range(2,16)` (two-site cover-up) | graph_coverage | Caught: `graph_coverage` — the per-tag count dict defeats a consistent two-site cover-up (pass_count 56≠64 etc.) |
| F8 compound: `range(-8,9)`→`range(-8,8)` **and** `len==79`→`len==75` | algebra_coverage | Caught: `algebra_coverage` — per-tag counts (unit=75≠79) defeat the adjusted pin |
| F9 `for n in [5,6]:`→`[6,5]` (order swap) | representation_coverage | Caught: `representation_coverage` (`groups==[5,6]` pin) |
| F10 drop last subset mask | graph_coverage | Caught: `graph_coverage` (aliases 763≠764) |
| **F6 `not exceeds_block(first-1)`→`not exceeds_block(first-2)`** | **obstruction (repaired P1-5 check)** | **SURVIVOR** — section run: `survived`; full script: **exit 0**, prints `checks=183728`. See new finding below. |

**Characterization probes around F6:** `first-1`→`first-3` also survives (exit 0);
`exceeds_block(first)`→`exceeds_block(first+1)` also survives (exit 0);
`first-1`→`first` is caught (`obstruction`, exit 1). So the repaired check pins
first == n−1 only against mutations preserving the exact `first`/`first-1` operands;
shifting the second conjunct to `first−k` (k≥2) or the first conjunct to `first+1`
weakens it to "first ∈ {n−1, n}" (resp. "first ≥ n−1") without detection.

---

## 5. P2-2 gate: exact m=2 (I−B) solve verification on CPU (/tmp, since deleted)

Pure-Python exact (`Fraction`) translation of `_factor`/`_border` (including the new
`M==2` branch) vs a dense exact solve of `y = 2(I−B)⁻¹x − x = (I−B)⁻¹(I+B)x` with B
built exactly as `cycle_reference()` builds it (`m[(u+s)%d,u] = t_u`, `B = m−mᵀ`):

- **104/104 exact tests, 0 mismatches**: isolated m=2 cycles with equal weights
  (t₀=t₁ ∈ {0,1,2,1/3}), unequal (1,2), (2,1), (1,−1), (−3/7, 5/11), (50,−49),
  (7,0), (0,7); random rational configurations over d ∈ {2,…,16} with 60 random
  (d,s) pairs; targeted full-d indexing tests covering m=1 (d=4,s=4), m=2
  (d=4/s=2, d=6/s=3, d=8/s=4, d=10/s=5), odd m (d=12/s=4 → m=3; d=9/s=3), and
  m=4/6/8 multi-cycle layouts. The m=2 contacts are exactly ±(a₀−a₁) as manuscript
  §3 states; the old defect (interior contact at row M−2=0 dropped when M=2) is gone.
- **Float finite-difference check of the full Cycle path for m=2**: kernel float
  forward matches dense to ≤2.2e-16; the `Cycle.backward` adjoint/da formula
  (`prev = solve(grad,−a)`, `h=(g+prev)/2`, traversal-order gathering) matches central
  finite differences of the objective to ≤6.6e-9 relative (m=2 cases d=4/s=2, d=6/s=3,
  d=8/s=4; m=3 and m=4 spots also ≤6.6e-9). Since backward reuses the same solve with
  negated parameters, exactness of the forward solve for arbitrary a covers the
  backward solve; the da gathering formula is unchanged by the fix and now
  empirically confirmed for m=2.
- GPU benchmarks ran m ≥ 16 (re-verified from JSON, §3 table); manuscript §4 honestly
  discloses that the two-vertex correction and the schedule check were added after
  timing and that reported latencies exclude them.

## 6. P2-3 gate: schedule validation (pure-Python simulation; torch unavailable on this box)

Faithful re-implementation of `schedule()`'s index arithmetic and of
`validate_schedule`'s predicate:
- 11 valid `schedule()` outputs (d ∈ {2,4,6,8,10,12,14,16}, various even-m shift sets)
  all accepted, with pair endpoints explicitly verified disjoint and covering 0..d−1.
- 8 odd-m / m<2 configurations (d=6/s=2, d=6/s=4, d=10/s=2, d=12/s=4, d=4/s=4,
  d=8/s=8, d=9/s=3, d=10/s=4) correctly raise `ValueError` in `schedule()`.
- 13 synthetic invalid schedules all rejected with `ValueError` before dispatch:
  duplicate vertex (cross-row and within-row), out-of-range vertex, negative vertex,
  cross-pass endpoint copy (breaks the per-pass permutation), wrong row length, three
  rows per pass, empty schedule, odd d, d<2, ndim≠3, non-contiguous, float dtype.
- A pair-orientation flip (still a perfect matching) is correctly accepted — the
  contract is the perfect-matching property (no shared vertices ⇒ no read-modify-write
  race), not equivalence to `schedule()` output. Code review confirms
  `validate_schedule` runs first in `Matching.forward` (line 99), before the
  parameter/device checks and any kernel launch; the device cache key
  `(data_ptr, _version, d)` is invalidated by in-place edits (version bump) and
  inference tensors bypass the cache entirely.

## 7. P2-4 gate: clean-room text scan + AST hygiene probes (/tmp copy of full snapshot)

Baseline `/tmp` copy `--check`: exit 0, `checks 183728 killed 49 usage 9 PYCACHE=0`
(second independent full replay; also proves path-independence). Gate attribution
established by timing + stderr: clean-room failures are fast (~0.1 s, before the suite);
manifest-custody failures are slow (~9 s, after the suite).

- **38/39 positive probes caught by the clean-room LEAK scan itself** (exit 1,
  `RuntimeError: clean-room violation in <file>`, correct filename), injected into
  MANUSCRIPT.md, STUDY_GPU_REPORT.md, and packaged `.py` files:
  host paths (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`, `/tmp/...`, `~/...`, `C:\Users\...`,
  `\\server\share\...`); tracking IDs (`aletheia`, `SOP-13`, `audit_log`, `audit-7`,
  `sop2`, `lpi-1`, `exp-2`, `ASTRA-9`, `prereg-1`); tool/model names (Claude, ChatGPT,
  Mistral, vibe, OpenAI, Anthropic, DeepMind, Gemini, Copilot, Qwen, Grok, Llama,
  Cursor, Perplexity, Sonnet, Haiku, Opus, Codex, DeepSeek, Aider, OpenCode, GPT).
- **Zero false positives**: 10 benign technical strings (Triton 3.9.0, SM_86,
  nvidia-smi, WikiText-2, AdamW, torch 2.15.0, Python Fraction, bits per byte, Cayley
  transform, perfect matching) all clean; a benign full-text injection failed only at
  the 9 s SHA-manifest custody gate ("manifest changed"), not the clean-room scan.
- **AST hygiene gate caught every probe**: bare `assert`, float literal, non-stdlib
  import, and `float()` call in `verify_matching_cayley.py`; bare `assert` in
  `mutate_matching_cayley.py`; the same walk logic detects an injected assert in
  `run_r4.py` itself (SCRIPTS includes all three CPU scripts).
- Residual pattern note (not counted as a finding): hyphenated `pre-reg` / `pre_reg` /
  `pre-registration` forms are NOT matched by the LEAK regex (only `prereg-`/`prereg_`).
  Such an injection still fails `--check` via the SHA-manifest custody gate, but a
  regenerated manifest would not be stopped by the text scan for that specific
  hyphenation. All other tested tracking-ID and vendor-name classes are covered.

---

## 8. Regression & clean-room check — PASS

- No bare `assert` anywhere in the bundle (grep; the only match is run_r4.py's own AST
  check referencing `ast.Assert`); all scripts use explicit `raise`.
- No new path leaks, internal tracking IDs, or model/vendor/CLI names: the shipped
  LEAK scan passes over all 15 manifested files (baseline exit 0), and my independent
  grep across `.py/.md/.json/.svg` found only public technical names (Triton, SM_86,
  nvidia-smi, WikiText-2, AdamW, torch) — appropriate for a systems paper.
- No new errors introduced: R4 replay exit 0 with receipt byte-identical; standalone
  verifier output identical to receipt; mutator campaign 49/49 with zero
  survivors/misattributions/exception-only kills.
- AST hygiene (no bare asserts, no inexact literals, no `float()` calls, stdlib-only
  imports) enforced and passing for the three CPU scripts; the GPU scripts are text-
  scanned by LEAK but not AST-scanned (scope unchanged from prior audit; they are not
  executed by run_r4).
- Scope note (not a finding): count-preserving "check-neutering" mutations (e.g.
  replacing a check's predicate with `True` while preserving its tag count) are
  undetectable by any output-pinning scheme and are outside the campaign's established
  threat model (implementation-value mutations); this limitation applied equally to the
  prior audited bundle.

---

## New finding (open)

- **P1-6 (new)** `verify_matching_cayley.py:341` — the repaired `obstruction` check can
  still be weakened without detection: mutating `not exceeds_block(first-1)` to
  `not exceeds_block(first-2)` (or `first-3`, or `exceeds_block(first)` to
  `exceeds_block(first+1)`) **survives the complete verifier** (full-script exit 0,
  `checks=183728` printed; section run `survived`). The check then pins only
  first ∈ {n−1, n} instead of first == n−1. *Impact: inconsequential — redundant given
  an existing exact pin.* The `degrees` check pins the complete degree lists
  ([1,1,4,4,5,5,6] for S5; [1,5,9,10,5,8,8] for A6), which independently fix
  first = 4 (n=5) and first = 5 (n=6); the Theorem-3 block obstruction follows from
  those pinned lists regardless of the obstruction conjunct's strength. No manuscript
  claim is affected. Reported as P1 per this audit series' protocol (surviving
  adversarial mutant → P1 with impact annotation), consistent with how the prior audit
  classified the equally inconsequential P1-4/P1-5. *Suggested fix:* derive the
  obstruction directly from the pinned `degrees` list (e.g. assert
  `min(d for d in degrees if d>1) == n-1`), or add the survivor variants to the
  mutator campaign.

## Residual observations (not counted)

1. LEAK regex does not match hyphenated `pre-reg`/`pre_reg` forms (only `prereg-`/
   `prereg_`); manifest custody gate still fails closed on any content change (§7).
2. `validate_schedule`'s device cache relies on PyTorch's `_version` counter; mutation
   via `.data` storage aliasing would bypass revalidation (exotic, outside normal
   autograd discipline; inference tensors always revalidate).
3. Count-preserving check-neutering is outside the mutation campaign's threat model
   (§8 scope note).

---

## Custody & SHA confirmation

- Snapshot read-only throughout (`dr-xr-xr-x`, original timestamps intact);
  `sha256sum -c SHA256SUMS.txt` = **15/15 OK before and after** all tests; the four
  custody files (`GROUP_OOD_GPU.json`, `LM_RACE_GPU.json`, `TRITON_GPU_BENCH.json`,
  `curves.svg`) match their prior digests **byte-identically** before and after;
  `find . -name __pycache__ -o -name "*.pyc"` = **0** before and after; no file inside
  the snapshot was created, modified, or deleted.
- Independent R4 replay run inside the snapshot: exit 0,
  `checks 183728 killed 49 usage 9 PYCACHE=0`; plus a second full replay from a `/tmp`
  copy (exit 0, identical output) and a standalone verifier run byte-identical to the
  receipt.
- All audit scripts, mutant copies, probe copies, and logs lived under
  `/tmp/audit_delta/` (plus `/tmp/r4_replay_delta.log`) and were **deleted** before this
  verdict was written; no scratch files remain from this audit.
- This verdict is the only file written outside `/tmp`:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/sparse_matching_cayley_gpu_delta_audit_verdict.md`.

## Bottom line

All five prior P1 verifier-hardening gaps are closed: each prior surviving mutation now
fails inside `verify_matching_cayley.py` itself at the predicted first invariant, the
per-section tag-count pins plus the 183,728-check total defeat even two-site cover-up
mutations, and the new signed `pooled_sign` identity closes the pooled-bracket sign gap.
All five prior P2 items are closed: novelty tags are present and honest; the m=2
bordered-solver defect is mathematically fixed (verified exactly on CPU, 104/104 rational
tests, with backward confirmed by finite differences) and honestly disclosed as
post-timing; non-matching schedules are now rejected before dispatch while valid
`schedule()` outputs pass; the clean-room text scan genuinely catches synthetic host-path,
tracking-ID, and tool-name leaks with zero false positives, and the AST gate catches all
hygiene probes; provenance wording now cleanly separates log-attributed environment
figures from JSON-recorded fields. One new inconsequential survivor (P1-6) remains on
the repaired obstruction check's second conjunct — redundant given the exact `degrees`
pin — so the delta verdict is PASS_WITH_FIXES with P0: 0, P1: 1, P2: 0. No P0; no
data-integrity, custody, or transcription failure found; the empirical K1/K2/K3 FAIL
decisions are untouched by the repairs.
