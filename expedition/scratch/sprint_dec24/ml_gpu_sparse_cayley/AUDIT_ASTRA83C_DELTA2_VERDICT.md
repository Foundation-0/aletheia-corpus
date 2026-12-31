VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 1 | P2: 1

# Independent Blinded Delta-2 Re-Audit — Sparse Matching-Cayley GPU Study

AUDIT role: independent adversarial delta-2 re-audit of the repaired bundle, blinded to
the repairer's intent. CPU-only throughout (`CUDA_VISIBLE_DEVICES=""`,
`PYTHONDONTWRITEBYTECODE=1`, `LC_ALL=C`, `python3 -I -B`, `--jobs 2`); no GPU workload was
invoked. torch/triton are not installed on this box (Python 3.14.8), so GPU kernel files
were verified by line-level review against the prior verdict's exact citations; the four
protected empirical artifacts are byte-identical to their prior digests, so every prior
JSON-based verification carries over unchanged. The snapshot was never modified; all
scratch copies, mutants and probes lived under `/tmp/audit_delta2/` and were deleted
before this verdict was written. The repair summary was treated as untrusted: every claim
in it was re-verified independently from raw code and `/tmp` execution.

---

## 1. Custody & integrity — PASS

- `sha256sum -c SHA256SUMS.txt` BEFORE all testing: **15/15 OK** (exit 0). AFTER all
  testing: **15/15 OK** (exit 0). Directory remained `dr-xr-xr-x` with original
  timestamps; `find . -name __pycache__ -o -name "*.pyc"` = **0** before and after.
- The four protected empirical artifacts match their prior digests **byte-identically**,
  before and after testing:
  `GROUP_OOD_GPU.json` = `9ebe1557e1ac...`, `LM_RACE_GPU.json` = `fd0f5600c4fa...`,
  `TRITON_GPU_BENCH.json` = `da9c6a3f59ba...`, `curves.svg` = `a02582687f9f...`
  (full digests re-computed and compared character-by-character).

## 2. Independent R4 replay — PASS

Inside the read-only snapshot:
`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`
→ `checks 183728 killed 56 usage 9 PYCACHE=0`, **EXIT=0**. Because `--check` internally
enforces receipt byte-comparison, `total==killed>=56`, stdout equality across the three
interpreter modes, 9 usage trials, zero bytecode and manifest equality, exit 0 confirms:
**183,728 checks; 56/56 mutants killed at the predicted first invariant; 0 survivors;
0 misattributed; 0 exception-only; 3 modes byte-identical; 9/9 usage trials; PYCACHE=0.**
- Receipt independently re-verified: `R4_RECEIPT.json` by_tag re-summed to exactly
  **183,728**; an independent instrumented run of the verifier produced a by_tag dict
  **identical** to the receipt's; a standalone `mutate_matching_cayley.py --jobs 2` run
  produced trials **identical** to the receipt's (56/56, 0/0/0); a pristine `/tmp` copy of
  the verifier exited 0 with `checks=183728` (path-independence).

## 3. P1-6 closure verification (repaired `obstruction` check) — arithmetic class CLOSED

The repair replaced the old `exceeds_block` two-conjunct check (verified: `exceeds_block`
fully removed; `block_cap`/`first` now appear only at `verify_matching_cayley.py:338-340`)
with:
```python
block_cap = n - 2
first = min(i for i in degrees if i > 1)
check("obstruction", first == block_cap + 1)
```
Pinned values confirmed empirically by an instrumented copy: n=5 → degrees
`[1,1,4,4,5,5,6]`, first=4, block_cap+1=4; n=6 → degrees `[1,5,9,10,5,8,8]`, first=5,
block_cap+1=5. Each mutant below was run two ways on a `/tmp` copy: section-style (first
failed invariant) and full-script subprocess (exit code, stdout, stderr tail).

**Caught inside `verify_matching_cayley.py` itself — 17/17** (all: section `obstruction`;
full-script exit 1, `Rejected: obstruction`, empty stdout):

| Class | Mutations | Result |
|---|---|---|
| Shipped cases 49–56 + summary's 9th edit | cap `n-3`, `n-1`; offset `+2`, `+0`, bare `block_cap`; left side `first+1`, `first-1`; filter `i>0`, `i>4` | 9/9 caught (repair summary's direct-verification table re-verified exactly, incl. empty stdout) |
| Independent cap shifts | `n-4`, `n` | 2/2 caught |
| Independent offset shifts | `+3`, `-1` | 2/2 caught |
| Independent first shifts | `first+2`, `first-2` | 2/2 caught |
| min→max | `max(i for i in degrees if i > 1)` | caught |
| Operator flip that falsifies | `==` → `!=` | caught |

The prior verdict's F6 survivor class (operand shifting on the old check) is genuinely
closed: every pure arithmetic shift of `block_cap`, the `+1` offset, or `first` now fails
at `obstruction`. Mutant counts in `STUDY_GPU_REPORT.md` ("183,728 checks and 56/56"),
`MANUSCRIPT.md:79` ("183,728 tagged checks… All 56 source mutations were killed"), and the
receipt match the actual `--check` output with **zero discrepancies**.

## 4. New finding P1-7 (open) — comparison-operator weakening still survives the repaired check

Mutating `first == block_cap + 1` to `first >= block_cap + 1` (or `<=`) **survives the
complete verifier**: section run `survived`; full-script **exit 0, prints
`checks=183728`** (empirically reproduced; compounds `i>2`+`>=` and cap `n-3`+`>= cap+2`
also survive). The check then attests only `first >= n-1` (resp. `<= n-1`) instead of
`first == n-1` — the same survivor class as the prior P1-6 (F6), which this audit series'
protocol counts as P1 with impact annotation. The shipped mutator campaign contains no
operator-weakening case, so `killed 56` is unaffected and the campaign as shipped cannot
detect this class.

*Impact: inconsequential — redundant given existing exact pins.* The upstream `degrees`
check pins the complete degree lists by literal equality (itself backed by
`character_gram`/`remaining`/`complete` pins), which fixes first = 4 (n=5) and 5 (n=6) =
n−1 deterministically; `block_cap`/`first` are referenced nowhere else (grep-verified).
Any mutation that changes `degrees` fails upstream, so **no false certificate is possible**
and no manuscript claim is affected — the Theorem-3 obstruction follows from the pinned
lists regardless of this conjunct's strength. Note the prior verdict's own suggested fix
(`min(d for d in degrees if d>1) == n-1`) has the identical exposure; the repair
implemented that suggestion. *Suggested genuine fix:* exercise the obstruction predicate
as a function on synthetic negative inputs (degree lists with first > n−1 and first < n−1)
so an operator weakening flips an outcome, or ship the operator-weakening variants as
mutator cases (the campaign then fails until the check is restructured).

*Not counted (characterization probes):* filter shifts `i>1`→`i>2`, `i>3`, `i!=1`, `i>=2`
and the two-site cap cover-up (`n-3` together with `+2`) also survive, but they leave the
computed `first` and the attested property **unchanged** on the pinned degree lists —
value-preserving mutations that no output-pinning scheme can detect in principle (same
class as the prior audit's scope note on count-preserving neutering).

## 5. Residual #1 closure verification (leak regex + synthetic probes) — specified repair WORKS

The new alternative `|\bpre[-_]reg(?:istration)?(?:\b|_)` is present in `run_r4.py:20-33`
(compiled pattern extracted and tested directly), and the seven synthetic probes
(`run_r4.py:84-85`) sit before the bundle scan (`:88-90`).

- **Positive probes (injection into `/tmp` bundle copies, full `--check` runs):** canonical
  hyphenated/underscored forms `pre-reg`, `pre_reg_1` (into `MANUSCRIPT.md`,
  `STUDY_GPU_REPORT.md`, `verify_matching_cayley.py`) all fail **fast (~0.1 s) at the
  clean-room scan itself**, exit 1, `RuntimeError: clean-room violation in <file>` with the
  **correct filename**. Direct regex tests: `pre-reg`, `pre_reg`, `pre-registration`,
  `pre_registration`, `pre-reg-1`, `pre_reg_1`, `prereg-1`, `prereg_1`, case variants
  (`PRE-REG`, `Pre_Reg`) all match.
- **Zero false positives:** 36 benign strings (prior audit's 10 plus 26 new probes
  targeting the new alternative's neighborhood: `pre-regime`, `pre-regulator`,
  `pre-registered`, `pre reg`, `pre.reg`, `Cutoff`, `N/A`, …) all clean; all 15 manifest
  files clean.
- **Probes are load-bearing:** deleting the new alternative from a `/tmp` copy of
  `run_r4.py` makes `--check` fail fast with `RuntimeError: missed synthetic leak`.
- All prior leak classes re-tested and still caught: 19 host-path forms, `astra`,
  `aletheia`, `prereg[-_]`, `audit_log`, `lpi/audit/sop`+suffix, `exp-2`/`exp_dec`/`exp7`,
  and 27 tool/model names (claude…perplexity-ai).

## 6. New finding P2-6 (open) — clean-room coverage gap on claimed tracking-ID classes + inaccurate repair claim

The current LEAK regex does **not** match `precheck-`, `precheck_1`, `prior`, `Policy`,
`Study`, `PRIOR_AUDIT` (empirically demonstrated against the compiled pattern), although:

1. the repair summary claims it **"retained the original precheck- and prereg_ matches"** —
   `prereg_` is retained (via `prereg[-_]`), but **no alternative matches `precheck-`**;
   the claim is false for the shipped regex;
2. the prior verdict §7 reports those exact tracking-ID classes (`prior`, `Policy`,
   `PRIOR_AUDIT`, `Study`, `precheck-1`) as caught by the pre-repair clean-room scan
   (P2-4 CLOSED).

The pre-repair bundle is unavailable for diffing, so this is either a repair-introduced
coverage regression of prior-closed P2-4 or a prior-verdict overstatement; in both cases
the shipped scan does not cover these classes, and the repair receipt contains an
inaccurate retention claim. *Mitigation verified empirically:* injecting `precheck-1` or
`prior Policy Study` into `MANUSCRIPT.md` still fails `--check` (exit 1) — but only at the
slow (~9 s) SHA-manifest custody gate (`RuntimeError: manifest changed`), not the fast
attributed text scan; the manifest gate fails closed on any content change. Severity: P2
(clean-room hygiene class, consistent with P2-4's classification), mitigated by the
fail-closed manifest gate; residual exposure is limited to the regenerated-manifest
threat model.

## 7. Regression sweep — no regressions except as noted in §6

| Item | Result |
|---|---|
| P1-1..P1-4 mutations | Re-run as full-script `/tmp` mutants: all still exit 1 at the predicted first invariant (`graph_coverage`, `representation_coverage`, `rational_coverage`, `pooled_sign`), empty stdout |
| P1-5 | Old `exceeds_block` target removed wholesale; closure subsumed by §3/§4 analysis of the replacement check |
| P2-1 novelty tags | Intact: `MANUSCRIPT.md:11`, `STUDY_GPU_REPORT.md:8` label `N0`/`N1_prov`; `N2_prov` only inside "zero" disclaimers; both texts state nothing has been refereed |
| P2-2 m=2 solver fix | Intact: `bench_triton_cayley.py:25-26` `top = tl.where(M==2,...) - tl.load(A+lo+M-1)`, `bottom = -top`; post-timing disclosure intact (MANUSCRIPT §4); sweep widths 64–1024 × shifts 1–4 → m ≥ 16 re-confirmed from `TRITON_GPU_BENCH.json` (compiler 3.9.0, device sm86) |
| P2-3 schedule validation | Intact: `validate_schedule` at `triton_matching_cayley.py:74`, called first in `Matching.forward` (line 99); perfect-matching check, shape/dtype/contiguity gates and `(data_ptr,_version,d)` cache with inference bypass all present |
| P2-4 clean-room scan | Specified Residual-#1 repair works (§5); coverage gap on precheck/prior/Policy/Study classes → finding P2-6 (§6) |
| P2-5 provenance wording | Intact: environment/harness figures attributed to logs with JSON absence stated; verified the three JSONs genuinely lack torch-version/guard/row-count/label keys (only `compiler`=triton 3.9.0 and `device`=sm86 in the bench JSON; no `torch`/`version`/`guard`/`idle`/`rows`/`label` keys anywhere) |
| Typography | No dash placeholders remain in any table (grep); `Cutoff` (MANUSCRIPT.md:131,141) and `N/A` (:213–222) present; ranges written out |
| Hygiene | No bare `assert` in the three CPU scripts (grep; AST gate passing inside `--check`); no new path/tool-name leaks in shipped files (baseline scan clean); K1/K2/K3 **FAIL** decisions untouched in both texts |
| Report/manuscript counts | 183,728 / 56-of-56 / 9 usage / zero survivors-misattributed-exception-only all match actual `--check` output exactly |

## 8. Repair-summary claim-by-claim verification

| Claim | Verdict |
|---|---|
| New obstruction form keeps `obstruction=2` and 183,728 total | **Verified** (receipt + independent re-sum) |
| Eight mutator cases 49–56 all fail first at `obstruction`; campaign minimum raised to 56 | **Verified** (CASES list, receipt trials, `run_r4.py` `>=56` guard, standalone campaign 56/56) |
| Nine independent full-script edits exit 1 with `Rejected: obstruction`, empty stdout | **Verified** (re-run all nine: 9/9 exact) |
| `checks 183728 killed 56 usage 9 PYCACHE=0`, both `--write`/`--check` exit 0, three modes agree, nine invalid-option tests pass | **Verified** for `--check` (replayed); `--write` not re-run (would modify the snapshot — out of scope for a read-only audit); mode agreement and usage trials enforced internally by the passing `--check` |
| Report/manuscript updated to 56; dash placeholders replaced with `Cutoff`/`N/A` | **Verified** |
| Residual 1: added `\bpre[-_]reg(?:istration)?(?:\b|_)`, seven synthetic probes, canonical forms caught, zero false positives | **Verified** (§5) |
| Residual 1: "retained the original precheck- and prereg_ matches" | **FALSE for precheck-** — no alternative matches `precheck-` (§6); `prereg_` retained |
| Custody: 15/15 OK, four protected files byte-identical | **Verified** (§1) |

## 9. Residual observations (not counted)

1. Behavior-preserving mutations on the repaired obstruction check (filter shifts
   `i>2`/`i>3`/`i!=1`/`i>=2`; two-site cap cover-up `n-3`+`2`) survive but leave the
   attested property unchanged given the upstream exact `degrees` pin — undetectable in
   principle by output pinning (§4).
2. Embedded-form evasions of the new leak alternative via word-character anchoring
   (`my_pre_reg_setting`, `xpre-reg`, `pre_regX`, `pre-registered`, `pre-registry`) are not
   text-scanned; the manifest gate still fails closed on any content change (same
   mitigation class as the prior audit's residual #1). `exp_a` (underscore+letter) is not
   matched while `exp-a` is — asymmetric gap of unknown provenance.
3. `validate_schedule`'s device cache still relies on PyTorch's `_version` counter
   (`.data` aliasing would bypass revalidation; inference tensors always revalidate) —
   unchanged from the prior audit.
4. Count-preserving check-neutering remains outside the mutation campaign's threat model
   (unchanged scope note).

---

## Custody & SHA confirmation

- Snapshot read-only throughout (`dr-xr-xr-x`, original timestamps intact);
  `sha256sum -c SHA256SUMS.txt` = **15/15 OK before and after** all tests (exit 0 both
  times); the four custody files match their prior digests **byte-identically** before and
  after; `find . -name __pycache__ -o -name "*.pyc"` = **0** before and after; no file
  inside the snapshot was created, modified or deleted.
- Independent R4 replay run inside the snapshot: exit 0,
  `checks 183728 killed 56 usage 9 PYCACHE=0`; plus a pristine `/tmp` copy replay (exit 0,
  identical output), a standalone mutator run (trials identical to receipt) and an
  instrumented verifier run (by_tag identical to receipt, sum 183,728).
- All audit scripts, mutant copies, probe copies and injection bundles lived under
  `/tmp/audit_delta2/` and were **deleted completely** (`rm -rf`, verified absent) before
  this verdict was written.
- This verdict is the only file written outside `/tmp`:
  `../sparse_matching_cayley_gpu_delta2_audit_verdict.md`.

## Bottom line

The delta-2 repair is substantially effective and mostly honestly reported. Custody is
intact (15/15 manifest, four GPU artifacts byte-identical, zero bytecode, before and
after). The independent R4 replay reproduces `checks 183728 killed 56 usage 9 PYCACHE=0`
exactly, and the receipt, report and manuscript counts match with zero discrepancies. The
P1-6 repair genuinely closes the prior operand-shift survivor class: all 17 tested
arithmetic/filter mutations of the repaired `obstruction` check — including every shipped
case and seven independent shifts — now fail inside `verify_matching_cayley.py` itself.
The Residual #1 repair works as specified: canonical hyphenated/underscored `pre-reg`
forms fail the clean-room scan fast with correct attribution, the synthetic probes are
load-bearing, and 36 benign strings plus all manifest files produce zero false positives.
No regressions were found in P1-1..P1-5, P2-1..P2-3, P2-5, typography, hygiene, or the
K1/K2/K3 FAIL decisions.

Two genuine issues remain. **P1-7:** the repaired obstruction check still admits
comparison-operator weakenings (`==` → `>=`/`<=`) that survive the complete verifier
(exit 0, checks=183728) — inconsequential and redundant given the exact upstream `degrees`
pin (no false certificate possible, no manuscript claim affected), but counted per this
series' protocol as it is the same survivor class as the prior P1-6. **P2-6:** the shipped
LEAK regex does not match the `precheck-`/`prior`/`Policy`/`Study` tracking-ID classes that
the prior verdict reported as covered and that the repair summary claims were "retained"
(the precheck- retention claim is verifiably false); injections of these strings still
fail `--check`, but only at the slow manifest custody gate rather than the fast attributed
text scan. Neither issue touches the empirical results, data custody, or the study's
conclusions; both are fixable with the suggested changes above. Verdict: PASS_WITH_FIXES
with P0: 0, P1: 1, P2: 1.
