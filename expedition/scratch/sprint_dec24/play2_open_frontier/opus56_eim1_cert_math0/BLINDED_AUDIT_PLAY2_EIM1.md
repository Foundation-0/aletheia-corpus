# Blinded 7-Gate Independent Audit — EIM-1 Exact Lean 4.37.1 Certificates & math0 Post-05 Upgrade

## VERDICT: PASS

R1 (leak/secret/host-path/internal-ID scan) = 0 real hits. R2 (Lean build / leanchecker / axiom
audit) = 0 failures. One minor disclosure finding (Gate 6, item E35) is recorded below; it does
not affect R1 or R2 and no document claims the item is proved.

Auditor note on process: the host `lean` resource pool (1 slot) was heavily contended by other
live workers during this audit. Two build attempts failed with `POOL_FULL` (infrastructure
contention, not a code failure); the guarded build and `leanchecker --fresh` were re-run with
pool queuing (`--wait-seconds`) and both returned RC=0. All Lean commands ran under
`host_resource_guard.py --pool lean`; max 2 parallel jobs; no `xargs -P`.

| Gate | Check | Result |
|---|---|---|
| 1 | Manifest & hygiene | PASS — `sha256sum -c SHA256SUMS` 39/39 OK before and after; 1:1 census (39 listed = 39 present); zero `.lake`/`.pycache`/`.pyc`; all files text/JSON (no binaries/weights); zero bare `assert` in Python; toolchain `leanprover/lean4:v4.37.1`, `warningAsError=true`, zero dependencies |
| 2 | Leak, secret, host-path, internal-ID scan (R1) | PASS — 0 real hits across all 24 patterns. Single raw hit is the substring "cs-" inside the legitimate math tag `combinatorics-on-words` (case-insensitive false positive, not an internal ID; no `CS-<id>` anywhere) |
| 3 | Prose gate (apros `--dupes --strict`) | PASS — `README.md` 0/0, `PR_BODY.md` 0/0, `math0_post05_upgrade.md` 0/0, RC=0 each |
| 4 | Independent Lean build, `leanchecker --fresh`, axiom audit, anti-vacuity (R2) | PASS — clean-copy `lake build --wfail` RC=0 (63 jobs, matches report); guarded `lake env leanchecker --fresh Eim1Cert` RC=0 (root imports all 29 modules, no unimported leaves); zero `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`extern`/`native_decide`/`Classical.choice`/`ofReduceBool`/`trustCompiler` in code (only a doc comment and the audit script itself mention these names); independent `#print axioms` on 21 headline theorems incl. `period_law`: only `[]`, `[propext]`, `[propext, Quot.sound]`; anti-vacuity verified (below) |
| 5 | Python verifier R4 parity & tamper check | PASS — all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) RC=0, byte-identical output; program-printed output sha256 `12c3e9a5d9e1d42d2bb413da63a913911a9f34c0e7bd4ee27aa72bb48468b285` matches expected; 24 checks PASS, 50/50 damaged claims REFUTED; independent zero-shared-code clock simulation: 26,688 cases (m ∈ {1,2,3,5}, q ∈ 1..30, n ∈ 1..24, all coprime p), home ⟺ q \| gcd(U_n, U_{n-1}−1), 0 mismatches |
| 6 | Live math0 compatibility & PR conflict check (read-only) | PASS with one minor finding — live `main` HEAD = `f194310` (exactly the post's baseline; main has not moved); PRs #325/#351/#358/#359 all open, all `mergeable=true`; #325 touches only `sparse_event_coding_bounds/` (no shared files); #351/#358/#359 edit post 05 as PR_BODY discloses; #359 stacked on #358's branch. E24 (Lambert) and E69 (chance test) explicitly disclosed as unformalized; γ_3 20-digit bracket explicitly disclosed as Python-checked (depth 161), not Lean. Finding: E35 (variance bounds) is not named in any doc's not-covered list (see below) |
| 7 | Cleanup & final re-verification | PASS — all `/tmp/audit_eim1_*` removed; `sha256sum -c SHA256SUMS` re-run inside `deliverable/`: 39/39 OK, RC=0; deliverable was treated read-only throughout |

## Gate 4 detail — anti-vacuity audit of `period_law`

Statement (`PeriodLaw.lean:455`): for `{m : Int} (hm : 1 ≤ m) {q p : Nat} (hp : p < q)
(hc : Nat.gcd p q = 1) {ds a b} (h : Run m q p ds a b) (hn : 1 ≤ ds.length)`:
`(a = p ∧ b = 0) ↔ q ∣ closed m ds.length`.

- `grid m n := Int.gcd (U m n) (U m (n-1) - 1)` (`Lucas.lean:21`); `return_grid` proves
  `grid = closed` for n ≥ 1; `home_iff` + `powB_eq` give the `q ∣ U_n ∧ q ∣ U_{n-1} − 1` form;
  `golden_period` rewrites `period_law` to exactly the gcd form claimed in the brief. The
  theorem is genuinely the claimed law, not a restatement that assumes its conclusion.
- `Run` is a real inductive clock simulation: `start` at `(p, 0)` (value `p/q`), each `year`
  step reads digit `d` and moves to `(b − d·q, a + m·b)` (value `βv − d`) under an `Inside`
  constraint forcing `0 ≤ βv − d < 1`. `next` and `every_fraction_returns` prove runs exist
  for every `p < q` and never terminate, so the hypotheses are inhabited — non-vacuous.
- Concrete instance proved in the same file: `half_past_seven` — 13/16 is home after exactly
  24 years and no earlier age (the Pisano period of 16). This directly answers Open Question 1
  of post 05 (previously Lean had only m = 1, q ≤ 40), for all m ≥ 1 and all q, with no reals.
- Spot-checks of 6 further headline theorems, all concrete and informative (non-vacuous):
  `shuffle_mean` (exact 9689.81-bit two-level code mean as rational bounds over falling
  factorials), `in_step` (p = 6/25 voice-step floors; 8 places dearest at 982012), `price_two`
  (exact iff characterization λ_2 = 3 + 2√2 in integer arithmetic), `minimum_words`
  (weight-8 codewords are exactly boxes), `fails_26_27`/`fails_27_28`/`first_failure`
  (26/27 and 27/28 never come home; every denominator ≤ 26 does), `code_distance` (distance 8).
- Independent `#print axioms` (21 theorems): `period_law`, `golden_period`, `half_past_seven`,
  `return_grid`, `home_iff`, `fails_26_27`, `fails_27_28`, `first_failure`, `minimum_words`,
  `tag_unique` → `[propext, Quot.sound]`; `every_fraction_returns`, `home_age`, `price_two`,
  `code_distance`, `order_cube`, `tree_count`, `match_wins` → `[propext]`; `wall_between`,
  `shuffle_mean`, `picture_bits`, `in_step` → `[]`. No `sorryAx`, `Classical.choice`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, or declared axiom anywhere. The deliverable's own
  `axiom_audit.txt` is internally consistent (260 + 352 + 49 = 661 theorems; declared axioms
  `[]`; sorryAx/ofReduceBool uses `[]`).

## Gate 5 detail — independent period_law check

Zero-shared-code Python simulation of the β-clock using exact rational interval arithmetic
(β bracketed via integer square roots; digit `d = floor(βv)`; state `(a, b)` for
`(a + bβ)/q`), testing home-at-age-n ⟺ `q ∣ gcd(U_n, U_{n-1} − 1)` for m ∈ {1, 2, 3, 5},
q ∈ {1..30}, n ∈ {1..24}, every p coprime to q: 26,688 cases, 0 mismatches. (The auditor's
first version of this script had its own bug — digit `floor(v)` instead of `floor(βv)` —
caught by hand-checking m = 1, q = 2, n = 3 against Lean's `Run` step; after the fix, full
agreement. This bug was in the audit script, not in the deliverable.)

## Gate 6 detail — finding (minor)

Per `work/ITEM_ACCOUNTING.md`, the 3 items with no Lean proof are E24 (Lambert-W formula),
E35 (variance bounds, real analysis), E69 (permutation test on archive data). Disclosure
status in `README.md` / `PR_BODY.md` / `math0_post05_upgrade.md`:

- E24: explicitly disclosed in all three ("The Lambert formula...", "the Lambert formula and
  the full chance P_m(w)").
- E69: disclosed in substance ("Everything that needs the daughter's weights or a test against
  chance").
- γ_3 20-digit bracket: explicitly disclosed as Python-only ("The program checks the twenty
  digits", "four things that the Lean files do not", depth 161).
- E35 (variance bounds): NOT named in any doc's not-covered / still-on-paper list; it appears
  only as body prose in the post (the spread/variance inequality, ~line 313) with no
  proof-status disclaimer nearby. No document claims E35 is proved in Lean, so this is an
  incomplete enumeration rather than a false claim, but the post-05 upgrade should add the
  variance bounds to its "What is still on paper" list before the PR is opened. The internal
  IDs E24/E35/E69 are correctly absent from the deliverable (consistent with Gate 2).

## Reproduction notes

- Lean verification ran on a clean copy at `/tmp/audit_eim1_lean` (since removed); the
  deliverable itself was never written to. `sha256sum -c SHA256SUMS` verified 39/39 OK both
  before and after all audit activity.
- The guarded build needed pool queuing due to host contention; final results:
  `lake build --wfail` RC=0 (63 jobs), `lake env leanchecker --fresh Eim1Cert` RC=0.
- Read-only `gh api` was used for all Gate 6 checks; nothing was committed, pushed, or opened.
