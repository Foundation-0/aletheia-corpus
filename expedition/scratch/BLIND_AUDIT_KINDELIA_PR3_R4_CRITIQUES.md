# Blinded 2-Architecture Pre-Submission Audit Raw Critiques — `kindelia/Kindelia` PR3 (R4)

- **Date:** `2026-12-05 UTC`
- **Target Fork Branch (`ahrazzle/Kindelia` vs `kindelia/Kindelia:main` @ `034f4b09`, rebased `MERGE_BASE=034f4b09`):**
  - PR 3: `feat/lean4-consensus-laws @ 34756b6190cb26a36f7a24115b85549b5102f7af`
- **Pareto Selector:** `select_pareto_model.py --task non_rl_systems --domain general --count 2 --json` (Saturday `11Z` off-peak Tier-P1; `0` `opencode-go`, `0` `grok`)
- **Prompt Blindness:** Verified `CLEAN_PROMPT=1` (`3,744 B`, `sha256: 172da6b10e0b0e4173c7d86c5c0bde0a886a462c68da36bcf4fd003a4d8b270c`; `0` model/vendor/tier/CLI/internal-ID/host-path/legal tokens).
- **Auditor 1 (`hermes` CLI, `deepseek/deepseek-v4.1-flash-1017`, Tier-P1 off-peak):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --timeout 600` (`--oneshot -Q --max-turns 48 --run-budget 600` on `chmod -R a-w` RO snapshot), `elapsed=255.5s`, `rc=1` (complete 59-line audit emitted cleanly prior to shutdown), `route=PASS`, `h4=PASS`.
- **Auditor 2 (`claude` CLI, `claude-sonnet-5-5`, Tier-P1 RO):** `ext_worker_run.py --cli claude --model claude-sonnet-5-5 --read-only --thinking low --scope pure-lean --timeout 600` (`-p --model claude-sonnet-5-5 --effort low --output-format stream-json --verbose --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`), `rc=0`, `elapsed=178.7s`, `62` assistant turns / `49` RO tool calls, `route=PASS`, `h4=PASS` (`H4` N/A — non-RL/non-inference Lean/C/Bend protocol verification).

---

## Auditor 1 Verbatim Output (`hermes` / `deepseek/deepseek-v4.1-flash-1017`)

`PR3 VERDICT: PASS (P0=0 | P1=0 | P2=4)`

I inspected all 13 files under `pr3/lean/`, `pr3/pr3_commit.txt`, `pr3/r3_to_r4.diff`, `pr3/pr3.diff` and `PR3_DRAFT_FOR_SUBMISSION.md`, and re-derived every `file:line` citation, section reference, constant and count against `upstream_ref/` (plus PR #332's actual diff/conversation for the one external claim). No blocking defects found.

1. P0 Findings
None.

- No `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`, `decide`, `opaque`, `constant`, `set_option` or attributes anywhere (`grep` over all `.lean` files returns only docstring prose mentioning `sorryAx`). Only three `private theorem`s exist (Basic.lean:156,168,180), all fully proved.
- No vacuous headline: `tx_coin_conservation` is non-vacuous (witness at TxCoinFork.lean:866 succeeds), `sign_guard_antichain` has a satisfying antecedent (4080 = 32·255/2 achievable) and a negative control, `diff_work_ge_one` is unconditional over `start level height time`.
- Arithmetic spot-checked independently: `rewardSum 24 = 1342176743129088` exactly; `2^53 = 9007199254740992 > supply`; `16·2^28 + 72·2^22 = 4,596,957,184 < 2^33 = 8,589,934,592`, headroom `3,992,977,408` as claimed; `eraReward 23 = 1`; counterexample values `q = −2^53`, `mant = 2046`, `work = 1` vs wrapped `q = 2^53−1`, `mant = 3070`, `work = 2^127` all reproduce by hand and match PR #332's stated `before` values verbatim.
- `StackBound` induction is sound (`depth ≤ peak` maintained; push case charged `f ≤ 16·w`); `fork_choice_wrap_u128_inverts_iff` biconditional is correct for `a < 2^128`, `1 ≤ w < 2^128`.

2. P1 Findings
None.

Counts (verified programmatically, not by eye):
- Public theorems per module: Basic 50 (53 decls − 3 private), SignGuard 8, DiffAt 11, RewardSupply 10, TxCoinFork 32, StackBound 8 → 69 law theorems + 50 helpers = **119**.
- `VerifyAxioms.lean` has exactly 119 `#print axioms` lines, **no duplicates**, and a perfect 1:1 set match against the 119 public declarations (zero missing, zero extra). Section headers say 50/8/11/10/32/8, matching.
- "6 modules" (README:15, VerifyAxioms:6, PR body:20) = Basic + 5 law modules; "8 modules" (pr3_commit.txt:56) = those plus `KindeliaLaws` and `VerifyAxioms` — consistent, not contradictory.
- Package config matches: `lean-toolchain` = `leanprover/lean4:v4.36.0`; `lake-manifest.json` `"packages": []`; `lakefile.toml` declares exactly the two libs; `.gitignore` = `.lake/`.

3. P2 Findings

- **P2-1 — unused hypothesis makes the headline statement stronger than documented** (`pr3/lean/KindeliaLaws/DiffAt.lean:103`, doc 99–102). `diff_at_u64_floor_exact (ux) (_hux : ux < U64_MOD)` never uses `_hux`; the identity holds for every `ux : Nat`. The docstring ("for EVERY `ux < 2^64`") and PR body:13 ("across all `2^64` unsigned differences") therefore understate, not overstate, the result. Either drop the binder or note that the Euclidean identity is unconditional and `diffUx_lt_u64` (line 87) supplies the 2^64 domain. Advisory only.

- **P2-2 — `BLOCK_FILE_BYTES_MAX = 2^22` reads like a SPEC constant** (`StackBound.lean:35-40`, cited as `SPEC.md:52, 69`). SPEC's actual per-file limit is `2^16` bytes (`SPEC.md:72`) and block size is `2^14` (`SPEC.md:53`); `2^22` is a work-derived *reach* ceiling (`2^28/2^6`). README:12 and PR body:18 correctly say "derived", but the Lean docstring omits the `2^16` per-file limit, so a reader skimming `SPEC.md §2` could read this as contradicting it. One clause citing `SPEC.md:72` would close the gap.

- **P2-3 — `sign_guard_needs_under` docstring slightly outruns the machine check** (`SignGuard.lean:140-148`). The theorem proves `∃ a b, sum a = sum b ∧ a ≠ b`; the claim that this "confirm[s] the `under` hypothesis is non-vacuous" additionally relies on the reader observing `¬ under 2 a b`, which is true by inspection but not proved. Rewording to "shows equal sums alone do not imply equality" would be exactly what is checked.

- **P2-4 — run-time build metrics are not statically checkable** (`PR3_DRAFT_FOR_SUBMISSION.md:40`, `pr3_commit.txt:56`). "All 19 Lake jobs build with 0 warnings" and "`leanchecker --fresh` exits `0`" cannot be derived from the diff; the exact job count in particular is brittle (7 modules across 2 libs). Consider dropping "19" or attaching the build log rather than asserting a number a reviewer cannot reproduce.

4. Citation & Alignment Spot-Check Summary

| Citation | Verified target | Result |
|---|---|---|
| `clang/block.c:89-94` | `diff_at` signed `int64_t` formula | exact |
| `clang/block.c:97-103` | `diff_work`, incl. `expo > 116 → 1<<127`, `expo > -64 ? >> : 0`, `n ? n : 1` | exact |
| `clang/block.c:81/82/83`, `132-135` | `KI`, `REWARD`, `HALVE`, `block_reward` | exact |
| `bend/block.bend:106-112` | `Diff.at.q` (`U64.sub(1023,x)`, `shrn 10`, `neg` / `shrn 10`) | exact |
| `bend/block.bend:129-154` | `Diff.work.low/high/if/work` | exact |
| `clang/tx.c:70` | `static u32 LEVEL;` | exact |
| `bend/tx.bend:43-44` | `Net{start: U64, level: U64}` | exact |
| `bend/LAWS.bend:58-62` / `82-88` | `sign_opens` / `sign_guard` | exact |
| `bend/LAWS.bend:213`, `225-227` | `Reward.sum`, `reward_sum < 2^64` | exact |
| `bend/LAWS.bend:478-479, 480, 489, 503-537` | mod-2^64 coin comment, `Entry.coin`, `Tree.coin`, `tx_coin` | exact |
| `clang/sign.c:46`, `sign.c:62-69` | `hash_chain`, `sign_key` | exact |
| `clang/exec.c:171-449`, `171-348`, `193-226`, `230-277`, `240-246`, `254-276`, `265-273`, `274-275`, `316-348`, `335`, `340-342`, `373-449` | all match the corresponding functions/branches | exact |
| `clang/state.c:198-207` | `state_take` (BUSY left in place) | exact |
| `bend/state.bend:10, 38-41` | `Entry` comment and `type Entry` | exact |
| `clang/chain.c:450` | `l.work += diff_work(diff);` | exact |
| `bend/chain.bend:1225` | `word.U128.add(Link.work(parent), block.Diff.work(d))` | exact |
| `bend/word.bend:486-492` | `U128.add` + comment "x + y, less 2^128 if it is as much." | exact |
| `SPEC.md:52, 69, 75, 549-550, 560-561, 854-857` | block work 2^28; reach 2^12/2^6; `level : U64`; 8 s-ahead wait; supply & `< 2^53`; Gap 2 stack text | exact |
| `SPEC.md §4, §9, §13 Gap 2/15/26` | 87, 512, 850, 913, 987 | exact section numbers |
| `PAPER.md §1.4, §3.8, §5` | 97, 449, 477 | exact |
| `034f4b09` | main HEAD per MANIFEST; no stale `9ea000c4`/`7aa69e71` anywhere in the artifacts | clean |
| PR `#332` claim | Actual #332 patch reads `u64 ux = height - (time - START); q = (int64_t)(ux >> 10) - ((ux >> 63) ? ((int64_t)1 << 54) : 0); d = {1024 + (ux & 1023), ...}` | claim accurate |

Scope boundaries are all present and honest, not overclaimed: unmodeled `H(tops)` (`SignGuard.lean:13-16`), `#332` vs `main` signed `diff_at` and the non-exploitability caveat (`DiffAt.lean:428-437`, `SPEC.md:549-550`), `u32 LEVEL` vs `U64` (`DiffAt.lean:16-17`), `Nat` vs mod-2^64 and the depth-1 `USER` assumption (`TxCoinFork.lean:13-19`), no `DiffAt` import / explicit `w` hypotheses (`TxCoinFork.lean:28-30`), conditional stack rates vs Gap 2/26 (`StackBound.lean:13-21`), and the pinned-`Init`-internals dependency (`Basic.lean:5-8`). The r3→r4 delta is documentation-only (no theorem statement changed) and fixes were applied consistently in all five artifacts.

---

## Auditor 2 Verbatim Output (`claude` / `claude-sonnet-5-5`, RO)

PR3 VERDICT: PASS (P0=0 | P1=0 | P2=6)

This is a static review only. I did not run `lake build`, so the zero-axiom result and the Lean 4.36.0 `Init` internal names (`Nat.div.go.eq_def`, `Nat.modCore.go.eq_def`, `Nat.div_rec_fuel_lemma`) rest on the author's build output, not on anything I ran.

## 1. P0 Findings
None.
- A scan of every `.lean` file found no `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide` or `decide`. The only `simp`-family hits are `dsimp only`.
- No headline theorem is vacuous:
  - The `ByteVec.under` hypothesis has a negative control, `sign_guard_needs_under` (`SignGuard.lean:142`).
  - Positive and negative witnesses exist for `txApply` (`TxCoinFork.lean:866`, `:876`).
  - The `diffQ` counterexample is checked by `rfl` (`DiffAt.lean:438`).
- I recomputed the counterexample by hand at `ux = 2^63 + 1022`:
  - The reference side gives `q = -2^53`, `mant = 2046`, `work = 1`.
  - The wrapped signed formula gives `1023 - x = 2^63 + 1`, which wraps to `-(2^63 - 1)`, so `q = 2^53 - 1`, `mant = 3070`, and `work = 2^127`.
  - Both match the docstring.

## 2. P1 Findings
None.

## 3. P2 Findings
1. **Build claims in the draft can't be checked from the snapshot.** `PR3_DRAFT_FOR_SUBMISSION.md:40` says "All 19 Lake jobs build with 0 warnings" and that `leanchecker --fresh` exits 0 "on every module". The listed commands at `:32-38` only check `KindeliaLaws` and `VerifyAxioms`. That does cover the others through imports, but the wording suggests per-module runs. Drop the job count or paste the build log.
2. **"69 public theorems covering the headline protocol laws" overstates it.** The draft (`:8`) says this, but README `:9-13` and `:5` count helpers inside the 69 (3 + 3 + 15 + 3 = 24 helpers). The README split is correct. Reword the draft, for example "69 public theorems, 45 headline plus 24 module-local helpers".
3. **PR #332 cannot be verified from the snapshot.** The claim that #332 proposes the unsigned-shift formula appears at `DiffAt.lean:49-52`, README `:10, :20`, and draft `:13, :25`. Confirm it against the actual PR before submitting. The C expression in the docstring does match `diffQ`.
4. **"Exact model parity" with Bend is slightly loose.** `bendDiffQ` (`DiffAt.lean:61-66`) returns a mathematical negative `Int`. `bend/block.bend:106-112` returns a modular `U64` via `U64.neg`. The two agree only under signed reinterpretation. Add that note to the `diff_at_matches_bend_q` docstring.
5. **`diff_at_u64_floor_exact` states less than its docstring says.** The theorem (`DiffAt.lean:103-105`) proves `toInt64 ux = 1024*q + r` with `r < 1024` and ignores `_hux`. The "equals floor" and "mod" conclusions come from uniqueness of division, which is only argued in the docstring. This is acceptable, but a one-line explicit corollary would match the draft's "exact floor/remainder theorem" wording.
6. **Check the commit author identity before submitting.** `pr3/pr3_commit.txt:2-3` carries an author name and email, while `MANIFEST.txt` names the fork owner `ahrazzle`. Confirm that this is the attribution you want upstream.

## 4. Citation & Alignment Spot-Check Summary

**Counts**
- `#print axioms` lines in `VerifyAxioms.lean`: 119, split Basic 50 / SignGuard 8 / DiffAt 11 / RewardSupply 10 / TxCoinFork 32 / StackBound 8.
- Public theorem counts match this split. `Basic.lean` has 53 `theorem` declarations, of which 3 are `private`, leaving 50. The other five modules have 8, 11, 10, 32 and 8 theorems, all public.
- 69 + 50 = 119.
- Headline/helper splits stated in the README are internally consistent: 5+3, 8+3, 17+15, 5+3.
- `pr3.diff` adds 13 files, matching `MANIFEST.txt`.
- Config files match the claims: `lean-toolchain` is `v4.36.0`, `lake-manifest.json` has `packages: []`, `.gitignore` has `.lake/`, and `lakefile.toml` names two libraries.
- Stale-reference scan found no `9ea000c4`, no "declarations", and none of the old line ranges fixed in the r3→r4 diff.

**C citations against `upstream_ref/clang`**
- `block.c`: `diff_at` at 89-94 (signed `int64_t`), `diff_work` at 97-103, `block_reward` at 132-135, `KI`/`REWARD`/`HALVE` at 81-83.
- `tx.c:70`: `static u32 LEVEL`.
- `chain.c:450`: `l.work += diff_work(diff)`.
- `sign.c`: `hash_chain` at 46, `sign_key` at 62-69.
- `state.c:198-207`: `state_take`.
- `exec.c`:
  - 171-449 spans `exec_defn` through the end of `tx_apply`.
  - `Inst` at 193-226, `Send` at 230-277, and the depth-1 debit at 240-246.
  - `Call` push at 265-273, busy rejection at 274-275.
  - `exec_loop` at 316-348, with `depth == 1` at 335 and `Done` write-back at 340-341 (the cited 340-342 also takes in the closing brace).
  - `tx_apply` at 373-449.

**Bend citations against `upstream_ref/bend`**
- `block.bend`: `Diff.at.q` at 106-112 and `Diff.work` at 129-154.
- `word.bend:486-492`: `U128.add`.
- `chain.bend:1225`: `word.U128.add(Link.work(parent), block.Diff.work(d))`.
- `tx.bend:43-44`: `Net{start: U64, level: U64}`.
- `state.bend`: `Entry` at 10 and 38-41.
- `LAWS.bend`:
  - `sign_opens` at 58-62, `Reward.sum` at 213, `reward_sum` at 225-227.
  - Comment at 478-479, `Entry.coin` at 480, `Tree.coin` at 489.
  - `tx_coin` at 503-537.
  - The four matched laws are `sign_opens`/`sign_guard`, `diff_least` (232), `reward_sum` and `tx_coin`.

**`SPEC.md` and `PAPER.md`**
- `SPEC.md`:
  - Line 52 (block work) and line 69 (reach) are correct.
  - Line 75 gives `(start : U64, level : U64)`.
  - Lines 549-550 say a block more than 8 s ahead of the clock waits.
  - Lines 560-561 give the 1,342,176,743,129,088 total and "under 2^53".
  - Gap 2 is at 850-858, and the quoted "16 bytes a unit … 72 a byte" is at 854-857.
  - Gap 15 is at 913-914 and Gap 26 at 987-994 (2^31 - 2^27 bytes; 156 and 111 bytes of code per file byte, counted by hand).
  - Section numbers §2, §4, §5, §7–§9 and §13 are all right.
- `PAPER.md`: §1.4 (lines 117-121) and §5 (lines 483-485) say Lean proofs are not built. §3.8 (lines 449-454) gives 24 eras. The §5 stack bullet is at 486-487.

**Arithmetic**
- 16·2^28 + 72·2^22 = 4,596,957,184, which is below 2^33 = 8,589,934,592 with 3,992,977,408 of headroom.

**Scope boundaries**
- All of these are stated explicitly and not overclaimed:
  - the unmodeled `H(tops)` hash,
  - `u32 LEVEL` against `U64`,
  - `Nat` against mod 2^64,
  - the depth-1 `Account` assumption (the SHA3-preimage argument checks out, since the `Inst` address is `hash_with(c->self, salt)` at `exec.c:211`),
  - single-step `u128` addition without importing `DiffAt`,
  - the rates assumed in `StackBound`, with Gaps 2 and 26 left open,
  - the pinned `Init` internals.
