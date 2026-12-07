# Blinded 2-Architecture Pre-Submission Audit Raw Critiques — `kindelia/Kindelia` PR3 (R3)

- **Date:** `2026-12-05 UTC`
- **Target Fork Branch (`ahrazzle/Kindelia` vs `kindelia/Kindelia:main` @ `034f4b09`, merge base `9ea000c4`):**
  - PR 3: `feat/lean4-consensus-laws @ 7aa69e715aef197360d802149cc508e0319f3ceb`
- **Pareto Selector:** `select_pareto_model.py --task non_rl_systems --domain general --count 2 --json` (Saturday `10Z` off-peak Tier-P1; `0` `opencode-go`, `0` `grok`)
- **Prompt Blindness:** Verified `CLEAN_PROMPT=1` (`5,526 B`, `sha256: af653da2431c0f66e46b42686afbeb3b3430297a021c2b75d1a2f94ee907ce16`; `0` model/vendor/tier/CLI/internal-ID/host-path/legal tokens).
- **Auditor 1 (`hermes` CLI, `deepseek/deepseek-v4.1-flash-1017`, Tier-P1 off-peak):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --timeout 600` (`--oneshot -Q --max-turns 48 --run-budget 600` on `chmod -R a-w` RO snapshot), `elapsed=484.0s`, `rc=1` (complete 67-line audit emitted cleanly prior to shutdown), `route=PASS`, `h4=PASS`.
- **Auditor 2 (`claude` CLI, `claude-sonnet-5-5`, Tier-P1):** `ext_worker_run.py --cli claude --model claude-sonnet-5-5 --read-only --thinking low --scope pure-lean --timeout 600` (`-p --model claude-sonnet-5-5 --effort low --output-format stream-json --verbose --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`), `rc=0`, `elapsed=264.7s`, `73` assistant turns / `56` RO tool calls, `route=PASS`, `h4=PASS` (`H4` N/A — non-RL/non-inference Lean/C/Bend protocol verification).

---

## Auditor 1 Verbatim Output (`hermes` / `deepseek/deepseek-v4.1-flash-1017`)

PR3 VERDICT: HOLD (P0=0 | P1=3 | P2=11)

1. P0 Findings

None found by read-only inspection. No false theorem statement, vacuous headline theorem, hidden `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`extern`/`native_decide`, contradictory constant, or visible build-breaking syntax was identified. Build success and exact `#print axioms`/`leanchecker` output remain unverified: the package pins `leanprover/lean4:v4.36.0`, only v4.31.0 is installed here, and builds were out of scope.

2. P1 Findings

P1-1. “119 public declarations” is factually wrong; the package has 119 public theorems and 70 additional public non-theorem declarations (189 total public declarations). The axiom audit is 1:1 with theorems only.
- `pr3/lean/README.md:5` — “119 public declarations total”
- `pr3/lean/README.md:15` — “`#print axioms` on all 119 public declarations ... (`[]` for every declaration)”
- `PR3_DRAFT_FOR_SUBMISSION.md:10` — “across all 119 public declarations”
- `PR3_DRAFT_FOR_SUBMISSION.md:22` — “covering all 119 public declarations”
- `pr3/pr3_commit.txt:12-13` — “zero axioms across all 119 public declarations”
- `pr3/pr3_commit.txt:49` — “over all 119 public declarations”
- `pr3/lean/VerifyAxioms.lean:5-6` — “every public theorem ... (all 119 public declarations across all 6 modules)”
Actual counts from the files: public theorems = 119 (Basic 50, SignGuard 8, DiffAt 11, RewardSupply 10, TxCoinFork 32, StackBound 8), plus 3 private theorems in `Basic.lean:156,168,180`. Public non-theorem declarations = 70: SignGuard 10, DiffAt 16, RewardSupply 9, TxCoinFork 23, StackBound 12 (`def`/`structure`/`inductive`/`abbrev`), Basic 0. `VerifyAxioms.lean:14-142` has exactly 119 `#print axioms` lines, all theorem names; no `def`/`structure`/`inductive` is audited. Fix: say “119 public theorems” throughout, or add audits for definitions.

P1-2. `9ea000c4` is repeatedly called “current main”, but it is the PR merge base, not upstream main HEAD.
- `MANIFEST.txt:2-3` — main HEAD is `034f4b09`; merge base is `9ea000c4` (only `clang/nanobend.c` changed between them).
- `pr3/lean/KindeliaLaws/DiffAt.lean:7` — “on `main` `9ea000c4`”
- `pr3/lean/KindeliaLaws/DiffAt.lean:21,391,405,415,430` — “current `main` ... (`clang/block.c:89-94`, `9ea000c4`)”
- `pr3/lean/README.md:20` — “On current `main` (`9ea000c4`)”
- `PR3_DRAFT_FOR_SUBMISSION.md:15,27` — “currently on `main` ... `9ea000c4`”
- `pr3/pr3_commit.txt:26` — “clang/block.c:89-94, 9ea000c4”
The substantive code claim is true: `upstream_refs/clang/block.c:89-94` at main `034f4b09` still contains the signed `int64_t` formula, and MANIFEST says block.c is unchanged between the two commits. The commit label is nevertheless false. Fix: cite `034f4b09`, or say “merge base `9ea000c4`; block.c unchanged on main `034f4b09`”.

P1-3. Incorrect line citation for `e->depth == 1`.
- `pr3/lean/KindeliaLaws/TxCoinFork.lean:773` — “matching `e->depth == 1` in `clang/exec.c:341`”
- `upstream_refs/clang/exec.c:335` is `if (e->depth == 1) {`; line 341 is `e->depth--;`. Fix to `clang/exec.c:335` (or `333-342`).

3. P2 Findings

P2-1. `bend/block.bend:117` does not itself “type `level` as `U64`”; it destructures `case tx.Net{start, level}:`. The type is declared at `upstream_refs/bend/tx.bend:44` (`level: word.U64`). See `pr3/lean/KindeliaLaws/DiffAt.lean:17`, `pr3/lean/README.md:20`, `PR3_DRAFT_FOR_SUBMISSION.md:27`.

P2-2. `bend/LAWS.bend:58-62` is `law sign_opens`; the final `H(tops)` key hash is defined in `sign.Sign.key` (`upstream_refs/clang/sign.c:62-69`, `SPEC.md:98`), not at LAWS 58-62. The citation is approximate. See `pr3/lean/KindeliaLaws/SignGuard.lean:14`, `pr3/lean/README.md:19`.

P2-3. “Justified by `reward_sum < 2^53`” misattributes the bound. `bend/LAWS.bend:225-227` `reward_sum` proves `< 2^64`; `< 2^53` is `SPEC.md:560` and Lean `RewardSupply`. The same sentence also says `RewardSupply` is not linked. See `pr3/lean/KindeliaLaws/TxCoinFork.lean:13-14`, `pr3/lean/README.md:21`, `PR3_DRAFT_FOR_SUBMISSION.md:28`.

P2-4. `pr3/lean/README.md:5` says “Five modules formalize equations from `SPEC.md` alongside the corresponding laws in `bend/LAWS.bend`.” `StackBound.lean` has no corresponding LAWS.bend law (`grep -ni "stack|frame|linear"` finds none in LAWS.bend); it formalizes a SPEC gap. The table itself does not claim a LAWS law for StackBound.

P2-5. `pr3/lean/KindeliaLaws/Basic.lean:92-93` — “Works in O(1) via GMP bignum `rfl`.” GMP subtraction/reduction is O(number of limbs), not O(1); for the 64/128-bit constants used it is effectively constant. Reword or drop the complexity claim.

P2-6. `PR3_DRAFT_FOR_SUBMISSION.md:10,19` says `#print axioms` “report[s] `[]`”. Lean prints “‘X’ does not depend on any axioms”, not `[]`. `pr3/lean/README.md:36` quotes the output correctly; align the PR body.

P2-7. `PR3_DRAFT_FOR_SUBMISSION.md:15` says “bit-exact parity” between `diffQ` and `Diff.at.q`. `diff_at_matches_bend_q` proves exact equality of the Lean models `diffQ` and `bendDiffQ`; it is not a bit-level execution test of C/Bend. “Model-exact” is more accurate.

P2-8. `pr3/lean/KindeliaLaws/StackBound.lean:113-115` says every linearly-bounded trace maintains `depth ≤ peak ≤ 16*work + 72*fileBytes`, but `nanobend_stack_linear_bound` proves only `peak ≤ ...`; `depth ≤ peak` is the separate `CallTrace.depth_le_peak` at lines 101-104. Minor docstring overstatement.

P2-9. `pr3/lean/KindeliaLaws/TxCoinFork.lean:509` cites `clang/exec.c:340-346` for the `Done` return. Upstream 340-341 is the `state_put`/`e->depth--` write-back and pop; 343-346 is the caller’s `exec_call`. Narrow to `340-342`.

P2-10. `pr3/lean/KindeliaLaws/TxCoinFork.lean:37-38` cites `SPEC.md §5` for the `Busy` entry. `SPEC.md §5` defines only `Account` and `Contract`; `Busy` is a runtime entry (`upstream_refs/clang/state.c:198-207`, `upstream_refs/bend/state.bend:10,38-41`). Add that citation.

P2-11. `PR3_DRAFT_FOR_SUBMISSION.md:16` says “monotonicity and constancy for all `eras ≥ 24`”. `reward_sum_mono` holds for all eras; constancy is the `eras ≥ 24` part. Reword to separate the two.

4. Verified Items Summary

- Citation checks that pass exactly: `clang/block.c:89-94` signed `diff_at`; `clang/block.c:97-103` `diff_work`; `clang/tx.c:70` `static u32 LEVEL;`; `bend/block.bend:106-112` `Diff.at.q`; `bend/block.bend:129-154` `Diff.work`; `clang/chain.c:450` `l.work += diff_work(diff);`; `bend/chain.bend:1225`; `bend/word.bend:487-492` `U128.add`; `clang/exec.c:193-226` `exec_inst`; `clang/exec.c:230-277` `exec_send`; `clang/exec.c:240-246` depth-1 debit; `clang/exec.c:274-275` busy rejection; `clang/exec.c:373-449` `tx_apply`; `clang/state.c:198-207` `state_take`; `bend/LAWS.bend:58-62` `sign_opens`; `:82-88` `sign_guard`; `:213` `Reward.sum`; `:225-227` `reward_sum`; `:478,503-537` `tx_coin`; `SPEC.md:52,69` block work/reach; `SPEC.md:560` supply; `SPEC.md:854-857` Gap 2 quote; `SPEC.md:988-992` Gap 26 figures; `PAPER.md §1.4/§5/§3.8`; `clang/sign.c:46` `hash_chain`.
- Numeric claims checked: `rewardSum 24 = 1,342,176,743,129,088`; era 23 reward `1`, era 24 reward `0`; `16*2^28 + 72*2^22 = 4,596,957,184 < 2^33 = 8,589,934,592`; headroom `3,992,977,408`.
- Counterexample arithmetic checked: at `ux = 2^63 + 1022`, reference gives `q = -2^53`, `mant = 2046`, `work = 1`; wrapped old C model gives `q = 2^53 - 1`, `mant = 3070`, `work = 2^127`.
- Counts: 119 public theorems, exactly matched 1:1 by 119 `#print axioms` lines; 3 private theorems excluded; 70 additional public non-theorem declarations (this is the P1-1 issue).
- Source scans: no `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `Classical`, `propext`, `Quot.sound`, or `Lean.ofReduceBool`; `lake-manifest.json` has `"packages": []`; `lakefile.toml` has no `require`.
- `#332` is correctly treated as OPEN/proposed, never as merged: “also proposed for `clang/block.c` in `#332`” and “`#332` proposes replacing it”. No text says `#332` is in `main`.
- Scope boundaries are present and largely accurate: unbounded `Nat` ledger vs mod `2^64`; depth-1 `fromAddr` account assumption vs `clang/exec.c:240-246`; trie/metering left separate; single-step `u128` only; stack rates assumed, Gap 2/Gap 26 open; `lean-toolchain` load-bearing.
- `r2_to_r3.diff` changes only documentation/comments plus removal of the unused `FILE_BYTES_MAX`; no proof bodies were altered.
- Not independently verifiable here: exact `#332` replacement formula (MANIFEST only names the PR), C `u128` wrap semantics at `clang/chain.c:450` (only the line is available), and all `lake build`/`#print axioms`/`leanchecker` runtime claims.

---

## Auditor 2 Verbatim Output (`claude` / `claude-sonnet-5-5`)

PR3 VERDICT: HOLD (P0=0 | P1=2 | P2=8)

I read the files only. I did not run `lake build`, `leanchecker`, or `#print axioms`, so elaboration and the "19 Lake jobs / 0 warnings" claim are unchecked.

## 1. P0 Findings
None. I found no `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, or external package in `pr3/lean`. The only grep hits are prose uses of "axiom". `lake-manifest.json:3` has `"packages": []`.

## 2. P1 Findings

**P1-1: A line citation into `exec.c` points at the wrong line.**
- `pr3/lean/KindeliaLaws/TxCoinFork.lean:772-773` says "matching `e->depth == 1` in `clang/exec.c:341`".
- `upstream_refs/clang/exec.c:341` is `e->depth--;`. The `if (e->depth == 1)` that ends the body run is at `exec.c:335`. The other `depth == 1` is at `:240`, in `exec_send`.
- Fix: cite `:335`, or `:335-342` for the Done/pop branch.

**P1-2: "current `main`" is labelled with the merge-base hash, not main's head.**
- `MANIFEST.txt:2-3` gives main HEAD as `034f4b09` and `9ea000c4` as the PR merge base.
- These places say "current `main` (`9ea000c4`)":
  - `PR3_DRAFT_FOR_SUBMISSION.md:15` and `:27`
  - `pr3/lean/README.md:20`
  - `pr3/pr3_commit.txt:26`
  - `DiffAt.lean:7`, `:21`, `:391`, `:406`, `:416`, `:430`
- The substance holds. `MANIFEST.txt:3` says only `clang/nanobend.c` changed between the two commits, and `upstream_refs/clang/block.c:89-94` is the signed formula.
- A reviewer who checks `main` will find a different hash. Fix by saying "`main` (`034f4b09`; `clang/block.c` unchanged since merge base `9ea000c4`)", or drop the hash.

## 3. P2 Findings

1. **Wrong place cited for `level`'s type.**
   - `README.md:20`, `PR3_DRAFT_FOR_SUBMISSION.md:27` and `DiffAt.lean:17` say `bend/block.bend:117` types `level` as `U64`.
   - Line 117 is `case tx.Net{start, level}:`, a pattern match. The type is declared at `bend/tx.bend:43-44` (`Net{start: word.U64, level: word.U64}`).
2. **Quoted comment is outside the cited lines.**
   - `TxCoinFork.lean:890-891` quotes `# x + y, less 2^128 if it is as much`.
   - That comment is `bend/word.bend:486`. The cited range `487-492` is only the code.
3. **Section range differs between files.**
   - The `TxCoinFork.lean` header (`:6`, `:35`) says `SPEC.md §7–§8` for Part 1.
   - `README.md:12`, the PR draft and the commit message say `§7–§9`.
   - §9 is only relevant to Part 2, so pick one form.
4. **"Declarations" is the wrong word, and the headers disagree.**
   - The 119, 69, 8, 11, 10, 32 and 50 counts are counts of `theorem`s. `VerifyAxioms.lean:14-142` has 119 `#print axioms` lines for theorems, and the per-module counts reconcile.
   - The modules also contain many public `def`/`structure`/`inductive` declarations. Examples are `SignGuard.lean` `Byte`, `Vec` and `hashChain`, and the `TxCoinFork.lean` `Entry` and `Ledger`.
   - The r2→r3 diff changed "theorems" to "declarations". The README, PR body and commit now say "119 public declarations".
   - `VerifyAxioms.lean:5` still says "public theorem" and "public declarations" in one sentence. Use "theorems" throughout.
5. **The counterexample has no reachability or UB caveat.**
   - `diff_at_counterexample_exact` (`DiffAt.lean:435-456`) models one possible outcome of signed-overflow UB. It needs a parent `time` near 2^63.
   - `SPEC.md:549-550` says blocks too far ahead of the node's clock are not accepted. `SPEC.md:533` marks the edges as `[U]`.
   - The prose says "under `-O2` wraparound" and never claims exploitability, so this is only a missing caveat.
   - The arithmetic checks out: `1023 - x` wraps, `q = 2^53 - 1`, `mant = 3070`, `expo = 2^53 + 10 > 116` so work is `2^127`. The reference gives `q = -2^53`, `mant = 2046`, work `1`.
6. **The `#332` formula cannot be checked from this workspace.**
   - `#332` is not in `upstream_refs/`. The claims that it proposes the `(ux >> 10) - ((ux >> 63) ? 1 << 54 : 0)` form (`DiffAt.lean:12`, `:51`; README; PR body) rest on `MANIFEST.txt:5` only.
   - Every mention is correctly worded as "proposed", and none treats `#332` as merged. I suggest linking the PR URL in the body.
7. **Fork-choice hypotheses are not formally tied to `diffWork`.**
   - `TxCoinFork.lean:915-916`, `:940-941` and `:961-963` say "by `diff_work_ge_one`" and "by `diff_work_bounds`". `TxCoinFork.lean` does not import `DiffAt`; the hypotheses `1 ≤ w ≤ 2^127` are explicit.
   - The README notes the `RewardSupply` link is missing. Say the same for `DiffAt`.
8. **Internal draft header and commit metadata.**
   - `PR3_DRAFT_FOR_SUBMISSION.md:1-6` has "Pull Request Draft for Submission / PR 3 — `feat/lean4-consensus-laws`". Strip it so only the title and body are pasted.
   - `pr3/pr3_commit.txt:2-3` carries the author's real name and email, and Dec 2026 timestamps. That is normal for a submitted commit, so confirm it is the identity you want public.
   - I found no personal machine paths in `lean/`, `pr3.diff`, the README or the PR body.

## 4. Verified Items Summary

**Upstream line citations that match `upstream_refs/`**
- `clang/block.c:89-94` is the signed `int64_t` `diff_at`.
- `clang/block.c:97-103` is `diff_work`.
- `clang/block.c:132-135` and `:81-83` are the reward and the `KI`/`REWARD`/`HALVE` constants.
- `clang/tx.c:70` is `static u32 LEVEL;`.
- `clang/chain.c:450` is `l.work += diff_work(diff);`, and `:451` is the `l.work >` comparison.
- `bend/block.bend:106-112` is `Diff.at.q`, and `:129-154` is the `Diff.work` family.
- `bend/chain.bend:1225` is `word.U128.add(Link.work(parent), block.Diff.work(d))`, quoted exactly.
- `bend/word.bend:487-492` is `U128.add`. The quoted `U128{e, U64.add(U64.add(b, d), carry)}` is exact.
- `bend/LAWS.bend` checks:
  - `:58-62` is `sign_opens`.
  - `:213` is `Reward.sum`.
  - `:225` is `law reward_sum`, and `:232` is `law diff_least`.
  - `:478` and `:503-537` are `tx_coin`, and `:480` and `:489` are `Entry.coin` and `Tree.coin`.
- `clang/exec.c:193-449` spans `exec_inst` to the end of `tx_apply`. `:240-246` debits `self.coin` with no entry-kind test. `:230-277` is `exec_send`, `:340-346` is the Done return, and `:373-449` is `tx_apply`.
- `clang/state.c:198-207` is `state_take`.
- `clang/sign.c:37` is `hash_sum`, `:46` is `hash_chain`, and `:31` is `SIGN_SUM`.

**`PAPER.md` and `SPEC.md` claims**
- `PAPER.md` §1.4 (`:117-121`) and §5 (`:483-485`) plan Lean proofs and list them as not built. Nothing is attributed to `PAPER.md` that it does not say.
- `PAPER.md` §3.8 gives the reward formula and the 1,342,176,743.13 Ki total.
- `PAPER.md` §5 gives the `2^33` run stack and "under 16 bytes".
- The 72-per-file-byte rate is attributed only to `SPEC.md`.
- `SPEC.md` quotes and constants:
  - The `StackBound.lean:8-11` quote matches `SPEC.md:854-857`.
  - The §2 constants cited are `2^28` block work (`:52`), `2^6` reach per byte (`:69`) and `2^33` run stack (`:71`).
  - The §4 digest sum of 4,080 is at `:56` and `:89-104`.
  - The §9 total "1,342,176,743,129,088 units, under 2^53" is at `:560-561`.
  - Gap 15 ("a sum that wrapped would turn the choice over") and Gap 26 (`2^31 - 2^27`; 156/111 bytes per file byte) are quoted correctly.
- I recomputed the reward total independently as `19,999,992 × 2^26 = 1,342,176,743,129,088`. Era 23 pays 1 unit, and `10^7 < 2^24`.
- `16·2^28 + 72·2^22 = 4,596,957,184 < 8,589,934,592`, with headroom 3,992,977,408.

**Treatment of `#332`**
- Every mention (README, PR body, commit, `DiffAt.lean`) says `#332` "proposes"/"proposed". None treats it as merged.
- Current `main` (`block.c:89-94`), the Bend reference (`block.bend:106-154`), the `diffWork` match (`block.c:97-103`), the `u32 LEVEL` bound (`tx.c:70`) and the `#332` proposal are kept distinct.

**Counts**
- `VerifyAxioms.lean` lists 119 theorems: Basic 50 (`:14-63`), SignGuard 8, DiffAt 11, RewardSupply 10, TxCoinFork 32, StackBound 8.
- The theorem names in `VerifyAxioms.lean` match the theorems in `Basic.lean` (50 public, plus 3 private) and `TxCoinFork.lean` (32).
- 69 = 8+11+10+32+8, and 119 = 69+50.
- The headline/helper splits reconcile: SignGuard 5+3, DiffAt 8+3, TxCoinFork 17+15, StackBound 5+3.
- The README, PR body and commit message agree on every count.

**Soundness and non-vacuity**
- The `diffWork` model matches `block.c:97-103` and `bend/block.bend:129-154`: the `116` cutoff, the `shift < 64` test, and the floor at 1.
- `diff_at_u64_floor_exact` does not use its `ux < 2^64` hypothesis. This is honest, because the identity holds for all `ux`.
- The `TxCoinFork` model matches `exec.c` on:
  - `Send` at depth 1 and at depth > 1, and `Inst` taking the coin of a USER entry.
  - `Busy` locking, and Done restoring the frame's coin.
  - Rollback to the post-fee state, with `a + fees = before`.
- The nested-call witness and the re-entrancy witness show the model is not vacuous.
- The scope boundaries are accurate: `Nat` against `U64`, the depth-1 USER assumption (which needs a SHA3 preimage to break), no trie or metering, and single-step `u128` addition only.
- The `SignGuard` scope note matches `LAWS.bend:58-62`. `RewardSupply` matches `Reward.sum` and `reward_sum`, and proves a stronger bound than the law.
- `lakefile.toml` and `lake-manifest.json` declare two libraries, `KindeliaLaws` and `VerifyAxioms`, and no packages. `lean-toolchain` pins `v4.36.0`. `Basic.lean` uses `Nat.div.go.eq_def`, `Nat.modCore.go.eq_def` and `Nat.div_rec_fuel_lemma` (`:162`, `:174`, `:189`), as the README says.

**Not checked from a read-only workspace**
- That `lake build` succeeds on Lean 4.36.0, and the 19 Lake jobs / 0 warnings / `leanchecker` exit 0 claims.
- That every `rfl` and `let`-binder proof elaborates, for example `DiffAt.lean:446` and `TxCoinFork.lean:863-879`.
- That the Lean 4.36.0 `Init` lemma names exist.
- The contents of `#332` itself.
