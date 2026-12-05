# Assignment: Build & Verify All 3 Upstream PR Branches for `kindelia/Kindelia` (Pre-Audit Stage)

## PI Directive (`SOP-23` — All 3 PRs Greenlit Post Blinded PASS)
- **DO NOT file any license issue or ask about LICENSE** (author is experienced and intentional).
- **HARD CONTAINMENT GUARDRAIL:** NEVER copy any `kindelia/Kindelia` source files into `$HOME/Projects/expedition/` or any of our repos (`Moissanite-Labs`, `Foundation-0`, `aletheia-corpus`). Do ALL cloning, building, and testing strictly inside `$HOME/.cache/aletheia-snaps/kindelia_pr_work/`! (Only write your concise receipt markdown to `$HOME/Projects/expedition/scratch/KINDELIA_PR_BUILD_RECEIPT.md` with zero copied upstream source blocks.)
- **DO NOT open upstream PRs on `kindelia/Kindelia` yet** in this worker — push the 3 verified branches to our fork `ahrazzle/Kindelia` so our blinded 2-arch `SOP-23` auditor clears `0 P0 | 0 P1` first, then we open all 3 PRs immediately.

## Inputs
- Read `$HOME/Projects/expedition/scratch/PORTAL_KINDELIA_PR_BLUEPRINT.md` (`sha256: ccbdebc3c083...`) for exact file:line citations and mathematical proofs for all 3 PRs.

## Required Execution Steps
1. **Fork & Isolated Clone:**
   - Ensure `ahrazzle/Kindelia` fork exists (`gh repo fork kindelia/Kindelia --clone=false` if needed) and clone cleanly into `$HOME/.cache/aletheia-snaps/kindelia_pr_work/` (verify `upstream/main` matches latest `kindelia/Kindelia` `main`, check open PRs/commits again so zero duplicates exist!).
   - Inspect repo build system (`Makefile`/build scripts, C compiler flags, test harness, Bend compiler if present) and coding style so our patches look 100% native to `kindelia/Kindelia`.
2. **Branch 1 (`fix/diff-at-overflow-and-type-root-oob`) — PR `#1` (CRITICAL UB / C-vs-Bend Consensus Split):**
   - Inspect `clang/block.c:89-94` (`diff_at`) and `clang/nanobend.c:1355-1358` (`type_root`) in full surrounding context.
   - Verify BOTH bugs directly on `upstream/main` FIRST with minimal standalone C reproducer tests (`ASan+UBSan -fno-sanitize-recover=all` MUST fail on `main` — proving non-vacuous bug reproduction!).
   - Apply the minimal, idiomatic fixes (`uint64_t` unsigned shift `ux >> 10` matching Bend `0/16384` error across edge values including `INT64_MIN .. INT64_MIN+1023`, and bounds check `t < L.types_from` in `type_root`).
   - Verify fixed code compiles cleanly (`-Wall -Wextra`, `ASan+UBSan stderr == ""`), passes existing repo tests + new regression test, and matches Bend semantics exhaustively across boundary values.
3. **Branch 2 (`fix/net-recv-part-spoof-kind`) — PR `#2` (HIGH P2P Spoofing in C + Bend):**
   - Inspect `clang/net.c:285-312` and `bend/net.bend:624-746` (`net_recv` / `Part.take`) in full surrounding context (and check all callers!).
   - Verify the 3-packet spoofed-kind delivery bug on `upstream/main` FIRST with a minimal reproducer test (MUST demonstrate spoofed delivery on `main`!).
   - Apply minimal, idiomatic parity fixes in BOTH `clang/net.c` and `bend/net.bend` (validate packet `count` & `kind` before mutating `have`/`data`, properly reset/track `part->last`, preserve valid multi-packet reassembly).
   - Verify fixed code passes C `ASan+UBSan` regression tests (both legitimate reassembly AND 3-packet spoof rejection + mismatched-count/stale-`last` R5 controls) + Bend syntax/typecheck if Bend toolchain is installed (or exact state-machine parity test if Bend2 binary isn't installed — report honestly!).
4. **Branch 3 (`feat/lean4-consensus-laws`) — PR `#3` (HIGH Clean-Room Pure-`Init` Lean `4.36.0` Consensus Laws):**
   - Inspect `PAPER.md:117-120,483-485` and exact consensus definitions in `kindelia/Kindelia` (`sign_guard`, `diff_at`, `reward_sum < 2^53`, `tx_coin`, saturating `u128`, Gap-2 stack invariants).
   - Author a **100% clean-room Pure-`Init` Lean `4.36.0`** formal verification package (e.g. `formal/lean/` or matching repo conventions, zero Mathlib deps, `lean-toolchain` pinned to `leanprover/lean4:v4.36.0`, `lakefile.toml`).
   - Verify LIVE with `lake build`, `#print axioms` (EVERY theorem strictly `[]` — zero `propext`/`Classical.choice`/`Quot.sound`/`sorryAx`/`Lean.ofReduceBool`!), AND `leanchecker --fresh` (`RC=0`!).
   - Ensure the Lean specs accurately model the ACTUAL `kindelia/Kindelia` consensus equations (verify zero spec drift against `PAPER.md` & C/Bend formulas!).
5. **Hygiene, Push to Fork & Handoff:**
   - Across ALL 3 branches: verify **ZERO** internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `P447`, `Aletheia`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** secrets, **ZERO** build binaries/ELFs/pycache committed.
   - Draft clean, concise, maintainer-friendly upstream PR title + body markdown for each of the 3 PRs in `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (technical, humble, exact repro commands, zero hype, zero mention of license).
   - Push all 3 branches cleanly to `origin` (`ahrazzle/Kindelia`, standalone `git -C ... push` commands!).
   - Write full verification receipt (branch names, commit SHAs on `ahrazzle/Kindelia`, `ASan+UBSan`, `leanchecker --fresh`, `R5` before/after repro proofs, `audit-check PASS`) to `$HOME/Projects/expedition/scratch/KINDELIA_PR_BUILD_RECEIPT.md` (with `sha256sum`).
   - Keep `$HOME/.cache/aletheia-snaps/kindelia_pr_work/` clean (no build artifacts) OR let `council-kindelia-prs` fetch straight from `ahrazzle/Kindelia` + delete local clone after audit!
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, 3 fork branch names + commit SHAs, repro/ASan/Lean verdicts, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
