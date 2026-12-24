You are a frontier research scout operating in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi275_crocswap_kappa`.

MISSION:
Excavate the current public frontier of `CrocSwap/integer-mult-bounds` (`Apache-2.0`, forked by `1337isnot1337`) and `ahrazzle`'s prior contributions (`#5349`, `#5350`, `#5385`, `#7540`, `#7543`, open `#5386`) so we can launch a genuinely high-impact **N2 scalar integer multiplication (`kappa`) breakthrough strike**!

STEPS:
1. Query `gh api repos/CrocSwap/integer-mult-bounds` and recent commits on default branch (`gh api repos/CrocSwap/integer-mult-bounds/commits?per_page=20`).
2. Check current open PRs (`gh pr list --repo CrocSwap/integer-mult-bounds --state open --limit 30 --json number,title,author,updatedAt,url`) and open issues (`gh issue list --repo CrocSwap/integer-mult-bounds --state open --limit 25 --json number,title,author,labels,url`), PLUS inspect `ahrazzle`'s open PR `#5386` and most recent merged PR `#7543` (`gh pr view 5386 --repo CrocSwap/integer-mult-bounds`, `gh pr view 7543 --repo CrocSwap/integer-mult-bounds`).
3. Inspect the repo's `README.md` (current record `kappa` bound, current champion word/construction, exact verifier command, `CONTRIBUTING.md`) AND check `1337isnot1337/integer-mult-bounds` recent branches/commits (`gh api repos/1337isnot1337/integer-mult-bounds/commits?per_page=10`) to see what `1337isnot1337` is currently pushing!
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi275_crocswap_kappa/CROCSWAP_KAPPA_FRONTIER.md` (<= 50 lines, ZERO em/en dashes) with:
   - Exact current champion `kappa` bound & champion word/construction (with exact commit/PR citation).
   - Status of `ahrazzle`'s open PR `#5386` (is it stale, ready to rebase, or blocked by a review comment?).
   - Exact open bottlenecks / active frontier problems in `CrocSwap/integer-mult-bounds` where exact algebraic/combinatorial/SAT/ADD-chain/Lean 4 work can push the record lower (`N2` beat on `kappa` or ADD count) or resolve an active open issue/audit!
   - Recommended concrete Stage-1 experiment + exact kill-gate for our next strike (`LPI-275A`).

Return a concise <=10 line summary.
