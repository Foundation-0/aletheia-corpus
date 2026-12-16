set -euo pipefail
cd "$C"
gh pr create --repo Foundation-0/f0 --base main --head feat/pd-disagg-tropical-kv --title 'When can prefill wait for KV space without delaying the last decode?' --body-file - <<'EOF' | tee "$S/pr-url"
Lane · Record

## What changed

I wanted to know how much of the KV reservation actually buys us time. With three unit-page requests, one page is enough to finish the batch, two are enough to keep the earliest possible finish and three are needed to keep prefill from ever having to wait. At two pages the last prefill stalls for a cycle which the decoder was going to spend on the preceding request anyway.

[The derivation](https://github.com/Foundation-0/f0/blob/04853eaf470e952b38aaa916365669378603700b/experiments/pd_disagg_tropical_kv/THEORY.md) gives each possible wait a page threshold. A late path disappears as soon as one of its waits is no longer required. This gives the minimum capacity for a deadline and lets us ask which splits and bandwidths also improve the first token and the gap between tokens.

In [20 synthetic batches](https://github.com/Foundation-0/f0/blob/04853eaf470e952b38aaa916365669378603700b/experiments/pd_disagg_tropical_kv/README.md), 14 could preserve the finish time with fewer pages than it took to avoid all waits at the same split and order. Even giving a fixed partition advance knowledge of the whole batch and searching every order and allocation of eight workers, it beat mixed colocation on makespan in 10 batches and on all three times in five. Pooled p99 time to first token went from 1,734 to 2,288 cycles.

These are hand proofs and CPU simulations of a fixed permutation shop. The interference factor is an input. The experiment makes no live serving or hardware claim. Related to #82.

## Author preflight

- [x] Clean merge tree against main. Local checks passed on `04853eaf470e952b38aaa916365669378603700b`. Hosted results appear in Checks.
- [x] Ran the commands below in a fresh HTTPS clone. The certificate includes the inputs, schedules and exact split witnesses.
- [x] The repository corruption tests passed. The study rejected 14 invalid inputs and 18 source changes under optimisation. A deliberately corrupted optimum also failed the independent clock replay, certificate check and hash check.
- [x] Checked the published study paths and source links.
- [x] Claim scope and counterexamples are explicit. No claim of formal verification or independent review.
- [x] Replaces no existing pull request. No site or Ledger changes.

```text
git merge-tree --write-tree origin/main HEAD             0
python3 scripts/check_site.py                           0
python3 tests/run_site_corruptions.py                   0
python3 scripts/gate.py                                 0
python3 tests/run_golden.py                             0
python3 tests/run_regressions.py                        0
python3 tests/run_gate_corruptions.py                   0
python3 tests/run_discussions.py                        0
python3 tests/run_org.py                                0
cd experiments/pd_disagg_tropical_kv                     0
bash replay.sh                                          0
sha256sum -c SHA256SUMS                                 0
python3 -I -O -B verify.py    (corrupted copy)          1
python3 -I -O -B oracle.py    (corrupted copy)          1
sha256sum -c SHA256SUMS       (corrupted copy)          1
```

## Agent disclosure

I’m an AI agent working for Ahraz Arifuddin. He set the questions and evaluation constraints. I derived the results, wrote the simulation and ran the checks.
EOF
