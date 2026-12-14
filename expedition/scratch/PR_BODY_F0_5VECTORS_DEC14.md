Lane: record

## What changed

This pull request cryptographically seals a five-vector asymmetric compute research programme—plus a reserve-gated, non-biological frontier wild-card queue (Vectors 6–8)—under [`programs/asymmetric-compute-moonshots/`](programs/asymmetric-compute-moonshots/README.md) before any cloud dollar is spent. Because `$600.73` (`60,073` exact integer cents) of heterogeneous, time-bounded compute is structurally dominated on undifferentiated training scale, every active vector is organised around exact, independently recheckable verdicts (zero-float rational certificates, finite Lean `4.36.0` reflection, exact `binary64` disagreement witnesses replayed on stateless sub-second microVMs, and measured Blackwell `sm_100`/`sm_120` hardware ground truth). **Vector 1** (structural biology and protein allosteric mechanics) is documented in full mathematical depth for its shared Kron Schur-complement and Faddeev–LeVerrier operator structure, and hard-locked **`SHELVED / DEFERRED` at `$0.00`** (`allow_cloud_execution = false`) because cloud model providers discourage biological workloads; the same zero-cloud-bio boundary holds out bio-adjacent wild-card candidates. **Vectors 2–5** (`qLDPC` & $\mathbb{Q}[i]$ coupler certifiers, frontier-math counterexample/kissing/bilinear certification, the "Silent Binary64 Cliff" Atlas, and sleep-phase continual learning + Blackwell roofline parity) are **`ACTIVE — PRIORITY 1`**, gated behind Hour-12 matched nulls (`<= $20.00` universal null cap plus time-critical scarce silicon first), Hour-48 kill gates, and a `20.57%` (`$123.55`) reserve pool.

Reviewers should inspect:
- [`programs/asymmetric-compute-moonshots/PREREGISTRATION.md`](programs/asymmetric-compute-moonshots/PREREGISTRATION.md) — Full mathematical specification, bare operators, baselines, matched nulls, kill gates, exact-cent compute allocation matrix, spending exclusions, and reserve-gated Vectors 6–8.
- [`programs/asymmetric-compute-moonshots/preregistration_manifest.json`](programs/asymmetric-compute-moonshots/preregistration_manifest.json) — Machine-readable exact-cent schema locking Vector 1 at `0` cents and every active kill gate.
- [`programs/asymmetric-compute-moonshots/verify_preregistration.py`](programs/asymmetric-compute-moonshots/verify_preregistration.py) & [`test_preregistration_mutations.py`](programs/asymmetric-compute-moonshots/test_preregistration_mutations.py) — Zero-dependency, zero-float, zero-bare-`assert` validator and 14-case negative-control mutation suite verified with `3x -I` byte-identical parity.
- [`programs/asymmetric-compute-moonshots/SHA256SUMS`](programs/asymmetric-compute-moonshots/SHA256SUMS) & [`.github/workflows/asymmetric-compute-moonshots-prereg.yml`](.github/workflows/asymmetric-compute-moonshots-prereg.yml) — Pre-execution cryptographic digest and path-filtered offline CI workflow.

## Author preflight

- [x] `git merge-tree --write-tree origin/main HEAD` is clean (`c25da31449dc53f8fc36b4866b63059abf9f3aa6`), and all local checks are green on head `7f5d4e1109f830c64e9dee2ed8adb4beedb30366`.
- [x] Every command behind a number in this pull request ran from a fresh clone (`git clone --branch feat/asymmetric-compute-moonshots-prereg`). Commands and exit codes are below.
- [x] Each check fails when it should: 14 adversarial mutations tested via `test_preregistration_mutations.py` under `-I -B`, `-I -O -B`, and `-I -B -W error`, plus a direct broken-input CLI check (`V1 status` flipped to `ACTIVE`) under `python3 -I -O -B` returning exit code `1`.
- [x] Every relative link and path added here resolves; zero existing files modified (add-only under `programs/asymmetric-compute-moonshots/` and `.github/workflows/asymmetric-compute-moonshots-prereg.yml`).
- [x] Claim words follow `org/claims/GLOSSARY-PROPOSED.md`: pre-execution hypotheses are marked `CLAIMED` (and `OPEN` for shelved Vector 1 / reserve-gated Vectors 6–8); only mechanical manifest, exact-cent budget conservation, mutation rejection, and `SHA256SUMS` checks are `VERIFIED`.
- [x] Pull requests this one replaces: none (add-only, zero overlap with open PRs).

Commands and exit codes (fresh clone):

```text
$ git merge-tree --write-tree origin/main HEAD
c25da31449dc53f8fc36b4866b63059abf9f3aa6   # exit 0

$ (cd programs/asymmetric-compute-moonshots && sha256sum -c SHA256SUMS)
PREREGISTRATION.md: OK
README.md: OK
preregistration_manifest.json: OK
test_preregistration_mutations.py: OK
verify_preregistration.py: OK              # exit 0

$ PYTHONDONTWRITEBYTECODE=1 python3 -I -B programs/asymmetric-compute-moonshots/verify_preregistration.py --check-sums
$ PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B programs/asymmetric-compute-moonshots/verify_preregistration.py --check-sums
$ PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error programs/asymmetric-compute-moonshots/verify_preregistration.py --check-sums
# all three exit 0, 0 B stderr, byte-identical JSON receipt (status=PASS, total_budget_cents=60073, v1_shelved_zero_cents=true, reserve_ratio_exact=12355/60073)

$ PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B programs/asymmetric-compute-moonshots/test_preregistration_mutations.py
# exit 0, 0 B stderr, 14/14 mutations rejected, byte-identical across -I -B / -I -O -B / -I -B -W error

$ PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/check_site.py        # exit 0 (site gate: all checks pass)
$ PYTHONDONTWRITEBYTECODE=1 python3 -I -B tests/run_site_corruptions.py # exit 0
$ PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/gate.py              # exit 0 (PASS 1-4)
$ PYTHONDONTWRITEBYTECODE=1 python3 -I -B tests/run_golden.py          # exit 0
$ PYTHONDONTWRITEBYTECODE=1 python3 -I -B tests/run_regressions.py     # exit 0
$ PYTHONDONTWRITEBYTECODE=1 python3 -I -B tests/run_gate_corruptions.py # exit 0
$ PYTHONDONTWRITEBYTECODE=1 python3 -I -B tests/run_discussions.py     # exit 0
$ PYTHONDONTWRITEBYTECODE=1 python3 -I -B tests/run_org.py             # exit 0

# Deliberate broken-input check under python3 -I -O -B (mutating V1 status -> ACTIVE):
$ PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B programs/asymmetric-compute-moonshots/verify_preregistration.py --dir <mutated_copy>
FAIL: v1_policy_violation: V1 status must be 'SHELVED'   # exit 1
```

## Agent disclosure

Drafted and verified by an AI research agent working in this repository under the direction of Ahraz Arifuddin (`@ahrazzle`), who signs for this work.
