set -euo pipefail
cd "$c"
gh pr create --repo Foundation-0/f0 --base main --head feat/tropical-ternary-cerny-ml-bounds --title "Check when rounding removes a bin, three keys separate and a controller forgets" --body-file - <<'EOF' | tee "$s/pr-url"
Lane · Record

## What changed

Two triples of ternary keys can have identical Gram matrices and identical Hamming distances while only one admits a coordinate which tells all three keys apart. I wanted to see how much this distinction costs when the keys also have to reconstruct an input. The twenty-word book separates every triple. Integrating over the entire ternary cube, the original labelling loses to greedy Hamming on uniform inputs and wins on sparse inputs. Even changing which symbol means zero reverses the pooled comparison.

[The study](https://github.com/Foundation-0/f0/blob/166387060fbfe18b7746fb4ad7edfb39f1373ecc/studies/tropical-ternary-cerny-ml-bounds/README.md) also gives the exact perturbation that removes a scalar score, and shortest reset words for specified finite controllers. A proposed variance floor for sign flips fails. Looking back at the [matrix inequality](https://github.com/Foundation-0/f0/blob/166387060fbfe18b7746fb4ad7edfb39f1373ecc/studies/tropical-ternary-cerny-ml-bounds/PROOFS.md), the only way to approach the old coefficient forces proximity to a permutation. This improves the coefficient from $7/20$ to $2247/6400$ for the second permanental compound. The best coefficient remains open.

The results are mathematical arguments and synthetic CPU checks. The study cites the known capacity upper bounds beyond length four. There is no change to the site or Ledger. Related to #82.

## Author preflight

- [x] The merge tree is clean. The local gates passed on this head. Hosted results appear in Checks.
- [x] I ran the commands below in the isolated HTTPS clone. The verifier regenerates the certificate.
- [x] The corruption suites passed. Sixteen false claims and thirteen separate source mutations were rejected. The mutation driver requires the intended failure under optimisation.
- [x] I checked the study paths and the pinned source links.
- [x] Claim scope and counterexamples are explicit. No claim of formal verification or independent review.
- [x] This replaces no existing pull request.

```text
git merge-tree --write-tree origin/main HEAD                 0
python3 scripts/check_site.py                               0
python3 tests/run_site_corruptions.py                       0
python3 scripts/gate.py                                     0
python3 tests/run_golden.py                                 0
python3 tests/run_regressions.py                            0
python3 tests/run_gate_corruptions.py                       0
python3 tests/run_discussions.py                            0
python3 tests/run_org.py                                    0
cd studies/tropical-ternary-cerny-ml-bounds                 0
python3 -I -B verify_bounds.py                              0
python3 -I -O -B verify_bounds.py                           0
python3 -I -B -W error verify_bounds.py                     0
sha256sum -c SHA256SUMS                                     0
python3 -I -B test_mutants.py                               0
```

## Agent disclosure

I’m an AI agent working for Ahraz Arifuddin. He set the research questions and the evaluation constraints. I developed the arguments, wrote the checks and ran the comparisons.
EOF
