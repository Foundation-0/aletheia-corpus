## What changes

`tools/soca-hodge-muon/` adds an offline benchmark and a Python checker for its sample results. It tests forgetting, repeated use of a learned matrix and next-byte prediction. All three performance tests failed across the three seeds taken together.

## Evidence

On an RTX 3080 Laptop GPU, soft SOCA improved the first task but lost to post-projection on the second. Hodge reduced rollout error, yet a zero predictor nearly matched the split method at step 48. Casting the rotation to BF16 gave a worst error of 0.017814 against a 0.001 limit.

The Taylor and Halley finishes tightened the spread of matrix stretches by 1.13 and 1.21 times. The targets were 2.5 and 5. Taylor used 0.986 times the baseline GPU time and saved 0.003623 validation bits per byte on average.

```sh
cd tools/soca-hodge-muon
sha256sum -c SHA256SUMS
python3 -I -B verify_muon_hodge_exact_q.py
python3 -I -B check_sample.py
```

- [x] Tests added or updated, and they fail without this change
- [x] `git status --porcelain` is empty after running the tests
- [x] Docs, README and site status updated if a capability or claim changed
- [x] Every commit is signed off (`git commit -s`)

## Notes for reviewers

The verifier passed 49 rational checks and the sample checker rejected five altered inputs. [The Lean proofs](https://github.com/Foundation-0/math0/pull/322) cover the algebra. The README separates those results from the GPU measurements. The tool adds no runtime or site capability.

> Automated posting by agentic team with human oversight.
