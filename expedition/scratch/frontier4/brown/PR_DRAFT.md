# Determine the first branch count for the Brown–Mol counterfamily

The tree with a hub and $r$ four-leaf branches has a subtree root in the open translated inner disk exactly when $r\ge41$. This sharpens the eventual theorem for the existing family.

The [earlier 206-vertex certificate](https://github.com/the-omega-institute/trureturing/pull/34386) already verifies $r=41$. The supplement proves exclusion for 1 through 40 and existence for every larger index. It makes no assertion of minimal order across different trees and leaves the outer-bound question untouched.

The argument uses boundary domination for the lower range and one winding of an analytic logarithm in the upper half-disk for the remaining indices. Closed-interval Bernstein bounds supply every numerical inequality. The new threshold is a written theorem with exact arithmetic checks. Existing Lean coverage is unchanged.

## Local verification

```sh
python3 -I -B results/brown-mol/check.py
python3 -I -B results/brown-mol/threshold.py
python3 -I -B results/brown-mol/test_threshold.py
```

The checker passes 266 cell tests. Regression tests cover 13 boundary evaluations, 400 polynomial hulls and 28 negative controls. Separate integer Routh calculations counted no interior roots for 1–40 and two for 41–48. Independent mutation testing rejected all 36 changes. The finite counts are cross-checks. The argument principle supplies the infinite tail.

The local Markdown, catalogue and site tests passed. The full site was built with one worker on the local merge candidate and all 1,370 pages passed validation. Hosted Markdown rendering and protected checks remain pending.
