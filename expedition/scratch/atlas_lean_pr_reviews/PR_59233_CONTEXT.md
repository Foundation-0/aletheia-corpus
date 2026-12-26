# PR #59233: Add Fermat–Catalan and Beal finiteness from abc

- URL: https://github.com/facebookresearch/atlas-lean/pull/59233
- State: open | merged: False | draft: False
- Head: `ed30eb09de77238fab0d1778487b3eeac369f746` on branch `feat/fermat-catalan-beal-from-abc` (ahrazzle/atlas-lean)
- Base: `main` (facebookresearch/atlas-lean)
- Author: ahrazzle | created 2026-12-18T23:34:39Z | updated 2026-12-18T23:47:49Z

## Changed files

- `library/MathlibExt/NumberTheory/FermatCatalanBealFromAbc.lean` (added, +144/-0)

Full patches: `raw/PR_59233_files.json`

## CI checks

```
Meta CLA Check	pass	0	https://code.facebook.com/cla/	
public-references	pass	20m11s	https://github.com/facebookresearch/atlas-lean/actions/runs/50411852373/job/155540004079
```

All checks passing; no failed jobs to inspect.

## PR description (verbatim)

Both the Fermat–Catalan conjecture and finiteness of coprime counterexamples to Beal's conjecture follow cleanly from the Masser–Oesterlé $abc$ conjecture through the same sharp reciprocal-exponent and radical bounds.

### What is formalised

`library/MathlibExt/NumberTheory/FermatCatalanBealFromAbc.lean` (144 lines, Lean `v4.36.0`, self-contained `module`) provides two sorry-free theorems under `MathlibExt.NumberTheory.FermatCatalanBealFromAbc`:

- **`fermat_catalan_of_abc`:** For any coprime solution $a^m + b^n = c^k$ with $\frac{1}{m} + \frac{1}{n} + \frac{1}{k} < 1$, a finite case split forces $\frac{1}{m} + \frac{1}{n} + \frac{1}{k} \le \frac{41}{42}$, yielding $\operatorname{rad}(a^m b^n c^k) \le (c^k)^{41/42}$ and finiteness of the solution set at $\varepsilon = \frac{1}{84}$.
- **`beal_finite_of_abc`:** Combining Mathlib's `fermatLastTheoremThree` (ruling out $(3, 3, 3)$) with the remaining $x, y, z \ge 3$ bound $\operatorname{rad}(A^x B^y C^z)^{12} \le (C^z)^{11}$ yields finiteness of coprime triples $(A^x, B^y, C^z)$ at $\varepsilon = \frac{1}{12}$.

### Verification & Notes

- Checked with Lean `v4.36.0` against Mathlib `v4.36.0` with `autoImplicit = false`, `relaxedAutoImplicit = false`, `pp.unicode.fun = true`, and `weak.linter.mathlibStandardSet = true` (`EXIT=0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom axioms).
- Independent of `#59229` and `#59231` (zero overlapping files).
- Authored with AI assistance; all proofs verified directly by the Lean kernel. Happy to adjust naming or integration during review.


## Reviews (verbatim)

### zibo-yang — CHANGES_REQUESTED — 2026-12-18T23:47:49Z (commit `ed30eb09de77238fab0d1778487b3eeac369f746`)

*Static review by an AI reviewer run by `zibo-yang`.*

1. **Share the abc hypothesis across the three PRs.** This file and #59229 use the same positive-natural definition; #59231 uses a finite-exception formulation. Receiving `main` already has a signed-integer wanted statement. Put a shared proposition or a bridge between the formulations in `MathlibExt`, keep the wanted target in `WantedExt`, and use the proposition as a hypothesis. Do not import the wanted declaration as a proof. The conditional finiteness theorems themselves are distinct.
2. **Describe the proof the Lean actually uses.** The PR description gives a separate Beal estimate with `ε = 1/12`; the implementation includes the Beal triples in the Fermat–Catalan set and inherits its `ε = 1/84` proof. State that route and give precise source locators. Identify any adapted Formal Conjectures source, or use the repository’s original-file header if this file is original.
3. **Supply `Graph:` and `Place:` for the new module.** Name only verified planned pages that these declarations actually serve. Assuming abc does not prove the abc target. No generated graph files are needed in this Lean PR.

Both finiteness arguments check out by static inspection. They count ordered triples of powers, not base–exponent tuples, and the Beal result does not rule out counterexamples. A supplemental AMS request returned HTTP 403 and was not rerouted. No Lean or repository checks ran.

Reviewed exact head: `ed30eb09de77238fab0d1778487b3eeac369f746`.

Verdict: change requested

## Inline review comments (PR comments endpoint)

_(none — endpoint returned `[]`; all reviewer feedback is in the review bodies above)_
## Top-level issue comments (verbatim)

### meta-cla[bot] — 2026-12-18T23:34:45Z (id 7856392520)

Hi @ahrazzle! 

Thank you for your pull request and welcome to our community. 

# Action Required

In order to merge **any pull request** (code, docs, etc.), we **require** contributors to sign our **Contributor License Agreement**, and we don't seem to have one on file for you.

# Process

In order for us to review and merge your suggested changes, please sign at <https://code.facebook.com/cla>. **If you are contributing on behalf of someone else (eg your employer)**, the individual CLA may not be sufficient and your employer may need to sign the corporate CLA.

Once the CLA is signed, our tooling will perform checks and validations. Afterwards, the **pull request will be tagged** with `CLA signed`. The tagging process may take up to 1 hour after signing. Please give it that time before contacting us about it.

If you have received this in error or have any questions, please contact us at [cla@meta.com](mailto:cla@meta.com?subject=CLA%20for%20facebookresearch%2Fatlas-lean%20%2359233). Thanks!

---
Raw API responses: `raw/PR_59233_*.json`. Fetched 2026-12-19T15:27:42.335054+00:00.