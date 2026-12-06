# W8 Lean verification receipt

Lean 4.36.0. The original 59,246-byte certificate prefix is unchanged (SHA-256 `c405a4c3c49a2f7ee913737b008f63fd8863b190b107a2c06f0cd38f4ad7b0cd`).

| Command | Exit | Result |
| --- | ---: | --- |
| `lake build` | 0 | Both modules built; 0 warnings |
| `lake env lean VerifyAxioms.lean` | 0 | 264 declarations audited; 0 warnings |
| `lake env leanchecker --fresh PRCollapseWhiteningCert` | 0 | Fresh kernel check passed |
| `lake env leanchecker --fresh VerifyAxioms` | 0 | Fresh kernel check passed |

The audit matches every qualified theorem and lemma in the source: 0 missing, 0 extra, 0 duplicate. Dependency sets: `[]`: **122**; `[propext]`: **11**; `[propext, Quot.sound]`: **131**. No declaration uses `Classical.choice`, `sorryAx`, or `Lean.ofReduceBool`.

The universal results cover participation-ratio bounds and isotropy, the exact and bounded k-spike cases, positive cosine comparison, whitening and permutation invariance, and the indefinite-form obstructions. The comparisons use exact cross-product equality; no numerical tolerance or sampled witness is used to prove a universal bound.
