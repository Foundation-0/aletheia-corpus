# Claims & Epistemic Boundaries (Pillar 6)

| Claim ID | Claim | Verification Class | Evidence Artifact |
|---|---|---|---|
| C6.1 | `OAI/Combinatorics/Progressions/` (4,774 `.lean` files) contains 0 `sorry`/`admit` and 0 custom `axiom` tokens | Reproducible static source audit | `audit_results.json` |
| C6.2 | `CONTENTS.md:L3793-3806` & `overview.tex:L405` advertise single-log quasipolynomial bounds while `Model.lean:L31-38` & `Conclusions.lean:L26-39` formalize only double-log $\exp(-c(\log\log N)^{1+\eta})$ bounds | Line-numbered & SHA-256-pinned source audit | `audit_results.json`, `OPENAI_FAMILY159_AUDIT.md` |
| C6.3 | `UniformRelativePatchSource.lean:L450-472` + `DensityBoundFromInvariant.lean:L51-88` generate the double-log regime via $\exp(U) \le N$ | Line-numbered source trace | `OPENAI_FAMILY159_AUDIT.md` |
| C6.4 | `zero-error-torus-frontier` `data/witnesses.json` Lovász bounds for $C_{25}, C_{27}, C_{29}, C_{31}$ match $\frac{n\cos(\pi/n)}{1+\cos(\pi/n)}$ to $< 5\times 10^{-11}$ | Reproducible numerical check | `audit_results.json` |
| C6.5 | `simplex-laver-frontier` cites canonical Mazzotta DOI `10.46298/cm.12763` across 18 files with 0 legacy wrong DOIs | Reproducible grep/regex audit | `audit_results.json` |

## Explicit Non-Claims
- This package does **NOT** claim an independent local Lean 4.34.1 kernel build of the 4,774 modules in `openai-math-verify` (`Conclusions.olean` is not prebuilt locally and `ErdosReciprocal.json:L13` sets `enable_nanoda = false`).
- This package does **NOT** claim a resolution of Erdős Problem #142 or #3.
