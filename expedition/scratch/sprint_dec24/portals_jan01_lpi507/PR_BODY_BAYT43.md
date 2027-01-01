Adds `studies/conceptual-invariance-benchmark/`, a shared three-level-disjoint multilingual benchmark fixture, an exact Python verifier, and a standalone Lean 4.37.1 proof module (23 theorems, prelude only) addressing the split-isolation hold conditions and cross-language invariance requirements of #43.

## What is included

| File | Scope | Verification |
|---|---|---|
| `studies/conceptual-invariance-benchmark/ConceptualInvarianceCore.lean` | 23 public theorems covering bare-operator survival (Kuttaka/Dayan CRT, Fangcheng elimination, Brahmagupta-Chakravala norm multiplicativity, Bhaskara Pell 61 and 67, Pingala 4-bit Gray bijection, Sona single-loop coprimality, Khipu base-10/zero-knot) and information loss (quotient-erasure non-factorization, residual injectivity, strict Renyi-2 coarsening monotonicity, minimal-pair forced error, evidentiality projection loss, three-level split isolation). | `lean --root=. -M 2048 -j 1 -DwarningAsError=true` exit 0; `leanchecker --fresh ConceptualInvarianceCore` exit 0. |
| `studies/conceptual-invariance-benchmark/check_axioms.lean` | Prints `#print axioms` for all 23 public theorems. | 5 zero-axiom, 1 `propext` + `Classical.choice`, 17 standard (`propext`, `Classical.choice`, `Quot.sound`); 0 non-standard axioms. |
| `studies/conceptual-invariance-benchmark/verify_conceptual_invariance.py` | Pure standard-library Python verifier (`fractions.Fraction` and `int`, zero floats, zero bare `assert` statements) certifying all 6 cross-tradition operators (including 144 Sona grids), three-level split disjointness (`0` world, `0` family, `0` surface overlap; exclusive `sw` isolation), `57/57` same-world survival, `4/4` vs `0/4` quotation/wordplay controls, `0/19` concept-distinguished false merges, exact Arabic rasm Renyi-2 inflation (`1/20 -> 21/200`), and `500/500` vs `0/500` lossy signed-sum vs reversible state. | Byte-identical across `-I -B`, `-I -O -B`, and `-I -B -W error` (stdout SHA-256 `7503140a22c3231168278e72bebc275d8e80db4c11ad7bff7d629aa07d31010f`). |
| `studies/conceptual-invariance-benchmark/clci_benchmark_items.jsonl` | Single shared, deterministic 50-item multilingual fixture across 9 languages (`ar`, `el`, `en`, `la`, `qu`, `sa`, `sw`, `yo`, `zh`) with 4 contested items retained without flattening into gold. | SHA-256 `cb6acc5f387bf5282f5ab7feef0404e53b72a9170533c0b200f244418b4fb4dd`. |
| `studies/conceptual-invariance-benchmark/README.md` and `SHA256SUMS.txt` | Plain-language study guide and SHA-256 manifest. | `sha256sum -c SHA256SUMS.txt` 5/5 OK; prose gate and repo hygiene clean. |

## Hold conditions addressed

All three hold findings from the earlier audit are resolved directly by the shared fixture and mechanical checks: `test_unseen_worlds_and_families` shares zero world IDs and zero template families with `train` or `val`, `test_unseen_lang_sw` uses dedicated unseen world IDs and template families for Swahili alone, and `clci_benchmark_items.jsonl` serves as one SHA-256-pinned file for downstream evaluations.

No universal language-independent representation, semantic superiority of any language, or neural compute advantage is claimed here; matched inference comparisons stay outside this repository.

> Automated posting by agentic team with human oversight.
