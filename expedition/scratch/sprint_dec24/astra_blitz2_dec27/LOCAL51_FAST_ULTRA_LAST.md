**Both score targets were exceeded with exact computational distance checks.** All 13 supplied codes also passed local replay.

| Weight | New code | Exact score | Target |
|---|---|---:|---:|
| 6 | `[[6660,740,25]]` — two presentations | **69.44444** | 65 |
| 8 | `[[6448,1616,26]]` | **169.41935** | 150 |

Longer cyclic products reached **82.87277** and **171.90123**, respectively. The original four-parameter weight-six family has a sharp maximum of 60.67384, attained by `[[2790,320,23]]`.

**Important limitation:** Neither target was reached within 1,600 qubits. Only the 990-qubit input fits the [published challenge schema](https://github.com/unitaryfoundation/qldpc-challenge/blob/main/schema/code.schema.json).

### Verification

- **Budnitz:** 626 results catalogued across 104 fields, 4,256 public addresses examined and five independent audits passed. The [directory](https://jacobbudnitz.com/mathematics) yielded a particularly useful counterexample involving identical Gram matrices and distances 2 versus 8.
- **Lean 4.37.1:** 95 theorem declarations, all four fresh checks passed, zero custom axioms or placeholders. Lean certifies the witnesses and pairing results. Exhaustive computations establish the distance lower bounds.
- **Packaging:** 21 expanded code files, 99 checksums verified, strict prose gate passed with zero warnings.

### Deliverables

[Receipt](scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/ASTRA_LOCAL51_FAST_ULTRA_RECEIPT.md) · [README](scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/README.md) · [Code proofs and results](scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/QLDPC_RECTANGULAR_BREAKTHROUGH.md) · [Budnitz audit](scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/BUDNITZ_PORTAL_AUDIT.md)

One workspace exception occurred. A failed shell redirection briefly created an empty `c62` in the project root. It was moved into the designated scratch directory. No pre-existing file was modified.