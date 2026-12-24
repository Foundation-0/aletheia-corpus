# Extended Run-Shortening Upper Bound for the Binary Chvatal-Sankoff Constant (C_31a < 0.8219629193816920)

Standalone zero-float verification bundle for the binary Chvatal-Sankoff constant `C_31a = gamma_2`:

- **Certified upper bound:** `C_31a < 8219629193816920 / 10000000000000000 = 0.8219629193816920` (enclosed in `[0.82196291938169198..., 0.82196291938169199...]`)
- **Improvement over `[Gu2026]` (`0.82196291938286845*`):** `-1.17646e-12` (`+5.89%` larger KL gain `Delta = 0.001166116609...` vs `0.001101294918...`)
- **Method:** Uses `[Tom2026]`'s `h = 13` automaton certificate (`z = 223/625`, `lambda = 8116075413730513074 / 2^64`) and `[Gu2026]`'s run-shortening redistribution theorem (`k = 26`, `b = 25`), extending the retained-match floor from `p' >= 19` (`j_max = 6`) to `p' >= 15` (`j_max = 10`). Because `p' = 15 >= h = 13` and `14 - j >= 4 >= 2`, every hypothesis of `[Gu2026]`'s Covering Lemma (Section 2) and Weight Bound (Section 3) holds verbatim with zero new analytic assumptions, while all max-flow inequalities (11)-(12) hold with strictly larger minimum slack (`+0.00519238 > 0` across all `m = 0..11`).
- **Verifier SHA-256 (`certify_c31a.py`):** `5371a0c9e380c1e45f3228eb5e47901761b27855e899397e1925f78487f9725b` (`0` AST float violations, `1.92s`, `18.8 MB` RSS, `6/6` negative controls rejected).

## Verification

```bash
python3 -W error certify_c31a.py
```
