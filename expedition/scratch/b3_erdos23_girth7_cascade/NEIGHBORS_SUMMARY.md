# Neighbors Summary: odd-girth bipartization

- **U-1, `k = 4`: exact bound `1/81`, the best possible.** Odd girth >= 9 implies `D_2 <= N^2/81`. 4 colours, 5 points, 777 patterns (73 tight, those of `C_9`), 79 cuts, 14 positive definite blocks.
- **Normalization:** raw cut multipliers do not sum to 1; divide by `Z(G) = sum lambda_j Pr[type_j]`. Normalized statements assume `N >= 1`; at `N = 0` the bounds read `0 <= 0`.
- **Sign:** only the sum over 120 orderings is nonpositive. Single orderings are positive on 72 of 73 tight patterns (`k = 4`) and 31 of 32 (`k = 3`).
- The preceding colour rules alone stop at `1/49` for `k = 4`, because `C_7` obeys them; other encodings are not excluded. `k = 5` (`1/121`) is open.
- **U-2, equality classified:** for `n = 7, 9` and `N >= 1`, `D_2 = N^2/n^2` exactly for balanced `C_n` blow-ups. Regularity alone admits bipartite graphs; `D_2 > 0` excludes them.
- **U-2, stability:** the mean square of `deg/N - 2/n` about the target is at most `650 eps` (`n = 7`) and `2942 eps` (`n = 9`); it bounds the variance. Edit-distance stability is OPEN.
- **U-3:** triangle-free and `#C_5 <= N^5/50500` implies `D_2 <= N^2/25` (was `1/60000`, gain `120/101`), strict for `N >= 1`.
- **U-3 curve:** `D_2/N^2 <= 1/49 + (2/5) S`; `S <= 12/245` gives `1/25`; slope floor `12/49`. `S` is not `#C_5`.
- **U-4:** `D_2 = |E| - MaxCut = (min H + |E|)/2`. Of 19 graphs screened exactly with uniform weights, only odd cycles reach `1/(odd girth)^2`; next is `C_13(1,5)` at ratio `150/169`.
- **U-5:** MaxCut EXACT_ISOMORPHISM; Brouwer gap STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION; weight quantization REJECTED_VOCAB_SMUGGLING. Lens numbers now match the script.
- **Prior art:** N2 provisional. The 1992 Erdos, Gyori, Simonovits full text was read and has nothing for `k >= 3`; see `PRIOR_ART_LOCK_K4_AND_GENERAL_K.md`. MathSciNet was not searched.
- **Lean-checked (earlier work, not rebuilt here):** `1/49`, `C_7` sharpness, `1/60000`. **Python-refereed only:** `1/81`, `650`, `2942`, `1/50500`, the curve. The classification is a written proof on top of these.
- **Boundary:** `k = 3, 4` are cases of Conjecture 14.12 (arXiv:1306.5167, attributed to Erdos). Erdos Problem #23 (`k = 2`) remains OPEN.
- 3-mode R4 parity: PASS (exit 0, empty stderr, identical stdout). Tamper self-test: 56 of 56 rejected.
- stdout (no option) `97ccdf32524aa3f4fc6e4da4074aadb71d8df63be3ab07f1f36e1d3c2db47780`
- probe `57a2a3248fde1badacff264c737bc87629f71e1047ab5812ba54eba9c4cc26cb`
- cert `d7747cd7af2bbb2198a492fc02cbab7af8b53675c21b28e880f3c62658b27ed1`
