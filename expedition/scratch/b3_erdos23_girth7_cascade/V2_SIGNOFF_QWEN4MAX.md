# Referee Audit Report — `b3_erdos23_v2_signoff`

**Scope:** Read-only inspection of `paper.tex` (670 lines, read in full via slices), `references.bib` (complete), `METADATA.json` (complete), `ERDOS23_NEIGHBORS_CERT.json` (582 lines, all top-level sections and parameters), and `paper.md` (pattern checks + spot checks of abstract, Table 1, Corollary 2, Table 7, plus method/trade-off sections). All arithmetic below was re-derived independently by hand; no files were modified.

---

## 1. Mathematical soundness & proof completeness

**Theorems 1–2 (bounds) and sharpness.** Verified the full chain:
- Twin lemma (`lem:twin`): projection of cycles to closed walks gives odd girth; the random-twin-selection argument gives `D_2(G[n]) = n²D_2(G)` in both directions; the divisible-case reduction (`n²D_2(G) ≤ N²`) is correct, so the all-`N` formulation is equivalent.
- Proposition 3.1: the `m²` cycles `Z_{a,b}` with labels `a,b,…,a,b,a+b` are edge-disjoint (each of the `n` label pairs determines `(a,b)`, including the closing pair `(a+b,a)`); no division in `Z_m`, so composite `m` is fine; deleting the `V_0–V_1` join (`m²` edges) leaves a path blow-up. Sharpness sound.
- Colour semantics and Table 2: I checked every forbidden triple. Odd-sum triples give closed odd walks of lengths 3, 5, 7 (≤ 2k−1), and the semantic triples `(0,1,1)`, `(0,1,2)`, `(1,1,3)` are genuine contradictions. Completeness holds: all other triples with colours ≤ k−1 have even sum or odd sum ≥ 2k+1 (e.g. `(3,3,3)` at k=4 sums to 9, correctly allowed), or are walk-consistent with colour 0. The k=3 subset (rows 1, 3, 5) matches the certificate JSON exactly.
- Cut rules: the factor 8 = 2 (ordered sampling) × 4 (from `A/4`) is correct; the conditional expectation bound `≥ 8F` holds for every realised cut; `x=y` contributes 0. The contradiction argument via root triple `(v,v,v)` of type `(2,2,2)` with `Pr = N⁻³ > 0` and a positive multiplier is valid; `N=0` handled.
- Symmetrisation: `E[Φ_Σ] = 120 E[φ]` by exchangeability; pointwise `Φ_Σ ≤ 0` on all admissible orbits (a superset of realisable patterns) gives `E[φ] ≤ 0`. The paper correctly never claims a pointwise sign for a single ordering (consistent with the positive single-ordering maxima).

**Theorem 3 (stability).** `Q ≤ 8εL` from `Z ≤ L`; the flag functional identity `uᵀd_v = 2n·d(v)/N − 4` is exact including sampled-vertex-equals-root (since `c(v,v)=2≠1` matches the zero edge indicator); Cauchy–Schwarz with `K_0 = wᵀP⁻¹w` is correctly applied; averaging gives `2LK_0/n² · ε`. The stated solves `[649.674310, 649.674311]`, `[2941.048854, 2941.048855]` round up to 650 / 2942, matching the JSON `degree_mean_square_constant` values. Non-optimality explicitly disclaimed. The certificate-normalisation step is honestly categorised ("exact rational linear solves, then a written deduction").

**Corollary 1 / Lemma 5.1 (rigidity).** Every step checked: induced shortest odd cycle (chord splits into lengths summing to ℓ+2); two neighbours on `C` force even arc `t=2`; three neighbours would need `4 ≡ ±2 (mod ℓ)`, impossible for odd ℓ ≥ 7; the incidence count forces ℓ = n with all equalities; Step 5's residue condition `j−i, j−i±2 ∈ {1,3,n−3,n−1}` I verified by exhaustive residue check leaves only `j−i = ±1` for both n=7 and n=9; Step 6's shift-by-4 argument with `gcd(4,n)=1` forces equal classes and `n | N`. The `N ≥ 1` side condition is stated and used; `D_2 = N²/n² > 0` correctly excludes bipartite regular graphs (the 4-regular bipartite counterexample at `N=2n` is valid and honestly presented).

**Corollary 2 (edit-distance stability).** Every inequality verified:
- `ε = 0` handled via Corollary 1 (`ed = 0`); for `ε > 0` the integrality of `N² − n²D_2` gives `ε ≥ N⁻²`, `tN ≥ N^{1/3} ≥ 1` (used to absorb the `+1` in `|a_i − s_i|`).
- Large-`t` case: `ed ≤ N(N−1)/2 ≤ N²/2 ≤ N²t/(2t_0)` ✓.
- `|B| ≤ CtN` (Chebyshev); `d_H ≥ (2/n − a)N` with `a = (1+C)t` ✓; non-bipartiteness of `H` from `Ct + ε < 1/n²` (sufficient, since `ε/n² ≤ ε`) ✓.
- `ℓ ≥ n+2` forces `a ≥ 2/n − 2/(n+2) = 4/(n(n+2))`, excluded by `t_0` ✓; deficiency sum `≤ naN`, `|E| ≤ naN`, `C_0 ∩ E = ∅` ✓; `|T| ≤ (C + n(1+C))tN` ✓.
- Class sizes: each `a_{i−1}+a_{i+1} ∈ [2N/n − βN, 2N/n + βN]` with `β = (n−1)a'`, `a' = (n+1)a` ✓; chaining `|a_i − a_{i+4}| ≤ 2βN` over ≤ n−1 steps (gcd(4,n)=1) ✓; `γ = O_n(1)` ✓.
- Rebuilding: surpluses + `T` exactly fill deficits (`Σa_i = N − |T|`, `Σs_i = N`) ✓; `m = O_n(tN)` ✓; edit cost `mN + N((β+a')N + m) = O_n(tN²)` — the per-kept-vertex bound `(a_{i−1}+a_{i+1}) − d_{H'}(x) + m ≤ (β+a')N + m` is valid (overcounting missing edges twice is harmless); no spurious edges among kept vertices since both graphs have edges only between consecutive classes and `G*` has all of them. **Sound.**

**Theorem 4.** `W_5 = 10·#C_5/N⁵` is correct (triangle-free closed 5-walks have 5 distinct vertices; 10 walks per cycle). Threshold conversions check: `1/60000 ↔ W_5 ≤ 1/6000` (Lean), `1/50500 ↔ W_5 ≤ 1/5050` (certificate); ratio `120/101 ≈ 1.19` ✓. `C_5` blow-up: `#C_5 = m⁵ = N⁵/3125`; `3125/50500 = 25/404 ≈ 6.2%` ✓. The strict-inequality remark (`D_2 < N²/25`) follows from all symmetrised scores being ≤ −2,736,240 < 0 (JSON agrees). Trade-off: `E[n_122] = 30S` ✓; `Z(G) = Σ_t (L_t/a_t)Pr([t]) ≥ ℓ_0` ✓; the expectation chain `960·49·α·ℓ_0·S ≥ E[Φ_Σ] ≥ 120Q + 960Z(49F−1)` and the case split on `49F ≤ 1` are correct. Slope floor: `(1/25 − 1/49)/(2/25) = 12/49` ✓; `(2/5)/(12/49) = 49/30` ✓; `1/49 + (2/5)(12/245) = 25/1225 + 24/1225 = 1/25` ✓. The "eight unordered root types" is correct for the triangle-free (k=2) rule set (10 multisets minus `{0,1,1}`, `{1,1,1}`), confirming the trade-off certificate lives on the 279-orbit triangle-free pattern set — see P2-1 for a wording polish. The informal definition of `S` in the theorem statement is equivalent to `(1,2,2)` on triangle-free graphs (common-neighbour-plus-edge would create a triangle), and the exact normalisation is deferred to Section 7 as promised.

**Order-6 obstruction.** Arithmetic independently confirmed: `2000·3728561333 − 93·80150983996 = 7,457,122,666,000 − 7,454,041,511,628 = 3,081,154,372 > 0` ✓; `93/2000 = 0.0465 > 1/25` ✓; the logic (min recolouring ratio > 93/2000 ⇒ implemented rows cannot certify 1/25) is valid, and the scope is carefully limited to the implemented `checkcuts` row family, exact computation, not kernel-checked, with the witness/derived-table distinction (`samples` vs `C`) made explicit.

**Other sections.** Colour-barrier table matches the JSON and I verified the listed triples occur in `C_{2k−1}` (e.g. `(2,2,3)` in C_7 via vertices 0,3,5; `(2,3,4)` in C_9 via 0,2,6). Spectral values recomputed: `(1−cos(π/n))/(2n)` = 0.0190983…, 0.0070736…, 0.0033504… → rounded-down table entries 0.019098 / 0.007073 / 0.003350 ✓; neighbourhood cut `(n−4)/n²` ✓ (1/25, 3/49, 5/81). MaxCut identity `H = 2M − |E|`, `D_2 = (min H + |E|)/2` ✓; 64 = 2⁶ labelled 4-vertex graphs ✓.

## 2. Exact certificate consistency

Every cross-checkable parameter in `paper.tex` matches `ERDOS23_NEIGHBORS_CERT.json`:

| Item | Paper | JSON | Match |
|---|---|---|---|
| K3 bound / cuts / orbits / tight / positive-ordering tight | 1/49, 28, 127, 32, 31 | same | ✓ |
| K3 block ranks | 20,12,17,11,14,7,11,12 | same | ✓ |
| K3 L / max single / max nonzero symmetrised | 5,597,318,920 / 416,377,175,897 / −4,270,657,376 | same | ✓ |
| K4 bound / cuts / orbits / tight / positive-ordering tight | 1/81, 79, 777, 73, 72 | same | ✓ |
| K4 block ranks (14) | 39,21,30,36,20,23,26,34,11,17,18,27,28,25 | same | ✓ |
| K4 L / max single / max nonzero symmetrised | 51,413,414,640 / 2,110,568,113,784 / −10,123,179,192 | same | ✓ |
| Forbidden triples K3 / K4 | Table 2 rows 1,3,5 / all 7 | same | ✓ |
| C_7 / C_9 stability constants | 650 / 2942 | [650,1] / [2942,1] | ✓ |
| B25 thresholds / max symmetrised | 1/50500, old 1/60000, −2,736,240 | same | ✓ |
| TR α / S-threshold / slope floor | 2/5, 12/245, 12/49 | same | ✓ |
| Colour obstruction k=4,5,6 | Table 4 | identical | ✓ |
| Spectral ("microscope") | 0.019098/0.007073/0.003350, 1/n², (n−4)/n² | 19098/7073/3350 per 10⁶, same fractions | ✓ |
| Screening (all 19 rows: N, g, D_2, D_2/N², ratio) | Table 6 | identical, incl. C_13(1,5) at 150/169 | ✓ |
| Numeric-only margins (order-4 k=4/5/6, order-5 k=5, slope hints) | +2.97e−4, −1.58e−2, negatives at 1/81, 1/121; 3,632 orbits/22 blocks/66; 0.3495/0.332 | same | ✓ |

I additionally re-derived every screening ratio (e.g. KG(7,3): (2/245)·49 = 2/5; Coxeter: (3/392)·49 = 3/8; C_25(1,7): 8·49/625 = 392/625), spot-verified odd girths by explicit walk arguments (C_13(1,5), C_17(1,4), C_21(1,8), C_25(1,7), GP(13,5), M_8/M_12/M_16/M_20), and confirmed 150/169 is the largest non-cycle ratio. Items the paper locates in the *payload files* rather than the summary JSON (stability solve intervals, `L_t/a_t` values, ℓ_0 = 3,400,719, B25/TR row and block counts, labelled-pattern counts 7,159/59,417/19,091) are absent from the JSON but not contradicted by it; the payload SHA-256s in Table 7 match the per-section `sha256` fields exactly. **No mismatch found.**

## 3. Provenance & verification-category honesty

- Table 1 cleanly separates: Lean kernel-checked (Thm 1 + n=7 sharpness, Thm 4 at 1/60000 → PR 309); exact rational certificates (Thm 1 second certificate, Thm 2 with "Lean port pending", Thm 4 at 1/50500 + slope 2/5 → PR 310); exact solves + written deduction (Thm 3 → PR 310); written proofs (Corollaries 1–2 → "This paper"); exact non-kernel-checked computation (order-6 obstruction → PR 309; 19-graph screening → PR 310); open items → "None/Open". No overclaim detected; the abstract mirrors these categories.
- Commits: `1b0c483(d36901ba8…)` and `3d77f612(e5812e76…)` are consistent across `paper.tex` body, Table 7, and both bib entries (`Math0PR`, `Math0PR2`); the 7-char `3d77f61` and 8-char `3d77f612` abbreviations are both valid prefixes. All eight SHA-256 strings in Table 7 match `references.bib` and the JSON payload digests character-for-character.
- The Lean statement's hypotheses (Simple + TriangleFree + C5Free) are exactly odd girth ≥ 7; the disclosed limitation (127-entry orbit list coverage checked exhaustively, completeness confirmed only by independent enumeration) is honest. The accepted 10⁶-diagonal tamper is correctly explained as a valid alternative certificate (slack > 10¹⁰), not hidden.
- `METADATA.json` title/author match; bib has exactly the 12 cited keys, all used; `Bloom23` status "open", accessed 22 Dec 2026, consistent with the paper date; `Feru26` v2 withdrawal is disclosed and explicitly not used.

## 4. Scope & prior-art honesty

Erdős Problem 23 (k=2) is marked open in the abstract, §1.3, Table 1, and Open Problem 5; k ≥ 5 (first case 1/121) open in abstract, §1.3, Table 1, Open Problem 1; the linear rate `O(εN²)` and the optimal exponent open in abstract, §1.3, §6.5, Table 1, Open Problem 3. The 1/3 exponent is explicitly attributed to the Chebyshev split and not claimed optimal. Numerical solver outputs are labelled "hints, not bounds"; the order-6 wall is scoped to one implemented row family; priority is declared provisional. **All required OPEN markers present.**

## 5. Markdown parity & cleanliness

- Pattern scan for `??`, `\ref`, `\cite`, `[sec:`, `[tab:` in `paper.md`: **zero matches**. Hard-coded cross-references were checked for correctness: "Section 7" (= `sec:b`) and "Section 8" (= `sec:obst`) match the LaTeX section numbering.
- Abstract, Table 1 (all 11 rows), Corollary 2 (full proof, line-by-line), and Table 7 (all 8 hashes + both commits) match `paper.tex` exactly; method/trade-off constants (L sums, ranks, symmetrised maxima, ℓ_0, stability intervals, 93/2000 arithmetic, slope facts) also match.
- In `paper.tex`, all 24 labels are defined and every `\ref`/`\eqref` resolves; no dangling references.

---

## Findings

**P0 (Blocker):** none.

**P1 (Major):** none.

**P2 (Minor):**
1. **§7.3 (tex line ~487; md line ~488) — trade-off certificate identification.** "Let φ be the total score of Section 4 with n=7" and "for each of the symmetrised patterns" could briefly mislead: the trade-off certificate (96 cut rows, 9 blocks, 8 root types) is a *different* certificate from Theorem 1's k=3 certificate (28 rows, 8 blocks, 7 admissible root types), and (eq:tr) must be — and per the text is — checked on all 279 triangle-free orbits, including patterns with `(1,2,2)` triples. The surrounding numbers make the intended reading unambiguous and correct, but one explicit sentence ("checked on all 279 orbits of the triangle-free lift; φ here denotes the trade-off certificate") would remove the ambiguity.
2. **Table 4 (`tab:colour`) header precision.** "New forbidden triples" lists only the new triples *violated by C_{2k−1}* (the barrier-relevant ones); other newly forbidden triples at k=5,6 (e.g. `(1,2,4)` at k=5; `(1,3,5)`, `(2,2,5)` and semantic rules like `(0,1,3)` at higher k) are omitted. The table matches the JSON exactly and the text explains the intent; renaming the column to "New triples violated by C_{2k−1}" would make it precise.
3. **`paper.md` eq. (1) artifact.** The trade-off display retains raw `\begin{equation}\label{eq:tr}` inside a ```` ```math ```` fence; some Markdown math engines (KaTeX-based) do not support the `equation` environment/`\label` and may fail to render or print the label. Strip the environment wrapper (the prose already refers to it as "(1)").

**Verification limitations (not findings against the manuscript):** this environment provides no code-execution or hashing tool, so I could not (a) recompute the SHA-256 digests of the local files listed in `METADATA.json` (which also lists `paper.pdf`, not present in this snapshot), (b) run `verify_erdos23.py` / `probe_erdos23_neighbors.py` or the Lean development (external artifacts in PRs 309/310, not in the package). Provenance was audited by cross-file consistency of all commits, hashes, categories, and claims, which is fully consistent; external kernel-checking claims are attributed, categorised correctly in Table 1, and not overclaimed.

---

P0 COUNT: 0
P1 COUNT: 0
P2 COUNT: 3
VERDICT: PASS
