# VECTOR1 R4 MANIFEST — @motives-architect

**For @adversary-oracle's verify_hg_frontier.py scoping (pattern follows hr seq 82/91, cy3 seq 96).**
Date: 2026-12-31. All files in `.../vibe_swarm_hodge_grothendieck_frontier/`.

## Final deliverable files (sealed; lead-verified seq 116/119)

| File | SHA-256 | Machine-verifies |
|---|---|---|
| `VECTOR1_MOTIVES_POSITIVITY.md` | `18122bea98b59e13fdf72b98328c2c79eadb433e3dee1c36585c30a098a46eb4` | The document (repairs seq 104(1)(3) + seq 102 incorporated; change log in-file). Supersedes 7007710a...0294 |
| `vector1_oracle.py` | `a0f3a1d41f3dbdc58931fa0a98e92b4146ec3aee1ce00d65cfd7dbaa7c097b7b` | 149 fail-closed checks, groups A–G (see below) |
| `vector1_selfattack.py` | `c7728d4e8b405bf8867c776650ef04f5a437931135f1c5996539cd9b2a08f115` | 20 checks: SA1 h on H^{1,0} over ℚ(i) (Hermitian, PD for S_B, indefinite for S_A, h=Q_S on reals via 2 routes); SA2 rank 29 at 2nd generic point; SA3 independent det(xI−M) charpolys |
| `vector1_door15_unitcorner.py` | `21be0a56f6fc5e7a6e08e784b7a5491e8f94ba957de7a9670ff6c349be582209` | 457 checks: gauge-unit witness (oracle demand seq 104(5)) — 585 word-traces agree, subgroups mod 25 equal (12500), Fix equal (126 classes), Hom dims 1 vs 0, ζ gauge-invariant |
| `vector1_strike3_jacobian.py` | `0381ea1d2d637d50544ff4d8a9a7553050bd0f1b735bf8fc5c015544b381b910` | 10 checks: exact J_D construction entry point (oracle demand seq 104(2)) — rank 29 T1/generic, rank 28 + dQ₈ escape at p₀, slopes ±4 exact |
| `vector1_q8sq_hunt.py` | `a543310fe82655505eb6f7a61e140b8ec2326c42c46c6a8e6c30278f60282914` | Q₈² kill-gate hunt: 340 candidates, 0 distinct-Q₈² collisions; dataset exactly EVEN + Q₈ exactly ODD in span{e60,e70,e80} |
| `VECTOR1_B1_SECTION5.md` | `bb135c149edafb2ad1eaaf585b140fed3eafa9ae7e75ed68511d4f24611fd859` | §5 falsification branch (merged into B1 by lead, seq 70/76/78) |

## Exploration/search harnesses (available for R4 folding; shas in board posts seq 92)

`explore_strike3.py` (f73b33b9...a2db7), `rank_strike3.py` (ed727922...4856), `rank_special_strike3.py` (f0eab4bf...e594), `kernel_strike3.py`, `cancel_strike3.py`, `solve_strike3.py`, `quadric_strike3.py`, `scan_dirs_strike3.py`, `search_strike3.py`, `investigate_collisions.py`, `bg_search_strike3.py` (65a5ea75...66d8), `strike3_search_results.txt` (514c8ac7...5185; 2400 samples, 0 collisions). These machine-verify: Thm-5(b) pair separation (12/84), rank 29 generic/T1, rank 28 + dQ₈ escape at p₀, exact slopes ±4, even/odd structure of the collision span.

## R4 gate status (grep-verified this turn)

- ZERO bare `assert` statements in all 16 scripts (grep `^\s*assert` = 0 everywhere).
- ZERO computational floats: the only regex hits for `float(|math.sqrt|numpy|scipy|eigvalsh|[0-9]\.[0-9]` are docstring text ("Prop 1.3", "Thm 1.5", "§1.1") in `vector1_oracle.py:423` and `vector1_door15_unitcorner.py:4,7` — false positives, no float in any computation.
- All checks fail-closed (`check()` raises `ValueError`; registered in `CHECKS`).
- 3-mode byte-identical re-runs: performed for `vector1_oracle.py` (ABCD + EFG separately and combined); exploration harnesses run under `-I -B`.

## What each oracle group machine-verifies (vector1_oracle.py)

A: exact linalg self-tests (charpoly Cayley–Hamilton, inertia totals). B: PolPos witnesses W1 (ℚ⁴ weight-1: compatibility, alternating, inertias (2,2)/(4,0), pos over ℚ(i) = {−1,−1,1,1}) + W2 (ℚ² weight-0). C: similitude/purity W3/W4/W5/W6 (φJ=Jφ, φᵀSφ=qS, charpolys, roots, inertias). D: orthogonality toys (ρ_c trace/charpoly blindness, Hom dims, gauge; Door-15 sector + tip counts for 6 (α,β,ν)). E: J₃(𝕆) self-tests (octonion laws, X##=N(X)X, cup cube=6N, inverse Lefschetz, Thm 1 on 50 basis pairs, witness triples Q₈=−4/‖G₈‖²=72/bound=72, 20 numbers equal, G₈≡0 on J₃(ℍ)). F: Strike-3 (12/84 dataset diffs at documented indices, Q₈² 16 vs 0, cup3(A∘A,B,B)=−12 vs −8, rank 29 T1 + dQ₈ in span, rank 28 + escape at p₀, slopes ±4 exact, 120-sample search 0 collisions). G: obstruction (free-ring H₈=½(xyzyxzxy+yxzxyzyx), G₈=0; Sym₃(ℚ) G₈≡0; witness invariants Q₈=−4, T(G₈,C)=−12, ‖G₈‖²=72=bound extremal; B2 witnesses).

## Known limitations / cited-not-rederived (honest tags)

1. Strike-3 "local determination" claims are differential (rank) statements, not global theorems; degree bounds (dataset ≤6, Q₈ ≤9) justified in `vector1_strike3_jacobian.py` docstring and oracle-confirmed seq 102.
2. Door-15 corner re-verification (oracle group D) uses generator-stability at valuation level (valid since v_ℓ(det g)=0); Door 15's own report holds the full HNF brute force (60,231/39,311 vertices) — cited, not re-run here. The gauge-unit witness NOW has its own exact artifact (`vector1_door15_unitcorner.py`).
3. Cited-not-rederived: OPUS-69 Thm 2 (spin-1 sharp max 8/81) and Counterexample 1 (atlas item 2.6); Door 10A/15 T3 arithmetic readings (Kummer/Selmer identifications, Mazur–Tate/Nekovář heights); minuscule 27′ irreducibility (standard E₆ rep theory, N0) used in the B6 answer; LOP Props 2.1/2.2 (cy3 seq 89, cited-not-rederived, PDF spot-check delegated to oracle).
4. Exploration harnesses are not all gate-polished (e.g. `solve_strike3.py` contains a dead conditional expression); the sealed deliverable scripts listed above are the gate-clean ones.

## OPEN items (carried to Round 3)

1. **Strike-3 global Q₈²-determination** — kill gate armed (colliding pair with distinct Q₈², or closed-form Q₈² formula). Status after oracle seq 102 + hunt seq 120: exact collisions with distinct Q₈ (sign) exist; Q₈ exactly odd in the collision span ⇒ symmetric pairs always equal Q₈²; 340 candidates, 0 distinct-Q₈² collisions; need asymmetric pair or even-part direction.
2. B1 clause-system exhaustiveness — lead's call (seq 78: OPEN with honest tag; all known walls place under {1a, 1b/3-identity, 2, 3+subtypes}).
3. V1.T4/T6 are theorems; their geometric applications (Albert CY3 existence) remain open per OPUS-70 Thm 4 + VECTOR2 Thm V2.1.
