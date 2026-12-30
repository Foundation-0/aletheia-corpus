# HR3494 Fetch Summary Receipt

Date: 2026-12-30T19:17Z · Mode: strictly read-only (no repo edits, no GitHub comments/PRs)
Env: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`
Source: `1337isnot1337/solved-conjectures` @ `main`, dir `results/intersecting-family-degree/` (via `gh api`)

## 1. Files fetched (all 4 files in the directory; no .py/.lean present)

| Local file | Size |
|---|---|
| `HR3494_PROOF.md` | 17025 B |
| `HR3494_REVIEW.md` | 7519 B |
| `HR3494_FORMALIZATION.md` | 5988 B |
| `HR3494_README.md` | 2061 B |

## 2. SHA-256 verification

```
129f1aa72250c2258a23e9f33f04ce406975b4319e97877850cbd61c49feab7c  HR3494_PROOF.md
```
**MATCH** against the `#3494` value `129f1aa7...feab7c`. Byte-identical.

## 3. Analysis of `HR3494_PROOF.md` ("sufficiently large k" invocations)

The theorem is stated for "every sufficiently large k"; the proof is a k→∞ asymptotic argument (counterexample sequence, subsequences, "eventually"/"for large indices" throughout). Invocation points:

- **Intro/Theorem**: main claim for sufficiently large k; finitely many remaining k ≥ 2 handled by **Frankl–Wang Theorem 1.9 (arXiv:2511.15508v1) at n ≥ 3k²**; existence of absolute M for Huang–Rao Question 5.1 (arXiv:2602.01692v3). Lower-bound example exceeds binom(2k-1,k-2) "for large k".
- **§1**: reduction via Huang–Rao **Theorem 1.4 (arXiv:2602.01692v3): n ≤ 12k** (hence a = k/n ≥ 1/12). Deletion parameter **s = 242** (m→∞ case) or **s = 2** (fixed m); requires n−s ≥ 2k "eventually", convexity of q "for large indices", and b−k = m−2 ≥ s = 242 eventually. Key constant: μq′(μ)/q(μ) ≥ s(a/(1−a))² ≥ **242/121 = 2** (m→∞ case), → 2 (fixed m case).
- **§2**: λ1−λ3 ≫ m/n "since a ≥ 1/12" (uses the n ≤ 12k reduction).
- **§3.2**: O'Donnell–Wimmer Corollary 1.2 (absolute constant c > 0); k/n → 1/2.
- **§5**: t ≤ k+2 "for large indices"; g ≥ 2^u ≥ exp(ck); binomial-sum estimate with **0 < η < 1/4**, choose **2H(η) < c**; hypergeometric lower-tail with **η = 1/30**; uniform set contains on average ≥ k/13 points of A.
- **§6**: arbitrary fixed q; "eventually" top-parameter lowering; final contradiction constant **c₁(q+1)(m−1)/12 · g** vs (12); uses m−1 ≥ m/2 (m ≥ 2).

**n ≥ 2k+3 vs n ≥ 2k+2**: No drastic constant improvement. The proof is uniform in m = n−2k ≥ 2; m = 2 and m = 3 enter only linearly (λ1−λ3 = (4m+o(1))/n, I = n(1−2p)/m, |B| = k+m−2, m−1 ≥ m/2). The threshold m ≥ 2 is sharp (fails at n = 2k+1, m = 1), so nothing is gained structurally by assuming m ≥ 3.

**Citations inside PROOF.md**: Frankl–Wang Thm 1.9 (arXiv:2511.15508v1, n ≥ 3k²) **is cited** (intro only, for small k). Huang–Rao arXiv:2602.01692v3 is cited via Question 5.1 and **Theorem 1.4 (n ≤ 12k)** — no tighter explicit bound from that preprint is used. Other citations: Erdős–Ko–Rado, Lovász form of Kruskal–Katona (arXiv:1009.2375v2), O'Donnell–Wimmer Corollary 1.2.

## 4. Foundation-0/continuum#102 activity check (after 19:09Z)

- PR `updatedAt`: **2026-12-30T19:09:48Z** — no update after our last reply (ahrazzle comment 19:09:47Z).
- Last `orda-aska` comment: **17:46:02Z** ("Correction to my last comment, about |Ric₃|...") — before 19:09Z.
- Head commit: `513dc19af4` "Bridge: settings of the counting runs and a blind test..." — no new commits.
- **Conclusion: no new orda-aska commit or comment after 19:09Z.**

## 5. H4 cleanliness

Content is pure combinatorics / extremal set theory (intersecting families, EKR, Kruskal–Katona, degree sequences). No physics content. Output H4-clean.
