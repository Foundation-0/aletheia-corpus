# Scout Report: formal-conjectures#12714 & Open Init-Only Targets (2026-12-28)

## 1. `google-deepmind/formal-conjectures#12714` — EXCAVATION

Identity: `#12714` is an OPEN ISSUE (not a PR; `pulls/12714` = 404). Formalization PR is **#12715** (`feat(Arxiv/2612.40025): formalize wild-matching Ramsey growth`, MelQiao, 2026-12-28 06:23 UTC, open/unmerged, 0 comments, 1 non-blocking AI review by codrut3 `COMMENTED`, evaluated Lean 4.36.0). Issue/PR comments: `[]`; review comments: `[]`. Issue checkbox "I plan on adding this conjecture" → formalization claimed by MelQiao, **proof unclaimed**; theorem tagged `@[category research open, AMS 5]` ends in `sorry`.

Source: arXiv:2612.40025v1, *Wild-matching Ramsey numbers* (23 Dec 2026, math.CO), Nicholas Crawford, Aleyah Dawkins, Emily Heath, Owen Henderschedt, Coy Schwieder. Conjecture 2.2 (p. 4), "Wild Matching Stability Conjecture": for fixed connected G with ≥1 edge and G ∉ {P₂, P₃, P₄}, r_M(G;k) = r(G;k)^(1+o(1)), equivalently log r_M(G;k) / log r(G;k) → 1. Here a maximum matching of K_N is wild (usable as any color). Paper proves polynomial-growth case (Thm 2.5); r_M(P₃;k)=3, r_M(P₄;k)=4 vs r(P₃;k)=k+O(1), r(P₄;k)=2k+O(1) motivates the exclusions.

Exact Lean (`FormalConjectures/Arxiv/2612.40025/WildMatching.lean`, PR #12715):
```lean
noncomputable def wildRamsey {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Sym2 (Fin N) → Fin k, ∃ i : Fin k, ∃ f : Fin n ↪ Fin N,
    ∀ x y, G.Adj x y → (f x).val / 2 = (f y).val / 2 ∨ c s(f x, f y) = i}

@[category test, AMS 5]
theorem single_vertex : wildRamsey (⊥ : SimpleGraph (Fin 1)) 1 = 1 := by ...  -- proved

@[category research open, AMS 5]
theorem wild_stability {n : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected)
    (he : G.edgeSet.Nonempty) (h₂ : ¬ Nonempty (G ≃g pathGraph 2))
    (h₃ : ¬ Nonempty (G ≃g pathGraph 3)) (h₄ : ¬ Nonempty (G ≃g pathGraph 4)) :
    Tendsto (fun k : ℕ ↦ Real.log (wildRamsey G k) / Real.log (multicolourRamsey G k))
      atTop (𝓝 1) := by
  sorry
```

Prior art (Law 4): **N1** (partial/adjacent prior art, ZERO duplicate full solves). Zero hits for `2612.40025` / `wildRamsey` in `isitsolved/lean-receipts`, `1337isnot1337/solved-conjectures`, `openai/math`, `Foundation-0/math0` (trees, open PRs, branches); `lean-receipts` `WildBlock.lean` is unrelated (trinomials). Zero unrelated studies in `Foundation-0/math0` open PRs/branches. But partial mathematical prior art exists: paper Thm 2.5 (polynomial growth), plus two independent public proofs of Conjecture 2.2 on the nonpolynomial triangle-core subclass (2-core = K₃): `blakestone-x/math/Graph-Theory/Crawford-EtAl-WildMatching-Ramsey-TriangleCore-Stability-20261228/Proof.md` (+ `Formal-Two-Copy/WildMatching.lean`) and `Infinilux/xiaoti-kuangzuo/problems/wild-matching-ramsey-stability/paper/TriangularCoreStability.md`. Full general conjecture remains open.

Verdict: **SKIP** for an `Init`-only Lean 4.37.1 strike. (a) Statement inherently uses Mathlib: `SimpleGraph`, `Sym2`, `Real.log`, `Filter.Tendsto`, `multicolourRamsey`, `pathGraph`, `≃g` — not expressible in `Init`. (b) Genuinely open asymptotic; no finite-witness or counterexample angle exists (the only proved test is `single_vertex`, and the negative collapse cases are the excluded P₂/P₃/P₄, not the conjecture). (c) Partial prior art (N1) already occupies the tractable triangle-core subclass.

## 2. Five most recent 0-comment open PRs suitable for Init-only exact finite/structural work
All created 2026-12-28, 0 comments: #12730 (binary Kneser chromatic number, dim 2k+1, k≥4), #12703 (six decimal palindromes in GP), #12691 (nonvanishing coeff of (1−x)^A(1+x)^B), #12685 (Bell-number factorization minima), #12681 (swap-right permutation is a bijection). Excluded from this list: #12743/#12742/#12740/#12741 (docs), #12739/#12735/#12732/#12731 (already solved/disproved), #12733 (Gaussian measure), #12717/#12715/#12713 (Mathlib-heavy; #12705/#12717/#12709 already under active math0 PRs 449/446/445).

## 3. Ranked Backup Targets

**Rank 1 — PR #12703** (`Mathoverflow111505.six_palindromes`, AMS 11, open): ∃ a n : ℕ, 0 < a ∧ 2 ≤ n ∧ ∀ i ≤ 5, Nat.digits 10 (a·n^i) = (Nat.digits 10 (a·n^i)).reverse. Angle: pure **exact finite witness**; a=1,n=11 gives 5 terms (1,11,121,1331,14641), search up to a,n ≤ 10⁷+1 found none for 6; define decimal digit recursion in `Init` (no Mathlib `Nat.digits` needed) and certify witness/refutation by kernel-checked computation. Prior art: **N0** for the 6-term existential (MO 111505 has 0 answers, open); adjacent literature N1 (Harminc–Šoták on palindromic APs; Chakrabarty–Datta arXiv:1703.03932 on infinite GPs). Zero duplicates in the 4 repos or math0.

**Rank 2 — PR #12691** (`Mathoverflow515696.coeff_ne_zero`, AMS 5, open): `coeff A B k := ∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j * A.choose j * B.choose (k-j)`; prove `coeff A B k ≠ 0` for 9 ≤ A ≤ k and 2k+9 ≤ A+B (boundary test `coeff 9 18 9 = -1709` by `decide +kernel`). Angle: **structural exact integer/binomial proof** (Krawtchouk nonvanishing; symmetry reductions; sharpness at 8 via Pell families); uses only `Nat.choose`, `Finset.range`, `Int` arithmetic from `Init`. Prior art: **N0** for this exact statement (MO 515696 has 0 answers, open; exhaustive A≤300,B≤1000 found no zeros); adjacent N1 (MO 506180 binary Krawtchouk nonvanishing). Zero duplicates in the 4 repos or math0.

`Foundation-0/math0` open PRs checked (449 LubellMulticolour, 448 QldpcHolonomy, 446 OreStrong, 445 cycle-Wilf, 439 sharp Lubell, 424 Ramsey witness): no active study overlaps #12703 or #12691.
