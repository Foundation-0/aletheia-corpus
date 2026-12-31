# LPI-441: corpus × Hodge theory and motives

**Outcome.** Two new theorems about threefolds, one exact identification of our three-point SDP optimum with the Hodge index theorem, and a precise list of what our invariants cannot see. All new results are N1_prov: not found in a short literature search, not refereed. Proofs are in `MANUSCRIPT.md`.

## Theorems

1. **Full-cone obstruction (Theorem 4).** No smooth complex projective threefold with K ≡ 0 has the cubic form of J₃(𝕆) and nef cone equal to the whole positive cone.
   - *Why:* rational rank-one classes f₁ + m·w + m²q·f₂ would all give K3 fibrations with c₂ ≤ 24, but c₂ grows like m².
   - *Relevance:* this excludes the "ample cone = positive cone" version of a question discussed by Günaydin–Kidambi and raised more generally by Looijenga–Lunts. The case of a smaller nef cone stays **open**.
2. **Nef canonical class (Theorem 3).** Any threefold with the cubic form of J₃(ℝ), J₃(ℂ), J₃(ℍ) or J₃(𝕆) has K nef, and ν(K) is the Jordan rank of K. The powers E³ of elliptic curves realise ℝ, ℂ and (in characteristic p) ℍ.
3. **Three-point SDP = Hodge index (Theorem 6).** On Eᵈ, the index inequality for L and Σxᵢxᵢᵗ is exactly n ≤ d(a²−1)/(a²−d). That is the all-degree optimum of our equiangular report for a ≥ 5, a ≤ d ≤ a²−2. At a = 7 parity arguments beat it in 16 dimensions (d = 30: 74 against 75).
4. **Glennie and polarisations (Theorem 5).**
   - Self-adjoint endomorphisms of a polarised motive always satisfy Glennie's identity (N0).
   - Two exact triples share all 20 intersection numbers but have Q₈ = −4 and 0, so no Hodge–Riemann inequality on four classes sees G₈.
   - Our sharp bound det Γ₂(det Γ₃)²/2592 holds for every polarisation, with Γ minus the Hodge–Riemann form.
5. **Relative position (Theorems 7, 8).** `m_ij` is the Hodge–Deligne second difference (N0). But `pos(F, F̄)` takes the same value {±3, (±1)²⁷} at polarised and unpolarised points, so it cannot detect positivity.

**Known synthesis, verified exactly (N0):** Jordan product = cup product + inverse Lefschetz map; Hodge index at the unit ⇔ f₅ ≠ 0; boundary Hodge numbers of the E₇ domain; [E₆/P₁] − [F₄/P₄] = 𝕃⁸(1+𝕃⁴+𝕃⁸), with a count over 𝔽₂.

**The shared wall.** Sign, associativity and integrality are three independent certificates. Positivity supplies only the first.

## Rejected or left open

- Bridge candidate 4 (scissors congruence): **dropped**. No matching operator was found in `incentre-lattices`, `bayt-al-hikma` or `continuum`.
- Discrete Hodge decompositions and Lorentzian Gram matrices in `math0`: shared words or signatures only.
- `ShtukaCondition` against Griffiths transversality: obstruction proved (finite against infinitesimal; a continuous solution is zero).
- Frobenius shortness: open. No map from Hodge or weight filtrations to that axiom is defined.
- The Rost invariant g₃ vanishes over ℝ and ℚ, so no statement of our corpus over these fields can see it.

## Next strikes

| # | Repo | Target | Kill gate | Scope |
|---|---|---|---|---|
| 1 | `math0` | Albert cubic on a Calabi–Yau threefold with smaller nef cone | one integral (c₂, cone) passing Riemann–Roch and contraction tests | N2 / N1 |
| 2 | `math0` | Degree-2 Hodge–Riemann (Gram₄) bound at a = 7, d = 30, n = 75 | exact feasible averaged point at n = 75 | N1 |
| 3 | `math0#523` | Do triple numbers with Λ-products determine Q₈²? | two triples, equal numbers, different Q₈² | N1 |
| 4 | `continuum` | Lean: `pos` is blind to signature, on dimension 14 | definitions need new axioms | N0 maths |
| 5 | `incentre-lattices` | Self-stress space as a Lefschetz primitive part | dimension differs from h₂ − h₁ | N0/N1 |

`bayt-al-hikma` gets no strike until a text with a real polyhedral dissection is found.

## Read before relying on this

- **Audit first:** Theorem 4. Its proof cites Beauville–Bogomolov, Miyaoka–Yau, Albert–Jacobson and a semiampleness result. I read the last one through Lazić–Oguiso–Peternell (Prop. 2.2), not in Oguiso's original paper.
- **Dependency:** Theorem 5(c) imports Theorem 4 of `math0#523`. That manuscript failed one blinded audit and was repaired. Its constants were confirmed, but the repaired text has not been re-audited.
- **Machine checks** cover the finite algebra only, not the cited geometry.
- **Brief corrections:** the equiangular folder has no `MANUSCRIPT.md`, so I used its report. The Hessian index (1,26) and the double-difference identity are classical, not new.

## Verification

- Verifier: 92 checks in 15 groups, integers and fractions only.
- Mutation test: 128 mutants, 0 survivors, 0 misattributed. 123 change a formula or input, 5 only a claimed value.
- `R4 PASS` in `-I -B`, `-I -O -B` and `-I -B -W error`; bad `--jobs` values, including `²`, exit with 2.
- Hashes are in `SHA256SUMS.txt`, run details in `R4_RECEIPT.json`.
