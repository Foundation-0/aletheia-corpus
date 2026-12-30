from pathlib import Path
def edit(file,replacements):
    s=(Path('runs/baseline')/file).read_text()
    for a,b in replacements:
        if a not in s: raise ValueError(a)
        s=s.replace(a,b)
    (Path('runs/edits')/file).write_text(s)
edit('CONJECTURES_WAVE2_REPORT.md',[
('**"Only if" is new.**','**"Only if" appears new within the search in §8.**'),
('**Corollary 4 (Theorem 3.6, decision procedure).** Suppose P = −1/3 + p₁/x + O(x⁻²) with p₁ > 0, and Q\n  is arbitrary (0 ∉ Q(ℕ)).','''**Corollary 4 (Theorem 3.6, partial decision procedure).** Use real algebraic coefficients
  and initial values as on pp. 2 and 7 of Hagihara. Suppose P = −1/3 + p₁/x + O(x⁻²) with p₁ > 0.
  Allow any Q in this domain (0 ∉ Q(ℕ)).'''),
('Every algebraic\nidentity, closed form and exact example is machine-checked (§6).','The checks in §6 cover the stored polynomials and examples.'),
('P dipping below −1/3, i.e. p₂ ∈ [−1/9, 0).','P eventually below −1/3, including p₂ = 0 with a negative later leading term.'),
('for some M and all large x','for some M > 0 and all large x'),
('There is no Δ²g term because 1/3 is the triple root of λ³ − λ² + λ/3 − 1/27 = (λ − 1/3)³.', '''The coefficient 3 of g(n+2) cancels the Δ² term for every P,Q.
At limiting coefficients (−1/3, 1/27) we have λ³ − λ² + λ/3 − 1/27 = (λ − 1/3)³.'''),
('Iterating (S) gives, for n ≥ n₁ + 2 [V04],','''Sum Δ²g(i) = V(n₁) − Σ_{k=n₁}^{i−1} a(k)g(k) + b(i)g(i)
with weight n−1−i from i = n₁ to n−2. The sum of the weights for i > k is
(n−2−k)(n−1−k)/2. This gives, for n ≥ n₁ + 2 [V04],'''),
('Since g ≥ 0 on [n₁, ∞), it follows that','Since g ≥ 0 on [n₁, ∞), for n ≥ n₁ + d it follows that'),
('Then g(n) ≥ D(n₂)(n − n₂).','Then g(n) ≥ D(n₂)(n − n₂) for n ≥ n₂.'),
('All terms below are nonnegative, so Tonelli permits the rearrangement [V05: finite\nversion]:','''Sum −D(j) over j ≥ n. Each Δ²g(i) occurs i−n+1 times, and the resulting
weight of a(k)g(k) is Σ_{i=n}^k (i−n+1). Tonelli applies by nonnegativity. This gives
the following identity (V05 checks the finite analogue).'''),
('Since Q ≠ 0 on ℕ, W(N) ≠ 0.', '''The first two shifted columns and the old first column form an even permutation.
Independence gives W(0) ≠ 0, and Q ≠ 0 on ℕ gives W(N) ≠ 0. The sign can flip
before the common positive tail. On that tail (R) forces Q > 0.'''),
('Fix K < K₀ and N_K','Choose a fresh 0 < K < K₀ and N_K ≥ N'),
('S_M ≥ (1+δ)(S_M − Σ_{j<N_K+J} g(j)sʲ), where S_M := Σ_{n=N_K}^{M} sⁿ g(n).','''S_M ≥ (1+δ)(S_M − Σ_{j=N_K}^{N_K+J−1} g(j)sʲ), where S_M := Σ_{n=N_K}^{M} sⁿ g(n).
    Indeed each shift m ≤ J covers [N_K+J, M] when M ≥ N_K+J. Discard only nonnegative terms.'''),
('for every ε > 0.', 'for every 0 < ε < 27q₀ by bounding each sufficiently late factor below by 27q₀ − ε.'),
('Let K ↑ K₀','Take nth roots and send n to infinity first. Let K ↑ K₀'),
('The Casoratian grows like (μ|λ|²)ⁿ with |λ| > μ.', '''For the f-Casoratian, |W_f(n)|^{1/n} → q₀ = μ|λ|² with |λ| > μ
    for either nonreal root λ, by the product formula. Polynomial prefactors can occur.'''),
('So g(n) = O(n⁻ᴹ) for every M: superpolynomial\n    decay.', '''Iterate at n = 2ʲn₀ from a sufficiently large integer n₀.
    Monotonicity bounds g between these points and gives g(n) = O(n⁻ᴹ) for every M > 0.'''),
('The left side of (C) is ≥ c·n^{−2C}, since ∏(1 − C/k) ≥ c n^{−2C} and 27Q(k) = 1 − a(k) − b(k).\n    The right side is O(n^{−3M}). Contradiction.', '''Increase N until 0 ≤ a(k)+b(k) ≤ C/k ≤ 1/2 for k ≥ N. Then
    log(27Q(k)) ≥ −2C/k. The left side of (C) is ≥ c·n^{−2C} for some c > 0.
    The right side is O(n^{−3M}). Choose 3M > 2C for a contradiction.'''),
('As rational functions this means','Since a nonzero rational difference has integral leading exponent, this means'),
('So a(n) ≥ K max(b(n), n⁻²) with','Eventually b(n) ≤ 10p₁/n. So a(n) ≥ K max(b(n), n⁻²) with'),
('and (ii) holds. Theorem 1 applies.', '''and (ii) holds.
  Indeed, take b(n) ≤ C/n² eventually with C ≥ 1 and use K = κ/(2C). Theorem 1 applies.'''),
('**Corollary 4.** Case (II-2), any Q.', '''**Corollary 4.** Case (II-2), for the real algebraic inputs of Theorem 3.6.
The quasi-order test is effective by comparing leading coefficients after cancellation.
Use Procedure 1 with (8) and the parameters of Lemma 5.2 in the first branch only.'''),
('So searching for an n with f(n) ≤ 0 halts iff','In the failure branch, searching for an n with f(n) ≤ 0 halts iff'),
('the halting characterization of Theorem 3.6. ∎','''the halting characterization of Theorem 3.6. No membership test for H is needed. ∎'''),
('''- An untrusted float run to n = 6000 shows sign changes every ≈ 28 steps. This matches the predicted
  phase ∝ n^{2/3}, from ε³ = (p₁/3 + q₁)/n = −(2/3)/n.
''',''),
('## 6. Machine verification','''## 6. Machine verification

For this snapshot the target, roles, parameters, E1–E3 inputs and six ordered initial
triples are fixed. Both checkers require reduced rational functions and unpadded
witness lists. Run sha256sum -c SHA256SUMS against the trusted manifest separately
to check file bytes, including this report. The scripts validate certificate data.'''),
('reason why the x⁻³ level is genuinely harder: there b(n)/a(n) is unbounded.', '''reason to separate the x⁻³ level. There a(n) = O(n⁻³), so the n⁻² lower bound
     fails. For p₂ > 0, b cannot be O(|a|), whereas for P ≡ −1/3 we have b = 0.'''),
('The machine checks cover every algebraic identity, closed form, inequality certificate and exact\nexample. The remaining steps are elementary real analysis, written out in full in §2:', '''Section 6 lists the finite checks. The general determinant identity, infinite sums,
inequalities and limits require the proof in §2. In particular it uses'''),
('Three regions remain open:', 'Regions outside this result include'),
('i.e. p₀ ∈ (−1/3, −1/4) or p₀ ∈ [0, 1], at the double-root threshold;', '''including boundary jets at p₀ = −1/4 and p₀ = 0
     for which its hypotheses fail, at the double-root threshold,'''),
('Here b/a is unbounded, so\n     Lemma B does not apply, and increasing positive solutions cannot be excluded by divergence;', '''Here a(n) = O(n⁻³)
     prevents the harmonic divergence argument,'''),
('i.e. p₂ ∈ [−1/9, 0). Here b < 0 breaks','including p₂ = 0 with a later negative term. Here b < 0 breaks'),
('Theorem 1\'s condition (ii) must be imposed on a(n) = 1 − 27Q(n) − B(n−1), not on A. Example E3\n   shows the difference.', '''Example E3 rules out using just A < 0 in place of (ii). Under (i) for rational P,
   B(n) − B(n−1) = o(max(b(n),n⁻²)), so a quantitative lower bound of the same
   form on −A would also suffice after reducing K.''')])
edit('PRIOR_ART_WAVE2.md',[
('**Corollary 4.** Theorem 3.6\'s halting characterization extends to all Q when P is in case (II-2).',
 '''**Corollary 4.** For the real algebraic inputs of Theorem 3.6 its halting characterization
  extends to all admissible Q when P is in case (II-2).'''),
('P dipping below −1/3 (p₂ ∈ [−1/9, 0)).','P eventually below −1/3 (including p₂ = 0 with a later negative term).'),
('including','including')])
edit('run_R4.sh',[('3 scripts x 4 modes','3 scripts x 3 modes')])
