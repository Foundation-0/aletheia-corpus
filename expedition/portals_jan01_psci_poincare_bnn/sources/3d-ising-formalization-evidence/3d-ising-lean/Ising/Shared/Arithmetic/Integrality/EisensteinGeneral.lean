import Ising.Shared.Foundations.PressureSeries

/-!
# Eisenstein's theorem (weak form) over the fraction field of a domain

Let `A` be a domain with fraction field `K`. If `P ∈ K⟦t⟧` is algebraic over `K[t]`, choose an
annihilating polynomial `G` of minimal degree, so that `G(P) = 0` and `G'(P) ≠ 0`. A
Newton–Hensel argument writes `P = u + t^N w` with `u` a polynomial and `w` satisfying
`e w = g + t w² K(w)`, where `e(0) ≠ 0` and all data have coefficients in `A[1/c]` for a suitable
nonzero `c ∈ A`; a Hensel integrality lemma then shows that all coefficients of `P` lie in
`A[1/c']` for a single nonzero `c' ∈ A`.

In characteristic `p`, the existence of an annihilating `G` with `G'(P) ≠ 0` needs an extra
argument: if `G' = 0` then `G(Y) = H(Y^p)`, and splitting the coefficients of `H` by residues of
`t`-exponents modulo `p` (`exists_aeval_eq_zero_of_expand`) and taking `p`-th roots of
coefficients in an algebraic closure (`exists_aeval_eq_zero_of_frobenius`) produces an
annihilating polynomial of smaller degree.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

namespace EisensteinGen

section Field

variable {K : Type*} [Field K]

/-- A power series `s` is `B`-integral below `N` if its coefficients of index `< N` lie in the
subring `B`. -/
def IntBelowGen (B : Subring K) (N : ℕ) (s : PowerSeries K) : Prop :=
  ∀ k < N, PowerSeries.coeff k s ∈ B

/-- A power series with all coefficients in `B` is `B`-integral below every `N`. -/
theorem IntBelowGen.of_forall {B : Subring K} {s : PowerSeries K}
    (hs : ∀ n, PowerSeries.coeff n s ∈ B) (N : ℕ) : IntBelowGen B N s :=
  fun k _ ↦ hs k

/-- `B`-integrality below `N` is closed under multiplication. -/
theorem IntBelowGen.mul {B : Subring K} {N : ℕ} {s t : PowerSeries K} (hs : IntBelowGen B N s)
    (ht : IntBelowGen B N t) : IntBelowGen B N (s * t) := fun k hk ↦ by
  rw [PowerSeries.coeff_mul]
  refine B.sum_mem fun p hp ↦ B.mul_mem (hs _ ?_) (ht _ ?_) <;>
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    omega

/-- `B`-integrality below `N` is closed under powers. -/
theorem IntBelowGen.pow {B : Subring K} {N : ℕ} {s : PowerSeries K} (hs : IntBelowGen B N s)
    (m : ℕ) : IntBelowGen B N (s ^ m) := by
  induction m with
  | zero =>
    intro k _
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact B.one_mem
    · exact B.zero_mem
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul hs

/-- If the coefficients of `L` have all coefficients in `B` and `w` is `B`-integral below `N`,
then so is `L(w)`. -/
theorem IntBelowGen.eval {B : Subring K} {N : ℕ} {w : PowerSeries K}
    {L : Polynomial (PowerSeries K)} (hL : ∀ j n, PowerSeries.coeff n (L.coeff j) ∈ B)
    (hw : IntBelowGen B N w) : IntBelowGen B N (L.eval w) := fun k hk ↦ by
  rw [Polynomial.eval_eq_sum_range, map_sum]
  exact B.sum_mem fun j _ ↦ ((IntBelowGen.of_forall (hL j) N).mul (hw.pow j)) k hk

/-- Let `B` be a subring of a field `K`. If `e w = g + t w² L(w)` in `K⟦t⟧`, where `e`, `g` and
the coefficients of the polynomial `L` are power series with coefficients in `B`, and the
constant coefficient of `e` is a unit of `B`, then `w` has coefficients in `B`. -/
theorem coeff_mem_of_hensel_gen (B : Subring K) (w e g : PowerSeries K)
    (L : Polynomial (PowerSeries K)) (he : ∀ n, PowerSeries.coeff n e ∈ B)
    (he0 : PowerSeries.coeff 0 e ≠ 0) (he0' : (PowerSeries.coeff 0 e)⁻¹ ∈ B)
    (hg : ∀ n, PowerSeries.coeff n g ∈ B) (hL : ∀ j n, PowerSeries.coeff n (L.coeff j) ∈ B)
    (h : e * w = g + PowerSeries.X * w ^ 2 * L.eval w) :
    ∀ n, PowerSeries.coeff n w ∈ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hw : IntBelowGen B n w := ih
    have hmem : ((0 : ℕ), n) ∈ Finset.HasAntidiagonal.antidiagonal n := by simp
    have hsum : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
        PowerSeries.coeff p.1 e * PowerSeries.coeff p.2 w ∈ B := by
      refine B.sum_mem fun p hp ↦ B.mul_mem (he _) (hw _ ?_)
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨hne, hp⟩ := hp
      have h1 : p.1 ≠ 0 := by
        intro h0
        exact hne (Prod.ext h0 (by simp only; omega))
      omega
    have hrhs : PowerSeries.coeff n (g + PowerSeries.X * w ^ 2 * L.eval w) ∈ B := by
      rw [map_add, mul_assoc]
      refine B.add_mem (hg n) ?_
      cases n with
      | zero => rw [PowerSeries.coeff_zero_X_mul]; exact B.zero_mem
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul]
        exact ((hw.pow 2).mul (IntBelowGen.eval hL hw)) m (Nat.lt_succ_self m)
    have hlhs : PowerSeries.coeff n (e * w) = PowerSeries.coeff 0 e * PowerSeries.coeff n w +
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
          PowerSeries.coeff p.1 e * PowerSeries.coeff p.2 w := by
      rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hmain : PowerSeries.coeff 0 e * PowerSeries.coeff n w ∈ B := by
      have := B.sub_mem hrhs hsum
      rwa [← h, hlhs, add_sub_cancel_right] at this
    rw [← inv_mul_cancel_left₀ he0 (PowerSeries.coeff n w)]
    exact B.mul_mem he0' hmain

/-- The subring of power series all of whose coefficients lie in a subring `B` of `K`. -/
def seriesSubGen (B : Subring K) : Subring (PowerSeries K) where
  carrier := {s | ∀ n, PowerSeries.coeff n s ∈ B}
  mul_mem' {s t} hs ht n := by
    rw [PowerSeries.coeff_mul]
    exact sum_mem fun p _ ↦ mul_mem (hs p.1) (ht p.2)
  one_mem' n := by
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact one_mem B
    · exact zero_mem B
  add_mem' {s t} hs ht n := by
    rw [map_add]
    exact add_mem (hs n) (ht n)
  zero_mem' n := by
    rw [map_zero]
    exact zero_mem B
  neg_mem' {s} hs n := by
    rw [map_neg]
    exact neg_mem (hs n)

/-- Membership in the subring of series with coefficients in `B`. -/
theorem mem_seriesSubGen {B : Subring K} {s : PowerSeries K} :
    s ∈ seriesSubGen B ↔ ∀ n, PowerSeries.coeff n s ∈ B :=
  Iff.rfl

/-- `seriesSubGen` is monotone. -/
theorem seriesSubGen_mono {B C : Subring K} (h : B ≤ C) : seriesSubGen B ≤ seriesSubGen C :=
  fun _ hs ↦ mem_seriesSubGen.2 fun n ↦ h (mem_seriesSubGen.1 hs n)

/-- The variable `t` has coefficients in every subring. -/
theorem X_mem_seriesSubGen (B : Subring K) : PowerSeries.X ∈ seriesSubGen B := by
  refine mem_seriesSubGen.2 fun n ↦ ?_
  rw [PowerSeries.coeff_X]
  split_ifs
  · exact one_mem B
  · exact zero_mem B

/-- A polynomial with coefficients in `B` is a series with coefficients in `B`. -/
theorem coe_mem_seriesSubGen {B : Subring K} {p : K[X]} (hp : ∀ n, p.coeff n ∈ B) :
    (p : PowerSeries K) ∈ seriesSubGen B := by
  refine mem_seriesSubGen.2 fun n ↦ ?_
  rw [Polynomial.coeff_coe]
  exact hp n

/-- Dividing by a power of `t` preserves having coefficients in `B`. -/
theorem mem_seriesSubGen_of_X_pow_mul {B : Subring K} {k : ℕ} {s : PowerSeries K}
    (h : PowerSeries.X ^ k * s ∈ seriesSubGen B) : s ∈ seriesSubGen B := by
  refine mem_seriesSubGen.2 fun n ↦ ?_
  have := mem_seriesSubGen.1 h (n + k)
  rwa [PowerSeries.coeff_X_pow_mul] at this

/-- The subring of polynomials over `K⟦t⟧` all of whose coefficients lie in a subring `R`. -/
def polySubGen (R : Subring (PowerSeries K)) : Subring (PowerSeries K)[X] where
  carrier := {p | ∀ n, p.coeff n ∈ R}
  mul_mem' {p q} hp hq n := by
    rw [Polynomial.coeff_mul]
    exact sum_mem fun x _ ↦ mul_mem (hp x.1) (hq x.2)
  one_mem' n := by
    rw [Polynomial.coeff_one]
    split_ifs
    · exact one_mem R
    · exact zero_mem R
  add_mem' {p q} hp hq n := by
    rw [Polynomial.coeff_add]
    exact add_mem (hp n) (hq n)
  zero_mem' n := by
    rw [Polynomial.coeff_zero]
    exact zero_mem R
  neg_mem' {p} hp n := by
    rw [Polynomial.coeff_neg]
    exact neg_mem (hp n)

/-- Membership in the subring of polynomials with coefficients in `R`. -/
theorem mem_polySubGen {R : Subring (PowerSeries K)} {p : (PowerSeries K)[X]} :
    p ∈ polySubGen R ↔ ∀ n, p.coeff n ∈ R :=
  Iff.rfl

/-- Constant polynomials with value in `R`. -/
theorem C_mem_polySubGen {R : Subring (PowerSeries K)} {a : PowerSeries K} (ha : a ∈ R) :
    Polynomial.C a ∈ polySubGen R := by
  refine mem_polySubGen.2 fun n ↦ ?_
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact zero_mem R

/-- The polynomial variable has coefficients in `R`. -/
theorem X_mem_polySubGen (R : Subring (PowerSeries K)) :
    (Polynomial.X : (PowerSeries K)[X]) ∈ polySubGen R := by
  refine mem_polySubGen.2 fun n ↦ ?_
  rw [Polynomial.coeff_X]
  split_ifs
  · exact one_mem R
  · exact zero_mem R

/-- Composition preserves having coefficients in `R`. -/
theorem comp_mem_polySubGen {R : Subring (PowerSeries K)} {p q : (PowerSeries K)[X]}
    (hp : p ∈ polySubGen R) (hq : q ∈ polySubGen R) : p.comp q ∈ polySubGen R := by
  rw [Polynomial.comp_eq_sum_left]
  exact sum_mem fun n _ ↦ mul_mem (C_mem_polySubGen (mem_polySubGen.1 hp n)) (pow_mem hq n)

/-- `divX` preserves having coefficients in `R`. -/
theorem divX_mem_polySubGen {R : Subring (PowerSeries K)} {p : (PowerSeries K)[X]}
    (hp : p ∈ polySubGen R) : p.divX ∈ polySubGen R := by
  refine mem_polySubGen.2 fun n ↦ ?_
  rw [Polynomial.coeff_divX]
  exact mem_polySubGen.1 hp (n + 1)

/-- The algebra map `K[t] → K⟦t⟧` is the coercion of polynomials to power series. -/
theorem algebraMap_polynomial_eq_coe_gen (p : K[X]) :
    algebraMap K[X] (PowerSeries K) p = (p : PowerSeries K) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

/-- A nonzero polynomial over `K[t]` vanishing at a power series is not constant. -/
theorem natDegree_ne_zero_of_aeval_eq_zero {P : PowerSeries K} {G : K[X][X]} (hG0 : G ≠ 0)
    (hG : Polynomial.aeval P G = 0) : G.natDegree ≠ 0 := by
  intro hd
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.aeval_C,
    algebraMap_polynomial_eq_coe_gen] at hG
  have h0 : G.coeff 0 = 0 := Polynomial.coe_injective K (by rw [hG, Polynomial.coe_zero])
  exact hG0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])

/-- The polynomial `∑_{(k, i) ∈ S} c(k, i) t^i Y^k` over `K[t]`. -/
noncomputable def ofCoeffs (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → K) : K[X][X] :=
  ∑ x ∈ S, Polynomial.monomial x.1 (Polynomial.monomial x.2 (c x))

/-- The coefficients of `ofCoeffs S c`. -/
theorem coeff_ofCoeffs (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → K) (k i : ℕ) :
    ((ofCoeffs S c).coeff k).coeff i = if (k, i) ∈ S then c (k, i) else 0 := by
  classical
  have hz : ∀ b : ℕ × ℕ, b ≠ (k, i) →
      ((Polynomial.monomial b.1 (Polynomial.monomial b.2 (c b))).coeff k).coeff i = 0 := by
    intro b hb
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with h1
    · simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with h2
      · exact absurd (Prod.ext h1 h2) hb
      · rfl
    · rw [Polynomial.coeff_zero]
  rw [ofCoeffs, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single (k, i) (fun b _ hb ↦ hz b hb) (fun h' ↦ absurd h h')]
    simp
  · exact Finset.sum_eq_zero fun b hb ↦ hz b fun e ↦ h (e ▸ hb)

/-- The degree of `ofCoeffs S c` in `Y` is at most any bound on the first indices in `S`. -/
theorem natDegree_ofCoeffs_le {S : Finset (ℕ × ℕ)} (c : ℕ × ℕ → K) {D : ℕ}
    (hS : ∀ x ∈ S, x.1 ≤ D) : (ofCoeffs S c).natDegree ≤ D :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx ↦
    (Polynomial.natDegree_monomial_le _).trans (hS x hx)

/-- The coefficients of `ofCoeffs S c` evaluated at a power series `Q`. -/
theorem coeff_aeval_ofCoeffs (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → K) (Q : PowerSeries K)
    (m : ℕ) : PowerSeries.coeff m (Polynomial.aeval Q (ofCoeffs S c)) =
      ∑ x ∈ S, c x * PowerSeries.coeff m (PowerSeries.X ^ x.2 * Q ^ x.1) := by
  simp only [ofCoeffs, map_sum, Polynomial.aeval_monomial, algebraMap_polynomial_eq_coe_gen,
    Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow, mul_assoc,
    PowerSeries.coeff_C_mul]

/-- Every polynomial over `K[t]` is of the form `ofCoeffs S c`. -/
theorem eq_ofCoeffs (V : K[X][X]) {N : ℕ} (hN : ∀ k, (V.coeff k).natDegree < N) :
    V = ofCoeffs (Finset.range (V.natDegree + 1) ×ˢ Finset.range N)
      (fun x ↦ (V.coeff x.1).coeff x.2) := by
  ext k i
  rw [coeff_ofCoeffs]
  split_ifs with h
  · rfl
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at h
    rcases h with h | h
    · have hk : V.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega)
      rw [hk, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hN k; simp at h; omega)

/-- The `t`-degrees of the coefficients of a polynomial over `K[t]` are bounded. -/
theorem exists_natDegree_coeff_lt (V : K[X][X]) : ∃ N : ℕ, ∀ k, (V.coeff k).natDegree < N := by
  refine ⟨(Finset.range (V.natDegree + 1)).sup (fun k ↦ (V.coeff k).natDegree) + 1,
    fun k ↦ ?_⟩
  by_cases hk : k ≤ V.natDegree
  · exact Nat.lt_succ_of_le
      (Finset.le_sup (f := fun k ↦ (V.coeff k).natDegree) (Finset.mem_range.2 (by omega)))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.natDegree_zero]
    exact Nat.succ_pos _

/-- A nonzero polynomial over `K[t]` has a nonzero coefficient `t^i Y^k`. -/
theorem exists_coeff_coeff_ne_zero {V : K[X][X]} (hV : V ≠ 0) :
    ∃ k i : ℕ, (V.coeff k).coeff i ≠ 0 := by
  by_contra! H
  refine hV ?_
  ext k i
  simpa using H k i

/-- Coefficient `p n` of `h(t) T(t^p)` is coefficient `n` of `contract_p(h)(t) T(t)`. -/
theorem coeff_mul_expand (p : ℕ) (hp : p ≠ 0) (h : K[X]) (T : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff (p * n) ((h : PowerSeries K) * PowerSeries.expand p hp T) =
      PowerSeries.coeff n ((Polynomial.contract p h : PowerSeries K) * T) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_subset
    (s₁ := (Finset.HasAntidiagonal.antidiagonal n).image fun x ↦ (x.1 * p, p * x.2)),
    Finset.sum_image]
  · simp_rw [Polynomial.coeff_coe, PowerSeries.coeff_expand_mul, Polynomial.coeff_contract hp]
  · intro x _ y _ hxy
    simp only [Prod.ext_iff] at hxy ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp) hxy.1,
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) hxy.2⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← hx]
    ring
  · intro y hy hy'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    by_cases hd : p ∣ y.2
    · exfalso
      obtain ⟨b, hb⟩ := hd
      obtain ⟨a, ha⟩ : p ∣ y.1 := (Nat.dvd_add_left ⟨b, hb⟩).1 (hy ▸ dvd_mul_right p n)
      refine hy' (Finset.mem_image.2 ⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.2 ?_, ?_⟩)
      · apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp)
        rw [mul_add, ← ha, ← hb, hy]
      · ext
        · simp [ha, mul_comm]
        · simp [hb]
    · rw [PowerSeries.coeff_expand, ite_eq_right_iff.2 fun h ↦ absurd h hd, mul_zero]

/-- If a nonzero polynomial over `K[t]` vanishes at `Q(t^p)`, then a nonzero polynomial of no
larger degree vanishes at `Q`. -/
theorem exists_aeval_eq_zero_of_expand (p : ℕ) (hp : p ≠ 0) {Q : PowerSeries K}
    {H : K[X][X]} (hH0 : H ≠ 0) (hH : Polynomial.aeval (PowerSeries.expand p hp Q) H = 0) :
    ∃ V : K[X][X], V ≠ 0 ∧ Polynomial.aeval Q V = 0 ∧ V.natDegree ≤ H.natDegree := by
  obtain ⟨k₀, i₀, hki⟩ := exists_coeff_coeff_ne_zero hH0
  have hle : i₀ ≤ i₀ * p := Nat.le_mul_of_pos_right i₀ (Nat.pos_of_ne_zero hp)
  set H₁ := Polynomial.C (Polynomial.X ^ (i₀ * p - i₀)) * H with hH₁
  have hH₁0 : Polynomial.aeval (PowerSeries.expand p hp Q) H₁ = 0 := by
    rw [hH₁, map_mul, hH, mul_zero]
  have hki₁ : (H₁.coeff k₀).coeff (i₀ * p) ≠ 0 := by
    rw [hH₁, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      show i₀ * p - (i₀ * p - i₀) = i₀ by omega]
    simpa using hki
  have hk₀ : k₀ < H₁.natDegree + 1 := Nat.lt_succ_of_le
    (Polynomial.le_natDegree_of_ne_zero fun h ↦ hki₁ (by rw [h, Polynomial.coeff_zero]))
  refine ⟨∑ k ∈ Finset.range (H₁.natDegree + 1),
    Polynomial.monomial k (Polynomial.contract p (H₁.coeff k)), fun h ↦ hki₁ ?_, ?_, ?_⟩
  · have h1 := congrArg (fun V : K[X][X] ↦ (V.coeff k₀).coeff i₀) h
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Polynomial.coeff_contract hp, hk₀] using h1
  · ext n
    rw [map_sum, map_zero, map_sum, ← map_zero (PowerSeries.coeff (p * n)), ← hH₁0,
      Polynomial.aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.aeval_monomial, algebraMap_polynomial_eq_coe_gen, Algebra.smul_def,
      algebraMap_polynomial_eq_coe_gen, ← map_pow, coeff_mul_expand]
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    exact (Polynomial.natDegree_monomial_le _).trans ((Nat.lt_succ_iff.1
      (Finset.mem_range.1 hk)).trans (Polynomial.natDegree_C_mul_le _ _))

/-- **Frobenius descent.** If `∑_j c_j x_j(n)^p = 0` for all `n`, where `c_{j₀} ≠ 0`, then
there is a relation `∑_j μ_j x_j(n) = 0` for all `n` with `μ_{j₀} ≠ 0`. -/
theorem exists_relation_of_frobenius (p : ℕ) [Fact p.Prime] [CharP K p] {ι α : Type*}
    (s : Finset ι) (c : ι → K) (x : ι → α → K) {j₀ : ι} (hc : c j₀ ≠ 0)
    (h : ∀ n, ∑ j ∈ s, c j * x j n ^ p = 0) :
    ∃ μ : ι → K, μ j₀ ≠ 0 ∧ ∀ n, ∑ j ∈ s, μ j * x j n = 0 := by
  have hp : p.Prime := Fact.out
  have hroot : ∀ a : K, ∃ b : AlgebraicClosure K, b ^ p = algebraMap K _ a := fun a ↦
    IsAlgClosed.exists_pow_nat_eq _ hp.pos
  choose r hr using hroot
  have hr0 : r (c j₀) ≠ 0 := by
    intro h0
    have h1 := hr (c j₀)
    rw [h0, zero_pow hp.ne_zero, eq_comm, map_eq_zero] at h1
    exact hc h1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K (AlgebraicClosure K), ℓ (r (c j₀)) ≠ 0 := by
    by_contra! H
    exact hr0 ((Module.forall_dual_apply_eq_zero_iff K _).1 H)
  refine ⟨fun j ↦ ℓ (r (c j)), hℓ, fun n ↦ ?_⟩
  have hz : ∑ j ∈ s, x j n • r (c j) = 0 := by
    refine (pow_eq_zero_iff hp.ne_zero).1 ?_
    rw [sum_pow_char, ← map_zero (algebraMap K (AlgebraicClosure K)), ← h n, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, mul_pow, hr, ← map_pow, ← map_mul, mul_comm]
  calc ∑ j ∈ s, ℓ (r (c j)) * x j n = ℓ (∑ j ∈ s, x j n • r (c j)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    _ = 0 := by rw [hz, map_zero]

/-- If a nonzero polynomial over `K[t]` vanishes at the coefficientwise Frobenius twist of `Q`,
then a nonzero polynomial of no larger degree vanishes at `Q`. -/
theorem exists_aeval_eq_zero_of_frobenius (p : ℕ) [Fact p.Prime] [CharP K p]
    {Q : PowerSeries K} {V : K[X][X]} (hV0 : V ≠ 0)
    (hV : Polynomial.aeval (PowerSeries.map (frobenius K p) Q) V = 0) :
    ∃ W : K[X][X], W ≠ 0 ∧ Polynomial.aeval Q W = 0 ∧ W.natDegree ≤ V.natDegree := by
  obtain ⟨N, hN⟩ := exists_natDegree_coeff_lt V
  obtain ⟨k₀, i₀, hki⟩ := exists_coeff_coeff_ne_zero hV0
  set S := Finset.range (V.natDegree + 1) ×ˢ Finset.range N with hS
  have hmem : (k₀, i₀) ∈ S := by
    rw [hS, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero fun h ↦ hki ?_), ?_⟩
    · rw [h, Polynomial.coeff_zero]
    · exact lt_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero hki) (hN k₀)
  have hrel₀ : ∀ m, ∑ x ∈ S, (V.coeff x.1).coeff x.2 *
      PowerSeries.coeff m (PowerSeries.X ^ x.2 * Q ^ x.1) ^ p = 0 := by
    intro m
    have := congrArg (PowerSeries.coeff m) hV
    rw [eq_ofCoeffs V hN, coeff_aeval_ofCoeffs, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← frobenius_def, ← PowerSeries.coeff_map, map_mul, map_pow, map_pow, PowerSeries.map_X]
  obtain ⟨μ, hμ, hrel⟩ := exists_relation_of_frobenius p S (fun x ↦ (V.coeff x.1).coeff x.2)
    (fun x m ↦ PowerSeries.coeff m (PowerSeries.X ^ x.2 * Q ^ x.1)) (j₀ := (k₀, i₀)) hki hrel₀
  refine ⟨ofCoeffs S μ, fun h ↦ hμ ?_, ?_, natDegree_ofCoeffs_le _ fun x hx ↦ ?_⟩
  · have := coeff_ofCoeffs S μ k₀ i₀
    rwa [h, Polynomial.coeff_zero, Polynomial.coeff_zero, eq_comm,
      ite_eq_left_iff.2 fun h' ↦ absurd hmem h'] at this
  · ext m
    rw [coeff_aeval_ofCoeffs, hrel m, map_zero]
  · rw [hS, Finset.mem_product, Finset.mem_range] at hx
    omega

/-- In characteristic `p`, a nonzero polynomial `G` over `K[t]` with `G' = 0` vanishing at a
power series `P` can be replaced by a nonzero polynomial of smaller degree vanishing at `P`. -/
theorem exists_lt_of_derivative_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] {P : PowerSeries K}
    {G : K[X][X]} (hG0 : G ≠ 0) (hG : Polynomial.aeval P G = 0)
    (hD : Polynomial.derivative G = 0) :
    ∃ W : K[X][X], W ≠ 0 ∧ Polynomial.aeval P W = 0 ∧ W.natDegree < G.natDegree := by
  have hp : p.Prime := Fact.out
  have hGH : Polynomial.expand K[X] p (Polynomial.contract p G) = G :=
    Polynomial.expand_contract p hD hp.ne_zero
  set H := Polynomial.contract p G
  have hH0 : H ≠ 0 := fun h ↦ hG0 (by rw [← hGH, h, map_zero])
  have hdeg : G.natDegree = H.natDegree * p := by rw [← hGH, Polynomial.natDegree_expand]
  have hGd := natDegree_ne_zero_of_aeval_eq_zero hG0 hG
  have hHx : Polynomial.aeval
      (PowerSeries.expand p hp.ne_zero (PowerSeries.map (frobenius K p) P)) H = 0 := by
    rw [← PowerSeries.map_expand, PowerSeries.map_frobenius_expand, ← Polynomial.expand_aeval,
      hGH]
    exact hG
  obtain ⟨V, hV0, hV, hVd⟩ := exists_aeval_eq_zero_of_expand p hp.ne_zero hH0 hHx
  obtain ⟨W, hW0, hW, hWd⟩ := exists_aeval_eq_zero_of_frobenius p hV0 hV
  refine ⟨W, hW0, hW, ?_⟩
  have hH : H.natDegree ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdeg
    exact hGd hdeg
  have : H.natDegree < H.natDegree * p := lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hH) hp.one_lt
  omega

/-- If `P` is algebraic over `K[t]`, then it is a simple root of some polynomial: there is `G`
with `G(P) = 0` and `G'(P) ≠ 0` (take `G` of minimal degree). -/
theorem exists_aeval_eq_zero_aeval_derivative_ne_zero_gen {P : PowerSeries K}
    (h : IsAlgebraic K[X] P) :
    ∃ G : K[X][X], Polynomial.aeval P G = 0 ∧
      Polynomial.aeval P (Polynomial.derivative G) ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ G : K[X][X], G ≠ 0 ∧ Polynomial.aeval P G = 0 ∧ G.natDegree = d := by
    obtain ⟨G, hG0, hG⟩ := h
    exact ⟨_, G, hG0, hG, rfl⟩
  obtain ⟨G, hG0, hG, hGd⟩ := Nat.find_spec hex
  refine ⟨G, hG, fun hD ↦ ?_⟩
  by_cases hG' : Polynomial.derivative G = 0
  · have hdeg : G.natDegree ≠ 0 := natDegree_ne_zero_of_aeval_eq_zero hG0 hG
    obtain ⟨q, hq⟩ := CharP.exists K
    rcases CharP.char_is_prime_or_zero K q with hq' | rfl
    · have : Fact q.Prime := ⟨hq'⟩
      obtain ⟨W, hW0, hW, hWd⟩ := exists_lt_of_derivative_eq_zero q hG0 hG hG'
      have := Nat.find_min' hex ⟨_, hW0, hW, rfl⟩
      omega
    · have : CharZero K := CharP.charP_to_charZero K
      exact hdeg (Polynomial.derivative_eq_zero.1 hG')
  · have hlt : (Polynomial.derivative G).natDegree < G.natDegree :=
      Polynomial.natDegree_derivative_lt fun h0 ↦ hG' (Polynomial.derivative_of_natDegree_zero h0)
    have := Nat.find_min' hex ⟨_, hG', hD, rfl⟩
    omega

/-- **Newton–Hensel normal form.** If `F(P) = 0` and `F'(P) ≠ 0` for `F ∈ K⟦t⟧[Y]`, then for
a suitable `N`, writing `P = u + t^N w` with `u` the truncation of `P` below degree `N`, the
series `w` satisfies `e w = g + t w² L(w)` with `e(0) ≠ 0`, where `e`, `g` and the coefficients
of `L` lie in every subring `R` of `K⟦t⟧` containing `t`, `u` and the coefficients of `F` and
closed under division by powers of `t`. -/
theorem exists_hensel_data_gen (F : (PowerSeries K)[X]) (P : PowerSeries K) (hF : F.eval P = 0)
    (hD : (Polynomial.derivative F).eval P ≠ 0) :
    ∃ N : ℕ, ∃ w e g : PowerSeries K, ∃ L : (PowerSeries K)[X],
      P = (PowerSeries.trunc N P : PowerSeries K) + PowerSeries.X ^ N * w ∧
      e * w = g + PowerSeries.X * w ^ 2 * L.eval w ∧ PowerSeries.coeff 0 e ≠ 0 ∧
      ∀ R : Subring (PowerSeries K), PowerSeries.X ∈ R →
        (∀ (k : ℕ) (s : PowerSeries K), PowerSeries.X ^ k * s ∈ R → s ∈ R) →
        (∀ j, F.coeff j ∈ R) → (PowerSeries.trunc N P : PowerSeries K) ∈ R →
        e ∈ R ∧ g ∈ R ∧ ∀ j, L.coeff j ∈ R := by
  -- `F'(P) = t^r D₀` with `D₀(0) ≠ 0`
  obtain ⟨r, D₀, hD₀, hDr⟩ : ∃ r : ℕ, ∃ D₀ : PowerSeries K, PowerSeries.coeff 0 D₀ ≠ 0 ∧
      (Polynomial.derivative F).eval P = PowerSeries.X ^ r * D₀ := by
    refine ⟨_, _, ?_, PowerSeries.X_pow_order_mul_divXPowOrder.symm⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.2 hD
  -- truncation `P = u + t^N w` with `N = 2 r + 1`
  obtain ⟨u, hu⟩ : ∃ u : PowerSeries K,
      u = (PowerSeries.trunc (2 * r + 1) P : PowerSeries K) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : PowerSeries.X ^ (2 * r + 1) ∣ P - u := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp [hu, PowerSeries.coeff_trunc, hm]
  have hPu : P = u + PowerSeries.X ^ (2 * r + 1) * w := by
    rw [← hw]
    ring
  -- Taylor expansion of `F` at `u`: `T = T₀ + Y (T₁ + Y Q)`
  obtain ⟨T, hT⟩ : ∃ T, T = Polynomial.taylor u F := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = T.divX.divX := ⟨_, rfl⟩
  have hTQ : T = Polynomial.C (T.coeff 0) +
      Polynomial.X * (Polynomial.C (T.coeff 1) + Polynomial.X * Q) := by
    have h1 := Polynomial.divX_mul_X_add T
    have h2 := Polynomial.divX_mul_X_add T.divX
    rw [Polynomial.coeff_divX, zero_add] at h2
    rw [hQ]
    linear_combination -h1 - Polynomial.X * h2
  obtain ⟨q, hq⟩ : ∃ q, q = Q.eval (PowerSeries.X ^ (2 * r + 1) * w) := ⟨_, rfl⟩
  have hTy : T.coeff 0 + PowerSeries.X ^ (2 * r + 1) * w *
      (T.coeff 1 + PowerSeries.X ^ (2 * r + 1) * w * q) = 0 := by
    have h1 : T.eval (PowerSeries.X ^ (2 * r + 1) * w) = 0 := by
      rw [hT, Polynomial.taylor_eval, add_comm, ← hPu]
      exact hF
    rw [hTQ] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X] at h1
    rw [← hq] at h1
    exact h1
  -- the linear coefficient: `T₁ = t^r e` with `e(0) = D₀(0) ≠ 0`
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub u P (Polynomial.derivative F)
  obtain ⟨e, he⟩ : ∃ e, e = D₀ - PowerSeries.X ^ (r + 1) * w * k := ⟨_, rfl⟩
  have ht1 : T.coeff 1 = PowerSeries.X ^ r * e := by
    rw [hT, Polynomial.taylor_coeff_one, he]
    linear_combination hk + hDr - k * hPu
  have he0 : PowerSeries.coeff 0 e ≠ 0 := by
    rw [he, map_sub, mul_assoc, PowerSeries.coeff_X_pow_mul']
    simpa using hD₀
  -- the constant coefficient: `T₀ = -t^(N + r) g`
  obtain ⟨g, hg⟩ : ∃ g, g = w * e + PowerSeries.X ^ (r + 1) * w ^ 2 * q := ⟨_, rfl⟩
  have ht0 : T.coeff 0 = -(PowerSeries.X ^ (3 * r + 1) * g) := by
    rw [hg]
    linear_combination hTy - PowerSeries.X ^ (2 * r + 1) * w * ht1
  refine ⟨2 * r + 1, w, e, g, Polynomial.C (-(PowerSeries.X ^ r)) *
    Q.comp (Polynomial.C (PowerSeries.X ^ (2 * r + 1)) * Polynomial.X), ?_, ?_, he0, ?_⟩
  · rw [← hu]
    exact hPu
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
    rw [← hq, hg]
    ring
  · intro R hX hdiv hFR huR
    rw [← hu] at huR
    have hTR : T ∈ polySubGen R := by
      rw [hT, Polynomial.taylor_apply]
      exact comp_mem_polySubGen (mem_polySubGen.2 hFR)
        (add_mem (X_mem_polySubGen R) (C_mem_polySubGen huR))
    have hQR : Q ∈ polySubGen R := by
      rw [hQ]
      exact divX_mem_polySubGen (divX_mem_polySubGen hTR)
    refine ⟨hdiv r e ?_, hdiv (3 * r + 1) g ?_, mem_polySubGen.1 ?_⟩
    · rw [← ht1]
      exact mem_polySubGen.1 hTR 1
    · rw [← neg_neg (PowerSeries.X ^ (3 * r + 1) * g), ← ht0]
      exact neg_mem (mem_polySubGen.1 hTR 0)
    · exact mul_mem (C_mem_polySubGen (neg_mem (pow_mem hX r)))
        (comp_mem_polySubGen hQR (mul_mem (C_mem_polySubGen (pow_mem hX _)) (X_mem_polySubGen R)))

end Field

section Away

variable {A : Type*} [CommRing A]

/-- The subring `A[1/c]` of `K`: the elements `x` such that `c ^ m * x` lies in (the image of)
`A` for some `m`. -/
def away (K : Type*) [Field K] [Algebra A K] (c : A) : Subring K where
  carrier := {x | ∃ m : ℕ, ∃ z : A, algebraMap A K c ^ m * x = algebraMap A K z}
  mul_mem' := by
    rintro a b ⟨m, z, hz⟩ ⟨m', z', hz'⟩
    exact ⟨m + m', z * z', by rw [map_mul, ← hz, ← hz']; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨m, z, hz⟩ ⟨m', z', hz'⟩
    refine ⟨m + m', z * c ^ m' + c ^ m * z', ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hz, ← hz']
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨m, z, hz⟩
    exact ⟨m, -z, by rw [map_neg, ← hz]; ring⟩

variable {K : Type*} [Field K] [Algebra A K]

/-- Membership in `A[1/c]`. -/
theorem mem_away {c : A} {x : K} :
    x ∈ away K c ↔ ∃ m : ℕ, ∃ z : A, algebraMap A K c ^ m * x = algebraMap A K z :=
  Iff.rfl

/-- `A[1/c] ⊆ A[1/(c k)]`. -/
theorem away_le_mul_right (c k : A) : away K c ≤ away K (c * k) := by
  rintro x ⟨m, z, hz⟩
  refine ⟨m, k ^ m * z, ?_⟩
  rw [map_mul, map_mul, map_pow, ← hz]
  ring

/-- `A[1/k] ⊆ A[1/(c k)]`. -/
theorem away_le_mul_left (c k : A) : away K k ≤ away K (c * k) := by
  rw [mul_comm]
  exact away_le_mul_right k c

variable [IsDomain A] [IsFractionRing A K]

/-- Finitely many elements of the fraction field lie in a common ring `A[1/c]` with `c ≠ 0`. -/
theorem exists_away_of_finset (s : Finset K) :
    ∃ c : A, c ≠ 0 ∧ ∀ x ∈ s, x ∈ away K c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert x s _ ih =>
    obtain ⟨c, hc, hs⟩ := ih
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
    refine ⟨c * b, mul_ne_zero hc (nonZeroDivisors.ne_zero b.2), fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · refine away_le_mul_left _ _ ⟨1, a, ?_⟩
      rw [pow_one, mul_comm]
      exact hab
    · exact away_le_mul_right _ _ (hs y hy)

/-- A nonzero element of `A[1/c]` becomes invertible in a larger ring `A[1/c']`. -/
theorem exists_inv_mem_away {c : A} (hc : c ≠ 0) {q : K} (hq : q ∈ away K c)
    (hq0 : q ≠ 0) : ∃ c' : A, c' ≠ 0 ∧ away K c ≤ away K c' ∧ q⁻¹ ∈ away K c' := by
  obtain ⟨m, z, hz⟩ := hq
  have hc' : algebraMap A K c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hc
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hz
    exact hz.elim (fun h ↦ hc' (pow_eq_zero_iff'.1 h).1) hq0
  refine ⟨c * z, mul_ne_zero hc hz0, away_le_mul_right c z, 1, c ^ (m + 1), ?_⟩
  rw [pow_one, map_mul, map_pow, ← hz]
  field_simp
  ring

end Away

end EisensteinGen

open EisensteinGen in
/-- **Eisenstein's theorem, weak form.** If a power series with coefficients in the fraction
field `K` of a domain `A` is algebraic over `K[t]`, then all its coefficients lie in `A[1/c]`
for a single nonzero `c ∈ A`. -/
theorem exists_pow_mul_coeff_mem_of_isAlgebraic {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (P : PowerSeries K) (h : IsAlgebraic K[X] P) :
    ∃ c : A, c ≠ 0 ∧ ∀ n : ℕ, ∃ m : ℕ, ∃ z : A,
      algebraMap A K c ^ m * PowerSeries.coeff n P = algebraMap A K z := by
  classical
  obtain ⟨G, hG, hG'⟩ := exists_aeval_eq_zero_aeval_derivative_ne_zero_gen h
  obtain ⟨F, hFdef⟩ : ∃ F, F = G.map (algebraMap K[X] (PowerSeries K)) := ⟨_, rfl⟩
  have hF : F.eval P = 0 := by
    rw [hFdef, Polynomial.eval_map_algebraMap]
    exact hG
  have hD : (Polynomial.derivative F).eval P ≠ 0 := by
    rw [hFdef, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact hG'
  obtain ⟨N, w, e, g, L, hPw, hwe, he0, hR⟩ := exists_hensel_data_gen F P hF hD
  obtain ⟨c₁, hc₁, hs⟩ := exists_away_of_finset (A := A)
    (G.support.biUnion (fun j ↦ (G.coeff j).coeffs) ∪ (PowerSeries.trunc N P).coeffs)
  have hpoly : ∀ p : K[X], (∀ i, p.coeff i ≠ 0 → p.coeff i ∈ away K c₁) →
      (p : PowerSeries K) ∈ seriesSubGen (away K c₁) := by
    intro p hp
    refine coe_mem_seriesSubGen fun i ↦ ?_
    by_cases hi : p.coeff i = 0
    · rw [hi]
      exact zero_mem _
    · exact hp i hi
  have hFR : ∀ j, F.coeff j ∈ seriesSubGen (away K c₁) := by
    intro j
    rw [hFdef, Polynomial.coeff_map, algebraMap_polynomial_eq_coe_gen]
    refine hpoly _ fun i hi ↦ hs _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨j, Polynomial.mem_support_iff.2 fun hj ↦ hi (by rw [hj, Polynomial.coeff_zero]),
        Polynomial.coeff_mem_coeffs hi⟩))
  have huR : (PowerSeries.trunc N P : PowerSeries K) ∈ seriesSubGen (away K c₁) :=
    hpoly _ fun i hi ↦ hs _ (Finset.mem_union_right _ (Polynomial.coeff_mem_coeffs hi))
  obtain ⟨heR, hgR, hLR⟩ := hR _ (X_mem_seriesSubGen _)
    (fun _ _ ↦ mem_seriesSubGen_of_X_pow_mul) hFR huR
  obtain ⟨c, hc, hle, hinv⟩ := exists_inv_mem_away hc₁ (mem_seriesSubGen.1 heR 0) he0
  have hw := coeff_mem_of_hensel_gen (away K c) w e g L (fun n ↦ hle (mem_seriesSubGen.1 heR n)) he0
    hinv (fun n ↦ hle (mem_seriesSubGen.1 hgR n)) (fun j n ↦ hle (mem_seriesSubGen.1 (hLR j) n)) hwe
  have hP : P ∈ seriesSubGen (away K c) := by
    rw [hPw]
    exact add_mem (seriesSubGen_mono hle huR)
      (mul_mem (pow_mem (X_mem_seriesSubGen _) N) (mem_seriesSubGen.2 hw))
  exact ⟨c, hc, fun n ↦ mem_away.1 (mem_seriesSubGen.1 hP n)⟩

end Ising3D
