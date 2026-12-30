module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.NormalFields.Directions
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open AbcNumberFields.V.Sharp (absAt)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem exists_slope_eq_sum {S : Type} [Field S] (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → S, ∀ z, 𝒮.slope c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => evalRoot c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    evalRoot c t ϑ (Polynomial.derivative f) * evalRoot c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      evalRoot c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [Sheet.slope, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem exists_logSlope_eq_sum {S : Type} [Field S] (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → S, ∀ z, 𝒮.logSlope c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := exists_slope_eq_sum 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := exists_slope_eq_sum 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / evalRoot c t ϑ (𝒮.A l) - D' k / evalRoot c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [Sheet.logSlope, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_elim_mul {S : Type} [CommRing S] (L : γ ⊕ Fin s → S) (u : γ → S) (y : Fin s → S) :
    ∑ k, Sum.elim u y k * L k = ∑ k, u k * L (.inl k) + ∑ j, y j * L (.inr j) := by
  rw [Fintype.sum_sum_type]; rfl

theorem absAt_pos (w : Option Nat.Primes) {q : ℚ} (hq : q ≠ 0) : 0 < absAt w q := by
  rcases w with _ | p
  · simpa [absAt] using hq
  · have : Fact p.1.Prime := ⟨p.2⟩
    simp only [absAt, Option.elim]
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg q) (padicNorm.nonzero hq).symm

theorem absAt_zero (w : Option Nat.Primes) : absAt w 0 = 0 := by
  rcases w with _ | p <;> simp [absAt]

theorem normal_of_directions (𝓛 : Locus σ r) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (hAt : 𝓛.At x V A) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (hρ : ∀ i, 𝓛.ρ i = rename .inr (ρ i)) (𝒮 : Sheet γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ)
    (hcoord : 𝒮.coord c (fun i => x (.inl (𝓛.e i))) ϑ = x)
    (hA : ∀ j l, 𝒮.logSlope c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l)
    (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ) (h0 : 0 < m₀) (h1 : 0 < m₁) (Λ : ℝ) (hΛ : Real.log (m₀ * m₁) ≤ Λ)
    (hspan : 𝒮.Spanning c (fun i => x (.inl (𝓛.e i))) ϑ fun b k => (z' b k : ℚ))
    (hdir : ∀ b, 𝒮.Tangential ρ c (fun i => x (.inl (𝓛.e i))) ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.minor c (fun i => x (.inl (𝓛.e i))) ϑ I ≠ 0 →
        (∀ I', absAt w (𝒮.minor c (fun i => x (.inl (𝓛.e i))) ϑ I') ≤
          absAt w (𝒮.minor c (fun i => x (.inl (𝓛.e i))) ϑ I)) →
        (∀ j, 𝒮.logSlope c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          absAt w (m₀ * 𝒮.logSlope c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) l) ≤
            w.elim (m₀ * m₁ : ℝ) fun _ => 1) :
    𝓛.Normal x A (fun b l => x l * 𝒮.logSlope c (fun i => x (.inl (𝓛.e i))) ϑ
      (Sum.elim (fun k => (z' b k : ℚ)) 0) l) Λ := by
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with ht
  choose L hL using fun l => exists_logSlope_eq_sum 𝒮 c t ϑ l
  have hx := hAt.ne_zero
  have hAL : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, sum_elim_mul] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → ℚ) l,
      x l * 𝒮.logSlope c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.logSlope c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, sum_elim_mul, hAL, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hminor : ∀ I, 𝒮.minor c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [Sheet.minor]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.minor c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have hone : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, hAt.dual']
    rw [hminor, hone, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  refine ⟨fun b i => ?_, fun zv => ?_, m₀, m₁, h0, h1, hΛ, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [hcoord] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [AbcNumberFields.V.evalAt, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', hyy⟩ := hspan fun i => zv i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := hyy i
    rw [hL, sum_elim_mul, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, sum_elim_mul, hAL, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, -, hImax⟩ := Finset.exists_max_image Finset.univ (fun I => absAt w (𝒮.minor c t ϑ I))
      ⟨_, Finset.mem_univ (fun i => Sum.inl (𝓛.e i))⟩
    have hI : 𝒮.minor c t ϑ I ≠ 0 := by
      intro hzero
      have h := hImax _ (Finset.mem_univ (fun i => .inl (𝓛.e i)))
      simp only [hzero, absAt_zero] at h
      exact absurd h (not_le.2 (absAt_pos w hI₀))
    refine ⟨I, fun hdet => hI (by rw [hminor, hdet, mul_zero]), fun b y hzero l => ?_⟩
    have key := (hdir b).2 w I y hI (fun I' => hImax I' (Finset.mem_univ _)) (fun j => ?_) l
    · simp only [Pi.add_apply] at key ⊢
      rwa [hsplit, mul_div_cancel_left₀ _ (hx l)]
    · have h := hzero j
      simp only [Pi.add_apply] at h
      rw [hsplit] at h
      exact (mul_eq_zero.1 h).resolve_left (hx _)

end AbcNumberFields.Extra.Towers.Normal.NormalFields.Directions
