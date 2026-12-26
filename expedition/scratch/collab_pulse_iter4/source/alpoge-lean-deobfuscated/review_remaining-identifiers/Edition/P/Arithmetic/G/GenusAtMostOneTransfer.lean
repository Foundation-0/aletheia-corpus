/- Reading edition
Assumes a classification of low-genus models, the quadratic genus formula and a lift
to the double cover. For function fields of genus at most one, transfers the octic
conclusion for N ≥ 7 from ℂ to algebraically closed base fields of characteristic zero.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace genus_le_one_case

theorem countable_subfield_embeds_complex {k : Type} [Field k] [CharZero k] (S : Set k) (hS : S.Countable) :
    Nonempty (Subfield.closure S →+* ℂ) := by
  set baseField17 := Subfield.closure S
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ baseField17
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℤ ℂ
  have hCountable : Cardinal.mk baseField17 ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max S).trans (max_le hS.le_aleph0 le_rfl)
  have hC : Cardinal.mk ℂ = Cardinal.mk t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht (by simp)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have hst : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← hC, Cardinal.mk_complex]
    exact ((Cardinal.mk_set_le s).trans hCountable).trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨j⟩ := hst
  have hind : AlgebraicIndependent ℤ (fun x : s => (j x : ℂ)) := ht.1.comp _ j.injective
  let R := Algebra.adjoin ℤ (Set.range (Subtype.val : s → baseField17))
  let g : R →+* ℂ := ((MvPolynomial.aeval fun x : s => (j x : ℂ)).comp
    hs.1.aevalEquiv.symm.toAlgHom).toRingHom
  have hg : Function.Injective g :=
    Function.Injective.comp (f := hs.1.aevalEquiv.symm) hind hs.1.aevalEquiv.symm.injective
  let _ : Algebra R ℂ := g.toAlgebra
  have : Module.IsTorsionFree R ℂ := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (hg (by rw [map_zero]; exact h))
    · exact Or.inr h
  have : Module.IsTorsionFree R baseField17 := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (Subtype.ext (by simpa using h))
    · exact Or.inr h
  have : Algebra.IsAlgebraic R baseField17 := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := R) (S := baseField17) (M := ℂ)).toRingHom⟩

open Polynomial IntermediateField

def ev {baseField17 K : Type} [Field baseField17] [Field K] (σ : baseField17 →+* K) (t y : K) : baseField17[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom σ t) y

def Good {baseField17 K : Type} [Field baseField17] [Field K] (σ : baseField17 →+* K) (t y : K) (cubicPoly : baseField17[X]) : Prop :=
  y ^ 2 = cubicPoly.eval₂ σ t ∧ ∀ A B : baseField17[X], A.eval₂ σ t + B.eval₂ σ t * y = 0 → A = 0 ∧ B = 0

theorem modByMonic_sq_natDegree_le {baseField17 : Type} [Field baseField17] (cubicPoly : baseField17[X]) (G : baseField17[X][X]) :
    (G %ₘ (X ^ 2 - C cubicPoly)).natDegree ≤ 1 := by
  have hm : (X ^ 2 - C cubicPoly : baseField17[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have h1 : (X ^ 2 - C cubicPoly : baseField17[X][X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    exact two_ne_zero this
  have := natDegree_modByMonic_lt G hm h1
  rw [natDegree_X_pow_sub_C] at this
  omega

theorem ev_eq_modByMonic {baseField17 K : Type} [Field baseField17] [Field K] {σ : baseField17 →+* K} {t y : K} {cubicPoly : baseField17[X]}
    (hy : y ^ 2 = cubicPoly.eval₂ σ t) (G : baseField17[X][X]) :
    ev σ t y G = ((G %ₘ (X ^ 2 - C cubicPoly)).coeff 0).eval₂ σ t +
      ((G %ₘ (X ^ 2 - C cubicPoly)).coeff 1).eval₂ σ t * y := by
  have hm : (X ^ 2 - C cubicPoly : baseField17[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hq : ev σ t y (X ^ 2 - C cubicPoly) = 0 := by simp [ev, hy]
  have hG : ev σ t y G = ev σ t y (G %ₘ (X ^ 2 - C cubicPoly)) := by
    conv_lhs => rw [← modByMonic_add_div G (X ^ 2 - C cubicPoly)]
    rw [map_add, map_mul, hq, zero_mul, add_zero]
  rw [hG]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (modByMonic_sq_natDegree_le cubicPoly G)]
  simp only [ev, map_add, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X]
  ring

theorem ev_eq_zero_iff {baseField17 K : Type} [Field baseField17] [Field K] {σ : baseField17 →+* K} {t y : K} {cubicPoly : baseField17[X]}
    (h : Good σ t y cubicPoly) (G : baseField17[X][X]) : ev σ t y G = 0 ↔ G %ₘ (X ^ 2 - C cubicPoly) = 0 := by
  rw [ev_eq_modByMonic h.1]
  constructor
  · intro h0
    obtain ⟨hA, hB⟩ := h.2 _ _ h0
    rw [eq_X_add_C_of_natDegree_le_one (modByMonic_sq_natDegree_le cubicPoly G), hA, hB]
    simp
  · intro h0
    simp [h0]

theorem target_matches {baseField17 K K' : Type} [Field baseField17] [Field K] [Field K'] {σ : baseField17 →+* K} {t y : K}
    {σ' : baseField17 →+* K'} {t' y' : K'} {cubicPoly : baseField17[X]} (h : Good σ t y cubicPoly) (h' : Good σ' t' y' cubicPoly)
    (G : baseField17[X][X]) : ev σ t y G = 0 ↔ ev σ' t' y' G = 0 := by
  rw [ev_eq_zero_iff h, ev_eq_zero_iff h']

theorem linear_independent_of_cover {k K : Type} [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : PadicCubicGrowth.QuadraticPolynomialModel f t y) (A B : k[X]) (hAB : aeval t A + aeval t B * y = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨ht, hSecondPart, -, h2⟩ := h
  have hB : B = 0 := by
    by_contra hB
    have hb : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
    have hmem : ∀ P : k[X], aeval t P ∈ k⟮t⟯ := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)
    have hy : y ∈ k⟮t⟯ := by
      have : y = -(aeval t A) / aeval t B := by
        field_simp
        linear_combination hAB
      rw [this]
      exact div_mem (neg_mem (hmem A)) (hmem B)
    have htop : k⟮t⟯ = ⊤ := by
      rw [← hSecondPart]
      refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (IntermediateField.mem_adjoin_pair_left k t y)) ?_
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro z hz
      rcases hz with rfl | hz
      · exact IntermediateField.mem_adjoin_simple_self k z
      · rw [Set.mem_singleton_iff.1 hz]; exact hy
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 htop
    omega
  subst hB
  refine ⟨?_, rfl⟩
  by_contra hA
  exact ht ⟨A, hA, by simpa using hAB⟩

theorem isGeneric_of_cover {baseField17 k K : Type} [Field baseField17] [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : PadicCubicGrowth.QuadraticPolynomialModel f t y) (φ : baseField17 →+* k) (cubicPoly : baseField17[X]) (hf : cubicPoly.map φ = f) :
    Good ((algebraMap k K).comp φ) t y cubicPoly := by
  refine ⟨?_, fun A B hAB => ?_⟩
  · rw [h.2.2.1, ← hf, aeval_def, eval₂_map]
  · rw [← eval₂_map, ← eval₂_map, ← aeval_def, ← aeval_def] at hAB
    obtain ⟨hA, hB⟩ := linear_independent_of_cover h _ _ hAB
    exact ⟨(Polynomial.map_eq_zero_iff φ.injective).1 hA,
      (Polynomial.map_eq_zero_iff φ.injective).1 hB⟩

theorem ev_map_eq_ev_comp {baseField17 k K : Type} [Field baseField17] [Field k] [Field K] (τ : k →+* K) (φ : baseField17 →+* k)
    (t y : K) (G : baseField17[X][X]) : ev τ t y (G.map (mapRingHom φ)) = ev (τ.comp φ) t y G := by
  simp only [ev, coe_eval₂RingHom, eval₂_map]
  congr 1
  ext P
  · simp
  · simp

theorem octic_form_map {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (u : Fin 4 → R) :
    planeOcticForm (fun i => g (u i)) = g (planeOcticForm u) := by
  simp only [planeOcticForm, octicAuxiliaryPolynomial, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem octic_form_mul {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    planeOcticForm (fun i => c * u i) = c ^ 8 * planeOcticForm u := by
  simp only [planeOcticForm, octicAuxiliaryPolynomial]
  ring

theorem scale_transfer_props {k L : Type} [Field k] [Field L] [Algebra k L] (N : ℕ) (a b : Fin 4 → L) (lam : L)
    (hl : lam ≠ 0) (hab : ∀ i, a i = lam * b i) :
    (HasTranscendentalRatio k a → HasTranscendentalRatio k b) ∧ ((NondegenerateZeroSum fun i => a i ^ N) → NondegenerateZeroSum fun i => b i ^ N) ∧
      ((OnPermutedOctic fun i => b i ^ N) → OnPermutedOctic fun i => a i ^ N) := by
  have hN : lam ^ N ≠ 0 := pow_ne_zero _ hl
  have hp : ∀ i, a i ^ N = lam ^ N * b i ^ N := fun i => by rw [hab, mul_pow]
  refine ⟨fun ⟨i, j, h⟩ => ⟨i, j, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩, fun ⟨j, h⟩ => ⟨j, ?_⟩⟩
  · by_cases hb : b j = 0
    · exfalso
      apply h
      rw [hab j, hb, mul_zero, div_zero]
      exact isAlgebraic_zero
    · rwa [hab i, hab j, mul_div_mul_left _ _ hl] at h
  · have : ∑ i, a i ^ N = lam ^ N * ∑ i, b i ^ N := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hp i
    rw [this] at h1
    exact (mul_eq_zero.1 h1).resolve_left hN
  · intro i hi
    apply h2 i
    beta_reduce at hi ⊢
    rw [hp, hi, mul_zero]
  · intro i j hij hs
    apply h3 i j hij
    beta_reduce at hs ⊢
    rw [hp, hp, ← mul_add, hs, mul_zero]
  · have : (fun i => a i ^ N) ∘ swapOneSucc j =
        fun i => lam ^ N * ((fun i => b i ^ N) ∘ swapOneSucc j) i := by
      ext i
      simp [hp]
    rw [this, octic_form_mul, h, mul_zero]

theorem transfer {baseField17 k L L' R : Type} [Field baseField17] [Field k] [Field L] [Algebra k L] [Field L']
    [Algebra ℂ L'] [CommRing R] [Algebra baseField17 R] (φ : R →+* L) (ψ : R →+* L') (σ : baseField17 →+* k)
    (e : baseField17 →+* ℂ) (hφ : ∀ c, φ (algebraMap baseField17 R c) = algebraMap k L (σ c))
    (hψ : ∀ c, ψ (algebraMap baseField17 R c) = algebraMap ℂ L' (e c))
    (hZeroIff4 : ∀ r, φ r = 0 ↔ ψ r = 0)
    (hScalar7 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0)
    (hC : IsCurveFunctionField ℂ L') (hg : genus2 ℂ L' ≤ 1) (hP : LowGenusPowerOcticOver ℂ) (N : ℕ) (hN : 7 ≤ N)
    (α : Fin 4 → R) (hm : HasTranscendentalRatio k fun i => φ (α i)) (hp : NondegenerateZeroSum fun i => φ (α i) ^ N) :
    OnPermutedOctic fun i => φ (α i) ^ N := by
  have hk : ∀ r r', φ r = φ r' ↔ ψ r = ψ r' := fun r r' => by
    rw [← sub_eq_zero, ← map_sub, hZeroIff4, map_sub, sub_eq_zero]
  obtain ⟨h1, h2, h3⟩ := hp
  have hp' : NondegenerateZeroSum fun i => ψ (α i) ^ N := by
    refine ⟨?_, fun i hi => h2 i ?_, fun i j hij hs => h3 i j hij ?_⟩
    · have : φ (∑ i, α i ^ N) = 0 := by simpa using h1
      simpa using (hZeroIff4 _).1 this
    · have : ψ (α i ^ N) = 0 := by simpa using hi
      simpa using (hZeroIff4 _).2 this
    · have : ψ (α i ^ N + α j ^ N) = 0 := by simpa using hs
      simpa using (hZeroIff4 _).2 this
  have hm' : HasTranscendentalRatio ℂ fun i => ψ (α i) := by
    obtain ⟨i, j, hij⟩ := hm
    refine ⟨i, j, fun halg => hij ?_⟩
    obtain ⟨c, hc⟩ := hC.2 _ halg
    have hj : ψ (α j) ≠ 0 := fun h0 =>
      hp'.2.1 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    have hr : ψ (α i) = algebraMap ℂ L' c * ψ (α j) := by rw [hc, div_mul_cancel₀ _ hj]
    obtain ⟨c0, rfl⟩ := hScalar7 _ _ _ hj hr
    have : ψ (α i) = ψ (algebraMap baseField17 R c0 * α j) := by rw [map_mul, hψ, hr]
    rw [← hk, map_mul, hφ] at this
    have hj' : φ (α j) ≠ 0 := fun h0 => h2 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    beta_reduce
    rw [this, mul_div_cancel_right₀ _ hj']
    exact isAlgebraic_algebraMap _
  obtain ⟨j, hj⟩ := hP L' N (fun i => ψ (α i)) hN hC hg hm' hp'
  refine ⟨j, ?_⟩
  have key : ∀ {S : Type} [CommRing S] (g : R →+* S), planeOcticForm ((fun i => g (α i) ^ N) ∘ swapOneSucc j) =
      g (planeOcticForm ((fun i => α i ^ N) ∘ swapOneSucc j)) := by
    intro S _ g
    rw [← octic_form_map]
    congr 1
    ext i
    simp
  rw [key] at hj ⊢
  exact (hZeroIff4 _).2 hj

theorem scalar_descends {baseField17 : Type} [Field baseField17] (e : baseField17 →+* ℂ) (P Q : baseField17[X]) (c : ℂ) (hQ : Q ≠ 0)
    (h : P.map e = C c * Q.map e) : ∃ c0, c = e c0 := by
  obtain ⟨n, hn⟩ : ∃ n, Q.coeff n ≠ 0 := by
    by_contra h'
    exact hQ (Polynomial.ext fun n => by simpa using not_exists_not.1 h' n)
  refine ⟨P.coeff n / Q.coeff n, ?_⟩
  have := congrArg (fun p => p.coeff n) h
  simp only [coeff_map, coeff_C_mul] at this
  rw [map_div₀, this, mul_div_cancel_right₀ _ ((map_ne_zero e).2 hn)]

theorem ratio_scalar_descends {baseField17 L' : Type} [Field baseField17] [Field L'] [Algebra ℂ L'] (e : baseField17 →+* ℂ) (cubicPoly : baseField17[X])
    {t' y' : L'} (hD : PadicCubicGrowth.QuadraticPolynomialModel (cubicPoly.map e) t' y') (r s : baseField17[X][X]) (c : ℂ)
    (hs : ev ((algebraMap ℂ L').comp e) t' y' s ≠ 0)
    (h : ev ((algebraMap ℂ L').comp e) t' y' r =
      algebraMap ℂ L' c * ev ((algebraMap ℂ L').comp e) t' y' s) : ∃ c0, c = e c0 := by
  have hy : y' ^ 2 = cubicPoly.eval₂ ((algebraMap ℂ L').comp e) t' := (isGeneric_of_cover hD e cubicPoly rfl).1
  rw [ev_eq_modByMonic hy] at h hs
  rw [ev_eq_modByMonic hy] at h
  generalize (r %ₘ (X ^ 2 - C cubicPoly)).coeff 0 = A1 at h
  generalize (r %ₘ (X ^ 2 - C cubicPoly)).coeff 1 = rCoeffOne at h
  generalize (s %ₘ (X ^ 2 - C cubicPoly)).coeff 0 = A2 at h hs
  generalize (s %ₘ (X ^ 2 - C cubicPoly)).coeff 1 = sCoeffOne at h hs
  simp only [← eval₂_map, ← aeval_def] at h hs
  have := linear_independent_of_cover hD (A1.map e - C c * A2.map e) (rCoeffOne.map e - C c * sCoeffOne.map e) (by
    simp only [map_sub, map_mul, aeval_C]
    linear_combination h)
  by_cases hA : A2 = 0
  · have hB : sCoeffOne ≠ 0 := by
      rintro rfl
      apply hs
      simp [hA]
    exact scalar_descends e rCoeffOne sCoeffOne c hB (sub_eq_zero.1 this.2)
  · exact scalar_descends e A1 A2 c hA (sub_eq_zero.1 this.1)

theorem exists_complex_cover {baseField17 : Type} [Field baseField17] (e : baseField17 →+* ℂ) (cubicPoly : baseField17[X]) (hsq : Squarefree (cubicPoly.map e))
    (hDegThree2 : (cubicPoly.map e).natDegree = 3) (hGenusFormula : QuadraticModelGenusFormula) (hCoverLift : CurveFunctionFieldLift) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (t' y' : L'), IsCurveFunctionField ℂ L' ∧
      genus2 ℂ L' ≤ 1 ∧ PadicCubicGrowth.QuadraticPolynomialModel (cubicPoly.map e) t' y' := by
  obtain ⟨L', _, _, t', y', hC, hD⟩ := hCoverLift ℂ (cubicPoly.map e) hsq (by omega)
  refine ⟨L', _, _, t', y', hC, ?_, hD⟩
  rw [hGenusFormula ℂ L' (cubicPoly.map e) t' y' hsq (by omega) hD, hDegThree2]

theorem adjoin_eq_ev {k L : Type} [Field k] [Field L] [Algebra k L] (t y : L) (z : L)
    (hz : z ∈ Algebra.adjoin k {t, y}) : ∃ G : k[X][X], z = ev (algebraMap k L) t y G := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [ev]⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨X, by simp [ev]⟩
  | algebraMap r => exact ⟨C (C r), by simp [ev]⟩
  | add x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G + H, by rw [map_add]⟩
  | mul x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G * H, by rw [map_mul]⟩

theorem exists_quotient_repr {k L : Type} [Field k] [Field L] [Algebra k L] {f : k[X]} {t y : L}
    (hD : PadicCubicGrowth.QuadraticPolynomialModel f t y) (x : L) : ∃ G D : k[X][X],
      x = ev (algebraMap k L) t y G / ev (algebraMap k L) t y D := by
  have hx : x ∈ k⟮t, y⟯ := by rw [hD.2.1]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  obtain ⟨G, rfl⟩ := adjoin_eq_ev t y r hr
  obtain ⟨D, rfl⟩ := adjoin_eq_ev t y s hs
  exact ⟨G, D, rfl⟩

theorem common_denominator {A L : Type} [CommRing A] [Field L] (g : A →+* L) (a : Fin 4 → L)
    (h0 : ∀ i, a i ≠ 0) (hr : ∀ i, ∃ r s, a i = g r / g s) :
    ∃ (lam : L) (G : Fin 4 → A), lam ≠ 0 ∧ ∀ i, a i = lam * g (G i) := by
  choose r s hrs using hr
  have hs : ∀ i, g (s i) ≠ 0 := fun i h => h0 i (by rw [hrs i, h, div_zero])
  have hP : ∀ i, ∏ j ∈ Finset.univ.erase i, g (s j) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun j _ => hs j
  refine ⟨(∏ j, g (s j))⁻¹, fun i => r i * ∏ j ∈ Finset.univ.erase i, s j,
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hs j), fun i => ?_⟩
  rw [hrs i, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => g (s j))
    (Finset.mem_univ i)]
  have := hs i
  have := hP i
  field_simp

theorem poly_descends_subfield {k : Type} [Field k] (baseField17 : Subfield k) (P : k[X]) (h : ∀ n, P.coeff n ∈ baseField17) :
    ∃ P0 : baseField17[X], P0.map baseField17.subtype = P := by
  have : P ∈ lifts baseField17.subtype := (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩
  exact (mem_lifts _).1 this

theorem bipoly_descends_subfield {k : Type} [Field k] (baseField17 : Subfield k) (G : k[X][X])
    (h : ∀ n m, (G.coeff n).coeff m ∈ baseField17) :
    ∃ gens10 : baseField17[X][X], gens10.map (mapRingHom baseField17.subtype) = G := by
  have : G ∈ lifts (mapRingHom baseField17.subtype) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := poly_descends_subfield baseField17 (G.coeff n) (h n)
    exact ⟨P, hP⟩
  exact (mem_lifts _).1 this

theorem trivial_of_elliptic_cover (hNullstellensatz11 : QuadraticModelGenusFormula) (hPeriod14 : CurveFunctionFieldLift) (hLowGenus : LowGenusPowerOcticOver ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (f : k[X])
    (t y : L) (hsq : Squarefree f) (hDegThree2 : f.natDegree = 3) (hD : PadicCubicGrowth.QuadraticPolynomialModel f t y)
    (hm : HasTranscendentalRatio k a) (hp : NondegenerateZeroSum fun i => a i ^ N) : OnPermutedOctic fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  obtain ⟨lam, G, hl, hG⟩ := common_denominator (ev (algebraMap k L) t y) a h0 (fun i => exists_quotient_repr hD (a i))
  set S : Set k := Set.range (fun p : Fin 4 × ℕ × ℕ => ((G p.1).coeff p.2.1).coeff p.2.2) ∪
    Set.range f.coeff
  have hS : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  set baseField17 := Subfield.closure S
  obtain ⟨e⟩ := countable_subfield_embeds_complex S hS
  have hmem : ∀ x ∈ S, x ∈ baseField17 := fun x hx => Subfield.subset_closure hx
  choose gens10 hMapToG using fun i =>
    bipoly_descends_subfield baseField17 (G i) fun n m => hmem _ (Set.mem_union_left _ ⟨(i, n, m), rfl⟩)
  obtain ⟨cubicPoly, hSpec⟩ := poly_descends_subfield baseField17 f fun n => hmem _ (Set.mem_union_right _ ⟨n, rfl⟩)
  have hsep : cubicPoly.Separable := (separable_map baseField17.subtype).1
    (hSpec ▸ PerfectField.separable_iff_squarefree.2 hsq)
  have hPolyProp : Squarefree (cubicPoly.map e) := ((separable_map e).2 hsep).squarefree
  have hMapDegree3 : (cubicPoly.map e).natDegree = 3 := by
    rw [natDegree_map, ← natDegree_map baseField17.subtype, hSpec, hDegThree2]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := exists_complex_cover e cubicPoly hPolyProp hMapDegree3 hNullstellensatz11 hPeriod14
  have hGeneric := isGeneric_of_cover hD baseField17.subtype cubicPoly hSpec
  have hGenericAux3 := isGeneric_of_cover hD' e cubicPoly rfl
  have hb : ∀ i, a i = lam * ev ((algebraMap k L).comp baseField17.subtype) t y (gens10 i) := fun i => by
    rw [hG i, ← hMapToG i, ev_map_eq_ev_comp]
  obtain ⟨s1, s2, hTransfer69⟩ := scale_transfer_props (k := k) N a _ lam hl hb
  refine hTransfer69 (transfer (ev ((algebraMap k L).comp baseField17.subtype) t y)
    (ev ((algebraMap ℂ L').comp e) t' y') baseField17.subtype e ?_ ?_ (target_matches hGeneric hGenericAux3) (ratio_scalar_descends e cubicPoly hD')
    hC hg hLowGenus N hN gens10 (s1 hm) (s2 hp))
  · intro c
    simp [ev, Polynomial.algebraMap_apply]
  · intro c
    simp [ev, Polynomial.algebraMap_apply]

theorem trivial_of_rational (hNullstellensatz11 : QuadraticModelGenusFormula) (hPeriod14 : CurveFunctionFieldLift) (hLowGenus : LowGenusPowerOcticOver ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (t : L)
    (ht : k⟮t⟯ = ⊤) (hm : HasTranscendentalRatio k a) (hp : NondegenerateZeroSum fun i => a i ^ N) :
    OnPermutedOctic fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  have hMemAdjoin : ∀ x : L, x ∈ k⟮t⟯ := fun x => by rw [ht]; trivial
  have hTranscendental : Transcendental k t := by
    intro halg
    have := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    obtain ⟨i, j, hij⟩ := hm
    apply hij
    exact IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨_, hMemAdjoin (a i / a j)⟩ : k⟮t⟯))
  have hrep : ∀ i, ∃ r s : k[X], a i = eval₂RingHom (algebraMap k L) t r /
      eval₂RingHom (algebraMap k L) t s := fun i => by
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 (hMemAdjoin (a i))
    exact ⟨r, s, by rw [hrs, aeval_def, aeval_def]; rfl⟩
  obtain ⟨lam, G, hl, hG⟩ := common_denominator (eval₂RingHom (algebraMap k L) t) a h0 hrep
  set S : Set k := Set.range (fun p : Fin 4 × ℕ => (G p.1).coeff p.2)
  have hS : S.Countable := Set.countable_range _
  set baseField17 := Subfield.closure S
  obtain ⟨e⟩ := countable_subfield_embeds_complex S hS
  choose gens10 hGNonneg using fun i => poly_descends_subfield baseField17 (G i) fun n => Subfield.subset_closure ⟨(i, n), rfl⟩
  set cubicPoly : baseField17[X] := X ^ 3 - C 1
  have hfC : cubicPoly.map e = X ^ 3 - C 1 := by simp [cubicPoly]
  have hPolyProp : Squarefree (cubicPoly.map e) := by
    rw [hfC]
    exact (separable_X_pow_sub_C (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  have hMapDegree3 : (cubicPoly.map e).natDegree = 3 := by rw [hfC, natDegree_X_pow_sub_C]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := exists_complex_cover e cubicPoly hPolyProp hMapDegree3 hNullstellensatz11 hPeriod14
  have hGenericAux3 := isGeneric_of_cover hD' e cubicPoly rfl
  let φ : baseField17[X] →+* L := eval₂RingHom ((algebraMap k L).comp baseField17.subtype) t
  let ψ : baseField17[X] →+* L' := eval₂RingHom ((algebraMap ℂ L').comp e) t'
  have hb : ∀ i, a i = lam * φ (gens10 i) := fun i => by
    rw [hG i, ← hGNonneg i]
    simp [φ, eval₂_map]
  have hZeroIff4 : ∀ r, φ r = 0 ↔ ψ r = 0 := by
    intro r
    have h1 : φ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        by_contra hr
        apply hTranscendental
        refine ⟨r.map baseField17.subtype, (Polynomial.map_ne_zero_iff baseField17.subtype.injective).2 hr, ?_⟩
        rw [aeval_def, eval₂_map]
        exact h
      · rintro rfl
        simp
    have h2 : ψ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        exact (hGenericAux3.2 r 0 (by simpa [ψ] using h)).1
      · rintro rfl
        simp
    rw [h1, h2]
  have hScalar7 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0 :=
    fun r s c hs h => ratio_scalar_descends e cubicPoly hD' (C r) (C s) c (by simpa [ev, ψ] using hs)
      (by simpa [ev, ψ] using h)
  obtain ⟨s1, s2, hTransfer69⟩ := scale_transfer_props (k := k) N a _ lam hl hb
  exact hTransfer69 (transfer φ ψ baseField17.subtype e (fun c => by simp [φ]) (fun c => by simp [ψ]) hZeroIff4 hScalar7
    hC hg hLowGenus N hN gens10 (s1 hm) (s2 hp))

end genus_le_one_case

theorem genus_le_one_case : LowGenusOcticFromComplexCase := by
  intro hFirstHyp hNullstellensatz11 hPeriod14 hLowGenus k _ _ _ L _ _ N a hN hCurveField hgen hm hp
  rcases hFirstHyp k L hCurveField hgen with ⟨t, ht⟩ | ⟨f, t, y, hsq, hDegThree2, hD⟩
  · exact genus_le_one_case.trivial_of_rational hNullstellensatz11 hPeriod14 hLowGenus N a hN t ht hm hp
  · exact genus_le_one_case.trivial_of_elliptic_cover hNullstellensatz11 hPeriod14 hLowGenus N a hN f t y hsq hDegThree2 hD hm hp

end ArithmeticCore.PlaneOctic2
