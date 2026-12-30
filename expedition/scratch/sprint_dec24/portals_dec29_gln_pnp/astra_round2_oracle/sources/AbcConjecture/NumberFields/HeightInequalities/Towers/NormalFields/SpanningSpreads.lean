module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetStatements
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SpanningDirections
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.ModelAtGenericPoint

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal
open MvPolynomial AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws
open Fintype (card)
open scoped Matrix

namespace SpanningSpreads

theorem det_mul_eq_sum {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (P : Matrix ι κ R) (Q : Matrix κ ι R) :
    (P * Q).det = ∑ J : ι → κ, (∏ i, P i (J i)) * (Q.submatrix J id).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl κ)) _ _ fun J => ?_
  have h := (Equiv.prod_comp p (fun i => P i (J (p.symm i)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r))

def coeffDeriv (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  f.sum fun n b => Polynomial.monomial n (pderiv k b)

omit [Fintype γ] in
theorem coeff_coeffDeriv (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (n : ℕ) :
    (coeffDeriv k f).coeff n = pderiv k (f.coeff n) := by
  simp only [coeffDeriv, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]

theorem boundedPoly_mono {τ : Type} {g g' : ℕ} {f : Polynomial (MvPolynomial τ ℤ)} (hg : g ≤ g')
    (hf : BoundedPoly g f) : BoundedPoly g' f :=
  ⟨hf.1.trans hg, fun k => bounded_mono hg (hf.2 k)⟩

omit [Fintype γ] in
theorem boundedPoly_coeffDeriv {g : ℕ} {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : BoundedPoly g f)
    (k : γ ⊕ Fin s) : BoundedPoly (2 * g) (coeffDeriv k f) := by
  refine ⟨?_, fun n => by rw [coeff_coeffDeriv]; exact bounded_pderiv (hf.2 n) k⟩
  refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_).trans (hf.1.trans (by omega))
  rw [coeff_coeffDeriv, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem bounded_sub {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add hP (bounded_neg hQ)

def numer (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  Polynomial.derivative 𝒮.W * (coeffDeriv k (𝒮.A l) * 𝒮.B - coeffDeriv k 𝒮.B * 𝒮.A l) -
    coeffDeriv k 𝒮.W * (Polynomial.derivative (𝒮.A l) * 𝒮.B - Polynomial.derivative 𝒮.B * 𝒮.A l)

def denom {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S :=
  evalRoot c t ϑ (𝒮.A l) * evalRoot c t ϑ 𝒮.B * evalRoot c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem denom_ne_zero {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular c t ϑ)
    (l : σ ⊕ Fin r) : denom 𝒮 c t ϑ l ≠ 0 := by
  obtain ⟨-, hW, hco⟩ := hreg
  have h := div_ne_zero_iff.1 (hco l)
  exact mul_ne_zero (mul_ne_zero h.1 h.2) hW

omit [Fintype σ] [DecidableEq σ] in
theorem logSlope_eq {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular c t ϑ)
    (w : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ w l = (∑ k, w k * evalRoot c t ϑ (numer 𝒮 k l)) / denom 𝒮 c t ϑ l := by
  obtain ⟨-, hW, hco⟩ := hreg
  obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hco l)
  rw [SpanningDirections.logSlope_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [SpanningDirections.slopeAt, numer, denom, evalRoot, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    coeffDeriv] at hA hB hW ⊢
  field_simp
  ring

def scaled {S : Type} [Field S] {n : ℕ} (c : γ → S) (t : Fin s → S) (ϑ : S) (z : Fin n → γ → S) :
    Matrix σ (Fin n ⊕ Fin s) S :=
  Matrix.of fun i => Sum.elim (fun b => ∑ k, z b k * evalRoot c t ϑ (numer 𝒮 (.inl k) (.inl i)))
    fun j => evalRoot c t ϑ (numer 𝒮 (.inr j) (.inl i))

omit [Fintype σ] [DecidableEq σ] in
theorem logSlope_combination {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S}
    (hreg : 𝒮.Regular c t ϑ) (z : Fin n → γ → S) (y' : Fin n → S) (y : Fin s → S) (i : σ) :
    𝒮.logSlope c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i) =
      (scaled 𝒮 c t ϑ z *ᵥ Sum.elim y' y) i / denom 𝒮 c t ϑ (.inl i) := by
  rw [logSlope_eq 𝒮 hreg]
  congr 1
  simp only [Matrix.mulVec, dotProduct, scaled, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem spanning_iff {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular c t ϑ)
    (z : Fin n → γ → S) :
    𝒮.Spanning c t ϑ z ↔ ∃ J : σ → Fin n ⊕ Fin s, ((scaled 𝒮 c t ϑ z).submatrix id J).det ≠ 0 := by
  have hD := denom_ne_zero 𝒮 hreg
  constructor
  · intro hspan
    choose y y' hy using fun i' => hspan (Pi.single i' 1)
    let R : Matrix (Fin n ⊕ Fin s) σ S := Matrix.of fun col i' => Sum.elim (y' i') (y i') col
    have hMR : scaled 𝒮 c t ϑ z * R = Matrix.diagonal fun i => denom 𝒮 c t ϑ (.inl i) := by
      ext i i'
      have h1 := hy i' i
      rw [logSlope_combination 𝒮 hreg, eq_div_iff (hD _)] at h1
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      change (scaled 𝒮 c t ϑ z *ᵥ Sum.elim (y' i') (y i')) i = _
      rw [← h1, Pi.single_apply]
      split_ifs <;> simp
    have hdet : (scaled 𝒮 c t ϑ z * R).det ≠ 0 := by
      rw [hMR, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hD _
    by_contra hall
    push Not at hall
    apply hdet
    rw [← Matrix.det_transpose, Matrix.transpose_mul, det_mul_eq_sum]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose, hall J, mul_zero]
  · rintro ⟨J, hJ⟩ v
    set P := (scaled 𝒮 c t ϑ z).submatrix id J
    set u := P⁻¹ *ᵥ fun i => v i * denom 𝒮 c t ϑ (.inl i)
    let x : Fin n ⊕ Fin s → S := fun col => ∑ i, if J i = col then u i else 0
    have hx : scaled 𝒮 c t ϑ z *ᵥ x = P *ᵥ u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, x, P, Matrix.submatrix_apply, id, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_ite_eq]; simp
    have hu : P *ᵥ u = fun i => v i * denom 𝒮 c t ϑ (.inl i) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hJ), Matrix.one_mulVec]
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [logSlope_combination 𝒮 hreg, Sum.elim_comp_inl_inr, hx, hu, mul_div_cancel_right₀ _ (hD _)]

def entry (n : ℕ) (i : σ) : Fin n ⊕ Fin s → MvPolynomial (Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s)) ℤ :=
  Sum.elim (fun b => ∑ k : γ, X (some (.inl (.inr (b, k)))) *
      rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (numer 𝒮 (.inl k) (.inl i))))
    fun j => rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (numer 𝒮 (.inr j) (.inl i)))

def minorPoly {n : ℕ} (J : σ → Fin n ⊕ Fin s) : Polynomial (MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ _ (Matrix.of fun i j => entry 𝒮 n i (J j)).det

theorem evalRoot_minorPoly {S : Type} [Field S] {n : ℕ} (c : γ → S) (z : Fin n → γ → S) (t : Fin s → S) (ϑ : S)
    (J : σ → Fin n ⊕ Fin s) :
    evalRoot (Sum.elim c fun p => z p.1 p.2) t ϑ (minorPoly 𝒮 J) = ((scaled 𝒮 c t ϑ z).submatrix id J).det := by
  rw [minorPoly, Fibre.ModelAtGenericPoint.evalRoot_optionEquivLeft, AlgHom.map_det]
  congr 1
  ext i j
  have hv : (fun o : Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s) => o.elim ϑ (Sum.elim (Sum.elim c fun p => z p.1 p.2) t)) ∘
      Option.map (Sum.map Sum.inl id) = fun o => o.elim ϑ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | k <;> rfl
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id]
  rcases J j with b | j' <;>
    simp [entry, scaled, aeval_rename, hv, Fibre.ModelAtGenericPoint.aeval_symm_optionEquivLeft]

theorem boundedPoly_map_rename {τ τ' : Type} {g : ℕ} (e : τ → τ') {f : Polynomial (MvPolynomial τ ℤ)}
    (hf : BoundedPoly g f) : BoundedPoly g (f.map (rename e).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans hf.1, fun k => by
    rw [Polynomial.coeff_map]
    exact bounded_rename (hf.2 k) e⟩

omit [Fintype σ] [DecidableEq σ] in
theorem bounded_numer {g : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.Size ρ g) (k : γ ⊕ Fin s)
    (l : σ ⊕ Fin r) : Bounded (12 * g + 5) ((optionEquivLeft ℤ _).symm (numer 𝒮 k l)) := by
  obtain ⟨-, hW, hB, hA, -⟩ := hsize
  have exists_opens_agree_mem : ∀ f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), BoundedPoly (2 * g) f →
      Bounded (4 * g + 1) ((optionEquivLeft ℤ _).symm f) := fun f hf =>
    bounded_mono (by omega) (Fibre.ModelAtGenericPoint.bounded_symm_optionEquivLeft hf)
  have hdW := exists_opens_agree_mem _ (Fibre.ModelAtGenericPoint.boundedPoly_derivative hW)
  have hdA := exists_opens_agree_mem _ (Fibre.ModelAtGenericPoint.boundedPoly_derivative (hA l))
  have hdB := exists_opens_agree_mem _ (Fibre.ModelAtGenericPoint.boundedPoly_derivative hB)
  have hkW := exists_opens_agree_mem _ (boundedPoly_coeffDeriv hW k)
  have hkA := exists_opens_agree_mem _ (boundedPoly_coeffDeriv (hA l) k)
  have hkB := exists_opens_agree_mem _ (boundedPoly_coeffDeriv hB k)
  have hA' := exists_opens_agree_mem _ (boundedPoly_mono (by omega) (hA l))
  have hB' := exists_opens_agree_mem _ (boundedPoly_mono (by omega) hB)
  rw [numer]
  simp only [map_sub, map_mul]
  exact bounded_mono (by omega) (bounded_sub (bounded_mul hdW (bounded_sub (bounded_mul hkA hB') (bounded_mul hkB hA')))
    (bounded_mul hkW (bounded_sub (bounded_mul hdA hB') (bounded_mul hdB hA'))))

theorem boundedPoly_minorPoly {g n : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.Size ρ g)
    (J : σ → Fin n ⊕ Fin s) : BoundedPoly (card σ * (13 * g + 6 + card σ)) (minorPoly 𝒮 J) := by
  refine boundedPoly_optionEquivLeft (bounded_det _ fun i j => ?_)
  simp only [Matrix.of_apply]
  rcases J j with b | j'
  · refine bounded_mono ?_ (bounded_sum Finset.univ _ fun k _ =>
      bounded_mul (bounded_X _) (bounded_rename (bounded_numer 𝒮 hsize _ _) _))
    have := hsize.1
    rw [Finset.card_univ]
    omega
  · exact bounded_mono (by omega) (bounded_rename (bounded_numer 𝒮 hsize _ _) _)

def specialise {n : ℕ} (z : Fin n → γ → ℤ) :
    MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ Fin s) ℤ :=
  eval₂Hom C (Sum.elim (Sum.elim (fun k => X (.inl k)) fun p => C (z p.1 p.2)) fun j => X (.inr j))

omit [Fintype γ] in
theorem evalAt_specialise {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) (c : γ → S) (t : Fin s → S) :
    (evalAt c t).comp (specialise z) = evalAt (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t := by
  refine MvPolynomial.ringHom_ext (fun m => by simp [specialise, evalAt]) fun i => ?_
  rcases i with (k | p) | j <;> simp [specialise, evalAt]
  exact map_intCast (eval₂Hom (Int.castRingHom S) (Sum.elim c t)) _

omit [Fintype γ] in
theorem evalRoot_map_rename {S : Type} [CommRing S] {n : ℕ} (c : γ → S) (u : Fin n × γ → S) (t : Fin s → S) (Θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalRoot (Sum.elim c u) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) = evalRoot c t Θ W := by
  unfold evalRoot
  rw [Polynomial.eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [evalAt]) fun i => ?_
  rcases i with k | j <;> simp [evalAt]

omit [Fintype γ] in
theorem isMinimal_map_rename {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) {c : γ → S} {t : Fin s → S} {Θ : S}
    {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hW : W.Monic) (hmin : FrameModel.IsMinimal c t Θ W) :
    FrameModel.IsMinimal (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) := by
  intro f hf hroot k
  have hcomp := evalAt_specialise z c t
  have h1 := hmin (f.map (specialise z)) (Polynomial.degree_map_le.trans_lt (hf.trans_eq (hW.degree_map _)))
    (by rw [evalRoot, Polynomial.eval₂_map, hcomp]; exact hroot) k
  rwa [Polynomial.coeff_map, ← RingHom.comp_apply, hcomp] at h1

theorem evalRoot_ne_zero_of_generic {τ K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] (c : τ → ℚ)
    {W : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)} (f : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)) (hW : W.Monic)
    {T : Fin s → K} {Θ : K} (hT : AlgebraicIndependent ℚ T) (hroot : evalRoot (algebraMap ℚ K ∘ c) T Θ W = 0)
    (hmin : FrameModel.IsMinimal (algebraMap ℚ K ∘ c) T Θ W) {t₀ : Fin s → E} {ϑ₀ : E}
    (hW₀ : evalRoot (algebraMap ℚ E ∘ c) t₀ ϑ₀ W = 0) (hf₀ : evalRoot (algebraMap ℚ E ∘ c) t₀ ϑ₀ f ≠ 0) :
    evalRoot (algebraMap ℚ K ∘ c) T Θ f ≠ 0 := by
  intro hf
  have hdiv := Polynomial.modByMonic_add_div f W
  have hR : evalRoot (algebraMap ℚ K ∘ c) T Θ (f %ₘ W) = 0 := by
    have h1 := congrArg (evalRoot (algebraMap ℚ K ∘ c) T Θ) hdiv
    simp only [evalRoot, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h1 hroot hf ⊢
    rw [hroot, hf, zero_mul, add_zero] at h1
    exact h1
  have hsat : Satisfies (FrameModel.relations c) (algebraMap ℚ E ∘ c) := fun q hq => by
    have h0 : aeval c q = 0 := RingHom.mem_ker.1 hq
    have h1 := congrArg (algebraMap ℚ E) h0
    rw [map_zero] at h1
    rw [← h1, ← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
    congr 1
    exact MvPolynomial.ringHom_ext (fun m => by simp) fun i => by simp
  have hcoef : ∀ k, evalAt (algebraMap ℚ E ∘ c) t₀ ((f %ₘ W).coeff k) = 0 := fun k =>
    Fibre.ModelAtGenericPoint.evalAt_eq_zero_of_independent c T hT _ t₀ hsat
      (hmin _ (Polynomial.degree_modByMonic_lt f hW) hR k)
  have hRE : evalRoot (algebraMap ℚ E ∘ c) t₀ ϑ₀ (f %ₘ W) = 0 := by
    unfold evalRoot
    rw [Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_eq_zero fun k _ => by rw [hcoef k, zero_mul]
  apply hf₀
  have h2 := congrArg (evalRoot (algebraMap ℚ E ∘ c) t₀ ϑ₀) hdiv
  simp only [evalRoot, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h2 hW₀ hRE ⊢
  rw [← h2, hRE, hW₀, zero_mul, add_zero]

theorem minor_size_bound_le_fair {a g n : ℕ} (hn : n ≤ a) : n * (13 * g + 6 + n) + (g + n * g) ≤ fair a g := by
  have hy : 2 ≤ a + g + 2 := by omega
  have h9 : (a + g + 2) ^ 9 ≤ fair a g := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h7 : 2 ^ 7 ≤ (a + g + 2) ^ 7 := Nat.pow_le_pow_left hy 7
  have hsplit : (a + g + 2) ^ 9 = (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := by ring
  have hsq : n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g hn
    have := Nat.mul_le_mul_right (13 * g + 6 + n) hn
    nlinarith
  calc n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := hsq
    _ ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := Nat.mul_le_mul_right _ h7
    _ ≤ fair a g := hsplit ▸ h9

theorem iterate_le {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (g : ℕ) : G^[3] (G g) ≤ G^[6] g := by
  have hself : ∀ b, b ≤ G b := fun b => by
    have := Fibre.ModelAtGenericPoint.thousand_mul_succ_sq_le_of_fair hG b
    nlinarith
  calc G^[3] (G g) = G^[4] g := (Function.iterate_succ_apply G 3 g).symm
    _ ≤ G^[4] (G^[2] g) := (hG.1.iterate 4) ((hself g).trans (hself (G g)))
    _ = G^[6] g := (Function.iterate_add_apply G 4 2 g).symm

end SpanningSpreads

open SpanningSpreads in
theorem spanningSpreadsOf : SpanningSpreadsOf := by
  intro a G hG hnorm γ σ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT hroot hmin E _ _ z t₀ ϑ₀ h hz
    hreg₀ hspan₀
  set cQ : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with hcQ
  have hmap : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ cQ =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [hcQ, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, hJ⟩ := (spanning_iff 𝒮 hreg₀ _).1 hspan₀
  have hE : evalRoot (algebraMap ℚ E ∘ cQ) t₀ ϑ₀ (minorPoly 𝒮 J) ≠ 0 := by
    rw [hmap E]
    exact (evalRoot_minorPoly 𝒮 _ (fun b k => (z b k : E)) t₀ ϑ₀ J).trans_ne hJ
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hWK : evalRoot (algebraMap ℚ K ∘ cQ) T Θ W' = 0 := by
    rw [hmap K, evalRoot_map_rename]
    exact hroot
  have hminK : FrameModel.IsMinimal (algebraMap ℚ K ∘ cQ) T Θ W' := by
    rw [hmap K]
    exact isMinimal_map_rename z 𝒮.monic hmin
  have hWE : evalRoot (algebraMap ℚ E ∘ cQ) t₀ ϑ₀ W' = 0 := by
    rw [hmap E, evalRoot_map_rename]
    exact hreg₀.1
  have hK := evalRoot_ne_zero_of_generic cQ (minorPoly 𝒮 J) (𝒮.monic.map _) hT hWK hminK hWE hE
  have hfair := minor_size_bound_le_fair (g := g) (show card σ ≤ a by omega)
  have hGg := hG.2 g
  have hγ := hsize.1
  have hcardγ : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have hWb : BoundedPoly (G g) W' := boundedPoly_mono (by nlinarith) (boundedPoly_map_rename _ hsize.2.1)
  have hfb : BoundedPoly (G g) (minorPoly 𝒮 J) := boundedPoly_mono (by omega) (boundedPoly_minorPoly 𝒮 hsize J)
  have hH' : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (cQ k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have hWQ : evalRoot cQ t ϑ W' = 0 := by
    rw [hcQ, evalRoot_map_rename]
    exact hreg.1
  rcases hnorm _ s (G g) W' (minorPoly 𝒮 J) cQ (H + |h|) K T Θ t ϑ hcardγ (𝒮.monic.map _) hWb hfb hH' hc' hT hWK
    hminK hK hWQ with hrel | hne
  · left
    obtain ⟨P, hP, hdeg, hcoef, hev⟩ := hrel
    have hit := iterate_le hG g
    refine ⟨P, hP, hdeg.trans hit, fun α => (hcoef α).trans ?_, hev⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hit) (by linarith)
  · right
    exact (spanning_iff 𝒮 hreg _).2 ⟨J, (evalRoot_minorPoly 𝒮 c (fun b k => (z b k : ℚ)) t ϑ J).symm.trans_ne hne⟩

end AbcNumberFields.Extra.Towers.Normal
