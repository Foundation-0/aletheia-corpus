/- Reading edition
Studies the algebra embedding A ↦ A ⊗ 1 reindexed by an equivalence, proving entry, trace,
inverse, positivity and block formulas, and transporting Siegel points, theta products,
Galois data and flat Lie subalgebras.
-/

import P.Siegel.G.GaloisLiftsOfSiegelThetaValues

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Siegel2 Siegel2.GaloisActionOnDomainPoints
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  (e : μ ≃ ι × κ)
def tensorEmbed (R : Type) [CommRing R] : Matrix ι ι R →ₐ[R] Matrix μ μ R :=
  AlgHom.ofLinearMap
    { toFun A := (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      map_add' A B := by rw [add_kronecker]; rfl
      map_smul' c A := by rw [smul_kronecker]; rfl }
    (by change ((1 : Matrix ι ι R) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e = 1
        rw [one_kronecker_one, submatrix_one_equiv])
    fun A B => by
      change ((A * B) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e =
        (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e * (B ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      rw [submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]
variable {R R' : Type} [CommRing R] [CommRing R']
theorem generatorPencil_eq_kronecker_submatrix (A : Matrix ι ι R) : tensorEmbed e R A = (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e := rfl
theorem tensor_embed_apply (A : Matrix ι ι R) (i j : μ) : tensorEmbed e R A i j = if (e i).2 = (e j).2 then A (e i).1 (e j).1 else 0 := by
  simp [generatorPencil_eq_kronecker_submatrix, one_apply]
theorem tensor_embed_map (f : R → R') (h : f 0 = 0) (A : Matrix ι ι R) : (tensorEmbed e R A).map f = tensorEmbed e R' (A.map f) := by
  ext i j; simp only [map_apply, tensor_embed_apply]; split_ifs <;> simp [h]
theorem tensor_embed_transpose (A : Matrix ι ι R) : (tensorEmbed e R A)ᵀ = tensorEmbed e R Aᵀ := by
  ext i j; simp only [transpose_apply, tensor_embed_apply, eq_comm]
theorem tensor_embed_trace (A : Matrix ι ι R) : (tensorEmbed e R A).trace = Fintype.card κ * A.trace := by
  refine (Equiv.sum_comp e fun p => (A ⊗ₖ (1 : Matrix κ κ R)) p p).trans ((trace_kronecker _ _).trans ?_)
  rw [trace_one, mul_comm]
theorem tensor_embed_injective (k : ι → κ) : Function.Injective (tensorEmbed e R) := fun A B h => by
  ext i j
  simpa [tensor_embed_apply] using congrFun (congrFun h (e.symm (i, k i))) (e.symm (j, k i))
theorem tensor_embed_inv {A : Matrix ι ι R} (h : IsUnit A.det) : (tensorEmbed e R A)⁻¹ = tensorEmbed e R A⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, mul_nonsing_inv _ h, map_one])
def valClosure {X : Type} (y : μ → X) (k : κ) : ι → X := fun j => y (e.symm (j, k))
theorem slice_mul_vec_tensor_embed (A : Matrix ι ι R) (y : μ → R) (k : κ) : valClosure e (tensorEmbed e R A *ᵥ y) k = A *ᵥ valClosure e y k := by
  ext i
  simp only [valClosure, mulVec, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [tensor_embed_apply]
omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
theorem dot_product_eq_sum_slices (x y : μ → R) : x ⬝ᵥ y = ∑ k, valClosure e x k ⬝ᵥ valClosure e y k := by
  simp only [valClosure, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
theorem tensor_embed_pos_def {Y : Matrix ι ι ℝ} (h : Y.PosDef) : (tensorEmbed e ℝ Y).PosDef := (h.kronecker PosDef.one).submatrix e.injective
theorem complex_matrix_tensor_embed (A : Matrix ι ι ℤ) : hMem8 (tensorEmbed e ℤ A) = tensorEmbed e ℂ (hMem8 A) := tensor_embed_map e _ (map_zero _) A
theorem complexify_tensor_embed (A : Matrix ι ι ℝ) : local_rules (tensorEmbed e ℝ A) = tensorEmbed e ℂ (local_rules A) := tensor_embed_map e _ (map_zero _) A
theorem bilinear_tensor_embed_eq_sum (Ω : Matrix ι ι ℤ) (x y : μ → ℂ) : logDeriv2 (tensorEmbed e ℤ Ω) x y = ∑ k, logDeriv2 Ω (valClosure e x k) (valClosure e y k) := by
  simp only [logDeriv2, complex_matrix_tensor_embed, dot_product_eq_sum_slices e, slice_mul_vec_tensor_embed]
omit [DecidableEq κ] in
theorem ex_sum_eq_prod (f : κ → ℂ) : ex (∑ k, f k) = ∏ k, ex (f k) := by simp only [ex, Finset.mul_sum, exp_sum]
theorem congr_mod_tensor_embed {N : ℕ} {A B : Matrix ι ι ℤ} (h : sameValueAt N A B) : sameValueAt N (tensorEmbed e ℤ A) (tensorEmbed e ℤ B) := fun i j => by
  rw [← map_sub, tensor_embed_apply]; split_ifs
  exacts [h _ _, dvd_zero _]

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {χ' : (μ → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ thetaAlt : (ι → ℂ) → ℂ}
  {thetaTwo2 profile : (μ → ℂ) → ℂ}
theorem exists_theta_prod_eq_const_mul (D : ActionCompatibilityData Ω χ J Θ) (D' : ActionCompatibilityData (tensorEmbed e ℤ Ω) χ' (tensorEmbed e ℝ J) thetaTwo2) (h : ∀ m, χ' m = ∏ k, χ (valClosure e m k)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (valClosure e y k) = c * thetaTwo2 y := by
  suffices H : ∃ c : ℂ, (fun y => ∏ k, Θ (valClosure e y k)) = c • thetaTwo2 by
    obtain ⟨c, hc⟩ := H
    obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
    refine ⟨c, ?_, fun y => congrFun hc y⟩
    rintro rfl
    have := congrFun hc fun i => y₀ (e i).1
    rw [zero_smul] at this
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
    exact hy (Eq.trans (by congr 1; ext j; simp [valClosure]) hk)
  refine D'.uniq _ ⟨⟨?_, fun p q => ?_⟩, fun v hWitness y => ?_⟩ fun m => translate_eq_smul_iff.2 fun y => ?_
  · exact continuous_finset_prod _ fun k _ => D.holomorphic.1.1.comp (by unfold valClosure; fun_prop)
  · exact Differentiable.fun_finset_prod fun k _ => D.holomorphic.1.2 (valClosure e p k) (valClosure e q k)
  · rw [bilinear_tensor_embed_eq_sum, ← Finset.sum_neg_distrib, Finset.sum_div, ex_sum_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => D.holomorphic.2 (valClosure e v k) ?_ (valClosure e y k)
    rw [← slice_mul_vec_tensor_embed, ← complexify_tensor_embed, hWitness]; rfl
  · rw [bilinear_tensor_embed_eq_sum, Finset.sum_div, ex_sum_eq_prod, h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => D.theta_add_lattice (valClosure e m k) (valClosure e y k)
theorem galois_theta_transport_tensor_embed {σ : ℂ ≃+* ℂ} {u : ℕ → Matrix ι ι ℤ} (h : GaloisThetaTransport Ω σ Θ thetaAlt u)
    (h1 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (valClosure e y k) = c * thetaTwo2 y) (h2 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, thetaAlt (valClosure e y k) = c * profile y) :
    GaloisThetaTransport (tensorEmbed e ℤ Ω) σ thetaTwo2 profile fun N => tensorEmbed e ℤ (u N) := by
  obtain ⟨c, c0, hc⟩ := h1
  obtain ⟨d, d0, hd⟩ := h2
  obtain ⟨a, a0, hWitness⟩ := h.val
  have s0 : σ c ≠ 0 := by simpa using c0
  refine ⟨fun N N' x y => congr_mod_tensor_embed e (h.action_entry_compatible N N' x y), fun N hN => (h.mul N hN).imp fun k hk => ⟨hk.1, ?_⟩,
    (σ c)⁻¹ * ((∏ _k : κ, a) * d), mul_ne_zero (inv_ne_zero s0) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => a0) d0),
    fun N N' x y z ⟨m, hm⟩ => ?_⟩
  · rw [tensor_embed_transpose, ← map_mul, ← map_mul, ← map_smul]; exact congr_mod_tensor_embed e hk.2
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ s0, ← map_mul, ← hc, map_prod, mul_assoc, ← hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [complex_matrix_tensor_embed, slice_mul_vec_tensor_embed]
    exact hWitness N N' x y _ ⟨valClosure e m k, funext fun j => congrFun hm _⟩
end

variable {g G : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (ε : Fin G ≃ Fin g × κ)
def hIdem4 : SymplecticIndex G ≃ SymplecticIndex g × κ := (ε.sumCongr ε).trans (Equiv.sumProdDistrib _ _ _).symm
theorem tensor_embed_from_blocks {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) :
    tensorEmbed (hIdem4 ε) R (fromBlocks a b c d) = fromBlocks (tensorEmbed ε R a) (tensorEmbed ε R b) (tensorEmbed ε R c) (tensorEmbed ε R d) := by
  ext (i | i) (j | j) <;> rfl
theorem tensor_embed_symplectic_form (R : Type) [CommRing R] : tensorEmbed (hIdem4 ε) R (J (Fin g) R) = J (Fin G) R := by
  rw [J, tensor_embed_from_blocks, map_zero, map_neg, map_one, J]
theorem tensor_embed_mem_siegel {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : tensorEmbed ε ℂ τ ∈ siegelProof G ∧ hcLe2 (tensorEmbed ε ℂ τ) = tensorEmbed (hIdem4 ε) ℝ (hcLe2 τ) := by
  refine ⟨⟨by rw [Matrix.IsSymm, tensor_embed_transpose, h.1.eq], by rw [tensor_embed_map ε _ zero_im]; exact tensor_embed_pos_def ε h.2⟩, ?_⟩
  rw [hcLe2, hcLe2, tensor_embed_from_blocks, tensor_embed_map ε _ zero_im, tensor_embed_map ε _ zero_re, tensor_embed_inv ε h.2.det_pos.ne'.isUnit]
  simp only [map_mul, map_neg, map_add]
theorem theta_prod_slices_eq_smul (l1 : coefficientNorm2) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, complexEquality τ (valClosure (hIdem4 ε) y k) = c * complexEquality (tensorEmbed ε ℂ τ) y := by
  refine exists_theta_prod_eq_const_mul (hIdem4 ε) (χ' := ratIndicator) (theta_datum l1 h) ?_ fun m => ?_
  · rw [tensor_embed_symplectic_form, ← (tensor_embed_mem_siegel ε h).2]; exact theta_datum l1 (tensor_embed_mem_siegel ε h).1
  · rw [ratIndicator, dot_product_eq_sum_slices ε, Finset.sum_div, ex_sum_eq_prod]; rfl
theorem galois_compatible_tensor_embed (l1 : coefficientNorm2) {σ : ℂ ≃+* ℂ} {τ τ' : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (h : GaloisCompatibleData σ τ τ' u) :
    GaloisCompatibleData σ (tensorEmbed ε ℂ τ) (tensorEmbed ε ℂ τ') fun N => tensorEmbed (hIdem4 ε) ℤ (u N) := by
  refine compatibleLift_iff_transport.2 ⟨(tensor_embed_mem_siegel ε h.src).1, (tensor_embed_mem_siegel ε h.tgt).1, ?_⟩
  rw [← tensor_embed_symplectic_form ε]
  exact galois_theta_transport_tensor_embed (hIdem4 ε) (compatibleLift_iff_transport.1 h).2.2 (theta_prod_slices_eq_smul ε l1 h.src) (theta_prod_slices_eq_smul ε l1 h.tgt)

theorem to_real_tensor_embed (A : MatrixFamily g ℚ) : toR (tensorEmbed (hIdem4 ε) ℚ A) = tensorEmbed (hIdem4 ε) ℝ (toR A) := tensor_embed_map _ _ Rat.cast_zero A
theorem cast_rat_tensor_embed (A : MatrixFamily g ℤ) : intToRat (tensorEmbed (hIdem4 ε) ℤ A) = tensorEmbed (hIdem4 ε) ℚ (intToRat A) := tensor_embed_map _ _ Int.cast_zero A
abbrev tensorEmbedLieHom : MatrixFamily g ℚ →ₗ⁅ℚ⁆ MatrixFamily G ℚ := (tensorEmbed (hIdem4 ε) ℚ).toLieHom
theorem map_reduce_comm (𝔩 : Lie g) : project2 (𝔩.map (tensorEmbedLieHom ε)) = (project2 𝔩).map (tensorEmbed (hIdem4 ε) ℝ).toLinearMap := by
  rw [project2, project2, realSpan2, realSpan2, Submodule.map_span, Set.image_image]
  congr 1; ext Y
  exact ⟨fun ⟨_, ⟨A, a, b⟩, c⟩ => ⟨A, a, by rw [← c, ← b]; exact (to_real_tensor_embed ε A).symm⟩,
    fun ⟨A, a, b⟩ => ⟨_, ⟨A, a, rfl⟩, (to_real_tensor_embed ε A).trans b⟩⟩
theorem mem_comap_of_tensor_embed_mem (locUnif : LocalUniformization) (k : SymplecticIndex g → κ) (𝔥 : Lie G) {Y : MatrixFamily g ℝ} (h : tensorEmbed (hIdem4 ε) ℝ Y ∈ project2 𝔥) :
    Y ∈ project2 (𝔥.comap (tensorEmbedLieHom ε)) := by
  have t : project2 (⊤ : Lie g) = ⊤ := by simpa using (locUnif g).1 ∅
  have i := (locUnif G).1 {𝔥, (⊤ : Lie g).map (tensorEmbedLieHom ε)}
  have j : 𝔥 ⊓ (⊤ : Lie g).map (tensorEmbedLieHom ε) = (𝔥.comap (tensorEmbedLieHom ε)).map (tensorEmbedLieHom ε) := by
    ext A
    exact ⟨fun ⟨a, B, _, b⟩ => ⟨B, by subst b; exact a, b⟩, fun ⟨B, a, b⟩ => ⟨by subst b; exact a, B, trivial, b⟩⟩
  rw [sInf_pair, iInf_pair, j, map_reduce_comm, map_reduce_comm, t] at i
  obtain ⟨Y', a, b⟩ := i.ge ⟨h, Y, trivial, rfl⟩
  rwa [← tensor_embed_injective (hIdem4 ε) k b]
theorem flat_map_tensor_embed (locUnif : LocalUniformization) (k : SymplecticIndex g → κ) {τ : CoordinateFamily g} {𝔩 : Lie g} (h : IsMinimalLie 𝔩 τ) :
    IsMinimalLie (𝔩.map (tensorEmbedLieHom ε)) (tensorEmbed ε ℂ τ) ∧ (𝔩 ≤ partner τ → 𝔩.map (tensorEmbedLieHom ε) ≤ partner (tensorEmbed ε ℂ τ)) := by
  obtain ⟨p1, p2⟩ := tensor_embed_mem_siegel ε h.1.1
  refine ⟨⟨⟨p1, ?_, ?_⟩, fun subalg b => LieSubalgebra.map_le_iff_le_comap.2 (h.2 _ fun Y y => mem_comap_of_tensor_embed_mem ε locUnif k _ (b ⟨?_, ?_⟩))⟩,
    fun a => LieSubalgebra.map_le_iff_le_comap.2 (a.trans (((locUnif g).2.2.2.2 τ h.1.1).2 _ (mem_comap_of_tensor_embed_mem ε locUnif k _ ?_)))⟩
  · rintro _ ⟨A, a, rfl⟩
    change (tensorEmbed (hIdem4 ε) ℚ A)ᵀ * _ + _ * tensorEmbed (hIdem4 ε) ℚ A = 0
    rw [tensor_embed_transpose, ← tensor_embed_symplectic_form ε, ← map_mul, ← map_mul, ← map_add, h.1.2.1 A a, map_zero]
  · rintro _ ⟨A, a, rfl⟩
    change _ * toR (tensorEmbed (hIdem4 ε) ℚ A) - toR (tensorEmbed (hIdem4 ε) ℚ A) * _ ∈ _
    rw [map_reduce_comm, to_real_tensor_embed, p2, ← map_mul, ← map_mul, ← map_sub]
    exact ⟨_, h.1.2.2 A a, rfl⟩
  · rw [map_reduce_comm]; exact ⟨Y, y.1, rfl⟩
  · change hcLe2 _ * tensorEmbed (hIdem4 ε) ℝ Y + tensorEmbed (hIdem4 ε) ℝ Y * hcLe2 _ = 0
    rw [p2, ← map_mul, ← map_mul, ← map_add, show hcLe2 τ * Y + Y * hcLe2 τ = 0 from y.2, map_zero]
  · rw [← p2]; exact ((locUnif G).2.2.2.2 _ p1).1.2.2

end PureShimura2.HasPermutationExpansion
