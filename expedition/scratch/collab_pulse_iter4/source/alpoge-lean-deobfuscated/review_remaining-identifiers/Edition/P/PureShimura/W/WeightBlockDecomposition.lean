/- Reading edition
Analyzes a basis split into three-dimensional blocks on which middle elements act
diagonally with weights, deriving bracket formulas, commuting operators that are blockwise
scalar, and diagonal action of automorphisms fixing middle vectors.
-/

import P.PureShimura.I.IsotropicLinesAndTorusEigenvalueInputs
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModPFrobenius.IsIntegralAutomorph
open Matrix Complex PureShimura2.L

section
variable {ι : Type} {n : ℕ} (e : Module.Basis ι ℂ (Vec2 n ℂ)) {A : SquareMatrix n ℂ} {d : ι → ℂ} {w : Vec2 n ℂ} {μ : ℂ} {j k : ι}
theorem norm_charpoly_root_le (h : ∀ i, A *ᵥ e i = d i • e i) (w : Vec2 n ℂ) (k : ι) : e.repr (A *ᵥ w) k = d k * e.repr w k :=
  LinearMap.congr_fun (e.ext (f₁ := e.coord k ∘ₗ A.mulVecLin) (f₂ := d k • e.coord k) fun i => by
    classical
    simp only [LinearMap.comp_apply, mulVecLin_apply, h, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with q <;> simp [q]) w
theorem repr_eq_zero_of_eigenvalue_ne (h : ∀ i, A *ᵥ e i = d i • e i) (q : A *ᵥ w = μ • w) (n : d k ≠ μ) : e.repr w k = 0 := by
  have := norm_charpoly_root_le e h w k
  rw [q, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n.symm
theorem one2 (h : ∀ k, k ≠ j → e.repr w k = 0) : w = e.repr w j • e j := e.repr.injective (Finsupp.ext fun k => by
  classical
  rw [map_smul, Finsupp.smul_apply, e.repr_self, Finsupp.single_apply]
  split_ifs with q
  · simp [q]
  · simp [h k (Ne.symm q)])
theorem matrix_ext_of_basis_mulVec {B : SquareMatrix n ℂ} (h : ∀ i, A *ᵥ e i = B *ᵥ e i) : A = B :=
  ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := A.mulVecLin) (f₂ := B.mulVecLin) h))
end

variable {D : Datum2} {r : ℕ} {e : Module.Basis (Fin r × Fin 3) ℂ (Vec2 D.n ℂ)} {σ τ : Fin r} {w : Vec2 D.n ℂ}
def wt (σ : Fin r) (i : Fin r × Fin 3) : ℂ := if σ = i.1 then 1 - (i.2.1 : ℂ) else 0
theorem weight_self (σ : Fin r) (a : Fin 3) : wt σ (σ, a) = 1 - (a.1 : ℂ) := if_pos rfl
theorem weight_eq_zero_of_ne {i : Fin r × Fin 3} (h : σ ≠ i.1) : wt σ i = 0 := if_neg h
theorem nz {a : Fin 3} (n : a ≠ 1) : 1 - (a.1 : ℂ) ≠ 0 := fun z => n (Fin.ext (Nat.cast_eq_one.1 (sub_eq_zero.1 z).symm))
def monoElt (c : ℂ) (p q : Fin 3 → ℂ) : Fin 3 → ℂ := ![p 1 * q 0 - p 0 * q 1, c * (p 0 * q 2 - p 2 * q 0), p 2 * q 1 - p 1 * q 2]
variable (e) in
def hDivMulLe : Prop := ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = wt σ i • e i
variable (e) in
def blockVec (σ : Fin r) (p : Fin 3 → ℂ) : Vec2 D.n ℂ := p 0 • e (σ, 0) + p 1 • e (σ, 1) + p 2 • e (σ, 2)
theorem exists_block_decomposition (x : Vec2 D.n ℂ) : ∃ p : Fin r → Fin 3 → ℂ, x = ∑ σ, blockVec e σ (p σ) := ⟨fun σ a => e.repr x (σ, a),
  (e.sum_repr x).symm.trans ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun _ _ => Fin.sum_univ_three _))⟩
variable (h : hDivMulLe e)
include h
theorem ad_weight_additive (σ i j) : ad D.L ℂ (e (σ, 1)) *ᵥ ad D.L ℂ (e i) *ᵥ e j = (wt σ i + wt σ j) • ad D.L ℂ (e i) *ᵥ e j := by
  have := congrArg (· *ᵥ e j) (ad_bracket_eq_commutator (L := D.L) (e (σ, 1)) (e i))
  simp only [h σ, ad_smul, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul] at this
  rw [add_smul]
  exact (eq_sub_iff_add_eq.1 this).symm
theorem b2 (n : σ ≠ τ) (a b : Fin 3) : ad D.L ℂ (e (σ, a)) *ᵥ e (τ, b) = 0 := by
  rcases eq_or_ne a 1 with rfl | p
  · rw [h, weight_eq_zero_of_ne n, zero_smul]
  rcases eq_or_ne b 1 with rfl | q
  · rw [ad_mul_vec_antisymm, h, weight_eq_zero_of_ne n.symm, zero_smul, neg_zero]
  refine e.forall_coord_eq_zero_iff.1 fun k => ?_
  rcases eq_or_ne σ k.1 with rfl | s
  · exact repr_eq_zero_of_eigenvalue_ne e (h τ) (ad_weight_additive h τ _ _) (by rw [weight_eq_zero_of_ne n.symm, weight_eq_zero_of_ne (i := (k.1, a)) n.symm, weight_self, zero_add]; exact (nz q).symm)
  · exact repr_eq_zero_of_eigenvalue_ne e (h σ) (ad_weight_additive h σ _ _) (by rw [weight_eq_zero_of_ne s, weight_eq_zero_of_ne (i := (τ, b)) n, weight_self, add_zero]; exact (nz p).symm)
theorem tor (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) : (∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0) ∧
    ∀ σ a, ad D.L ℂ w *ᵥ e (σ, a) = (e.repr w (σ, 1) * (1 - (a.1 : ℂ))) • e (σ, a) := by
  have a : ∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0 := fun k n =>
    repr_eq_zero_of_eigenvalue_ne e (h k.1) ((z _).trans (zero_smul ℂ w).symm) ((weight_self k.1 k.2).trans_ne (nz n))
  refine ⟨a, fun σ b => ?_⟩
  conv_lhs => rw [← e.sum_repr w, ad_sum, sum_mulVec]
  rw [Finset.sum_eq_single (σ, 1) (fun k _ n => ?_) (by simp), ad_smul, smul_mulVec, h, weight_self, smul_smul]
  rw [ad_smul, smul_mulVec]
  rcases eq_or_ne k.2 1 with q | q
  · exact smul_eq_zero_of_right _ (b2 h (fun s => n (Prod.ext s q)) k.2 b)
  · exact smul_eq_zero_of_left (a k q) _
theorem eq_smul_of_centralizing (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) (q : ∀ τ, σ ≠ τ → ad D.L ℂ w *ᵥ e (τ, 0) = 0) :
    w = e.repr w (σ, 1) • e (σ, 1) := one2 e fun ⟨τ, a⟩ n => by
  rcases eq_or_ne a 1 with rfl | p
  · simpa [e.ne_zero] using ((tor h z).2 τ 0).symm.trans (q τ fun s => n (by rw [s]))
  · exact (tor h z).1 _ p
theorem exists_bracket_formula : ∃ c : Fin r → ℂ, ∀ p q : Fin r → Fin 3 → ℂ,
    ad D.L ℂ (∑ σ, blockVec e σ (p σ)) *ᵥ ∑ σ, blockVec e σ (q σ) = ∑ σ, blockVec e σ (monoElt (c σ) (p σ) (q σ)) := by
  choose c hc using fun σ => (⟨_, eq_smul_of_centralizing h (fun τ => by
      rw [ad_weight_additive h]
      rcases eq_or_ne τ σ with rfl | n
      · rw [weight_self, weight_self]; norm_num
      · rw [weight_eq_zero_of_ne n, weight_eq_zero_of_ne n, add_zero, zero_smul]) fun τ n => by
      rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, b2 h n, b2 h n, mulVec_zero, mulVec_zero, sub_zero]⟩ :
    ∃ c : ℂ, ad D.L ℂ (e (σ, 0)) *ᵥ e (σ, 2) = c • e (σ, 1))
  refine ⟨c, fun p q => ?_⟩
  rw [ad_sum, sum_mulVec]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have a : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 0) = e (σ, 0) := by rw [h, weight_self]; simp
  have b : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 2) = -e (σ, 2) := by rw [h, weight_self]; norm_num
  rw [mulVec_sum, Finset.sum_eq_single σ (fun τ _ n => by
    simp only [blockVec, ad_add, ad_smul, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, b2 h n.symm, smul_zero, add_zero]) (by simp)]
  simp only [blockVec, ad_add, ad_smul, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, ad_mulVec_self, a, b, hc, monoElt, cons_val,
    ad_mul_vec_antisymm (e (σ, 0)) (e (σ, 1)), ad_mul_vec_antisymm (e (σ, 2)) (e (σ, 1)), ad_mul_vec_antisymm (e (σ, 2)) (e (σ, 0))]
  module
theorem ad_sandwich_eq_zero (x u v : Vec2 D.n ℂ) : ad D.L ℂ x *ᵥ ad D.L ℂ (ad D.L ℂ x *ᵥ u) *ᵥ ad D.L ℂ x *ᵥ v = 0 := by
  obtain ⟨c, hc⟩ := exists_bracket_formula h
  obtain ⟨x, rfl⟩ := exists_block_decomposition (e := e) x
  obtain ⟨u, rfl⟩ := exists_block_decomposition (e := e) u
  obtain ⟨v, rfl⟩ := exists_block_decomposition (e := e) v
  rw [hc, hc, hc, hc]
  exact Finset.sum_eq_zero fun σ _ => by simp only [blockVec, monoElt, cons_val]; module
theorem exists_central_diagonal_operator (a : Fin r → ℂ) : ∃ Ω : SquareMatrix D.n ℂ, (∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) ∧ ∀ i, Ω *ᵥ e i = a i.1 • e i := by
  obtain ⟨c, hc⟩ := exists_bracket_formula h
  obtain ⟨Ω, q⟩ : ∃ Ω : SquareMatrix D.n ℂ, ∀ i, Ω *ᵥ e i = a i.1 • e i := ⟨LinearMap.toMatrix' (e.constr ℂ fun i => a i.1 • e i),
    fun i => (LinearMap.toMatrix'_mulVec _ _).trans (e.constr_basis ℂ _ i)⟩
  have s : ∀ p : Fin r → Fin 3 → ℂ, Ω *ᵥ ∑ σ, blockVec e σ (p σ) = ∑ σ, blockVec e σ (a σ • p σ) := fun p => by
    simp only [mulVec_sum, blockVec, mulVec_add, mulVec_smul, q, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨Ω, fun x => ext_iff_mulVec.2 fun y => ?_, q⟩
  obtain ⟨x, rfl⟩ := exists_block_decomposition (e := e) x
  obtain ⟨y, rfl⟩ := exists_block_decomposition (e := e) y
  rw [← mulVec_mulVec, ← mulVec_mulVec, hc, s, s, hc]
  exact Finset.sum_congr rfl fun σ _ => by simp only [blockVec, monoElt, cons_val, Pi.smul_apply, smul_eq_mul]; module
theorem commuting_operator_blockwise_scalar {Ω : SquareMatrix D.n ℂ} (c : ∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) (i : Fin r × Fin 3) :
    Ω *ᵥ e i = e.repr (Ω *ᵥ e (i.1, 1)) (i.1, 1) • e i := by
  obtain ⟨σ, a⟩ := i
  have k : ∀ x y, ad D.L ℂ (Ω *ᵥ x) *ᵥ y = Ω *ᵥ ad D.L ℂ x *ᵥ y := fun x y => by
    rw [ad_mul_vec_antisymm, mulVec_mulVec, ← c, ← mulVec_mulVec, ad_mul_vec_antisymm x, mulVec_neg]
  have z : ∀ τ, ad D.L ℂ (e (τ, 1)) *ᵥ Ω *ᵥ e (σ, 1) = 0 := fun τ => by
    rw [ad_mul_vec_antisymm, k, h]; simp [wt]
  rcases eq_or_ne a 1 with rfl | n
  · exact eq_smul_of_centralizing h z fun τ q => by rw [k, b2 h q, mulVec_zero]
  have := (tor h z).2 σ a
  rw [k, h, weight_self, mulVec_smul, mul_comm, mul_smul] at this
  exact smul_right_injective _ (nz n) this
theorem automorph_fixing_middle_diagonal {g : SquareMatrix D.n ℂ} (a : harm D.L g) (f : ∀ σ, g *ᵥ e (σ, 1) = e (σ, 1)) (i : Fin r × Fin 3) : ∃ l : ℂ, g *ᵥ e i = l • e i := by
  obtain ⟨σ, b⟩ := i
  rcases eq_or_ne b 1 with rfl | n
  · exact ⟨1, (f σ).trans (one_smul _ _).symm⟩
  refine ⟨_, one2 e fun ⟨τ, c⟩ q => repr_eq_zero_of_eigenvalue_ne e (h σ) (μ := 1 - (b.1 : ℂ)) (by rw [← f σ, ← a.monoElt, h, weight_self, mulVec_smul]) ?_⟩
  rcases eq_or_ne σ τ with rfl | s
  · exact fun z => q (Prod.ext rfl (Fin.ext (Nat.cast_injective (sub_right_injective ((weight_self _ _).symm.trans z)))))
  · exact (weight_eq_zero_of_ne s).trans_ne (nz n).symm

end PureShimura2.ModPFrobenius.IsIntegralAutomorph
