/- Reading edition
Computes tensor sum and product images of diagonal matrices with entry bounds, and studies
the submodule annihilating the tensor pairing, proving eigen and stability properties
under central adjoint actions.
-/

import P.PureShimura.I.IntegralAutomorphismCuspEstimates
import P.PureShimura.C.CongruenceClassCountingBounds
import P.PureShimura.W.WeightFiltrationOfSplitSl2
import P.PureShimura.A.AutomorphismComponentClosedness
import P.PureShimura.S.SpectralCalculusForQSymmetricMatrices
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.G.I
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.U Filter Topology
open W (FrameworkConditions norm2 isIrreducibleDatum)
open NormedSpace (exp)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear)
open scoped N.NilpotentOrbitDegeneration
open Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def coordinateEmbedding2 (l : κ) : Matrix ι ι ℝ →ₐ[ℝ] Matrix (κ → ι) (κ → ι) ℝ := .ofLinearMap
  ⟨⟨fun x => tau2 (update (fun _ => 1) l x), fun x y => by ext; simp only [tensor_update_apply, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [tensor_update_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg tau2 (update_eq_self l _)).trans rho_one) fun x y => .symm ((tau_mul_tau _ _).trans (congrArg tau2 (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem commute_embeddings_of_ne {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℝ) : Commute (coordinateEmbedding2 l x) (coordinateEmbedding2 l' y) :=
  (tau_mul_tau _ _).trans (.trans (congrArg tau2 (funext fun j => by by_cases a : j = l <;> simp [a, h])) (tau_mul_tau _ _).symm)
theorem diagonal_commutator (x y : Matrix ι ι ℝ) : tensorDerivation κ (x * y - y * x) = tensorDerivation κ x * tensorDerivation κ y - tensorDerivation κ y * tensorDerivation κ x := by
  change ∑ l, coordinateEmbedding2 l _ = (∑ l, coordinateEmbedding2 l x) * (∑ l, coordinateEmbedding2 l y) - (∑ l, coordinateEmbedding2 l y) * ∑ l, coordinateEmbedding2 l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, coordinateEmbedding2 l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (commute_embeddings_of_ne h.symm x y),
    map_sub, map_mul, map_mul]
theorem exp_diagonalEmbedding (x : Matrix ι ι ℝ) : exp (tensorDerivation κ x) = rho2 κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, coordinateEmbedding2 l x) = tau2 fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, ite_false]; exact rho_one.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => commute_embeddings_of_ne (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (coordinateEmbedding2 l x) = coordinateEmbedding2 l (exp x) from (NormedSpace.map_exp (coordinateEmbedding2 (ι := ι) l) (coordinateEmbedding2 l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (tau_mul_tau _ _).trans (congrArg tau2 (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg tau2 (funext fun l => if_pos (Finset.mem_univ l)))
omit [Fintype ι] [DecidableEq κ] in
theorem tensor_prod_diagonal (a : κ → ι → ℝ) : (tau2 fun l => diagonal (a l)) = diagonal fun I => ∏ l, a l (I l) := by
  ext I J
  simp only [tau2, of_apply, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
omit [Fintype ι] in
theorem tensor_sum_diagonal (a : ι → ℝ) : tensorDerivation κ (diagonal a) = diagonal fun I => ∑ l, a (I l) := by
  refine (Finset.sum_congr rfl fun l _ => (congrArg tau2 (funext fun j => ?_)).trans (tensor_prod_diagonal (update 1 l a))).trans
    ((map_sum (diagonalAddMonoidHom _ ℝ) _ _).symm.trans (congrArg diagonal (funext fun I => ?_)))
  · by_cases h : j = l <;> simp [h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (Fintype.prod_eq_single l fun j h => by simp [h]).trans (by simp)
omit [Fintype ι] in
theorem one_entry_bound : EntriesBounded2 (1 : Matrix ι ι ℝ) 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
omit [Fintype ι] in
theorem tensor_sum_entry_bound {X : Matrix ι ι ℝ} {β : ℝ} (h : EntriesBounded2 X β) : EntriesBounded2 (tensorDerivation κ X) (Fintype.card κ * β) := fun I J => by
  change |(∑ l, tau2 (update (fun _ => 1) l X)) I J| ≤ _
  rw [Matrix.sum_apply, ← nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_)
  rw [tensor_update_apply, abs_mul, Finset.abs_prod]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => one_entry_bound _ _)).trans (h _ _)
end

theorem exists_lattice_sum_bound : ∃ e : ℕ, ∀ (α p : Type) [Fintype p] (ν : ℕ) (f : α → p → ℤ) (β : α → ℝ) (F : α → ℂ) (K : ℝ), Fintype.card p ≤ ν →
    Injective f → 0 ≤ K → (∀ a, 1 ≤ β a ∧ (∀ i, |(f a i : ℝ)| ≤ β a) ∧ ‖F a‖ * β a ^ (2 * ν) ≤ K) → ‖∑' a, F a‖ ≤ K * 2 ^ (e * ν) := by
  obtain ⟨u, u0, us, ub⟩ : ∃ u : ℤ → ℝ, (∀ m, 0 ≤ u m) ∧ Summable u ∧ ∀ (m : ℤ) (b : ℝ), 1 ≤ b → |(m : ℝ)| ≤ b → 1 ≤ b ^ 2 * u m :=
    ⟨_, fun m => by positivity, ((Real.summable_one_div_int_add_rpow (1 / 2) 2).2 one_lt_two).mul_left 4, fun m b b1 l => by
      have : (m : ℝ) + 1 / 2 ≠ 0 := fun z => by
        have : 2 * m + 1 = 0 := by exact_mod_cast (show (2 * m + 1 : ℝ) = 0 by linarith)
        omega
      rw [Real.rpow_two, sq_abs, ← mul_assoc, mul_one_div, one_le_div (by positivity)]
      nlinarith [abs_le.1 l]⟩
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (∑' m, u m) one_lt_two
  refine ⟨e, fun α p _ ν f β F K l bounds_pull K0 h => ?_⟩
  classical
  have p0 : ∀ g : p → ℤ, 0 ≤ ∏ i, u (g i) := fun g => Finset.prod_nonneg fun _ _ => u0 _
  have k : ∀ s : Finset α, ∑ a ∈ s, ∏ i, u (f a i) ≤ 2 ^ (e * ν) := fun s => by
    rw [← Finset.sum_image (f := fun g => ∏ i, u (g i)) bounds_pull.injOn]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (f · i)) (Finset.image_subset_iff.2
      fun a m => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ m) fun g _ _ => p0 g).trans ?_
    rw [← Finset.prod_univ_sum _ fun _ => u]
    refine (Finset.prod_le_prod₀ (g := fun _ => 2 ^ e) (fun _ _ => Finset.sum_nonneg fun _ _ => u0 _) fun i _ =>
      (us.sum_le_tsum _ fun _ _ => u0 _).trans he.le).trans ?_
    rw [Finset.prod_const, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ l)
  refine (tsum_of_norm_bounded ((summable_of_sum_le (fun a => p0 _) k).hasSum.mul_left K) fun a => ?_).trans
    (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun a => p0 _) k) K0)
  have := Finset.prod_le_prod₀ (s := .univ) (fun _ _ => zero_le_one) fun i _ => ub _ _ (h a).1 ((h a).2.1 i)
  rw [Finset.prod_const_one, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul] at this
  refine (le_mul_of_one_le_right (norm_nonneg _) this).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (le_trans ?_
    (h a).2.2) (p0 _)))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h a).1 (Nat.mul_le_mul_left _ l)) (norm_nonneg _)

theorem hKerIff2 (z : boundedIntegralKernelStatement) (ν : ℕ) : ∃ c : ℕ, ∀ (a ι : Type) [Fintype a] (L : ι → Matrix a a ℤ) (B : ℕ), Fintype.card a ≤ ν →
    (∀ e i j, |L e i j| ≤ B) → ∃ (d : ℕ) (W : Matrix (Fin d) a ℤ), d ≤ ν ∧ (∀ i j, |W i j| ≤ (B + 2) ^ c) ∧ (∀ e, W * L e = 0) ∧
      Injective (W.map (Int.castRingHom ℂ)).vecMul ∧ ∀ w : a → ℂ, (∀ e, w ᵥ* (L e).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  choose c z using z
  obtain ⟨c', hc⟩ := ((Set.finite_Iic ν).image c).bddAbove
  refine ⟨c', fun a ι _ L B l h => ?_⟩
  let q := Fintype.equivFin a
  obtain ⟨v, v1, v2, -⟩ := z _ B (Set.range fun (p : ι × a) i => L p.1 (q.symm i) p.2) (Set.forall_mem_range.2 fun p i => h _ _ _)
  obtain ⟨μ, f, bounds_pull, hs, hi⟩ := exists_linearIndependent' ℂ fun j (k : a) => (v j (q k) : ℂ)
  have := hi.finite
  let e := (Finite.equivFin μ).symm
  refine ⟨_, of fun k i => v (f (e k)) (q i), (Nat.card_le_card_of_injective f bounds_pull).trans ((Nat.card_fin _).trans_le l), fun i j =>
    ((v1 _).1 _).trans (pow_le_pow_right₀ (by omega) (hc ⟨_, l, rfl⟩)), fun i => Matrix.ext fun k j => .trans
      (Fintype.sum_equiv q _ _ fun x => by simp [mul_comm]) ((v1 (f (e k))).2 _ ⟨(i, j), rfl⟩),
    vecMul_injective_iff.2 (hi.comp e e.injective), fun w hw => ?_⟩
  suffices h : w ∈ LinearMap.range (Matrix.map (of fun k i => v (f (e k)) (q i)) (Int.castRingHom ℂ)).vecMulLinear from
    h.imp fun _ => Eq.symm
  rw [range_vecMulLinear]
  change w ∈ Submodule.span ℂ (Set.range (((fun j (k : a) => (v j (q k) : ℂ)) ∘ f) ∘ e))
  rw [e.surjective.range_comp, hs]
  have r : ∀ φ : ℂ →ₗ[ℝ] ℝ, (fun k => (φ (w k) : ℂ)) ∈ Submodule.span ℂ (Set.range fun j (k : a) => (v j (q k) : ℂ)) := fun φ => by
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (v2 (fun i => φ (w (q.symm i))) (Set.forall_mem_range.2 fun p => by
      have := congrArg φ (congrFun (hw p.1) p.2)
      rw [vecMul, dotProduct, map_sum, Pi.zero_apply, map_zero] at this
      refine (Fintype.sum_equiv q.symm _ _ fun i => ?_).trans this
      rw [mul_comm (w _), map_apply, eq_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, castIntVec_apply]))
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => t j, funext fun k => ?_⟩
    have := congrFun ht (q k)
    rw [q.symm_apply_apply] at this
    simp [← this]
  convert add_mem (r Complex.reLm) (Submodule.smul_mem _ Complex.I (r Complex.imLm)) using 1
  exact funext fun k => (Complex.re_add_im _).symm.trans (congrArg _ (mul_comm _ _))

variable {D : Datum2} {x y h k z : Vec2 D.n ℝ} {p κ : Type} [Fintype κ] [DecidableEq κ]
theorem low {F F' : SquareMatrix D.n ℝ} {d : Vec2 D.n ℝ} (e : F * F' = 1) (hDiag5 : ad D.L ℝ h = F * diagonal d * F') {χ : ℝ}
    {𝒲 : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ)} (h1 : ∀ w ∈ 𝒲, w * tensorDerivation κ (ad D.L ℝ h) = χ • w)
    (h2 : ∀ w ∈ 𝒲, ∀ μ, 0 ≤ μ → ∀ z ∈ LaurentPoly D.L h μ, w * tensorDerivation κ (ad D.L ℝ z) ∈ 𝒲) {w} (m : w ∈ 𝒲) {g} (a : g ∈ FrameworkConditions D) (i : p)
    (I : κ → Fin D.n) (l : ∑ j, d (I j) < χ) : (w * rho2 κ g * rho2 κ F) i I = 0 := by
  have e' := mul_eq_one_comm.1 e
  have hConjDiagonal : F * diagonal d = ad D.L ℝ h * F := by rw [hDiag5, mul_assoc, e', mul_one]
  have hAux := tensorPow_mul_derivation_comm (κ := κ) hConjDiagonal
  rw [tensor_sum_diagonal] at hAux
  obtain ⟨V, hWLeV, hVInvariant, hVMinimal⟩ : ∃ V : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ), 𝒲 ≤ V ∧ (∀ μ < 0, ∀ z ∈ LaurentPoly D.L h μ, ∀ v ∈ V,
      v * tensorDerivation κ (ad D.L ℝ z) ∈ V) ∧ ∀ V', 𝒲 ≤ V' → (∀ μ < 0, ∀ z ∈ LaurentPoly D.L h μ, ∀ v ∈ V', v * tensorDerivation κ (ad D.L ℝ z) ∈ V') → V ≤ V' :=
    ⟨sInf {V | 𝒲 ≤ V ∧ ∀ μ < 0, ∀ z ∈ LaurentPoly D.L h μ, ∀ v ∈ V, v * tensorDerivation κ (ad D.L ℝ z) ∈ V}, le_sInf fun _ a => a.1,
      fun μ l z a v b => Submodule.mem_sInf.2 fun V c => c.2 μ l z a v (Submodule.mem_sInf.1 b V c), fun _ a b => sInf_le ⟨a, b⟩⟩
  have hVLeSub := hVMinimal ⟨⟨⟨{v | ∀ i I, ∑ j, d (I j) < χ → (v * rho2 κ F) i I = 0}, fun a b i I l => by
    rw [Matrix.add_mul, Matrix.add_apply, a i I l, b i I l, add_zero]⟩, fun _ _ _ => by rw [Matrix.zero_mul, Matrix.zero_apply]⟩, fun c v a i I l => by
    rw [Matrix.smul_mul, Matrix.smul_apply, a i I l, smul_zero]⟩ (fun w m i I l => by
      have := congrArg (fun A => (w * A) i I) hAux
      simp only [← Matrix.mul_assoc, h1 w m, mul_diagonal, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 (show (χ - ∑ j, d (I j)) * _ = 0 by linear_combination -this)).resolve_left (sub_pos.2 l).ne')
    fun μ hMuNeg z a v b i I l => by
      have r : rho2 κ F * rho2 κ F' = 1 := by rw [← tensorPow_mul2, e, rho_one]
      have r' := mul_eq_one_comm.1 r
      have c := diagonal_commutator (κ := κ) (ad D.L ℝ h) (ad D.L ℝ z)
      rw [← ad_bracket_eq_commutator, mem_eigenspace_iff3.1 a, ad_smul, map_smul] at c
      obtain ⟨X, hX⟩ : ∃ X, X = rho2 κ F' * (tensorDerivation κ (ad D.L ℝ z) * rho2 κ F) := ⟨_, rfl⟩
      have c' : μ • X = diagonal (fun I => ∑ j, d (I j)) * X - X * diagonal fun I => ∑ j, d (I j) := by
        rw [← one_mul (diagonal _ * X), ← r', mul_assoc, ← mul_assoc _ _ X, hAux, hX, mul_assoc, ← mul_assoc (rho2 κ F), r, one_mul,
          mul_assoc, mul_assoc, hAux, ← mul_sub, ← mul_assoc (tensorDerivation κ _), ← mul_assoc (tensorDerivation κ _), ← sub_mul, ← c, smul_mul_assoc, mul_smul_comm]
      rw [Matrix.mul_assoc, ← one_mul (_ * rho2 κ F), ← r, mul_assoc, ← hX, ← Matrix.mul_assoc, mul_apply]
      refine Finset.sum_eq_zero fun J _ => mul_eq_zero.2 ((lt_or_ge _ χ).imp (b i J) fun u => ?_)
      have := congrFun (congrFun c' J) I
      rw [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at this
      exact (mul_eq_zero.1 (show (∑ j, d (J j) - ∑ j, d (I j) - μ) * _ = 0 by linear_combination -this)).resolve_left
        (ne_of_gt (by linarith))
  have hVLeStable := hVMinimal ⟨⟨⟨{v ∈ V | ∀ μ, ∀ z ∈ LaurentPoly D.L h μ, v * tensorDerivation κ (ad D.L ℝ z) ∈ V}, fun a b => ⟨add_mem a.1 b.1, fun μ z c => by
    rw [Matrix.add_mul]; exact add_mem (a.2 μ z c) (b.2 μ z c)⟩⟩, zero_mem _, fun _ _ _ => by rw [Matrix.zero_mul]; exact zero_mem _⟩,
    fun c v a => ⟨V.smul_mem c a.1, fun μ z b => by rw [Matrix.smul_mul]; exact V.smul_mem c (a.2 μ z b)⟩⟩
    (fun w m => ⟨hWLeV m, fun μ z a => (lt_or_ge μ 0).elim (fun l => hVInvariant μ l z a w (hWLeV m)) fun l => hWLeV (h2 w m μ l z a)⟩)
    fun μ l z a v b => ⟨hVInvariant μ l z a v b.1, fun μ' z' a' => by
      have := add_mem (b.2 _ _ (ad_mem_eigenspace_add a a')) (hVInvariant μ l z a _ (b.2 μ' z' a'))
      rwa [ad_bracket_eq_commutator, diagonal_commutator, Matrix.mul_sub, Matrix.mul_assoc, sub_add_cancel, ← Matrix.mul_assoc] at this⟩
  let S : Subalgebra ℝ (Matrix (κ → Fin D.n) (κ → Fin D.n) ℝ) :=
    { carrier := {A | ∀ v ∈ V, v * A ∈ V}
      mul_mem' := fun a b v m => by rw [← Matrix.mul_assoc]; exact b _ (a v m)
      add_mem' := fun a b v m => by rw [Matrix.mul_add]; exact add_mem (a v m) (b v m)
      algebraMap_mem' := fun c v m => by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]; exact V.smul_mem c m }
  have hExpMem : ∀ u, rho2 κ (exp (ad D.L ℝ u)) ∈ S := fun u => by
    rw [← exp_diagonalEmbedding]
    refine NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional ?_
    rw [← one_mulVec u, ← e, ← mulVec_mulVec]
    induction F' *ᵥ u using Pi.single_induction with
    | zero => rw [mulVec_zero, ad_zero, map_zero]; exact zero_mem _
    | add a b c c' => rw [mulVec_add, ad_add, map_add]; exact add_mem c c'
    | single j c => exact fun v m => (hVLeStable m).2 (d j) _ (mem_eigenspace_iff3.2 (by
        rw [mulVec_mulVec, ← hConjDiagonal, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul]))
  refine hVLeSub (isPreconnected_connectedComponentIn.induction₂' (fun g g' => rho2 κ g ∈ S → rho2 κ g' ∈ S) (fun g a => ?_)
    (fun _ _ _ _ _ _ a b c => b (a c)) A.one_mem_component a (rho_one (κ := κ) (a := Fin D.n) (R := ℝ) ▸ one_mem S) w (hWLeV m)) i I l
  have u := (A.isAut_of_mem_component a).1.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((continuous_const.matrix_mul continuous_id).tendsto' g 1
    (nonsing_inv_mul g u)).eventually (A.controlled_approx_of_same_point univ_mem))] with g' a' b
  obtain ⟨v, -, hVMem⟩ := b (A.isAut_of_mem_component (A.mul_mem_component (A.inv_mem_component a) a')).1
  obtain rfl : g' = g * exp (ad D.L ℝ v) := by rw [hVMem]; exact (mul_nonsing_inv_cancel_left _ _ u).symm
  refine ⟨fun c => tensorPow_mul2 (κ := κ) g _ ▸ mul_mem c (hExpMem v), fun c => ?_⟩
  have := mul_mem c (hExpMem (-v))
  rwa [← tensorPow_mul2, mul_assoc, ad_neg, exp_mul_exp_neg, mul_one] at this

variable (p κ k) in
def pairingAnnihilator : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ) :=
  ⟨⟨⟨{w | ∀ u ∈ LaurentPoly D.L k 1, ∀ z, w * killingTensorPairing D.L κ ℝ u z = 0}, fun a b u m z => by rw [Matrix.add_mul, a u m, b u m, add_zero]⟩,
    fun _ _ _ => Matrix.zero_mul _⟩, fun c w a u m z => by rw [Matrix.smul_mul, a u m, smul_zero]⟩
theorem annihilator_eigen_of_center (m : z ∈ traceOrthogonalCenter D.L k) : ∃ c : ℝ, ∀ w ∈ pairingAnnihilator k p κ, w * tensorDerivation κ (ad D.L ℝ z) = c • w := by
  induction m using Submodule.span_induction with
  | mem _ a =>
    obtain ⟨u, hu, z, rfl⟩ := a
    refine ⟨-2⁻¹ * (u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z), fun w m => ?_⟩
    have := m u hu z
    rw [killingTensorPairing, LinearMap.mk₂_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one] at this
    linear_combination (norm := module) (2⁻¹ : ℝ) • this
  | zero => exact ⟨0, fun _ _ => by rw [ad_zero, map_zero, Matrix.mul_zero, zero_smul]⟩
  | add u v _ _ a b => exact a.elim fun c a => b.elim fun c' b => ⟨c + c', fun w m => by
      rw [ad_add, map_add, Matrix.mul_add, a w m, b w m, add_smul]⟩
  | smul s u _ a => exact a.elim fun c a => ⟨s * c, fun w m => by rw [ad_smul, map_smul, Matrix.mul_smul, a w m, smul_smul]⟩
theorem annihilator_stable (a : ∀ u ∈ LaurentPoly D.L k 1, ad D.L ℝ z *ᵥ u ∈ LaurentPoly D.L k 1) {w} (m : w ∈ pairingAnnihilator k p κ) : w * tensorDerivation κ (ad D.L ℝ z) ∈ pairingAnnihilator k p κ :=
  fun u b v => by
    have c : tensorDerivation κ (ad D.L ℝ z) * killingTensorPairing D.L κ ℝ u v = killingTensorPairing D.L κ ℝ u v * tensorDerivation κ (ad D.L ℝ z) + killingTensorPairing D.L κ ℝ (ad D.L ℝ z *ᵥ u) v +
        killingTensorPairing D.L κ ℝ u (ad D.L ℝ z *ᵥ v) := by
      have c := diagonal_commutator (κ := κ) (ad D.L ℝ z) (ad D.L ℝ (ad D.L ℝ u *ᵥ v))
      rw [← ad_bracket_eq_commutator, show ad D.L ℝ z *ᵥ ad D.L ℝ u *ᵥ v = ad D.L ℝ (ad D.L ℝ z *ᵥ u) *ᵥ v + ad D.L ℝ u *ᵥ ad D.L ℝ z *ᵥ v from
        leibniz_lie z u v, ad_add, map_add] at c
      simp only [killingTensorPairing, LinearMap.mk₂_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, killing_ad_mulVec_left]
      linear_combination (norm := module) (-2 : ℝ) • c
    rw [Matrix.mul_assoc, c, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, m u b, m u b, m _ (a u b), Matrix.zero_mul, add_zero,
      add_zero]

open N.A (weightFiltration6 weightSubmodule_antitone ev mem_realSpan_adjoin) in
theorem mem_traceOrthogonalCenter_and_ad_mem {T C s : ℕ} {τ : Fin s → ℝ} {κ : Fin s → Vec2 D.n ℝ} (C0 : 0 < C) (g : CellAssignment D T C y x h) (coordForm : Lie.OrthogonalTripotentDecomposition D.L x h τ κ) :
    h ∈ traceOrthogonalCenter D.L (∑ j, κ j) ∧ ∀ μ, 0 ≤ μ → ∀ z ∈ LaurentPoly D.L h μ, ∀ u ∈ LaurentPoly D.L (∑ j, κ j) 1, ad D.L ℝ z *ᵥ u ∈ LaurentPoly D.L (∑ j, κ j) 1 := by
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := exists_reduction_data2 g
  have M := (all_domains D).cartanDecompositionPoint x B.1
  have C := Z.C
  have hLogMulPos := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith [B.2.1]))
  obtain ⟨φ, r⟩ := N.NilpotentOrbitDegeneration.mem_roots_map_of_eval_eq_zero (D := D)
  obtain ⟨_, e, b, -, O, F, -, b1, hBaseBound, hBaseAux⟩ := (all_domains D).eventual_base_mem r Z.F Z.D
    (fun b => reduce_integer_eq (P := P) a b ▸ fun φ _ m => cast_mem_realSpan (mem_real_span_iff_rho_add_central.1 m φ)) B.1
  have st := (hBaseAux Finset.univ (by simp)).1
  have R := O.degree_blockSum_ge M F Finset.univ
  have e1 : ∑ i, e i ∈ weightFiltration6 (coordinateVector2 P) a 1 := sum_mem fun i _ => weightSubmodule_antitone (b1 i).1 (b1 i).2.2.1
  replace hBaseBound := hBaseBound.1
  rw [Finset.sum_add_distrib, ← map_sum] at hBaseBound
  generalize ∑ i, e i = E, N.A.Frame2.corootSum e (twistTerm D x ∘ e) Finset.univ = w at R st e1 hBaseBound
  have hScaleKappa : ∀ j, twistTerm D x (κ j) = -κ j := fun j => mem_lie_pp_iff.1 (coordForm.pos j).2.2.1
  have fr := fun τ => N.A.exists_ad_eigenvector_decomp M (τ := τ) hScaleKappa (fun j => by
    have := (coordForm.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) coordForm.kernel_iff_of_simple_factors
  obtain ⟨ε, f1, f2⟩ := fr τ
  rw [← coordForm.sum] at f1 f2
  have e0 := N.A.unique_of_compatible C Z.F Z.D (sum_mem fun j _ => (Z.scaled_adjoint_product_nonneg (f1 j).1 (coordForm.pos j).1).1) e1 (Z.hPrimeCase hLogMulPos f2) hBaseBound
  have sq : ∀ u ∈ ev w 2, ∀ v, twistTerm D x v = -v → u - twistTerm D x u = ⁅v, x⁆ → ⁅u, twistTerm D x E⁆ + ⁅E, twistTerm D x u⁆ = -v := fun u m v p q => by
    have lie_sub_eq_zero := (R.lie_sub_eq_zero M m).2
    have l1 := congrArg (twistTerm D x) lie_sub_eq_zero
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← sub_neg_eq_add, ← l1, ← lie_sub_eq_zero, ← sub_lie, q, ← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact isOdd_iff_ad_sq.1 p
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have := sq E (mem_realSpan_adjoin.2 R.top) (∑ j, κ j) (by simp only [map_sum, hScaleKappa, Finset.sum_neg_distrib]) (by
      rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
      exact Finset.sum_congr rfl fun j _ => (f1 j).2)
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • this
  have hEigenIff : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ v ∈ LaurentPoly D.L (∑ j, κ j) 1 := fun v => by
    rw [mem_realSpan_adjoin, smul_lie, smul_right_inj (two_ne_zero' ℝ), mem_eigenspace_iff3, one_smul]
    rfl
  obtain ⟨ε, f1, -⟩ := fr 1
  refine ⟨coordForm.sum ▸ sum_mem fun j _ => Submodule.smul_mem _ _ ?_, fun μ l z m u b => (hEigenIff _).1 (st z (l.eq_or_lt.elim (fun l => Z.hPrimeCase hLogMulPos
    ((mem_eigenspace_iff3.1 m).trans (by rw [← l, zero_smul]))) fun l => weightSubmodule_antitone zero_le_one (Z.scaled_adjoint_product_nonneg (mem_eigenspace_iff3.1 m) l).1) u ((hEigenIff u).2 b))⟩
  have m : ε j ∈ LaurentPoly D.L (∑ j, κ j) 1 := mem_eigenspace_iff3.2 (.trans (congrArg (⁅·, ε j⁆) (Finset.sum_congr rfl fun i _ => (one_smul ℝ (κ i)).symm) :) (f1 j).1)
  rw [← neg_mem_iff, ← sq _ ((hEigenIff _).2 m) _ (hScaleKappa j) (f1 j).2]
  exact add_mem (Submodule.subset_span ⟨_, m, _, rfl⟩) (Submodule.subset_span ⟨_, (hEigenIff _).1 (mem_realSpan_adjoin.2 R.top), _, rfl⟩)

end PureShimura2.EntrywiseAnalyticAt.G.I
