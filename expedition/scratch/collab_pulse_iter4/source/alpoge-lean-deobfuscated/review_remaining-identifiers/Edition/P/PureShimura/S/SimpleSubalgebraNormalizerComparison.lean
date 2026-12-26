/- Reading edition
Compares Cartan data of a simple subalgebra embedded in a larger Lie algebra, relating
root values through an integral matrix and bounding centralizer eigenspaces under rank
hypotheses.
-/

import P.PureShimura.C.CartanWeightBasesAndKillingForm
import P.PureShimura.D.DFourRootsAndLatticeEmbeddings
import P.PureShimura.S.SlTwoStringsAndWeightShifts
import P.PureShimura.E.ExtendedGaloisImageStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT
open Matrix PureShimura2.Lie LieAlgebra LieModule LieSubalgebra Finset
open PureShimura2.E (lieCentralizer extensionCandidates)
variable {𝔤 𝔰 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔰] [LieAlgebra ℂ 𝔰] {H : LieSubalgebra ℂ 𝔤} {H' : LieSubalgebra ℂ 𝔰}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : Basis ι H} {b' : Basis κ H'} {f : 𝔰 →ₗ⁅ℂ⁆ 𝔤}
  {x y : 𝔤} {c : ℂ}

theorem mem_centralizer_iff2 : y ∈ lieCentralizer f ↔ ∀ z, ⁅y, f z⁆ = 0 :=
  (Submodule.mem_iInf _).trans (forall_congr' fun z => by rw [LinearMap.mem_ker, ad_apply, ← lie_skew, neg_eq_zero])
theorem ResidueVector (h : LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x) (n : y ≠ 0) (e : ⁅x, y⁆ = c • y) : ∃ m : ℤ, |m| ≤ 1 ∧ c = m := by
  have := LinearMap.congr_fun h y
  simp only [pow_three, Module.End.mul_apply, ad_apply, e, lie_smul, smul_smul] at this
  have k : c * ((c - 1) * (c + 1)) = 0 := by linear_combination smul_left_injective ℂ n this
  rcases mul_eq_zero.1 k with k | k
  · exact ⟨0, by simp, by simpa using k⟩
  rcases mul_eq_zero.1 k with k | k
  exacts [⟨1, by simp, by simpa [sub_eq_zero] using k⟩, ⟨-1, by simp, by simpa [add_eq_zero_iff_eq_neg] using k⟩]
theorem injective_of_simple_ne_zero [IsSimple ℂ 𝔰] (n : f ≠ 0) : Function.Injective f := f.ker_eq_bot.1 ((IsSimple.eq_bot_or_eq_top _).resolve_right
  fun e => n (LieHom.ext fun y => LieHom.mem_ker.1 (e.ge (LieSubmodule.mem_top y))))
theorem isSl2Triple_map {h e e' : 𝔰} (i : Function.Injective f) (t : IsSl2Triple h e e') : IsSl2Triple (f h) (f e) (f e') :=
  ⟨(map_ne_zero_iff f i).2 t.1, by rw [← f.map_lie, t.2], by rw [← f.map_lie, t.3, map_nsmul], by
    rw [← f.map_lie, t.4, map_neg, map_nsmul]⟩
variable (f) in
def IntertwinesBracket (x : 𝔤) (z : H') : Prop := ∀ y, ⁅x, f y⁆ = f ⁅z.1, y⁆
omit [DecidableEq κ] in
theorem IntertwinesBracket.hEq6 {z : H'} (a : IntertwinesBracket f x z) (i : κ) : ⁅x, f (b'.e i)⁆ = b'.baseSupp i z • f (b'.e i) ∧
    ⁅x, f (b'.f i)⁆ = -b'.baseSupp i z • f (b'.f i) :=
  ⟨by rw [a, ← map_smul, b'.baseSupp_apply_smul_e]; rfl, by rw [a, ← map_smul, neg_smul, b'.baseSupp_apply_smul_f, neg_neg]; rfl⟩
variable [FiniteDimensional ℂ 𝔤] [FiniteDimensional ℂ 𝔰] [IsSimple ℂ 𝔤] [IsSimple ℂ 𝔰] (bounds_pull : Function.Injective f)
section
omit [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤]
include bounds_pull
theorem IntertwinesBracket.min {z : H'} (a : IntertwinesBracket f x z) (h : LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x) : ∃ p, HasBaseSupport b' z p ∧ isMinuscule b'.A p := by
  choose p _ e using fun i => ResidueVector h ((map_ne_zero_iff f bounds_pull).2 (b'.sl2 i).e_ne_zero) (a.hEq6 i).1
  refine ⟨p, e, fun v r => ?_⟩
  obtain ⟨y, n, k⟩ := exists_root_vector_of_isRoot b' id r
  obtain ⟨m, l, o⟩ := ResidueVector h ((map_ne_zero_iff f bounds_pull).2 n) ((a y).trans ((congrArg f (k z)).trans (map_smul f _ y)))
  exact (Int.cast_injective (α := ℂ) ((HasBaseSupport.sum2 e v).symm.trans o)).symm ▸ l
omit [DecidableEq κ] in
include b' in
theorem exists_comparison_of_normalizer (a : x ∈ f.range.normalizer) (o : ∀ z ∈ H', ⁅x, f z⁆ = 0) : ∃ z : H', IntertwinesBracket f x z :=
  let ⟨z, e⟩ := exists_inner_of_normalizer f bounds_pull a
  ⟨⟨z, b'.isCartanSubalgebra.2.le ((mem_normalizer_iff _ z).2 fun y m =>
    (map_eq_zero_iff f bounds_pull).1 ((e y).symm.trans (o y m)) ▸ zero_mem H')⟩, e⟩
end
attribute [local instance 100] LieRing.ofAssociativeRing in
include bounds_pull in
theorem upper_companion {r : ℕ} {b : Basis (Fin r) H} (hFinMod : DefiningMatrixHeightBound) (hMaps3 : ∀ z ∈ H', f z ∈ H) (i₀ : κ) {ϖ : Fin r → ℤ} (w : isNonzeroMinuscule b.A ϖ) :
    ∃ indices3 : κ → ℤ, indices3 ≠ 0 ∧ ∀ (x : H) z p q, IntertwinesBracket f x z → HasBaseSupport b x p → HasBaseSupport b' z q → ExplicitAbc b.A ϖ p → ExplicitAbc b'.A indices3 q := by
  obtain ⟨s, ρ, s1, s2, hRhoSpec⟩ := hFinMod 𝔤 H r b ϖ w
  let τ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (s → ℂ) := ⟨toLinAlgEquiv'.toLinearMap ∘ₗ ρ, fun {x y} =>
    (congrArg toLinAlgEquiv' (s2 x y)).trans (by rw [map_sub, map_mul, map_mul]; rfl)⟩
  have d : ∀ x : H, (ρ x).IsDiag := fun x => (Submodule.span_le (p := (diagonalLinearMap s ℂ ℂ).range.comap ρ)).2
    (Set.range_subset_iff.2 fun i => ⟨_, IsDiag.diagonal_diag fun m m' n => by
      change ρ _ m m' = 0
      rw [← (b.sl2 i).lie_e_f, s2, (hRhoSpec i).2, (hRhoSpec i).1, Matrix.sub_apply, mul_apply, mul_apply, sum_eq_zero, sum_eq_zero, sub_zero] <;>
        intro k _ <;> simp only [transpose_apply, of_apply, mul_ite, mul_one, mul_zero, ite_eq_right_iff, one_ne_zero]
      exacts [fun u v => n (Subtype.ext (v.trans u.symm)), fun u v => n (Subtype.ext (add_right_cancel (v.symm.trans u)))]⟩)
    (b.coe_cartan_eq_span.le x.2) |>.elim fun u e => e ▸ isDiag_diagonal u
  have ap : ∀ (x : H) v m, (τ x v) m = ρ x m m * v m := fun x v m =>
    (congrArg (fun A => (A *ᵥ v) m) (d x).diagonal_diag.symm).trans (mulVec_diagonal _ v m)
  have st : ∀ (x : H) i (m m' : s), m'.1 = m.1 + Pi.single i 1 → ρ x m m - ρ x m' m' = b.baseSupp i x := fun x i m m' e => by
    have := congrFun₂ ((s2 x (b.e i)).symm.trans ((congrArg ρ (b.baseSupp_apply_smul_e i x).symm).trans (map_smul ρ _ _))) m m'
    rw [← (d x).diagonal_diag, Matrix.sub_apply, diagonal_mul, mul_diagonal] at this
    simpa [(hRhoSpec i).1, e] using this
  have hResidualCondition : ∀ m, IsInvariantFamily b.A ϖ m → isMinuscule b.Aᵀ (ϖ - m ᵥ* b.A) := fun m o => by
    induction o with
    | z => simpa using w.2
    | s m i _ ih =>
      refine fun v r => le_of_eq_of_le (congrArg _ ?_) (ih _ (isRoot_reflect r i))
      rw [dot_reflection_swap, add_vecMul, single_vecMul, sub_add_eq_sub_sub, dotProduct_sub v _ (_ • _), dotProduct_smul, vecMul_transpose,
        mul_comm, dotProduct_comm v (row _ _)]; rfl
  replace st : ∀ (x : H) m, IsInvariantFamily b.A ϖ m → ∀ m' : s, m'.1 = m → ρ x m' m' = ρ x ⟨0, (s1 0).2 .z⟩ ⟨0, (s1 0).2 .z⟩ -
      ∑ k, m k * b.baseSupp k x := fun x m o => by
    induction o with
    | z => rintro ⟨_, _⟩ rfl; simp
    | s m i o ih =>
      intro m' e
      have := abs_le.1 (abs_coord_le_one_of_minuscule (hResidualCondition m o) i)
      generalize (ϖ - m ᵥ* b.A) i = c at *
      simp only [Pi.add_apply, Int.cast_add, add_mul, sum_add_distrib, ← sub_sub, ← ih ⟨m, (s1 m).2 o⟩ rfl]
      obtain rfl | rfl | rfl : c = 1 ∨ c = 0 ∨ c = -1 := by omega
      exacts [by simp [Pi.single_apply, ← st x i ⟨m, (s1 m).2 o⟩ m' e],
        by simp [show m' = ⟨m, (s1 m).2 o⟩ from Subtype.ext (by simpa using e)],
        by simp [Pi.single_apply, ← st x i m' ⟨m, (s1 m).2 o⟩ (by simp [e, Pi.single_neg])]]
  have hCompInjective : Function.Injective (τ.comp f) := (injective_of_simple_ne_zero (f := τ) fun z => w.1 (funext fun i => by
    have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
    have k := fun m => (mul_one _).symm.trans ((ap (b.h' i) 1 m).symm.trans (show _ = 0 by rw [z]; rfl))
    simpa [k, Pi.single_apply] using st (b.h' i) _ (.s 0 i .z) ⟨_, (s1 _).2 (.s 0 i .z)⟩ rfl)).comp bounds_pull
  have t := fun i => isSl2Triple_map hCompInjective (b'.sl2 i)
  have ev : ∀ (x : H) m, ⁅τ x, (Pi.single m 1 : s → ℂ)⁆ = ρ x m m • (Pi.single m 1 : s → ℂ) := fun x m => funext fun k =>
    (ap x _ k).trans (by by_cases q : k = m <;> simp [q])
  obtain ⟨m₀, n⟩ := not_forall.1 fun z => (t i₀).1 (LinearMap.ext fun v => funext fun m =>
    (ap ⟨_, hMaps3 _ (b'.h' i₀).2⟩ v m).trans (mul_eq_zero_of_left (z m) _))
  choose indices3 e using fun i => (M.integral_weight_and_shifted_vector_of_isSl2Triple (t i) (Pi.single_ne_zero_iff.2 one_ne_zero) (ev ⟨_, hMaps3 _ (b'.h' i).2⟩ m₀)).1
  have k : ∀ n, IsInvariantFamily b'.A indices3 n → ∃ m, ∀ (x : H) z, IntertwinesBracket f x z → ρ x m m = ρ x m₀ m₀ - ∑ k, n k * b'.baseSupp k z := fun n o => by
    induction o with
    | z => exact ⟨m₀, by simp⟩
    | s n i _ ih =>
      obtain ⟨m, l⟩ := ih
      obtain ⟨v, v0, u⟩ := M.exists_shifted_eigenvector_of_isSl2Triple (t i) (Pi.single_ne_zero_iff.2 one_ne_zero) (ev ⟨_, hMaps3 _ (b'.h' i).2⟩ m)
      obtain ⟨m', v0⟩ := Function.ne_iff.1 v0
      refine ⟨m', fun x z a => (mul_right_cancel₀ v0 ((ap x v m').symm.trans (congrFun (u (τ x) _ _ ((τ.map_lie _ _).symm.trans
        ((congrArg τ (a.hEq6 i).1).trans (map_smul τ _ _))) ((τ.map_lie _ _).symm.trans ((congrArg τ (a.hEq6 i).2).trans
        (map_smul τ _ _))) (ev x m)) m'))).trans ?_⟩
      rw [l x z a, l _ (b'.h' i) fun y => (f.map_lie _ y).symm, e]
      simp [Pi.single_apply, add_mul, sum_add_distrib, vecMul, dotProduct, sub_sub]
  refine ⟨indices3, fun z => n (by simpa [z] using e i₀), fun x z p q a u v o n n' c c' => ?_⟩
  obtain ⟨m, l⟩ := k n c
  obtain ⟨m', l'⟩ := k n' c'
  refine le_of_eq_of_le (Int.cast_injective (α := ℂ) ?_) (o _ _ ((s1 _).1 m.2) ((s1 _).1 m'.2))
  simp only [sub_dotProduct, Int.cast_sub, ← u.sum2, ← v.sum2]
  linear_combination l x z a - l' x z a - st x _ ((s1 _).1 m.2) m rfl + st x _ ((s1 _).1 m'.2) m' rfl

variable {N : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ} {N' : (κ → ℤ) →ₗ[ℤ] (κ → ℤ) →ₗ[ℤ] ℚ} (h : CartanDualPairing b.A N) (h' : CartanDualPairing b'.A N')
  (hMaps3 : ∀ z ∈ H', f z ∈ H) {I : Type} [Fintype I] {B : Module.Basis I ℂ 𝔤} {w : I → ι → ℤ} (W : ambient b B w) {F : Matrix κ ι ℤ}
variable (b b' F) in
structure CoordinateRankEmbedding : Prop where
  inducedMap : F * b.A * Fᵀ = b'.A
  va : ∀ z : κ → ℤ, HasBaseSupport b ⟨_, hMaps3 _ (∑ j, z j • b'.h' j).2⟩ (b.A *ᵥ (z ᵥ* F))
  ac : ∀ (x : H) z p, IntertwinesBracket f x z → HasBaseSupport b x p → HasBaseSupport b' z (F *ᵥ p)
include bounds_pull h h' W
omit [FiniteDimensional ℂ 𝔰] [IsSimple ℂ 𝔰] in
theorem copyIndex {x : H} {z p q y} (a : IntertwinesBracket f x z) (u : HasBaseSupport b x p) (v : HasBaseSupport b' z q) (d : y ⬝ᵥ b'.A *ᵥ y = 4) (e : y ⬝ᵥ q = 2)
    (o : N p p = 1 ∨ N p p ≤ 3 / 2 ∧ ∀ q, N q q ≤ 1 → q = 0) :
    ∃ F, CoordinateRankEmbedding b b' hMaps3 F ∧ (N p p = 1 → (2 : ℤ) • p = b.A *ᵥ (y ᵥ* F)) := by
  have t := fun i => isSl2Triple_map bounds_pull (b'.sl2 i)
  choose η hη using fun i j => (M.integral_weight_and_shifted_vector_of_isSl2Triple (t i) (b.sl2 j).e_ne_zero (b.baseSupp_apply_smul_e j ⟨_, hMaps3 _ (b'.h' i).2⟩).symm).1
  have c : ∀ i, ∃ v, LocalChartData3 b.A v ∧ v ⬝ᵥ η i = 2 := fun i => by
    obtain ⟨j, n⟩ := Finsupp.ne_iff.1 (B.repr.map_ne_zero_iff.2 (t i).e_ne_zero)
    have k : w j ⬝ᵥ η i = 2 := by exact_mod_cast (HasBaseSupport.sum2 (hη i) _).symm.trans (W.sup2 ((t i).lie_h_e_smul ℂ) n)
    exact ⟨_, W.mem_roots_map_of_eval_eq_zero j fun z => by simp [z] at k, k⟩
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (show y ≠ 0 from fun n => by simp [n] at e)
  obtain ⟨δ, δ0, k⟩ := killing_eq_scaled_pairing h (c i₀).choose_spec.1.choose
  obtain ⟨δ', k'⟩ := exists_killing_scale_on_coroots f h'.isActiveSlot h'.sym i₀
  replace k := fun (x : H) z p (a : IntertwinesBracket f x z) (u : HasBaseSupport b x p) i => (k x _ p _ u (hη i)).symm.trans (k' i x _ (a.hEq6 i).1)
  have ac : ∀ j, IntertwinesBracket f (f (b'.h j)) (b'.h' j) := fun j y => (f.map_lie _ y).symm
  obtain rfl : δ' = (N (η i₀) (η i₀) / 2 : ℚ) * δ := by
    have := k _ _ _ (ac i₀) (hη i₀) i₀
    rw [b'.baseSupp_apply_h', h'.isActiveSlot.two] at this
    push_cast at this ⊢
    linear_combination -this / 2
  simp only [← mul_assoc, mul_left_inj' δ0] at k
  generalize N (η i₀) (η i₀) / 2 = t at k
  obtain ⟨rfl, F, f1, f2, hFConclusion⟩ := h.maxCoord h' (η := of η) (t := t) (fun i j => by
    exact_mod_cast b'.baseSupp_apply_h' i j ▸ k _ _ _ (ac j) (hη j) i) (fun i => by exact_mod_cast v i ▸ k x z p a u i) c d e o
  refine ⟨F, ⟨f2, fun z j => ?_, fun x z p a u i => ?_⟩, hFConclusion⟩
  · rw [show (⟨_, hMaps3 _ (∑ j, z j • b'.h' j).2⟩ : H) = ∑ j, z j • ⟨_, hMaps3 _ (b'.h' j).2⟩ from Subtype.ext (by simp)]
    simp only [vecMul_eq_sum, mulVec_sum, mulVec_smul, ← (f1 _).2, map_sum, map_zsmul, hη]
    simp
  · have := k x z p a u i
    rw [show η i = _ from (f1 i).2, h.hPairing6, Rat.cast_one, mul_one, Rat.cast_intCast] at this
    exact this.symm
variable {hMaps3} (E : CoordinateRankEmbedding b b' hMaps3 F)
include E
omit [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤]
theorem hFlatRep {j : I} {z : κ → ℤ} (e : w j = z ᵥ* F) (n : w j ≠ 0) : B j ∈ f.range.toSubmodule := by
  have r := (vecMul_gram_eq E.inducedMap z z).symm.trans (h.norm_eq_two_of_isRoot (e ▸ W.mem_roots_map_of_eval_eq_zero j n))
  obtain ⟨y, hYProperty, k⟩ := exists_root_vector_of_isRoot b' id (h'.isRoot_of_norm_eq_two r)
  obtain ⟨c, l⟩ := Submodule.mem_span_singleton.1 (mem_of_basis_support_mem B (W := ℂ ∙ B j) (y := f y) fun i m => W.inj j i (e.trans (W.joinedRays h
    (e ▸ W.mem_roots_map_of_eval_eq_zero j n) (E.va z) ((f.map_lie _ y).symm.trans ((congrArg f (k _)).trans ((map_smul f _ y).trans (congrArg (· • f y)
      (((rootValues_sum_smul_coroot z).sum2 z).trans (by rw [r]; rfl)))))) m).symm) n ▸ Submodule.mem_span_singleton_self _)
  exact (Submodule.smul_mem_iff _ (left_ne_zero_of_smul (l ▸ (map_ne_zero_iff f bounds_pull).2 hYProperty))).1 (l ▸ f.mem_range_self y)
theorem hProd5 (a : ∀ i, ⁅f (b'.h i), y⁆ = 0) : y ∈ f.range.normalizer ∧ y ∈ f.range.toSubmodule ⊔ lieCentralizer f := by
  have k : ∀ z, LocalChartData3 b'.A z → ∀ e, ⁅(∑ j, z j • b'.h' j).1, e⁆ = (2 : ℂ) • e → ⁅y, f e⁆ ∈ f.range.toSubmodule := fun z r e l =>
    mem_of_basis_support_mem B fun j m => by
      have s := (vecMul_gram_eq E.inducedMap z z).trans (h'.norm_eq_two_of_isRoot r)
      have := W.joinedRays h (h.isRoot_of_norm_eq_two s) (E.va z) (by
        rw [leibniz_lie, ← f.map_lie, l, map_smul, lie_smul]; simp [sum_lie, Basis.h', a]) m
      exact hFlatRep bounds_pull h h' W E this fun o => by simp [← this, o] at s
  have n := (mem_normalizer_iff f.range y).2 fun _ ⟨z, e⟩ => e ▸ lie_mem_of_generators (b := b') f (fun y v => f.range.lie_mem (f.mem_range_self y))
    (fun i => ⟨k _ (isRoot_single i) _ (by simpa [Pi.single_apply, Basis.h'] using (b'.sl2 i).lie_h_e_smul ℂ), k _ (isRoot_neg h'.isActiveSlot.two (isRoot_single i)) _
      (by simpa [Pi.single_apply, Basis.h'] using (b'.sl2 i).symm.lie_h_e_smul ℂ)⟩) z
  obtain ⟨z, e⟩ := exists_inner_of_normalizer f bounds_pull n
  exact ⟨n, add_sub_cancel (f z) y ▸ Submodule.add_mem_sup (f.mem_range_self z) (mem_centralizer_iff2.2 fun u => by
    rw [sub_lie, e, f.map_lie, sub_self])⟩
omit bounds_pull h' [FiniteDimensional ℂ 𝔰] [IsSimple ℂ 𝔰] in
theorem exists_point_coord (i : κ) : ∃ x : H, x.1 = f (b'.h i) ∧ ∀ v : ι → ℤ, ∑ k, v k * b.baseSupp k x = (F *ᵥ b.A *ᵥ v) i :=
  ⟨_, by simp [Pi.single_apply, Basis.h'], fun v => ((E.va (Pi.single i 1)).sum2 v).trans (by
    rw [h.dot_mulVec_comm, ← dotProduct_mulVec, single_dotProduct, one_mul])⟩
variable [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤]
theorem scaledBound3 {x : H} {p y} (u : HasBaseSupport b x p) (n : N p p = 1) (z : F *ᵥ p ≠ 0) (e : (2 : ℤ) • p = b.A *ᵥ (y ᵥ* F)) : x.1 ∈ f.range ∧
    ∃ ν ∈ H, adIntEigenspaceSum ν = ⊤ ∧ adIntEigenspaceSum ((2 : ℂ)⁻¹ • ν) = f.range.toSubmodule ⊔ lieCentralizer f := by
  have k : ∀ (x : H) p y, HasBaseSupport b x p → (2 : ℤ) • p = b.A *ᵥ (y ᵥ* F) → ∃ z : H', x.1 = f z := fun x p y u e =>
    ⟨(2 : ℂ)⁻¹ • ∑ j, y j • b'.h' j, (congrArg Subtype.val (sub_eq_zero.1 (W.model_hom_ext_of_projection (x := x - (2 : ℂ)⁻¹ • ⟨_, hMaps3 _
      (∑ j, y j • b'.h' j).2⟩) fun i => by rw [map_sub, map_smul, E.va, ← e, u]; simp))).trans (map_smul f _ _).symm⟩
  obtain ⟨ν, ⟨z, a⟩, a', a''⟩ := h.exists_half_lattice_vector h' E.inducedMap n z e
  obtain ⟨t, v⟩ := exists_cartan_with_root_values b fun i => ν i
  obtain ⟨t', v'⟩ := k t ν z v a
  obtain ⟨J, _, B', w', W'⟩ := exists_weightBasis b'
  refine ⟨(k x p y u e).elim fun z e => ⟨_, e.symm⟩, t, t.2, W.eigenspaces_sup_eq_top v, le_antisymm (fun y m => mem_of_basis_support_mem B fun j n => ?_)
    (sup_le (fun _ ⟨y, e⟩ => e ▸ Submodule.mem_comap.1 (mem_of_basis_support_mem B' fun j _ => Submodule.mem_comap.2 ?_)) fun y m =>
      Submodule.mem_iSup_of_mem 0 (Module.End.mem_eigenspace_iff.2 (by
        rw [ad_apply, smul_lie, v', ← lie_skew, mem_centralizer_iff2.1 m]; simp)))⟩
  · obtain ⟨c, l⟩ := W.perm_apply_eq_of_fixes_torsion (x := (2 : ℂ)⁻¹ • t) m n
    have o : F *ᵥ b.A *ᵥ w j = 0 → B j ∈ f.range.toSubmodule ⊔ lieCentralizer f := fun o => (hProd5 bounds_pull h h' W E fun i => by
      obtain ⟨x, s, s'⟩ := exists_point_coord h W E i
      rw [← s, W.norm_charpoly_root_le, s', o]; simp).2
    by_cases q : w j = 0
    · exact o (by simp [q])
    simp only [map_smul, smul_eq_mul, mul_left_comm _ (2 : ℂ)⁻¹, ← mul_sum, HasBaseSupport.sum2 v, inv_mul_eq_iff_eq_mul₀ (two_ne_zero' ℂ)] at l
    exact (a'' _ (W.mem_roots_map_of_eval_eq_zero j q) ⟨c, by exact_mod_cast l⟩).elim (fun ⟨z, s⟩ => Submodule.mem_sup_left (hFlatRep bounds_pull h h' W E s q)) o
  · obtain ⟨c, l⟩ : 2 ∣ w' j ⬝ᵥ F *ᵥ ν := (em (w' j = 0)).elim (fun q => by simp [q]) fun q => a' _ (W'.mem_roots_map_of_eval_eq_zero j q)
    refine Submodule.mem_iSup_of_mem c (Module.End.mem_eigenspace_iff.2 ?_)
    rw [ad_apply, smul_lie, v', LieHom.coe_toLinearMap, ← f.map_lie, W'.norm_charpoly_root_le, (E.ac t t' ν (fun y => v' ▸ (f.map_lie _ y).symm) v).sum2,
      l, map_smul, smul_smul]
    simp
theorem scaleVar (T : IsPrimrecBoundedIndex b'.A) (l : Fintype.card ι ≤ 7) (minorDet3 : ∀ q, N q q ≤ 1 → q = 0) (rk : (b.A.map (Int.cast : ℤ → ZMod 2)).rank ≤ 6)
    {x : H} {p} (u : HasBaseSupport b x p) : Module.finrank ℂ ↥(lieCentralizer f ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1) < 6 ∧
      ∃ ν ∈ H, adIntEigenspaceSum ν = ⊤ ∧ LinearMap.ker (LieAlgebra.ad ℂ 𝔤 ν) = f.range.toSubmodule ⊔ H.toSubmodule := by
  classical
  have := b.isLieAbelian_cartan
  have hBracketZero : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0 := fun x u y v => congrArg Subtype.val (trivial_lie_zero H H ⟨x, u⟩ ⟨y, v⟩)
  obtain ⟨J, _, B', w', W'⟩ := exists_weightBasis b'
  constructor
  · obtain ⟨β, g, -⟩ := h'.survives T (isRoot_single (T.2.1.choose 0))
    obtain ⟨S, s⟩ : ∃ S : Finset I, ∀ j, j ∈ S ↔ w j ⬝ᵥ p = 1 ∧ F *ᵥ b.A *ᵥ w j = 0 := ⟨univ.filter _, mem_filter_univ⟩
    have n : ∀ j ∈ S, w j ≠ 0 := fun j m z => by simpa [z] using ((s j).1 m).1
    refine ((Submodule.finrank_mono fun y m => mem_of_basis_support_mem B fun j n => Submodule.subset_span (mem_coe.2 (mem_image_of_mem B ((s j).2
      ⟨by exact_mod_cast (u.sum2 _).symm.trans (W.sup2 (Module.End.mem_eigenspace_iff.1 m.2 :) n), funext fun i => ?_⟩)))).trans
      ((finrank_span_finset_le_card _).trans card_image_le)).trans_lt ?_
    · obtain ⟨x, e, e'⟩ := exists_point_coord h W E i
      exact Int.cast_eq_zero.1 ((e' _).symm.trans (W.sup2 (by rw [← lie_skew, e, mem_centralizer_iff2.1 m.1]; simp) n))
    obtain rfl | ⟨j, m⟩ := S.eq_empty_or_nonempty
    · simp
    have k := h.hLeMulL minorDet3 rk (β := β * F) (by rw [← g, ← E.inducedMap, transpose_mul]; simp only [Matrix.mul_assoc])
      (insert (-w j) (S.image w)) ((forall_mem_insert _ _ _).2 ⟨⟨isRoot_neg h.isActiveSlot.two (W.mem_roots_map_of_eval_eq_zero j (n j m)), by
        rw [← mulVec_mulVec, mulVec_neg, mulVec_neg, ((s j).1 m).2, neg_zero, mulVec_zero]⟩, forall_mem_image.2 fun j m =>
        ⟨W.mem_roots_map_of_eval_eq_zero j (n j m), by rw [← mulVec_mulVec, ((s j).1 m).2, mulVec_zero]⟩⟩)
    rwa [card_insert_of_notMem fun o => (mem_image.1 o).elim fun i e => by simpa [e.2, ((s j).1 m).1] using ((s i).1 e.1).1,
      card_image_of_injOn fun i m j _ e => W.inj i j e (n i m)] at k
  obtain ⟨ν, a, a'⟩ := h.hOfFixed h' E.inducedMap (T.2.2.1 ((injective_and_card_le_of_nondegenerate E.inducedMap h'.inj).2.trans l)) (univ.image w)
  obtain ⟨t, v⟩ := exists_cartan_with_root_values b fun i => ν i
  obtain ⟨z, c⟩ := exists_comparison_of_normalizer (b' := b') bounds_pull (hProd5 bounds_pull h h' W E fun i => hBracketZero _ (hMaps3 _ (b'.h' i).2) _ t.2).1 fun z m => hBracketZero _ t.2 _ (hMaps3 z m)
  obtain rfl := W'.model_hom_ext_of_projection (x := z) fun i => by simpa [a] using E.ac t z ν c v i
  refine ⟨t, t.2, W.eigenspaces_sup_eq_top v, le_antisymm (fun y m => mem_of_basis_support_mem B fun j n => ?_) (sup_le (fun _ ⟨y, e⟩ => e ▸ (c y).trans (by simp))
    (hBracketZero _ t.2))⟩
  by_cases q : w j = 0
  · exact Submodule.mem_sup_right (W.tor j q)
  obtain ⟨z, s⟩ := a' _ (mem_image_of_mem w (mem_univ j)) (W.mem_roots_map_of_eval_eq_zero j q) (Int.cast_eq_zero.1 ((HasBaseSupport.sum2 v _).symm.trans
    (W.sup2 (m.trans (zero_smul ℂ y).symm) n)))
  exact Submodule.mem_sup_left (hFlatRep bounds_pull h h' W E s q)

end PureShimura2.LT
