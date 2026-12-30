module
public import AbcConjecture.NumberFields.TorusDescent.SymbolSlopeBound

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
open Polynomial AbcNumberFields.SharpDiscriminant.StateDescentLemmas

namespace ArcRootsOf

theorem ofCoeff_monic {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {d : ℕ} (t : Fin d → R) :
    (ofCoeff t).Monic ∧ (ofCoeff t).natDegree = d := by
  have h := degree_sum_fin_lt t
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [ofCoeff, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem map_ofCoeff {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {d : ℕ} (t : Fin d → R) : (ofCoeff t).map f = ofCoeff (fun l => f (t l)) := by
  simp [ofCoeff, Polynomial.map_sum]

theorem ofCoeff_charCoeff {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F)
    (hd : Module.finrank ℚ F = d) : ofCoeff (charCoeff d x₀) = (Algebra.lmul ℚ F x₀).charpoly := by
  have hm := LinearMap.charpoly_monic (Algebra.lmul ℚ F x₀)
  have hn : (Algebra.lmul ℚ F x₀).charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, hd]
  conv_rhs => rw [hm.as_sum, hn]
  rw [ofCoeff, ← Fin.sum_univ_eq_sum_range (fun i => C ((Algebra.lmul ℚ F x₀).charpoly.coeff i) * X ^ i) d]
  rfl

theorem embeddings_mul_leftMulMatrix {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d : ℕ}
    (σ : Fin d → (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ k, σ i (e k) * algebraMap ℚ L (e.repr (x * e j) k) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

theorem det_embeddings_ne_zero {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) = (Algebra.embeddingsMatrixReindex ℚ L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ L)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ L).injective h)

theorem charpoly_map_eq_prod {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x : F) (hd : Module.finrank ℚ F = d) :
    (Algebra.lmul ℚ F x).charpoly.map (algebraMap ℚ L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) ℚ F := Module.finBasisOfFinrankEq ℚ F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (det_embeddings_ne_zero σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← embeddings_mul_leftMulMatrix (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]

theorem roots_prod_fin {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (v : Fin d → R) :
    (∏ i, (X - C (v i))).roots = Multiset.map v Finset.univ.val := by
  have h := roots_multiset_prod_X_sub_C (Multiset.map v Finset.univ.val)
  rwa [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at h

theorem card_filter_eq_count {α : Type} [DecidableEq α] {d : ℕ} (f : Fin d → α) (c : α) :
    (Finset.univ.filter fun j => f j = c).card = Multiset.count c (Multiset.map f Finset.univ.val) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

theorem exists_equiv_of_map_eq {α : Type} [DecidableEq α] {d : ℕ} (f g : Fin d → α)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin d ≃ Fin d, ∀ i, g (e i) = f i := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter_eq_count, card_filter_eq_count, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

def firstOrder (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

theorem firstOrder_apply {L : Type} [CommRing L] (f : PowerSeries L) :
    firstOrder L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f) :=
  rfl

theorem snd_eval {L : Type} [CommRing L] (P U : L[X]) (y b : L) :
    (eval (TrivSqZeroExt.inl y + TrivSqZeroExt.inr b)
      (P.map (TrivSqZeroExt.inlHom L L) + C DualNumber.eps * U.map (TrivSqZeroExt.inlHom L L))).snd =
      (derivative P).eval y * b + U.eval y := by
  have hsq : (TrivSqZeroExt.inr b : DualNumber L) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  have hinl : ∀ Q : L[X], eval (TrivSqZeroExt.inl y) (Q.map (TrivSqZeroExt.inlHom L L)) =
      TrivSqZeroExt.inl (Q.eval y) := fun Q => eval_map_apply (TrivSqZeroExt.inlHom L L) y
  rw [eval_add_of_sq_eq_zero _ _ _ hsq]
  simp [derivative_map, hinl]
  ring

theorem inr_eq_eps_mul {L : Type} [CommRing L] (b : L) :
    (TrivSqZeroExt.inr b : DualNumber L) = DualNumber.eps * TrivSqZeroExt.inl b := by
  ext <;> simp

end ArcRootsOf

open ArcRootsOf in
theorem arcRootsOf : ArcRootsOf := by
  intro hSS hTruncatedSeriesSplitting F L _ _ _ _ _ d x₀ σ u γ hd hArc
  classical
  set t := charCoeff d x₀ with ht
  set U : ℚ[X] := ∑ l, C (u l) * X ^ (l : ℕ) with hU
  set G : (PowerSeries L)[X] := ofCoeff (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) with hG
  have hgL : (ofCoeff t).map (algebraMap ℚ L) = ∏ i, (X - C (σ i x₀)) := by
    rw [ht, ofCoeff_charCoeff x₀ hd, charpoly_map_eq_prod σ x₀ hd]
  have hsym : ∀ s ∈ symbols d G, PowerSeries.coeff 0 s = 0 → s = 0 := by
    intro s hs h0
    let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries L := (PowerSeries.map (algebraMap ℚ L)).toRatAlgHom
    have hmem : s ∈ rootSymbols (φ ∘ γ) := List.mem_append_left _ hs
    rw [hSS.1 _ _ φ d γ] at hmem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    have hf0 : PowerSeries.coeff 0 f = 0 := by
      apply (algebraMap ℚ L).injective
      simpa [φ] using h0
    rw [hArc.2 f hf hf0, map_zero]
  obtain ⟨a, hGa, -, hsame⟩ := hTruncatedSeriesSplitting L d G (ofCoeff_monic _).1 (ofCoeff_monic _).2 hsym
  have hconst : ∏ j, (X - C (PowerSeries.coeff 0 (a j))) = ∏ i, (X - C (σ i x₀)) := by
    have h := congrArg (Polynomial.map (PowerSeries.constantCoeff (R := L))) hGa
    have h1 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ L) (γ l)) = algebraMap ℚ L (t l) :=
      fun l => by rw [← (hArc.1 l).1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    rw [hG, map_ofCoeff] at h
    simp only [h1] at h
    rw [← hgL, map_ofCoeff, h]
    simp [Polynomial.map_prod]
  have hroots : Multiset.map (fun j => PowerSeries.coeff 0 (a j)) Finset.univ.val =
      Multiset.map (fun i => σ i x₀) Finset.univ.val := by
    rw [← roots_prod_fin, hconst, roots_prod_fin]
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq _ _ hroots.symm
  refine ⟨fun i => a (e i), ?_, fun i => ⟨he i, ?_⟩⟩
  · rw [hGa]
    exact (Equiv.prod_comp e fun j => X - C (a j)).symm
  set y := σ i x₀ with hy
  set m := rootMultiplicity x₀ ((ofCoeff t).map (algebraMap ℚ F)) with hm
  have hmL : m = Multiset.count y (Multiset.map (fun i => σ i x₀) Finset.univ.val) := by
    rw [← roots_prod_fin, ← hgL, count_roots, hm,
      eq_rootMultiplicity_map (σ i : F →+* L).injective x₀, Polynomial.map_map]
    congr 2
    exact (σ i).comp_algebraMap
  have hm1 : 1 ≤ m := by
    rw [hmL]
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have hdvd : (X - C (a (e i))) ^ m ∣ G := by
    rw [hGa, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => PowerSeries.coeff 0 (a j) = y)]
    refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
    have h : ∀ j ∈ Finset.univ.filter (fun j => PowerSeries.coeff 0 (a j) = y),
        X - C (a j) = X - C (a (e i)) := fun j hj => by
      rw [hsame j (e i) ((Finset.mem_filter.1 hj).2.trans (he i).symm)]
    rw [Finset.prod_congr rfl h, Finset.prod_const, card_filter_eq_count (fun j => PowerSeries.coeff 0 (a j)) y,
      hroots, ← hmL]
  have hroot : eval (a (e i)) (hasseDeriv (m - 1) G) = 0 := by
    have hG0 : G ≠ 0 := (ofCoeff_monic _).1.ne_zero
    have hlt : m - 1 < rootMultiplicity (a (e i)) G := by
      have := (le_rootMultiplicity_iff hG0).2 hdvd
      omega
    have h1 := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    rw [← factorial_smul_hasseDeriv, IsRoot.def, LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at h1
    have hne : ((m - 1).factorial : PowerSeries L) ≠ 0 := fun h => by
      have h2 := congrArg (PowerSeries.coeff 0) h
      simp [Nat.factorial_ne_zero] at h2
    exact (mul_eq_zero.1 h1).resolve_left hne
  have hGmap : G.map (firstOrder L) =
      ((ofCoeff t).map (algebraMap ℚ L)).map (TrivSqZeroExt.inlHom L L) +
        C DualNumber.eps * (U.map (algebraMap ℚ L)).map (TrivSqZeroExt.inlHom L L) := by
    have h1 : ∀ l, firstOrder L (PowerSeries.map (algebraMap ℚ L) (γ l)) =
        TrivSqZeroExt.inl (algebraMap ℚ L (t l)) + DualNumber.eps * TrivSqZeroExt.inl (algebraMap ℚ L (u l)) :=
      fun l => by rw [firstOrder_apply, PowerSeries.coeff_map, PowerSeries.coeff_map, (hArc.1 l).1, (hArc.1 l).2,
        inr_eq_eps_mul]
    rw [hG, map_ofCoeff, map_ofCoeff, map_ofCoeff, hU]
    simp only [h1, ofCoeff, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, C_add, C_mul,
      Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [TrivSqZeroExt.inlHom_apply]
    ring
  have hfo := congrArg (fun z => (firstOrder L z).snd) hroot
  simp only [map_zero, TrivSqZeroExt.snd_zero] at hfo
  rw [← eval_map_apply, ← hasseDeriv_map, hGmap, firstOrder_apply, he i, map_add, ← smul_eq_C_mul, map_smul,
    smul_eq_C_mul, hasseDeriv_map (TrivSqZeroExt.inlHom L L), hasseDeriv_map (TrivSqZeroExt.inlHom L L), snd_eval,
    hasseDeriv_map, hasseDeriv_map, derivative_map,
    eval_map_algebraMap, eval_map_algebraMap] at hfo
  have hσ : ∀ P : ℚ[X], aeval (σ i x₀) P = σ i (aeval x₀ P) := fun P => aeval_algHom_apply (σ i) x₀ P
  rw [hσ, hσ] at hfo
  have hF0 : (ofCoeff t).map (algebraMap ℚ F) ≠ 0 := ((ofCoeff_monic t).1.map _).ne_zero
  have hD : aeval x₀ (derivative (hasseDeriv (m - 1) (ofCoeff t))) ≠ 0 := by
    intro h0
    rw [← eval_map_algebraMap, ← derivative_map, ← hasseDeriv_map] at h0
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := F) 1 (m - 1)) ((ofCoeff t).map (algebraMap ℚ F))
    rw [LinearMap.comp_apply, hasseDeriv_one', show 1 + (m - 1) = m by omega, Nat.choose_one_right,
      LinearMap.smul_apply] at hcomp
    rw [hcomp, eval_smul, smul_eq_zero] at h0
    have h3 := eval_iterate_derivative_rootMultiplicity (p := (ofCoeff t).map (algebraMap ℚ F)) (t := x₀)
    rw [← hm, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul] at h3
    have h4 := eval_divByMonic_pow_rootMultiplicity_ne_zero x₀ hF0
    rw [← hm] at h4
    rcases h0 with h0 | h0
    · omega
    · rw [h0, smul_zero] at h3
      exact h4 (by simpa [Nat.factorial_ne_zero] using h3.symm)
  show PowerSeries.coeff 1 (a (e i)) =
    σ i (-aeval x₀ (hasseDeriv (m - 1) U) / aeval x₀ (derivative (hasseDeriv (m - 1) (ofCoeff t))))
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (σ i)).2 hD)]
  linear_combination hfo

end AbcNumberFields.TorusTowers
