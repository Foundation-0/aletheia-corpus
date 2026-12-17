/- Reading edition
Repeats the affine chart construction and shows derivatives of a homogeneous clearing
polynomial, evaluated on the chart, expand as weight-bounded combinations of derivatives
of the original polynomial.
-/

import P.Vojta.W.WittHenselLiftAndHomogeneousClearing

section

noncomputable section
namespace ArithmeticCore.V.Lifts3.Affine
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Lifts3.TruncCongr
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

section affine
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s n : ℕ}

variable (p K s n) in
def affineChart : CoordinateFamily p (Option (Fin s)) (WittCoordinatePolynomial K n (Fin s)) := fun o => o.elim 1 (wittVariables p _ K)

variable (K s n) in
abbrev AffineJetRing : Type := CoordPolynomial (WittCoordinatePolynomial K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
abbrev negWeightFiltration : WittAuxiliary.Filtration2 (AffineJetRing K s n) := WittAuxiliary.weightFiltration2 _ fun v => -perturbationWeight p v

variable (p K s n) in
abbrev affineCoeffFiltration : WittAuxiliary.Filtration2 (AffineJetRing K s n) :=
  coeffwiseFiltration K (perturbationWeight p) fun v : CoordIndex (fun _ : Option (Fin s) => n) =>
    if v.1.1 = none then 0 else perturbationWeight p v

variable (K s) in
def dehomogenize7 : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K :=
  aeval fun o => o.elim 1 X

theorem weight_neg_eq_neg_weight {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) :
    Finsupp.weight (fun v => -perturbationWeight p v) a = -Finsupp.weight (perturbationWeight p) a := by
  have h := weight_const_mul3 (-1) (perturbationWeight p) a
  simp only [neg_one_mul] at h
  exact h

theorem mem_negWeightFiltration_zero (f : AffineJetRing K s n) : f ∈ (negWeightFiltration p K s n).F 0 := by
  refine WittAuxiliary.mem_weightFiltration_iff.2 fun a _ => ?_
  rw [weight_neg_eq_neg_weight]
  linarith [perturbationWeight_nonneg (p := p) a]

theorem neg_le_weight_of_mem_support {f : AffineJetRing K s n} {x : ℤ} (hf : f ∈ (negWeightFiltration p K s n).F x)
    {a : WittMultiIndex fun _ : Option (Fin s) => n} (ha : a ∈ f.support) : -x ≤
        Finsupp.weight (perturbationWeight p) a := by
  have h1 := WittAuxiliary.mem_weightFiltration_iff.1 hf a ha
  rw [weight_neg_eq_neg_weight] at h1
  linarith

theorem algebraMap_mem_negWeightFiltration (c : K) :
    algebraMap K (AffineJetRing K s n) c ∈ (negWeightFiltration p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact WittAuxiliary.C_mem_weightFiltration _ _

theorem algebraMap_mem_affineCoeffFiltration (c : K) : algebraMap K (AffineJetRing K s n) c ∈ (affineCoeffFiltration p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact C_mem_filtration (WittAuxiliary.C_mem_weightFiltration _ _)

theorem wittVariables_negWeight_bound (o : Option (Fin s)) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (negWeightFiltration p K s n) (-1) m (wittVariables p (fun _ : Option (Fin s) => n) (WittCoordinatePolynomial K n (Fin s)) o) :=
  witt_variable_degree_bound _ o m fun v _ => by
    rw [neg_one_mul]
    exact WittAuxiliary.X_mem_weightFiltration _ v

theorem none_variable_degree_zero (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (affineCoeffFiltration p K s n) 0 m (wittVariables p (fun _ : Option (Fin s) => n) (WittCoordinatePolynomial K n (Fin s)) none) :=
  witt_variable_degree_bound _ none m fun v hWitness => by
    have h := X_mem_coeffwiseFiltration (K := K) (wz := perturbationWeight (dep := fun _ : Fin s => n) p)
      (ws := fun v : CoordIndex (fun _ : Option (Fin s) => n) => if v.1.1 =
          none then 0 else perturbationWeight p v) v
    simp only [hWitness, if_true] at h
    rw [zero_mul]
    exact h

theorem some_variable_degree_one (l : Fin s) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (affineCoeffFiltration p K s n) 1 m (wittVariables p (fun _ : Option (Fin s) => n) (WittCoordinatePolynomial K n (Fin s)) (some l)) :=
  witt_variable_degree_bound _ (some l) m fun v hWitness => by
    have h := X_mem_coeffwiseFiltration (K := K) (wz := perturbationWeight (dep := fun _ : Fin s => n) p)
      (ws := fun v : CoordIndex (fun _ : Option (Fin s) => n) => if v.1.1 =
          none then 0 else perturbationWeight p v) v
    simp only [hWitness, reduceCtorEq, if_false] at h
    rw [one_mul]
    exact h

theorem map_C_negWeight_bound (w : WittVector p (WittCoordinatePolynomial K n (Fin s))) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (negWeightFiltration p K s n) 0 m (WittVector.map (C : WittCoordinatePolynomial K n (Fin s) →+* AffineJetRing K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittAuxiliary.C_mem_weightFiltration _ _

theorem map_C_wittVariable_degree_one (l : Fin s) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (affineCoeffFiltration p K s n) 1 m
      (WittVector.map (C : WittCoordinatePolynomial K n (Fin s) →+* AffineJetRing K s n)
          (wittVariables p (fun _ : Fin s => n) K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine C_mem_filtration ?_
  by_cases hj : j < n
  · have hc : (wittVariables p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [wittVariables, hj]
    rw [hc]
    exact WittAuxiliary.X_mem_weightFiltration (perturbationWeight p) _
  · have hc : (wittVariables p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [wittVariables, hj]
    rw [hc]
    exact zero_mem _

theorem ev_affineChart_mem_weightAtMost (hn : 0 < n) {A : WittCoordinatePolynomial K n (Option (Fin s))} {c : ℕ}
    (hA : A ∈ weightAtMost p _ K 1 c) :
    ev K _ (affineChart p K s n) A ∈ weightAtMost p _ K 1 c := by
  refine coeff_mem_weightAtMost hn ?_ le_rfl
  unfold ev
  refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ (WittAuxiliary.weightFiltration_monotone _) (fun a => ?_) (perturbationWeight p) _ _ A (fun v _ => ?_)
    fun a ha => weight_le_of_indexWeight_le hn (mem_weightAtMost_iff.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact WittAuxiliary.C_mem_weightFiltration _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      show (1 : WittVector p (WittCoordinatePolynomial K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact WittAuxiliary.weightFiltration_monotone _ (by simp [perturbationWeight]) (WittAuxiliary.weightFiltration2 K (perturbationWeight p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      show (wittVariables p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (wittVariables p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [wittVariables, hj]
      rw [hc]
      exact WittAuxiliary.X_mem_weightFiltration (perturbationWeight p) _

theorem ev_affineChart_frobeniusLift (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (affineChart p K s n) (wittFrobeniusSubstitution p (fun _ : Option (Fin s) => n) K f) =
      wittFrobeniusSubstitution p (fun _ : Fin s => n) K (dehomogenize7 K s f) := by
  have h : (ev K _ (affineChart p K s n)).comp (wittFrobeniusSubstitution p (fun _ : Option (Fin s) => n) K) =
      (wittFrobeniusSubstitution p (fun _ : Fin s => n) K).comp (dehomogenize7 K s) := by
    refine algHom_ext fun o => ?_
    have hWitness : (wittVariables p (fun _ : Option (Fin s) => n) K o).coeff 0 =
        X (PolynomialElimination.baseCoord (fun _ => hn) o) := by
      rw [← PolynomialElimination.witt_variable_coeff_of_lt (p := p) (A := K) (PolynomialElimination.baseCoord (fun _ => hn) o)]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, map_pow, hWitness, ev_X]
    cases o with
    | none => simp [PolynomialElimination.baseCoord, affineChart, dehomogenize7]
    | some l => simp [PolynomialElimination.baseCoord, affineChart, dehomogenize7, wittFrobeniusSubstitution]
  exact DFunLike.congr_fun h f

theorem dehomogenize_eq_aeval_optionEquiv (f : MvPolynomial (Option (Fin s)) K) :
    dehomogenize7 K s f = Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : dehomogenize7 K s = ((Polynomial.aeval (R := MvPolynomial (Fin s) K)
      (1 : MvPolynomial (Fin s) K)).restrictScalars K).comp
      (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [dehomogenize7, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

theorem coeff_dehomogenize (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (dehomogenize7 K s f).coeff m = ∑ i ∈ (optionEquivLeft K (Fin s) f).support,
        f.coeff (m.optionElim i) := by
  rw [dehomogenize_eq_aeval_optionEquiv, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

theorem weight_optionElim (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fintype.sum_option,
    Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem dehomogenize_ne_zero {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ)
    (h0 : f ≠ 0) :
    dehomogenize7 K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (dehomogenize7 K s f).coeff a.some = 0 := by simp [hz]
  rw [coeff_dehomogenize] at hc
  rw [Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra hNonzero
    have h1 := hf hNonzero
    have h2 := hf ha
    rw [← hae, weight_optionElim] at h2
    rw [weight_optionElim] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot] <;> simp

theorem totalDegree_dehomogenize_le {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) :
    (dehomogenize7 K s f).totalDegree ≤ δ := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hc := mem_support_iff.1 hm
  rw [coeff_dehomogenize] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 := hf hi
  rw [weight_optionElim] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem affine_coeff_weight_bound {k N : ℕ} (hN : 0 < N) {Q : WittCoordinatePolynomial K n (Fin s)}
    {Qs : WittCoordinatePolynomial K n (Option (Fin s))}
    (hEval95 : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : CoordinateFamily p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : WittMultiIndex fun _ : Option (Fin s) => n) (hI : Finsupp.weight (perturbationWeight p) I < N) :
    ∃ (t : Finset (WittMultiIndex fun _ : Fin s => n)) (c : (WittMultiIndex fun _ : Fin s => n) → WittCoordinatePolynomial K n (Fin s)),
      ev K _ (affineChart p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (perturbationWeight p) J ≤ Finsupp.weight (perturbationWeight p) I ∧
        c J ∈ (WittAuxiliary.weightFiltration2 K (perturbationWeight p)).F (Finsupp.weight (perturbationWeight p) J) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : CoordinateFamily p (Option (Fin s)) (AffineJetRing K s n), e = wittVariables p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : CoordinateFamily p (Fin s) (AffineJetRing K s n), z = CoordinateFamily.map C (wittVariables p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (AffineJetRing K s n), u = ∑ i ∈ Finset.range (M + 1),
      (-e none) ^ i :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (AffineJetRing K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : CoordinateFamily p (Fin s) (AffineJetRing K s n), y = fun j => (z j + e (some j)) * u :=
      ⟨_, rfl⟩
  obtain ⟨pt, hPtEq⟩ : ∃ pt : CoordinateFamily p (Option (Fin s)) (AffineJetRing K s n), pt = fun o => o.elim 1 y * x :=
      ⟨_, rfl⟩
  have m1 : Monotone (negWeightFiltration p K s n).F := WittAuxiliary.weightFiltration_monotone _
  have he1 : ∀ o, WittAuxiliary.HasWittDegreeBound (negWeightFiltration p K s n) (-1) (n - 1) (e o) := fun o => by
    rw [he]; exact wittVariables_negWeight_bound o _
  have hZNonneg3 : ∀ j, WittAuxiliary.HasWittDegreeBound (negWeightFiltration p K s n) 0 (n - 1) (z j) := fun j => by
    rw [hz]; exact map_C_negWeight_bound _ _
  have hENoneDeg : WittAuxiliary.HasWittDegreeBound (affineCoeffFiltration p K s n) 0 (n - 1) (e none) := by
    rw [he]; exact none_variable_degree_zero _
  have hESomeDeg : ∀ j, WittAuxiliary.HasWittDegreeBound (affineCoeffFiltration p K s n) 1 (n - 1) (e (some j)) := fun j => by
    rw [he]; exact some_variable_degree_one j _
  have hzJ : ∀ j, WittAuxiliary.HasWittDegreeBound (affineCoeffFiltration p K s n) 1 (n - 1) (z j) := fun j => by
    rw [hz]; exact map_C_wittVariable_degree_one j _
  have hu1 : WittAuxiliary.HasWittDegreeBound (negWeightFiltration p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun i _ => WittAuxiliary.HasWittDegreeBound.mono m1 ((he1 none).neg2.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : WittAuxiliary.HasWittDegreeBound (negWeightFiltration p K s n) 0 (n - 1) u := by
    have h := (WittAuxiliary.HasWittDegreeBound.one2 (Φ := negWeightFiltration p K s n) (m := n - 1)).add (hu1.mono m1 (by norm_num))
    have h2 : (1 : WittVector p (AffineJetRing K s n)) + (u - 1) = u := by ring
    rwa [h2] at h
  have huDeg : WittAuxiliary.HasWittDegreeBound (affineCoeffFiltration p K s n) 0 (n - 1) u := by
    rw [hu]
    exact WittAuxiliary.HasWittDegreeBound.sum2 fun i _ => (hENoneDeg.neg2.pow i).of_eq2 (mul_zero _)
  have hxJ : WittAuxiliary.HasWittDegreeBound (affineCoeffFiltration p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (WittAuxiliary.HasWittDegreeBound.one2 (Φ := affineCoeffFiltration p K s n) (m := n - 1)).add hENoneDeg
  have hDiffNegDeg : ∀ j, WittAuxiliary.HasWittDegreeBound (negWeightFiltration p K s n) (-1) (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((hZNonneg3 j).mul hu1).of_eq2 (by norm_num)).add (((he1 (some j)).mul hu0).of_eq2 (by norm_num))
  have hDiffDeg : ∀ j, WittAuxiliary.HasWittDegreeBound (affineCoeffFiltration p K s n) 1 (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (hESomeDeg j)).mul huDeg).of_eq2 (add_zero _)).add (hzJ j).neg2
  have hUXEq : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx]
    have h := geom_sum_mul_neg (-e none) (M + 1)
    rwa [sub_neg_eq_add] at h
  obtain ⟨d, hd⟩ : ∃ d : CoordinateFamily p (Option (Fin s)) (AffineJetRing K s n), d =
      CoordinateFamily.map C (affineChart p K s n) + e - pt :=
    ⟨_, rfl⟩
  have hDDeg : ∀ o, WittAuxiliary.HasWittDegreeBound (negWeightFiltration p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    intro o
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, hPtEq, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, CoordinateFamily.map,
            affineChart, map_one]
        ring
      rw [h0]
      exact WittAuxiliary.HasWittDegreeBound.zero_wittVector
    | some j =>
      have hMapZ : CoordinateFamily.map C (affineChart p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, hPtEq, Pi.sub_apply, Pi.add_apply, Option.elim_some, hMapZ, hy]
        linear_combination (-(z j + e (some j))) * hUXEq
      rw [h0]
      exact (((hZNonneg3 j).add ((he1 (some j)).mono m1 (by norm_num))).mul
          ((he1 none).neg2.pow (M + 1))).of_eq2
        (by push_cast; ring)
  have h1 : ev K _ (affineChart p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = CoordinateFamily.map C (affineChart p K s n) + e := by rw [hd]; abel
    rw [hs, he, coeff_ev_add_wittVariables]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hs : (wittAdditionPullback p _ K Qs).support ⊆ insert 0 (wittAdditionPullback p _ K Qs).support := Finset.subset_insert _ _
    have hEvalMonomialOne : ev K _ d (monomial (0 : WittMultiIndex fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev, aeval_monomial]
    rw [ev_add_taylor pt d Qs hs, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _),
        MvPolynomial.coeff_add, D_zero,
      Module.End.one_apply, hEvalMonomialOne, mul_one]
    have hmem : (∑ J ∈ (insert 0 (wittAdditionPullback p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈ (negWeightFiltration p K s n).F
            (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J hJMem => ?_
      have hm := ev_monomial_mem_filtration (negWeightFiltration p K s n) m1 algebraMap_mem_negWeightFiltration hDDeg J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (perturbationWeight p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := one_le_weight_of_ne_zero (p := p) (Finset.ne_of_mem_erase hJMem)
        nlinarith
      have h := (negWeightFiltration p K s n).mul (mem_negWeightFiltration_zero (ev K _ pt (D p K J Qs))) (m1 hle hm)
      rwa [zero_add] at h
    have hZNonneg3 : (∑ J ∈ (insert 0 (wittAdditionPullback p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)).coeff I = 0 := by
      by_contra hNonzero
      have := neg_le_weight_of_mem_support hmem (mem_support_iff.2 hNonzero)
      push_cast at this hI
      omega
    rw [hZNonneg3, add_zero]
  have h4 : ev K _ y Q = ∑ J ∈ (wittAdditionPullback p _ K Q).support,
      C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    have hyz : y = z + (y - z) := by abel
    conv_lhs => rw [hyz]
    rw [ev_add_taylor z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, ev_map_C, ev_witt_variables]
  refine ⟨(wittAdditionPullback p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, hPtEq, hEval95, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have hCoeffPowMem : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (affineCoeffFiltration p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (affineCoeffFiltration p K s n).F 0 := by
        have := hxJ 0 (Nat.zero_le _)
        rwa [zero_mul] at this
      have := WittAuxiliary.Filtration2.pow _ (WittAuxiliary.Filtration2.pow _ h0 (p ^ (n - 1))) (n * k)
      rwa [mul_zero, mul_zero] at this
    have hAffineBound := ev_monomial_mem_filtration (affineCoeffFiltration p K s n) weightedFiltration_mono3 algebraMap_mem_affineCoeffFiltration hDiffDeg J
    have hNegBound := ev_monomial_mem_filtration (negWeightFiltration p K s n) m1 algebraMap_mem_negWeightFiltration hDiffNegDeg J
    have hMulMem := (affineCoeffFiltration p K s n).mul hCoeffPowMem hAffineBound
    have hNegMul := (negWeightFiltration p K s n).mul
        (mem_negWeightFiltration_zero ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) hNegBound
    refine ⟨?_, ?_⟩
    · have := neg_le_weight_of_mem_support hNegMul (mem_support_iff.2 hc)
      linarith
    · have hc' := hMulMem I
      refine WittAuxiliary.weightFiltration_monotone _ ?_ hc'
      have : 0 ≤ Finsupp.weight (fun v : CoordIndex (fun _ : Option (Fin s) => n) =>
          if v.1.1 = none then 0 else perturbationWeight p v) I := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_nonneg fun v _ => by
          split_ifs <;> simp only [perturbationWeight, nsmul_eq_mul] <;> positivity
      linarith

end affine

end ArithmeticCore.V.Lifts3.Affine

namespace ArithmeticCore.V.Lifts3
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Lifts3.TruncCongr ArithmeticCore.V.Lifts3.Affine
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

end ArithmeticCore.V.Lifts3
