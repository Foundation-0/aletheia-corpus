/- Reading edition
Builds monic polynomials from coefficient vectors and bounds their root sets. Uses
integral dependence to show that a full tower in dimension zero gives subfamilies
concentrated faster than any power of T.
-/

import P.AdditionalResults.T.TowerArgumentStatementInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.F.FullTowerConcentration

noncomputable section

open Filter Topology Polynomial

def monicPolyOfCoeffs2 (d : ℕ) (c : Fin d → ℂ) : ℂ[X] := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

theorem degree_lowerSum_lt_degree_X_pow (d : ℕ) (c : Fin d → ℂ) :
    (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ d : ℂ[X]).degree := by
  rw [degree_X_pow]
  exact degree_sum_fin_lt c

theorem monicPolyOfCoeffs_monic (d : ℕ) (c : Fin d → ℂ) : (monicPolyOfCoeffs2 d c).Monic :=
  (monic_X_pow d).add_of_left (degree_lowerSum_lt_degree_X_pow d c)

theorem monicPolyOfCoeffs_natDegree (d : ℕ) (c : Fin d → ℂ) : (monicPolyOfCoeffs2 d c).natDegree = d := by
  unfold monicPolyOfCoeffs2
  rw [natDegree_add_eq_left_of_degree_lt (degree_lowerSum_lt_degree_X_pow d c), natDegree_X_pow]

theorem monicPolyOfCoeffs_eval (d : ℕ) (c : Fin d → ℂ) (z : ℂ) :
    (monicPolyOfCoeffs2 d c).eval z = z ^ d + ∑ i : Fin d, c i * z ^ (i : ℕ) := by
  simp [monicPolyOfCoeffs2, eval_finsetSum]

def polyRootFinset (d : ℕ) (c : Fin d → ℂ) : Finset ℂ := (monicPolyOfCoeffs2 d c).roots.toFinset

theorem mem_polyRootFinset_iff (d : ℕ) (c : Fin d → ℂ) (z : ℂ) :
    z ∈ polyRootFinset d c ↔ z ^ d + ∑ i : Fin d, c i * z ^ (i : ℕ) = 0 := by
  rw [polyRootFinset, Multiset.mem_toFinset, mem_roots (monicPolyOfCoeffs_monic d c).ne_zero, IsRoot, monicPolyOfCoeffs_eval]

theorem card_polyRootFinset_le (d : ℕ) (c : Fin d → ℂ) : (polyRootFinset d c).card ≤ d :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (monicPolyOfCoeffs_natDegree d c).le)

theorem pow_card_le_norm_prod_sub (z : ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (s : Multiset ℂ) :
    (∀ a ∈ s, δ ≤ ‖z - a‖) → δ ^ Multiset.card s ≤ ‖(s.map fun a => z - a).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    calc δ ^ Multiset.card s * δ ≤ ‖(s.map fun a => z - a).prod‖ * ‖z - a‖ :=
          mul_le_mul h2 h1 hδ (norm_nonneg _)
      _ = ‖z - a‖ * ‖(s.map fun a => z - a).prod‖ := mul_comm _ _

theorem exists_root_near_of_eval_small (d : ℕ) (hd : 1 ≤ d) (c : Fin d → ℂ) (z : ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ‖(monicPolyOfCoeffs2 d c).eval z‖ ≤ δ ^ d) : ∃ ρ ∈ polyRootFinset d c, ‖z - ρ‖ ≤ δ := by
  classical
  have hm := monicPolyOfCoeffs_monic d c
  have hcard : Multiset.card (monicPolyOfCoeffs2 d c).roots = (monicPolyOfCoeffs2 d c).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hRootsNonempty : (polyRootFinset d c).Nonempty := by
    rw [polyRootFinset, Multiset.toFinset_nonempty]
    intro h0
    rw [h0, Multiset.card_zero, monicPolyOfCoeffs_natDegree] at hcard
    omega
  obtain ⟨ρ, hρ, hRhoMin⟩ := Finset.exists_min_image (polyRootFinset d c) (fun a => ‖z - a‖) hRootsNonempty
  refine ⟨ρ, hρ, ?_⟩
  have hProdRoots := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  have hEventually29 : (monicPolyOfCoeffs2 d c).eval z = ((monicPolyOfCoeffs2 d c).roots.map fun a => z - a).prod := by
    conv_lhs => rw [← hProdRoots]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have hDistBound := pow_card_le_norm_prod_sub z ‖z - ρ‖ (norm_nonneg _) (monicPolyOfCoeffs2 d c).roots
    (fun a ha => hRhoMin a (Multiset.mem_toFinset.mpr ha))
  rw [hcard, monicPolyOfCoeffs_natDegree, ← hEventually29] at hDistBound
  exact le_of_pow_le_pow_left₀ (by omega) hδ (hDistBound.trans h)

def ResidueSubspaceFamily (T : ℕ → ℝ) (ρ : ℕ → ℝ) : Prop := ∀ C : ℝ, ∀ᶠ m in PointCountHypotheses, ρ m ≤ T m ^ (-C)

theorem mul_rpow_le {T k C : ℝ} (hT : 0 < T) (hk : k ≤ T) : k * T ^ (-(C + 1)) ≤ T ^ (-C) := by
  calc k * T ^ (-(C + 1)) ≤ T * T ^ (-(C + 1)) :=
        mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hT.le _)
    _ = T ^ (-C) := by
        rw [show -C = 1 + -(C + 1) by ring, Real.rpow_add hT, Real.rpow_one]

theorem negligible_const_mul {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {ρ : ℕ → ℝ} (hρ : ResidueSubspaceFamily T ρ)
    (k : ℝ) (hk : 0 ≤ k) : ResidueSubspaceFamily T (fun m => k * ρ m) := by
  intro C
  filter_upwards [hρ (C + 1), hT.eventually_ge_atTop (max k 1)] with m h1 h2
  have hExpand16 : 0 < T m := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h2)
  exact (mul_le_mul_of_nonneg_left h1 hk).trans (mul_rpow_le hExpand16 ((le_max_left _ _).trans h2))

theorem family_add {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {ρ σ : ℕ → ℝ} (hρ : ResidueSubspaceFamily T ρ) (hσ : ResidueSubspaceFamily T σ) :
    ResidueSubspaceFamily T (fun m => ρ m + σ m) := by
  intro C
  filter_upwards [hρ (C + 1), hσ (C + 1), hT.eventually_ge_atTop 2] with m h1 h2 h3
  have hExpand16 : 0 < T m := by linarith
  have := mul_rpow_le (C := C) hExpand16 h3
  linarith

theorem negligible_zero {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) : ResidueSubspaceFamily T (fun _ => 0) := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m h
  exact Real.rpow_nonneg h _

theorem family_finset_sum {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {ι : Type} (s : Finset ι)
    (ρ : ι → ℕ → ℝ) (h : ∀ i ∈ s, ResidueSubspaceFamily T (ρ i)) : ResidueSubspaceFamily T (fun m => ∑ i ∈ s, ρ i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using negligible_zero hT
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact family_add hT (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem negligible_rpow {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {ρ : ℕ → ℝ} (hρ : ResidueSubspaceFamily T ρ)
    (h0 : ∀ m, 0 ≤ ρ m) (a : ℝ) (ha : 0 < a) : ResidueSubspaceFamily T (fun m => ρ m ^ a) := by
  intro C
  filter_upwards [hρ (C / a), hT.eventually_ge_atTop 0] with m h1 h2
  calc ρ m ^ a ≤ (T m ^ (-(C / a))) ^ a := Real.rpow_le_rpow (h0 m) h1 ha.le
    _ = T m ^ (-C) := by
        rw [← Real.rpow_mul h2]
        congr 1
        field_simp

theorem eventually_rpow_neg_lt2 {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ m in PointCountHypotheses, T m ^ (-a) < ε :=
  ((tendsto_rpow_neg_atTop ha).comp hT).eventually (gt_mem_nhds hε)

theorem triangular_system_of_generated {N ℓ s : ℕ} {T : ℕ → ℝ} {S : SetSequence N ℓ} {π : PointFamilyParameters ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : IsAdmissibleEquationSystem T S s π A P) : isTriangularSystem A P :=
  ⟨h.1, fun j => ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1⟩⟩

theorem truncate_at_length_eq_zero {N : ℕ} (u : Fin N → ℂ) : bounded_specialization_none N u = 0 := by
  funext i
  simp [bounded_specialization_none, i.isLt]

theorem analyticAt_lastCoord {r p N : ℕ} (j : Fin N) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.2 j) 0 :=
  ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
    (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt 0

theorem exists_integral_equation_coords (hF : integralDependence) {N ℓ : ℕ} {T : ℕ → ℝ} {S : SetSequence N ℓ} {π : PointFamilyParameters ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin N → π.W N → ℂ}
    (h : IsAdmissibleEquationSystem T S N π A P) :
    ∃ (d : Fin N → ℕ) (c : ∀ j, Fin (d j) → π.W N → ℂ), (∀ j i, AnalyticAt ℂ (c j i) 0) ∧
      ∀ᶠ w in 𝓝 (0 : π.W N), (∀ j, P j w = 0) → ∀ j,
        w.2.2 j ^ d j + ∑ i, c j i (w.1, w.2.1, 0) * w.2.2 j ^ (i : ℕ) = 0 := by
  choose d c hc hEventually29 using fun j : Fin N =>
    hF π.r π.p N N A P (triangular_system_of_generated h) (fun w => w.2.2 j) (analyticAt_lastCoord j)
  refine ⟨d, c, fun j i => (hc j i).1, ?_⟩
  filter_upwards [Filter.eventually_all.2 hEventually29,
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => (hc j i).2] with w h1 h2 hP j
  have e : ∀ i, c j i w = c j i (w.1, w.2.1, 0) := fun i => by
    have := h2 j i
    simp only [truncate_at_length_eq_zero, map_zero] at this
    exact this
  have := h1 j hP
  rw [Finset.sum_congr rfl (fun i _ => by rw [e i])] at this
  exact this

theorem generated_vanishes_on_set {N ℓ s : ℕ} {T : ℕ → ℝ} {S : SetSequence N ℓ} {π : PointFamilyParameters ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : IsAdmissibleEquationSystem T S s π A P) : On2 S (fun m x => ∀ j, P j (π.arg m x) = 0) :=
  (Filter.eventually_all.2 fun j => (h.2.2 j).2.2.2).mono fun _ hm x hx j => (hm j x hx).1

theorem eventually_arg_norm_lt {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {S : SetSequence N ℓ} {π : PointFamilyParameters ℓ}
    (hB : Base T S) (hA : IsAdmissibleExtension T π S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ‖π.arg m x‖ < ε := by
  obtain ⟨η, hη, hb⟩ := hB
  filter_upwards [Metric.tendsto_nhds.mp π.tendsto2 ε hε, hb, hA 1, eventually_rpow_neg_lt2 hT hη hε,
    eventually_rpow_neg_lt2 hT one_pos hε] with m h1 h2 h3 h4 h5 x hx
  rw [PointFamilyParameters.arg, Prod.norm_def, Prod.norm_def]
  rw [dist_zero_right] at h1
  exact max_lt h1 (max_lt ((h3 x hx).trans_lt h5) ((h2 x hx).trans_lt h4))

theorem norm_triple_zero_third_le {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) (t : γ) : ‖((a, b, (0 : γ)) : α × β × γ)‖ ≤ ‖(a, b, t)‖ := by
  simp only [Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _))

theorem norm_triple_zero_tail_le {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) (t : γ) :
    ‖((a, (0 : β), (0 : γ)) : α × β × γ)‖ ≤ ‖(a, b, t)‖ := by
  simp only [Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max (norm_nonneg _) (norm_nonneg _))

theorem dist_triple_zero_middle {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) :
    dist ((a, (0 : β), (0 : γ)) : α × β × γ) (a, b, 0) = ‖b‖ := by
  rw [dist_eq_norm]
  simp [Prod.norm_def]

theorem false_of_full_tower_ell_zero (hF : integralDependence) : noFullTowerWithoutCharacters := by
  intro _ N ℓ T hT S π A P hℓ hSpecialLinear2 hDensity6 hFinite41
  subst hℓ
  obtain ⟨d, c, -, hEventually29⟩ := exists_integral_equation_coords hF hFinite41
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hEventually29
  obtain ⟨η, hη, hEventually38⟩ := hSpecialLinear2
  have hK : ∀ᶠ m in PointCountHypotheses, ((S m).card : ℝ) ≤ ∏ j, (d j : ℝ) := by
    filter_upwards [eventually_arg_norm_lt hT hDensity6 hFinite41.2.1 hε, generated_vanishes_on_set hFinite41] with m h1 h2
    let R : Fin N → Finset ℂ := fun j => polyRootFinset (d j) (fun i => c j i (π.lam m, π.nu2 m 0, 0))
    have hmaps : ∀ x ∈ S m, x.1 ∈ Fintype.piFinset R := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro j
      have hx2 : x.2 = 0 := Subsingleton.elim _ _
      have := hball (y := π.arg m x) (by rw [dist_zero_right]; exact h1 x hx) (h2 x hx) j
      simp only [R, mem_polyRootFinset_iff]
      simpa [PointFamilyParameters.arg, hx2] using this
    have hinj : Set.InjOn Prod.fst (S m : Set (X N 0)) :=
      fun x _ y _ h => Prod.ext h (Subsingleton.elim _ _)
    have h3 : (S m).card ≤ ∏ j, d j := by
      refine (Finset.card_le_card_of_injOn Prod.fst (fun x hx => hmaps x hx) hinj).trans ?_
      rw [Fintype.card_piFinset]
      exact Finset.prod_le_prod' fun j _ => card_polyRootFinset_le _ _
    exact_mod_cast h3
  have hEventually13 := ((tendsto_rpow_atTop hη).comp hT).eventually_gt_atTop (∏ j, (d j : ℝ))
  obtain ⟨m, h1, h2, h3⟩ := (hEventually38.and (hK.and hEventually13)).exists
  simp only [Function.comp] at h3
  linarith

theorem norm_eval_perturbed_coeffs_le (d : ℕ) (coeffs13 coeffsPert : Fin d → ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (hRoot21 : z ^ d + ∑ i, coeffs13 i * z ^ (i : ℕ) = 0) (L : ℝ) (hL : ∀ i, ‖coeffsPert i - coeffs13 i‖ ≤ L) :
    ‖(monicPolyOfCoeffs2 d coeffsPert).eval z‖ ≤ d * L := by
  rw [monicPolyOfCoeffs_eval]
  have e1 : z ^ d + ∑ i, coeffsPert i * z ^ (i : ℕ) = ∑ i, (coeffsPert i - coeffs13 i) * z ^ (i : ℕ) := by
    calc z ^ d + ∑ i, coeffsPert i * z ^ (i : ℕ)
        = (z ^ d + ∑ i, coeffsPert i * z ^ (i : ℕ)) - (z ^ d + ∑ i, coeffs13 i * z ^ (i : ℕ)) := by
          rw [hRoot21, sub_zero]
      _ = ∑ i, (coeffsPert i - coeffs13 i) * z ^ (i : ℕ) := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          simp [sub_mul]
  rw [e1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(coeffsPert i - coeffs13 i) * z ^ (i : ℕ)‖ ≤ ∑ _i : Fin d, L := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        calc ‖coeffsPert i - coeffs13 i‖ * ‖z‖ ^ (i : ℕ) ≤ L * 1 :=
              mul_le_mul (hL i) (pow_le_one₀ (norm_nonneg _) hz) (by positivity)
                ((norm_nonneg _).trans (hL i))
          _ = L := mul_one L
    _ = d * L := by simp


theorem exists_negligible_uniform_bound {α : Type} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) (S : ℕ → Finset α)
    (f : ℕ → α → ℝ) (hf : ∀ m x, 0 ≤ f m x)
    (h : ∀ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, f m x ≤ T m ^ (-C)) :
    ∃ e : ℕ → ℝ, (∀ m, 0 ≤ e m) ∧ (∀ m, ∀ x ∈ S m, f m x ≤ e m) ∧ ResidueSubspaceFamily T e := by
  classical
  refine ⟨fun m => if hS : (S m).Nonempty then (S m).sup' hS (f m) else 0, fun m => ?_,
    fun m x hx => ?_, fun C => ?_⟩
  · dsimp only
    split_ifs with hS
    · obtain ⟨x, hx⟩ := hS
      exact (hf m x).trans (Finset.le_sup' (f m) hx)
    · exact le_rfl
  · dsimp only
    rw [dif_pos ⟨x, hx⟩]
    exact Finset.le_sup' (f m) hx
  · filter_upwards [h C, hT.eventually_ge_atTop 0] with m hm h0
    split_ifs with hS
    · exact Finset.sup'_le hS _ fun x hx => hm x hx
    · exact Real.rpow_nonneg h0 _

theorem exists_root_bound_family {N : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) (d : Fin N → ℕ) (epsilon7 : ℝ)
    (hKBoundNonneg : 0 ≤ epsilon7) (e : ℕ → ℝ) (he0 : ∀ m, 0 ≤ e m) (hSmall10 : ResidueSubspaceFamily T e) :
    ∃ ρ : ℕ → ℝ, ResidueSubspaceFamily T ρ ∧ (∀ m, 0 ≤ ρ m) ∧
      ∀ j m, 1 ≤ d j → ((d j : ℝ) * epsilon7 * e m) ^ (1 / (d j : ℝ)) ≤ ρ m := by
  have hnn : ∀ (k : ℕ) m, 0 ≤ (k : ℝ) * epsilon7 * e m := fun k m =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKBoundNonneg) (he0 m)
  refine ⟨fun m => ∑ j, (((max (d j) 1 : ℕ) : ℝ) * epsilon7 * e m) ^ (1 / ((max (d j) 1 : ℕ) : ℝ)),
    ?_, fun m => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hnn _ m) _, fun j m hd => ?_⟩
  · refine family_finset_sum hT _ _ fun j _ => negligible_rpow hT
      (negligible_const_mul hT hSmall10 _ (mul_nonneg (Nat.cast_nonneg _) hKBoundNonneg))
      (fun m => hnn _ m) _ (by positivity)
  · have h1 := Finset.single_le_sum
      (f := fun j => (((max (d j) 1 : ℕ) : ℝ) * epsilon7 * e m) ^ (1 / ((max (d j) 1 : ℕ) : ℝ)))
      (fun j _ => Real.rpow_nonneg (hnn _ m) _) (Finset.mem_univ j)
    simp only [max_eq_left hd] at h1
    exact h1

theorem exists_large_clustered_subset {N ℓ : ℕ} (S : Finset (X N ℓ)) (R : Fin N → Finset ℂ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (K0 : ℝ) (hcard : ((Fintype.piFinset R).card : ℝ) ≤ K0)
    (PP : ∀ x ∈ S, ∀ j, ∃ r ∈ R j, ‖x.1 j - r‖ ≤ ρ) :
    ∃ F ⊆ S, (S.card : ℝ) ≤ (K0 + 1) * F.card ∧ ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ := by
  classical
  let g : X N ℓ → Fin N → ℂ := fun x j =>
    if h : ∃ r ∈ R j, ‖x.1 j - r‖ ≤ ρ then h.choose else 0
  have hg : ∀ x ∈ S, ∀ j, g x j ∈ R j ∧ ‖x.1 j - g x j‖ ≤ ρ := fun x hx j => by
    simp only [g, dif_pos (PP x hx j)]
    exact (PP x hx j).choose_spec
  have hmaps : ∀ x ∈ S, g x ∈ Fintype.piFinset R := fun x hx => by
    rw [Fintype.mem_piFinset]; exact fun j => (hg x hx j).1
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨∅, Finset.empty_subset _, by simp [hS], 0, by simp⟩
  · obtain ⟨x0, hx0⟩ := hS
    have ht : (Fintype.piFinset R).Nonempty := ⟨g x0, hmaps x0 hx0⟩
    obtain ⟨yMax, -, hy0⟩ := Finset.exists_max_image (Fintype.piFinset R)
      (fun y => (S.filter fun x => g x = y).card) ht
    refine ⟨S.filter fun x => g x = yMax, Finset.filter_subset _ _, ?_, yMax, ?_⟩
    · have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := S) (t := Fintype.piFinset R)
        (fun x hx => hmaps x hx)
      have hle : S.card ≤ (Fintype.piFinset R).card * (S.filter fun x => g x = yMax).card := by
        rw [hsum]
        calc ∑ b ∈ Fintype.piFinset R, (S.filter fun x => g x = b).card
            ≤ ∑ _b ∈ Fintype.piFinset R, (S.filter fun x => g x = yMax).card :=
              Finset.sum_le_sum hy0
          _ = (Fintype.piFinset R).card * (S.filter fun x => g x = yMax).card := by simp
      have hle' : (S.card : ℝ) ≤
          ((Fintype.piFinset R).card : ℝ) * (S.filter fun x => g x = yMax).card := by
        exact_mod_cast hle
      exact hle'.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [pi_norm_le_iff_of_nonneg hρ]
      intro j
      have := (hg x hx.1 j).2
      rw [hx.2] at this
      simpa using this

theorem exists_subfamily_concentrated {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) (S : SetSequence N ℓ) (hSpecialLinear2 : EventuallyPowerLowerBound T S)
    (K0 : ℝ) (hK0 : 0 ≤ K0) (ρ : ℕ → ℝ) (hRhoLe6 : ResidueSubspaceFamily T ρ)
    (hCluster : ∀ᶠ m in PointCountHypotheses, ∃ F ⊆ S m, ((S m).card : ℝ) ≤ (K0 + 1) * F.card ∧
      ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ m) :
    ∃ S' : SetSequence N ℓ, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧
      ∀ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C) := by
  classical
  let admissible : ℕ → Finset (X N ℓ) → Prop := fun m F => F ⊆ S m ∧
    ((S m).card : ℝ) ≤ (K0 + 1) * F.card ∧ ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ m
  have hG : ∀ᶠ m in PointCountHypotheses, ∃ F, admissible m F :=
    hCluster.mono fun m ⟨F, h1, h2, h3⟩ => ⟨F, h1, h2, h3⟩
  let S' : SetSequence N ℓ := fun m => if h : ∃ F, admissible m F then h.choose else ∅
  refine ⟨S', fun m => ?_, ?_, fun C => ?_⟩
  · simp only [S']
    split_ifs with h
    · exact h.choose_spec.1
    · exact Finset.empty_subset _
  · obtain ⟨η, hη, hEventually38⟩ := hSpecialLinear2
    refine ⟨η / 2, by positivity, ?_⟩
    filter_upwards [hEventually38, hG, hT.eventually_gt_atTop 0,
      ((tendsto_rpow_atTop (half_pos hη)).comp hT).eventually_ge_atTop (K0 + 1)] with m h1 h2 h3 h4
    simp only [Function.comp] at h4
    have hS' : S' m = h2.choose := dif_pos h2
    obtain ⟨-, hcard, -⟩ := h2.choose_spec
    rw [hS']
    have hsplit : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
      rw [← Real.rpow_add h3]; ring_nf
    have hpos : 0 < K0 + 1 := by linarith
    have h5 : T m ^ (η / 2) * (K0 + 1) ≤ (h2.choose.card : ℝ) * (K0 + 1) := by
      calc T m ^ (η / 2) * (K0 + 1) ≤ T m ^ (η / 2) * T m ^ (η / 2) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h3.le _)
        _ = T m ^ η := hsplit.symm
        _ ≤ (S m).card := h1
        _ ≤ (K0 + 1) * h2.choose.card := hcard
        _ = (h2.choose.card : ℝ) * (K0 + 1) := mul_comm _ _
    exact le_of_mul_le_mul_right h5 hpos
  · filter_upwards [hRhoLe6 C] with m hm
    by_cases h : ∃ F, admissible m F
    · obtain ⟨w, hw⟩ := h.choose_spec.2.2
      refine ⟨w, fun x hx => ?_⟩
      have hx' : x ∈ h.choose := by simpa only [S', dif_pos h] using hx
      exact (hw x hx').trans hm
    · refine ⟨0, fun x hx => ?_⟩
      simp [S', dif_neg h] at hx

theorem concentration_of_full_tower (hF : integralDependence) : fullTowerLocalizes := by
  classical
  intro _ N ℓ T hT S π A P hSpecialLinear2 hDensity6 hFinite41
  obtain ⟨d, c, hc, hEventually29⟩ := exists_integral_equation_coords hF hFinite41
  have hlip : ∀ j i, ∃ K : NNReal, ∃ U ∈ 𝓝 (0 : π.W N), LipschitzOnWith K (c j i) U :=
    fun j i => ((hc j i).contDiffAt (n := 1)).exists_lipschitzOnWith
  choose K U hU hL using hlip
  obtain ⟨ε0, hε0, hball⟩ := Metric.eventually_nhds_iff.mp
    (hEventually29.and (Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => hU j i))
  obtain ⟨epsilon7, hKBoundNonneg, hKBound⟩ : ∃ epsilon7 : ℝ, 0 ≤ epsilon7 ∧ ∀ j i, (K j i : ℝ) ≤ epsilon7 :=
    ⟨∑ j, ∑ i, (K j i : ℝ), by positivity, fun j i =>
      (Finset.single_le_sum (f := fun i => (K j i : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, (K j i : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ j))⟩
  obtain ⟨e, he0, heBound, hSmall10⟩ := exists_negligible_uniform_bound hT S (fun m x => ‖π.nu2 m x.2‖)
    (fun _ _ => norm_nonneg _) hFinite41.2.1
  obtain ⟨ρ, hRhoLe6, hRhoBound, hRhoBound12⟩ := exists_root_bound_family hT d epsilon7 hKBoundNonneg e he0 hSmall10
  let R : Fin N → ℕ → Finset ℂ := fun j m => polyRootFinset (d j) (fun i => c j i (π.lam m, 0, 0))
  have key : ∀ m, ∀ x ∈ S m, ‖π.arg m x‖ < min ε0 1 → (∀ j, P j (π.arg m x) = 0) →
      ∀ j, ∃ r ∈ R j m, ‖x.1 j - r‖ ≤ ρ m := by
    intro m x hx hxa hP j
    have hnorm : ‖π.arg m x‖ = ‖((π.lam m, π.nu2 m x.2, x.1) : π.W N)‖ := rfl
    have ha : dist (π.arg m x) 0 < ε0 := by
      rw [dist_zero_right]; exact hxa.trans_le (min_le_left _ _)
    have hRoot21 := (hball ha).1 hP j
    simp only [PointFamilyParameters.arg] at hRoot21
    have hlt : ‖π.arg m x‖ < ε0 := hxa.trans_le (min_le_left _ _)
    have hn1 : ‖((π.lam m, π.nu2 m x.2, 0) : π.W N)‖ < ε0 :=
      lt_of_le_of_lt ((norm_triple_zero_third_le _ _ _).trans_eq hnorm.symm) hlt
    have hn2 : ‖((π.lam m, 0, 0) : π.W N)‖ < ε0 :=
      lt_of_le_of_lt ((norm_triple_zero_tail_le _ (π.nu2 m x.2) x.1).trans_eq hnorm.symm) hlt
    have ha' : ∀ i, ((π.lam m, π.nu2 m x.2, 0) : π.W N) ∈ U j i := fun i => by
      have h := (hball (y := ((π.lam m, π.nu2 m x.2, 0) : π.W N)) (by rw [dist_zero_right]; exact hn1)).2 j i
      exact h
    have hb : ∀ i, ((π.lam m, 0, 0) : π.W N) ∈ U j i := fun i => by
      have h := (hball (y := ((π.lam m, 0, 0) : π.W N)) (by rw [dist_zero_right]; exact hn2)).2 j i
      exact h
    have hz : ‖x.1 j‖ ≤ 1 := by
      have h1 : ‖x.1‖ ≤ ‖π.arg m x‖ := by
        rw [hnorm, Prod.norm_def, Prod.norm_def]
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact (norm_le_pi_norm x.1 j).trans (h1.trans (hxa.le.trans (min_le_right _ _)))
    rcases Nat.eq_zero_or_pos (d j) with h0 | hd
    · exfalso
      have hs : ∑ i : Fin (d j), c j i (π.lam m, π.nu2 m x.2, 0) * x.1 j ^ (i : ℕ) = 0 := by
        have : IsEmpty (Fin (d j)) := by rw [h0]; infer_instance
        exact Finset.sum_of_isEmpty _
      rw [hs, add_zero, h0, pow_zero] at hRoot21
      exact one_ne_zero hRoot21
    · have hest := norm_eval_perturbed_coeffs_le (d j) (fun i => c j i (π.lam m, π.nu2 m x.2, 0))
        (fun i => c j i (π.lam m, 0, 0)) (x.1 j) hz hRoot21 (epsilon7 * e m) (fun i => by
          rw [← dist_eq_norm]
          refine ((hL j i).dist_le_mul _ (hb i) _ (ha' i)).trans ?_
          rw [dist_triple_zero_middle]
          exact mul_le_mul (hKBound j i) (heBound m x hx) (norm_nonneg _) hKBoundNonneg)
      have hProdNonneg : 0 ≤ (d j : ℝ) * epsilon7 * e m :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKBoundNonneg) (he0 m)
      have hδ : (((d j : ℝ) * epsilon7 * e m) ^ (1 / (d j : ℝ))) ^ (d j) = (d j : ℝ) * epsilon7 * e m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hProdNonneg]
        have : (1 / (d j : ℝ)) * (d j : ℝ) = 1 := by
          have : (d j : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
          field_simp
        rw [this, Real.rpow_one]
      obtain ⟨r, hr, hdist⟩ := exists_root_near_of_eval_small (d j) hd _ (x.1 j) _
        (Real.rpow_nonneg hProdNonneg _) (by rw [hδ]; linarith [hest])
      exact ⟨r, hr, hdist.trans (hRhoBound12 j m hd)⟩
  have hK0 : (0 : ℝ) ≤ ∏ j, (d j : ℝ) := by positivity
  refine exists_subfamily_concentrated hT S hSpecialLinear2 _ hK0 ρ hRhoLe6 ?_
  filter_upwards [eventually_arg_norm_lt hT hDensity6 hFinite41.2.1 (lt_min hε0 one_pos), generated_vanishes_on_set hFinite41] with m h1 h2
  refine exists_large_clustered_subset (S m) (fun j => R j m) (ρ m) (hRhoBound m) _ ?_
    (fun x hx => key m x hx (h1 x hx) (h2 x hx))
  have : (Fintype.piFinset fun j => R j m).card ≤ ∏ j, d j := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod' fun j _ => card_polyRootFinset_le _ _
  exact_mod_cast this

end

end ModularFiniteness.F.FullTowerConcentration
