import PCurvature.UniversalBoxes.PoincareSeriesProducts
import PCurvature.TameSystems.Main
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace PCurvatureTheory.Body
open Filter Real Finset Polynomial Topology Matrix
open scoped PowerSeries
variable {P : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [NormedCommRing R] [NormedAlgebra ℂ R]

theorem iteratedDeriv_map {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
    {f : ℂ → V} (h : AnalyticAt ℂ f 0) (l : V →L[ℂ] V') (n) : iteratedDeriv n (fun z => l (f z)) 0 = l (iteratedDeriv n f 0) :=
  congr($(l.iteratedFDeriv_comp_left (n := n) h.contDiffAt le_rfl) fun _ => 1)

theorem zero_mem_jets (U : Universal P) (W N) : 0 ∈ U.jets W N :=
  ⟨0, fun _ _ => by simp; positivity, by simp, by simp, by simp⟩

theorem eventually_norm_le {M : Cochain P (Matrix ι ι R)} {f : Chart P → ℂ → ι → R} (h : IsSection M f) {K : Set ℂ} (hK : IsCompact K) (hP : Disjoint K P)
    (i : Chart P) : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, z ∈ i.set → ‖f i z‖ ≤ 2 ^ N := by
  refine hK.induction_on (p := fun s => ∀ᶠ N : ℕ in atTop, ∀ z ∈ s, z ∈ i.set → ‖f i z‖ ≤ 2 ^ N) (by simp)
    (fun s t le h => h.mono fun _ h z hz => h z (le hz)) (fun s t h h' => (h.and h').mono fun _ h z hz => hz.elim (h.1 z) (h.2 z)) fun x hx => ?_
  have m := Chart.mem_nhds (Chart.mem_at (P := P) (Set.disjoint_left.1 hP hx))
  have c : ContinuousAt (fun z => ‖M i (.at P x) *ᵥ f (.at P x) z‖) x :=
    ((continuous_const.matrix_mulVec continuous_id).continuousAt.comp ((h.holo _).differentiableAt m).continuousAt).norm
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem m (c.eventually (gt_mem_nhds (lt_add_one _)))), ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (‖M i (.at P x) *ᵥ f (.at P x) x‖ + 1)] with N hN z hz hi
  exact h.glued hi hz.1 ▸ (le_of_lt hz.2).trans hN

theorem lower [FiniteDimensional ℂ R] [Algebra ℚ R] {U : Universal P} {e ν w : ℕ} {L C : ℝ} (good : U.Good e (ν + 1) w (L + 1) C) (h₀ : 0 ∉ P)
    {S : Sys R ι} {M : Cochain P (Matrix ι ι R)} (hS : S.HasMonodromy M) (hM : IsRep e M) :
    ∃ (κ : Type) (_ : Fintype κ) (o : κ → R) (a c : κ → ι), ∀ᶠ N : ℕ in atTop, ∀ g : ℂ → ℂ,
      (∀ z ∉ P, DifferentiableAt ℂ g z ∧ ‖g z‖ ≤ pole P z ^ (ν * N)) → ∀ i j, ∃ b : κ → _, (∀ μ, b μ ∈ U.jets (w * N) N) ∧ ∀ n : Fin (w * N),
        ‖PowerSeries.coeff n ((series g).map (algebraMap ℂ R) * S.fund i j) - ∑ μ, o μ * U.value (b μ) M n (a μ) (c μ)‖ ≤ exp (-L * N) := by
  have := FiniteDimensional.complete ℂ R
  obtain ⟨Y, hY⟩ := hS
  obtain ⟨K, hK, hP, H⟩ := good.lower
  obtain ⟨Z, hZ⟩ := (hY.unit _ 0 (Chart.mem_at h₀)).exists_right_inv
  have sec (a) : IsSection M fun i z => (Y i z a : ι → R) :=
    ⟨hY.glued a, fun i => differentiableOn_pi.2 fun b z hz => (hY.deriv i z hz a b).differentiableAt.differentiableWithinAt⟩
  let v := Module.finBasis ℂ R
  refine ⟨ι × ι × Σ _ : ι, Fin (Module.finrank ℂ R), inferInstance, fun μ => v μ.2.2.2 * Z μ.2.1 μ.1, (·.2.1), (·.2.2.1), ?_⟩
  filter_upwards [H _ (ι → R) _ (Pi.basis fun _ => v) M hM, eventually_all.2 fun a => eventually_all.2 (eventually_norm_le (sec a) hK hP),
    eventually_all.2 fun j => const_le_exp (∑ c, ‖Z c j‖) one_pos] with N H le big g hg i j
  have sg := (sec i).smul fun z hz => (hg z hz).1
  obtain ⟨b, hb, near⟩ := H _ sg fun k z hz => by
    rw [norm_smul, add_one_mul, pow_add]
    exact mul_le_mul (hg z (Chart.notMem hz.1)).2 ((le i k z hz.2 hz.1).trans (pow_le_pow_left₀ two_pos.le (two_le_pole P z) N)) (norm_nonneg _)
      (pow_pos (pole_pos P z) _).le
  refine ⟨fun μ => if μ.1 = j then b μ.2.2 else 0, fun μ => by dsimp only; split_ifs; exacts [hb _, zero_mem_jets ..], fun n => ?_⟩
  have m := Chart.mem_nhds (Chart.mem_at h₀)
  have ag : AnalyticAt ℂ g 0 := DifferentiableOn.analyticAt (fun z hz => (hg z (Chart.notMem hz)).1.differentiableWithinAt) m
  have e₁ : (series g).map (algebraMap ℂ R) = series fun z => algebraMapCLM ℂ R (g z) := by
    ext n
    rw [Germ.coeff_series, iteratedDeriv_map ag]
    simp [Germ.coeff_series, Algebra.smul_def]
  have e₂ : S.fund i j = ∑ c, series (Y (.at P 0) · i c) * PowerSeries.C (Z c j) := by
    simp only [hY.series_eq h₀]
    change _ = (S.fund * (Y (.at P 0) 0).map PowerSeries.C * Z.map PowerSeries.C : Matrix ι ι R⟦X⟧) i j
    rw [Matrix.mul_assoc, ← Matrix.map_mul, hZ]
    simp
  have e₃ (c) : PowerSeries.coeff n ((series g).map (algebraMap ℂ R) * series (Y (.at P 0) · i c)) =
      (((n : ℕ).factorial : ℂ)⁻¹ • iteratedDeriv n (fun z => g z • (Y (.at P 0) z i : ι → R)) 0) c := by
    rw [e₁, ← Germ.series_mul (((algebraMapCLM ℂ R).analyticAt _).fun_comp ag) ((differentiableOn_pi.1 ((sec i).holo _) c).analyticAt m), Germ.coeff_series]
    refine congrArg _ (Eq.trans ?_ (iteratedDeriv_map ((sg.holo _).analyticAt m) (.proj c) n))
    simp [Algebra.smul_def]
  refine le_trans (le_of_eq ?_) <| (norm_sum_le_of_le univ fun c _ => norm_mul_le_of_le ((norm_le_pi_norm _ c).trans (near n)) (le_refl ‖Z c j‖)).trans ?_
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single j (fun k hk => by simp [hk, Universal.value]), e₂, mul_sum, map_sum, Fintype.sum_prod_type, ← sum_sub_distrib]
    refine congrArg _ (sum_congr rfl fun c _ => ?_)
    rw [← mul_assoc, PowerSeries.coeff_mul_C, e₃, Pi.sub_apply, sub_mul, Finset.sum_apply, sum_mul]
    refine congrArg _ (sum_congr rfl fun μ _ => ?_)
    simp [Universal.value, Matrix.sum_apply, mul_sum, sum_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [← mul_sum, show -L * N = -(L + 1) * N + 1 * N by ring, exp_add]
    gcongr
    exact big j

variable (O : Orbifold)

theorem eval_q_ne {z : ℂ} (h : z ∉ O.P) : O.q.eval z ≠ 0 := mt (O.roots z).1 h

theorem isUnit_q : IsUnit (O.q : ℂ⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 (by simpa [coeff_zero_eq_eval_zero] using eval_q_ne O O.zero)

theorem exists_inv_le : ∃ C : ℕ, ∀ z ∉ O.P, Gain.BoundedByPow (pole O.P z) ‖(O.q.eval z)⁻¹‖ C := by
  refine ⟨⌈‖O.q.leadingCoeff⁻¹‖⌉₊ + 1 * O.q.roots.card, fun z hz => ?_⟩
  rw [(IsAlgClosed.splits O.q).eval_eq_prod_roots, mul_inv]
  refine ((Gain.BoundedByPow.nat (two_le_pole _ z) _).anti (norm_nonneg _) (Nat.le_ceil _)).norm_mul (((Gain.BoundedByPow.self (two_le_pole _ z)).pow _).anti (norm_nonneg _) ?_)
  have : ∀ s ∈ O.q.roots, ‖(z - s)⁻¹‖ ≤ pole O.P z := fun s hs => by
    rw [pole, ← mul_prod_erase _ _ ((O.roots s).1 (isRoot_of_mem_roots hs)), mul_left_comm, norm_inv]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_far z) (one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity))))
  generalize O.q.roots = m at this
  induction m using Multiset.induction with
  | empty => simp
  | cons s m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_inv, Multiset.card_cons, pow_succ']
    exact norm_mul_le_of_le (this s (by simp)) (ih fun t ht => this t (by simp [ht]))

theorem exists_order : ∃ C : ℕ, ∀ (R ι : Type) [CommRing R] [Algebra ℂ R] [Algebra ℚ R] [Fintype ι] [DecidableEq ι] (S : Sys R ι) (k : ℕ), ∀ y ∈ O.solutions S k,
    ∃ g : ℂ → ℂ, (∀ z ∉ O.P, DifferentiableAt ℂ g z ∧ ‖g z‖ ≤ pole O.P z ^ (C * k)) ∧ ∃ i j, y = (series g).map (algebraMap ℂ R) * S.fund i j := by
  obtain ⟨C, hC⟩ := exists_inv_le O
  refine ⟨1 + O.q.natDegree + C, ?_⟩
  rintro R ι _ _ _ _ _ S k y ⟨j, hj, a, b, eq⟩
  have an {z} (hz : z ∉ O.P) : AnalyticAt ℂ (fun z => z ^ j * (O.q.eval z)⁻¹ ^ k) z :=
    (analyticAt_id.pow j).mul (((AnalyticOnNhd.eval_polynomial _ z trivial).inv (eval_q_ne O hz)).pow k)
  refine ⟨_, fun z hz => ⟨(an hz).differentiableAt, ?_⟩, a, b, ((isUnit_q O).map (PowerSeries.map (algebraMap ℂ R)) |>.pow k).mul_left_cancel ?_⟩
  · rw [norm_mul, norm_pow, norm_pow]
    exact ((((Gain.BoundedByPow.of_le (two_le_pole _ z) (norm_nonneg z) ((norm_le_far z).trans (far_le_pole _ z))).pow j).mul ((hC z hz).pow k)).mono (by linarith)).le
  have : (O.q : ℂ⟦X⟧) ^ k * series (fun z => z ^ j * (O.q.eval z)⁻¹ ^ k) = PowerSeries.X ^ j := by
    rw [← Polynomial.coe_pow, ← Germ.series_eval, ← Germ.series_mul (AnalyticOnNhd.eval_polynomial _ 0 trivial) (an O.zero), ← Germ.series_id_pow]
    refine Germ.series_congr ((O.q.continuousAt.eventually_ne (eval_q_ne O O.zero)).mono fun z hz => ?_)
    simp [mul_left_comm, hz]
  rw [← mul_assoc, ← map_pow, ← map_mul, this, map_pow, ← polynomial_map_coe, eq, map_pow, PowerSeries.map_X]

theorem germs_subset_span {S : Sys ℂ ι} {M : Cochain O.P (Matrix ι ι ℂ)} (hS : S.Tame) (h : S.HasMonodromy M) :
    ∀ᶠ l in atTop, ∀ k : ℕ, ∀ y ∈ germs M (pole O.P · ^ k), ∀ a, y a ∈ Submodule.span ℂ (O.solutions S (k + l)) := by
  obtain ⟨C, H⟩ := h.germs_eq_sum hS O.zero
  obtain ⟨p, hp⟩ : punctures O.P ∣ O.q :=
    prod_dvd_of_coprime (fun a _ b _ h => pairwise_coprime_X_sub_C (s := id) Function.injective_id h) fun s hs => dvd_iff_isRoot.2 ((O.roots s).2 hs)
  have ne : punctures O.P * p ≠ 0 := fun h => eval_q_ne O O.zero (by simp only [hp, h, eval_zero])
  have deg : O.q.natDegree = #O.P + p.natDegree := by
    rw [hp, natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne), punctures, natDegree_finsetProd_X_sub_C_eq_card]
  filter_upwards [eventually_ge_atTop C] with l hl k y hy c
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨h, dh, eq⟩ := H k y hy c
  obtain ⟨u, hu⟩ := ((isUnit_q O).pow (k + (C + l))).exists_right_inv
  have mem (g : ℂ[X]) (hg : g.natDegree ≤ (k + (C + l)) * (1 + O.q.natDegree)) (a b) : u * g * S.fund a b ∈ Submodule.span ℂ (O.solutions S (k + (C + l))) := by
    rw [g.as_sum_range_C_mul_X_pow, ← coeToPowerSeries.ringHom_apply, map_sum, mul_sum, sum_mul]
    refine Submodule.sum_mem _ fun j hj => ?_
    convert Submodule.smul_mem _ (g.coeff j) (Submodule.subset_span (R := ℂ) (s := O.solutions S (k + (C + l))) (a := u * (PowerSeries.X ^ j * S.fund a b))
      ⟨j, (mem_range_succ_iff.1 hj).trans hg, a, b, by simp [← mul_assoc, hu]⟩) using 1
    simp [PowerSeries.smul_eq_C_mul]
    ring
  convert Submodule.sum_mem _ fun a (_ : a ∈ univ) => Submodule.sum_mem _ fun b (_ : b ∈ univ) => mem (O.q ^ l * p ^ (k + C) * h a b)
    ((natDegree_mul_le_of_le (natDegree_mul_le_of_le natDegree_pow_le natDegree_pow_le) (dh a b)).trans (by rw [deg]; nlinarith)) a b using 1
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, mul_assoc, ← mul_sum, ← eq]
  rw [hp, Polynomial.coe_mul] at hu ⊢
  linear_combination -y c * hu

end PCurvatureTheory.Body
