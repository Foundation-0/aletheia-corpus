import Ising.Shared.Pressure.Convergence.IsoPolyBridge
import Ising.Shared.Lattice.Clusters.ClusterExtent
import Ising.Shared.Foundations.ShiftInvariance
import Ising.Shared.Lattice.Clusters.MoebiusInversion
import Ising.Shared.Arithmetic.Integrality.GaussCongruence

/-!
# The bond-occupation series of a finite bond set

For a bond `e ∈ G`, `occSeries G e = (Z_G - Z_{G \ e}) / Z_G` is the generating series of the
probability that `e` is occupied in a random even subgraph of `G` (weight `t^{|E|/2}`).  Its
`n`-th coefficient only depends on the bonds of `G` within distance `2n + 1` of `e`, and the
sum over `e ∈ G` is `2 t d/dt log Z_G`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The bond-occupation series `(Z_G - Z_{G \ e}) / Z_G ∈ ℤ⟦t⟧`. -/
noncomputable def occSeries (G : Finset Bond) (e : Bond) : ℤ⟦X⟧ :=
  ((isoPoly G - isoPoly (G.erase e) : ℤ[X]) : ℤ⟦X⟧) *
    PowerSeries.invOfUnit ((isoPoly G : ℤ[X]) : ℤ⟦X⟧) 1

/-- The even subsets of `G \ e` are the even subsets of `G` avoiding `e`. -/
theorem evenSubsets_erase_eq_filter_notMem (G : Finset Bond) (e : Bond) :
    evenSubsets (G.erase e) = (evenSubsets G).filter fun E ↦ e ∉ E := by
  ext E
  simp only [Finset.mem_filter, mem_evenSubsets, Finset.subset_erase]
  tauto

/-- `Z_G - Z_{G \ e}` is the generating polynomial of the even subsets of `G` containing `e`. -/
theorem isoPoly_sub_isoPoly_erase (G : Finset Bond) (e : Bond) :
    isoPoly G - isoPoly (G.erase e) =
      ∑ E ∈ evenSubsets G, if e ∈ E then (Polynomial.X : ℤ[X]) ^ (E.card / 2) else 0 := by
  rw [isoPoly, isoPoly, evenSubsets_erase_eq_filter_notMem,
    ← Finset.sum_filter_add_sum_filter_not (evenSubsets G) (fun E ↦ e ∈ E),
    add_sub_cancel_right, Finset.sum_filter]

/-- Double counting: `Σ_{e ∈ G} (Z_G - Z_{G \ e}) = Σ_{E ⊆ G even} |E| t^{|E|/2}`. -/
theorem sum_isoPoly_sub_isoPoly_erase (G : Finset Bond) :
    ∑ e ∈ G, (isoPoly G - isoPoly (G.erase e)) =
      ∑ E ∈ evenSubsets G, Polynomial.C (E.card : ℤ) * Polynomial.X ^ (E.card / 2) := by
  simp only [isoPoly_sub_isoPoly_erase]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (mem_evenSubsets.mp hE).1, nsmul_eq_mul, Polynomial.C_eq_natCast]

/-- Coefficientwise: `Σ_{e ∈ G} [tⁿ] (Z_G - Z_{G \ e}) = 2n [tⁿ] Z_G`. -/
theorem sum_coeff_isoPoly_sub_erase (G : Finset Bond) (n : ℕ) :
    ∑ e ∈ G, ((isoPoly G).coeff n - (isoPoly (G.erase e)).coeff n) =
      2 * n * (isoPoly G).coeff n := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff n) (sum_isoPoly_sub_isoPoly_erase G)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow] at h
  rw [h, isoPoly, Polynomial.finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [Polynomial.coeff_X_pow]
  split_ifs with hn
  · rw [hn, mul_one]
    exact_mod_cast (Nat.two_mul_div_two_of_even (isoPoly_even_card (mem_evenSubsets.mp hE).2)).symm
  · rw [mul_zero]

/-- The constant coefficient of `Z_G` as a rational power series is `1`. -/
theorem constantCoeff_coe_map_isoPoly (G : Finset Bond) :
    PowerSeries.constantCoeff
      (((isoPoly G).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) = 1 := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_map, coeff_zero_isoPoly, map_one]

/-- The isotropic logarithm has constant coefficient `0`. -/
theorem constantCoeff_rename_logSeries (G : Finset Bond) :
    MvPowerSeries.constantCoeff
      (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G) : PowerSeries ℚ) = 0 := by
  rw [MvPowerSeries.constantCoeff_rename, logSeries]
  exact PowerSeries.constantCoeff_subst_eq_zero
    (by rw [map_sub, constantCoeff_halfSeries, map_one, sub_self]) _ PowerSeries.constantCoeff_log

/-- `exp (log Z_G) = Z_G` for the isotropic logarithm. -/
theorem exp_subst_rename_logSeries (G : Finset Bond) :
    (PowerSeries.exp ℚ).subst
        (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G) : PowerSeries ℚ) =
      (((isoPoly G).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) := by
  rw [rename_logSeries]
  exact exp_log_subst_eq_self (σ := Unit) (constantCoeff_coe_map_isoPoly G)

/-- `occSeries G e · Z_G = Z_G - Z_{G \ e}` over `ℚ`. -/
theorem map_occSeries_mul (G : Finset Bond) (e : Bond) :
    PowerSeries.map (Int.castRingHom ℚ) (occSeries G e) *
        (((isoPoly G).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) =
      (((isoPoly G).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) -
        (((isoPoly (G.erase e)).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) := by
  have h : occSeries G e * ((isoPoly G : ℤ[X]) : ℤ⟦X⟧) =
      ((isoPoly G - isoPoly (G.erase e) : ℤ[X]) : ℤ⟦X⟧) := by
    rw [occSeries, mul_assoc,
      PowerSeries.invOfUnit_mul _ _ (by simp [coeff_zero_isoPoly]), mul_one]
  simp only [Polynomial.polynomial_map_coe]
  rw [← map_mul, h, Polynomial.coe_sub, map_sub]

/-- `occSeries G e = 1 - exp (log Z_{G \ e} - log Z_G)` over `ℚ`. -/
theorem map_occSeries_eq (G : Finset Bond) (e : Bond) :
    PowerSeries.map (Int.castRingHom ℚ) (occSeries G e) =
      1 - (PowerSeries.exp ℚ).subst
        ((MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries (G.erase e)) : PowerSeries ℚ) -
          MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G)) := by
  have hP0 := constantCoeff_coe_map_isoPoly G
  have hPne : (((isoPoly G).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) ≠ 0 :=
    fun h0 ↦ by simp [h0] at hP0
  have ha : MvPowerSeries.constantCoeff
      ((MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries (G.erase e)) : PowerSeries ℚ) -
        MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G)) = 0 := by
    rw [map_sub, constantCoeff_rename_logSeries, constantCoeff_rename_logSeries, sub_zero]
  apply mul_right_cancel₀ hPne
  rw [map_occSeries_mul, sub_mul, one_mul, sub_right_inj, ← exp_subst_rename_logSeries G,
    ← exp_subst_add ha (constantCoeff_rename_logSeries G), sub_add_cancel,
    exp_subst_rename_logSeries]

/-- `2 t d/dt log Z_G = Σ_{e ∈ G} occSeries G e`, coefficientwise. -/
theorem two_mul_natCast_mul_coeff_rename_logSeries (G : Finset Bond) (n : ℕ) :
    2 * (n : ℚ) * PowerSeries.coeff n
        (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G) : PowerSeries ℚ) =
      ∑ e ∈ G, ((PowerSeries.coeff n (occSeries G e) : ℤ) : ℚ) := by
  have hA := map_occSeries_mul G
  have hexp := exp_subst_rename_logSeries G
  have hP0 := constantCoeff_coe_map_isoPoly G
  have hF0 := constantCoeff_rename_logSeries G
  set P : PowerSeries ℚ := (((isoPoly G).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ)
    with hP
  set F : PowerSeries ℚ := MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G) with hF
  have hchain : PowerSeries.derivative P = P * PowerSeries.derivative F := by
    rw [← hexp, PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF0),
      PowerSeries.derivative_exp]
  have hPne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP0
  have hS : (∑ e ∈ G, PowerSeries.map (Int.castRingHom ℚ) (occSeries G e)) =
      (2 : ℚ) • (PowerSeries.X * PowerSeries.derivative F) := by
    refine mul_right_cancel₀ hPne ?_
    rw [Finset.sum_mul, Finset.sum_congr rfl fun e _ ↦ hA e, smul_mul_assoc, mul_assoc,
      mul_comm (PowerSeries.derivative F), ← hchain]
    ext k
    rw [PowerSeries.coeff_smul, coeff_X_mul_derivative, map_sum, smul_eq_mul]
    simp only [map_sub, hP, Polynomial.coeff_coe, Polynomial.coeff_map, eq_intCast]
    rw [← mul_assoc]
    exact_mod_cast sum_coeff_isoPoly_sub_erase G k
  have hc := congrArg (PowerSeries.coeff n) hS
  rw [map_sum, PowerSeries.coeff_smul, coeff_X_mul_derivative, smul_eq_mul] at hc
  simp only [PowerSeries.coeff_map, eq_intCast] at hc
  rw [hc, mul_assoc]

/-- `isoPoly` is invariant under translations. -/
theorem isoPoly_shift (a : Site) (G : Finset Bond) : isoPoly (shift a G) = isoPoly G := by
  unfold isoPoly
  rw [evenSubsets_shift, Finset.sum_image (fun E _ F _ h ↦ shift_injective a h)]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [shift, Finset.card_image_of_injective _ (shiftBond_injective a)]

/-- Removing a bond commutes with translation. -/
theorem shift_erase (a : Site) (G : Finset Bond) (e : Bond) :
    shift a (G.erase e) = (shift a G).erase (e.1 + a, e.2) :=
  Finset.image_erase (shiftBond_injective a) G e

/-- Translation invariance of the bond-occupation series. -/
theorem occSeries_shift (a : Site) (G : Finset Bond) (e : Bond) :
    occSeries (shift a G) (e.1 + a, e.2) = occSeries G e := by
  unfold occSeries
  rw [← shift_erase, isoPoly_shift, isoPoly_shift]

/-- `log Z_G - log Z_{G \ e}` is the sum of the cluster weights of the clusters through `e`. -/
theorem logSeries_sub_logSeries_erase (G : Finset Bond) (e : Bond) (he : e ∈ G) :
    logSeries G - logSeries (G.erase e) =
      ∑ t ∈ (G.erase e).powerset, clusterWeight (insert e t) := by
  have h := Finset.sum_powerset_insert (Finset.notMem_erase e G) clusterWeight
  rw [Finset.insert_erase he] at h
  rw [logSeries_eq_sum_clusterWeight, logSeries_eq_sum_clusterWeight, h, add_sub_cancel_left]

/-- In total degree `≤ n`, only the clusters through `e` whose bonds are all near `e` contribute
to `log Z_G - log Z_{G \ e}`. -/
theorem coeff_sum_clusterWeight_insert_eq_inter (n : ℕ) (G G' : Finset Bond) (e : Bond)
    (h : ∀ b : Bond, (∀ d, |b.1 d - e.1 d| ≤ 2 * (n : ℤ) + 1) → b ∈ G → b ∈ G')
    (m : Fin 3 →₀ ℕ) (hm : m.degree ≤ n) :
    MvPowerSeries.coeff m (∑ t ∈ (G.erase e).powerset, clusterWeight (insert e t)) =
      MvPowerSeries.coeff m
        (∑ t ∈ ((G ∩ G').erase e).powerset, clusterWeight (insert e t)) := by
  rw [map_sum, map_sum]
  symm
  refine Finset.sum_subset (Finset.powerset_mono.mpr
    (Finset.erase_subset_erase e Finset.inter_subset_left)) fun t ht ht' ↦ ?_
  by_contra hne
  apply ht'
  rw [Finset.mem_powerset] at ht ⊢
  intro b hb
  have hbG := Finset.mem_erase.mp (ht hb)
  refine Finset.mem_erase.mpr ⟨hbG.1, Finset.mem_inter.mpr ⟨hbG.2, h b (fun d ↦ ?_) hbG.2⟩⟩
  have := clusterWeight_extent (insert e t) m hne d b.1 e.1
    (fst_mem_sitesOf (Finset.mem_insert_of_mem hb))
    (fst_mem_sitesOf (Finset.mem_insert_self e t))
  exact this.trans (by omega)

/-- Renaming the variables preserves agreement of the coefficients in total degree `≤ n`. -/
theorem coeff_rename_congr (n : ℕ) (p q : MvPowerSeries (Fin 3) ℚ)
    (h : ∀ m : Fin 3 →₀ ℕ, m.degree ≤ n → MvPowerSeries.coeff m p = MvPowerSeries.coeff m q)
    (m : Unit →₀ ℕ) (hm : m.degree ≤ n) :
    MvPowerSeries.coeff m (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) p) =
      MvPowerSeries.coeff m (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) q) := by
  rw [MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename]
  refine Finset.sum_congr rfl fun m' hm' ↦ h m' ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hm'
  rw [← Finsupp.degree_mapDomain (fun _ : Fin 3 ↦ ()), hm']
  exact hm

/-- Locality: the `n`-th coefficient of `occSeries G e` only depends on the bonds of `G` whose
base site is within sup-distance `2n + 1` of the base site of `e`. -/
theorem coeff_occSeries_congr (n : ℕ) (G G' : Finset Bond) (e : Bond) (he : e ∈ G)
    (he' : e ∈ G')
    (h : ∀ b : Bond, (∀ d, |b.1 d - e.1 d| ≤ 2 * (n : ℤ) + 1) → (b ∈ G ↔ b ∈ G')) :
    PowerSeries.coeff n (occSeries G e) = PowerSeries.coeff n (occSeries G' e) := by
  have hD : ∀ K : Finset Bond, e ∈ K →
      ((MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries (K.erase e)) : PowerSeries ℚ) -
        MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries K)) =
      -MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
        (∑ t ∈ (K.erase e).powerset, clusterWeight (insert e t)) := fun K hK ↦ by
    rw [← logSeries_sub_logSeries_erase K e hK, map_sub, neg_sub]
  have hc : ∀ K : Finset Bond, MvPowerSeries.constantCoeff
      ((MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries (K.erase e)) : PowerSeries ℚ) -
        MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries K)) = 0 := fun K ↦ by
    rw [map_sub, constantCoeff_rename_logSeries, constantCoeff_rename_logSeries, sub_zero]
  have hinter : G' ∩ G = G ∩ G' := Finset.inter_comm G' G
  have key : ∀ m : Unit →₀ ℕ, m.degree ≤ n →
      MvPowerSeries.coeff m
        ((MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries (G.erase e)) : PowerSeries ℚ) -
          MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G)) =
      MvPowerSeries.coeff m
        ((MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries (G'.erase e)) : PowerSeries ℚ) -
          MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G')) := by
    intro m hm
    rw [hD G he, hD G' he', map_neg, map_neg, neg_inj]
    refine coeff_rename_congr n _ _ (fun m' hm' ↦ ?_) m hm
    rw [coeff_sum_clusterWeight_insert_eq_inter n G G' e (fun b hb ↦ (h b hb).mp) m' hm',
      coeff_sum_clusterWeight_insert_eq_inter n G' G e (fun b hb ↦ (h b hb).mpr) m' hm',
      hinter]
  have hq : ((PowerSeries.coeff n (occSeries G e) : ℤ) : ℚ) =
      ((PowerSeries.coeff n (occSeries G' e) : ℤ) : ℚ) := by
    have h1 := congrArg (PowerSeries.coeff n) (map_occSeries_eq G e)
    have h2 := congrArg (PowerSeries.coeff n) (map_occSeries_eq G' e)
    rw [PowerSeries.coeff_map, eq_intCast] at h1 h2
    rw [h1, h2, map_sub, map_sub, PowerSeries.coeff_def (s := Finsupp.single () n) (by simp),
      coeff_exp_subst_congr _ _ (hc G) (hc G') n key _ (by simp)]
  exact_mod_cast hq

end Ising3D
