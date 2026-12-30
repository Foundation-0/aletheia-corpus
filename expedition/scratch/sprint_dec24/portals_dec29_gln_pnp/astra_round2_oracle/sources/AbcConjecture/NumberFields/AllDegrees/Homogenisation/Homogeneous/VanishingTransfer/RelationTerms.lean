import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.MembershipStatement
import AbcConjecture.NumberFields.Effective.Homogenization.RelationTransfer

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial BlockC BlockC.Claim AbcNumberFields.E.Homog.RelationTransfer
open AbcNumberFields.E.Homog (Tw' tT homogenizationDegree kap kH omH HomogenizeAtWeight homogenisingSubst wEq weightLeSubmodule dehom HomLaws PhiLaws InverseSeriesLaws WittMulBihomogeneous LargeWeight bK ptNu)

theorem relTransferOfW : RelTransferOfW := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn c4 τ u p _ ρ E hτ hρ
  rintro _ ⟨B, hBm, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (JetTheory.Kb p)
  have κle := fun l => AbcNumberFields.E.Homog.HomogenisedDatumHypotheses.kap_le (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (kap (m + 1) k τ) a ≤ E i := fun i => (hρ i).2.1
  obtain ⟨dA, dA'⟩ := (hΦ ι Unit (m + 1) s k hn τ p (JetTheory.Kb p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (mem_dLe.2 fun a ha => (deg_mono (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (κle l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_dLe.1 hA a ha) (Nat.cast_nonneg _))
        simp only [deg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := exists_factor (r := relVec p (m + 1) (relH (s := s) (m + 1) k τ E ρ u)) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (JetTheory.Kb p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have room : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ LargeWeight (m + 1) k := by
    have pw : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := pw 4 (by norm_num)
    have h3 := pw 3 (by norm_num)
    have h4 := pw 1 (by norm_num)
    rw [LargeWeight, homogenizationDegree]
    nlinarith
  have big : 2 * k ≤ kH k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [kH]
    omega
  generalize homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) (m + 1) k τ = Φ at dA dA' phi ⊢
  generalize hz : (Sum.elim (fun i => bK (ι := ι) (φ := Unit) (s := s) p (JetTheory.Kb p) (m + 1) (E i))
    fun i => WittVector.map (dehom (JetTheory.Kb p) (m + 1) m.succ_pos).toRingHom
      (relVec p (m + 1) (relH (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (JetTheory.Kb p) _ (relVec p (m + 1) ρ) B) = ev (JetTheory.Kb p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (JetTheory.Kb p) _ (fun i => uni p (fun _ : κ ⊕ κ => m + 1) (JetTheory.Kb p) (.inl i) *
        uni p (fun _ : κ ⊕ κ => m + 1) (JetTheory.Kb p) (.inr i)) B) := by
    rw [map_ev, map_ev]
    refine DFunLike.congr_fun (ev_congr fun i => ?_) B
    have t := fun y => truncate_map_uni (K := JetTheory.Kb p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittJetsTheory.truncate_eq_iff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (ptNu p (JetTheory.Kb p) (m + 1))
          (homR (s := s) (kap (m + 1) k τ) (E i) (ρ i))) :=
      WittJetsTheory.truncate_eq_iff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [Pt.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZ⟩ : ∃ Z : Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : Tw' ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weightedDegreeLE p _ _ (omH (m + 1) k τ) (LargeWeight (m + 1) k) ∧ HomogenizeAtWeight p _ (m + 1) k hn τ (LargeWeight (m + 1) k) (X * Φ A) ∈
        null₀ p _ (m + 1) (kH k) (relVec p (m + 1) (relH (s := s) (m + 1) k τ E ρ u)) *
          weightedDegreeLE p _ _ 1 (2 * (LargeWeight (m + 1) k : ℝ)) :=
    ⟨(weightedDegreeLE p _ _ (omH (m + 1) k τ) (LargeWeight (m + 1) k) ⊓
      (null₀ p _ (m + 1) (kH k) (relVec p (m + 1) (relH (s := s) (m + 1) k τ E ρ u)) *
        weightedDegreeLE p _ _ 1 (2 * (LargeWeight (m + 1) k : ℝ))).comap ({
          toFun := HomogenizeAtWeight p _ (m + 1) k hn τ (LargeWeight (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[JetTheory.Kb p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZ, e]
  refine Claim.map_mem _ fun a ha => ?_
  have lo := mem_dGe.1 (ev_mul_mem hBm).1 a ha
  have hi := mem_dLe.1 (ev_mul_mem hBm).2 a ha
  obtain ⟨N, β, a', e1, e2, e3, e4, e5, e6⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 e4).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have n2 := mul_le_mul_of_nonneg_left hi m0
  have room' := (Nat.cast_le (α := ℝ)).2 room
  have q1 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have q2 : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 n2 room' dA dA' hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * LargeWeight (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ LargeWeight (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have n3 : (N' : ℝ) / (p : ℝ) ^ m = LargeWeight (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w1 := dehom_mem e2
  have w2 : β * Φ A ∈ weightedDegreeLE p _ _ (omH (m + 1) k τ) (N' / (p : ℝ) ^ m) := weightedDegreeLE_mono (by linarith) (dLe_mul e5 dA)
  rw [hZ, e1, mul_assoc]
  refine ⟨weightedDegreeLE_mono (by linarith) (dLe_mul (mem_wLe.1 w1) w2), ?_⟩
  rw [HomogenizeAtWeight, Nat.add_sub_cancel, hN', (law N N' _ _).1 w1 (mem_wLe.2 w2), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_dGe.2 fun x hx => ?_, mem_dLe.2 fun x hx => ?_⟩, rfl⟩
    (weightedDegreeLE_mono ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (dLe_mul e6 dA')))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), e3]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), e3]
    refine ((deg_mono (fun l => ?_) a).trans hi).trans (by exact_mod_cast big)
    unfold towerIndicator
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end AbcNumberFields.DegreeFree.Homog
