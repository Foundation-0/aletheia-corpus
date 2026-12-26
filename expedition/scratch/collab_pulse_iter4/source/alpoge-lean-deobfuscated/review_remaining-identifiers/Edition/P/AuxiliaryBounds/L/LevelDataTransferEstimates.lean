/- Reading edition
Proves Lipschitz bounds for the pairing b in both arguments and an entropy bound by log 2
plus log card. It establishes digit and determination properties of level data, then
combines these into Gram transfer lower bounds through the affine point.
-/

module
public import P.AuxiliaryBounds.L.LevelDataCopySumsAndScales
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace LevelData

theorem abs_b_sub_le_dist_points {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) (y : Filtration2 𝔏) {n n' : v.T.toMeasuredLattice.X}
    (hn : v.volume3 n = 0) (hn' : v.volume3 n' = 0) : |v.b y n - v.b y n'| ≤ norm2 y.center2 * dist n n' := by
  have h0 : ∀ m, v.b 0 m = 0 := by
    intro m
    have := v.busemann_smul_shift 0 0 y m
    simpa [MetricCone.zero_smul2] using this
  have h := (v.center_properties y 0).2.2.2.2 n n' hn hn'
  simpa [h0, Filtration2.truncation_zero, MetricCone.norm2] using h

theorem abs_b_sub_le_dist_centered {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) (y y' : Filtration2 𝔏) {n : v.T.toMeasuredLattice.X}
    (hn : v.volume3 n = 0) : |v.b y n - v.b y' n| ≤ dist y.center2 y'.center2 * dist n ImportedChain.o := by
  have h := (v.center_properties y y').2.2.2.2 n ImportedChain.o hn v.height_origin
  simpa [v.busemann_origin] using h

theorem entropy_le_log_card3 {Γ : Type} [Fintype Γ] [Nonempty Γ] {Z : SampleDomain → Γ} (hDataZ : Loc Z) :
    H Z ≤ Real.log 2 + Real.log (Fintype.card Γ) := by
  obtain ⟨c₀⟩ := ‹Nonempty Γ›
  have h := entropy_le_fano_const hDataZ c₀
  have hp0 : 0 ≤ prob (fun ω => Z ω ≠ c₀) := by unfold prob; positivity
  have hp1 := Locality.prob_le_one2 (fun ω => Z ω ≠ c₀)
  have hb := Real.binEntropy_le_log_two (p := prob fun ω => Z ω ≠ c₀)
  have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  nlinarith

end LevelData

theorem gram_transfer_lower_bound (w : Setup2) (ℓ : Nat.Primes) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : SampleDomain → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : RenamingGroup) (pB basePoint8 J₀ : w.A.M.F) (β : ℝ≥0) {T τ distBound epsAux2 K : ℝ}
    (hτ : prob (fun ω => rename2 γ V ω ≠ Y' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (hIndexJ : (β : ℝ) * pairing2 (partitionValue w.A.toEquivariantModel V) J₀ - K ≤ pairing2 (partitionValue w.A.toEquivariantModel V) (β • pB))
    (hEventually17 : dist ((w.A.pl ℓ).nu2 (β • pB)) ((w.A.pl ℓ).nu2 (β • basePoint8)) ≤ distBound)
    (hshift : dist ((w.A.pl ℓ).nu2 (β • (γ • basePoint8))) ((w.A.pl ℓ).nu2 (β • basePoint8)) ≤ epsAux2) :
    (β : ℝ) * pairing2 (partitionValue w.A.toEquivariantModel V) J₀ - (K + √T * (distBound + epsAux2) + 2 * entropyScale τ T * (β * norm2 basePoint8)) ≤
      (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel Y') ((w.A.pl ℓ).nu2 (β • basePoint8)) := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLocComponentZero : ∀ {Z : SampleDomain → Γ}, Loc Z → (partitionValue w.A.toEquivariantModel Z).mean2 = 0 := fun hDataZ => (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hDataZ)).1
  have hLocNormBound : ∀ {Z : SampleDomain → Γ}, Loc Z → norm2 (partitionValue w.A.toEquivariantModel Z).center2 ≤ √T := by
    intro Z hDataZ
    have h1 : norm2 (partitionValue w.A.toEquivariantModel Z).center2 ^ 2 = H Z := by rw [Filtration2.normOf_truncation_sq hm, hLocComponentZero hDataZ, normFromZero_partitionElement_sq hDataZ]; ring
    have h2 := LevelData.entropy_le_log_card3 hDataZ
    have h3 : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [← Real.sqrt_sq (normOf_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hB : 0 ≤ distBound := le_trans dist_nonneg hEventually17
  have hS : 0 ≤ epsAux2 := le_trans dist_nonneg hshift
  have hv1 : (w.A.pl ℓ).volume3 ((w.A.pl ℓ).nu2 (β • pB)) = 0 := ((w.A.pl ℓ).center_properties (β • pB) 0).2.1
  have hNuVolumeZero : (w.A.pl ℓ).volume3 ((w.A.pl ℓ).nu2 (β • basePoint8)) = 0 := ((w.A.pl ℓ).center_properties (β • basePoint8) 0).2.1
  have hGammaNuVolumeZero : (w.A.pl ℓ).volume3 ((w.A.pl ℓ).nu2 (β • (γ • basePoint8))) = 0 := ((w.A.pl ℓ).center_properties (β • (γ • basePoint8)) 0).2.1
  have s2 : pairing2 (partitionValue w.A.toEquivariantModel V) (β • pB) ≤ (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel V) ((w.A.pl ℓ).nu2 (β • pB)) := by
    have h := ((w.A.pl ℓ).inner_le_busemann (partitionValue w.A.toEquivariantModel V) (β • pB)).1
    rw [Filtration2.inner_truncation hm, hLocComponentZero hV, zero_mul, sub_zero] at h
    exact h
  have hBPBound : (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel V) ((w.A.pl ℓ).nu2 (β • pB)) ≤ (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel V) ((w.A.pl ℓ).nu2 (β • basePoint8)) + √T * distBound := by
    have h := LevelData.abs_b_sub_le_dist_points (w.A.pl ℓ) (partitionValue w.A.toEquivariantModel V) hv1 hNuVolumeZero
    have h' : norm2 (partitionValue w.A.toEquivariantModel V).center2 * dist ((w.A.pl ℓ).nu2 (β • pB)) ((w.A.pl ℓ).nu2 (β • basePoint8)) ≤ √T * distBound :=
      mul_le_mul (hLocNormBound hV) hEventually17 dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel V) ((w.A.pl ℓ).nu2 (β • pB)) - (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel V) ((w.A.pl ℓ).nu2 (β • basePoint8)))]
  have hBRenameEq : (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel V) ((w.A.pl ℓ).nu2 (β • basePoint8)) = (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel (rename2 γ V)) ((w.A.pl ℓ).nu2 (β • (γ • basePoint8))) := by
    have e1 := (w.A.placeData_actOn ℓ γ (β • basePoint8) (partitionValue w.A.toEquivariantModel V) ((w.A.pl ℓ).nu2 (β • basePoint8))).2
    have e2 : w.A.toEquivariantModel.modularAction γ (partitionValue w.A.toEquivariantModel V) = partitionValue w.A.toEquivariantModel (rename2 γ V) := by rw [← w.A.toEquivariantModel.smul_eq_actOn]; exact smul_partitionElement γ hV
    have hNuEquivariant : γ • ((w.A.pl ℓ).nu2 (β • basePoint8)) = (w.A.pl ℓ).nu2 (β • (γ • basePoint8)) := by
      rw [← (w.A.placeData_actOn ℓ γ (β • basePoint8) (partitionValue w.A.toEquivariantModel V) ((w.A.pl ℓ).nu2 (β • basePoint8))).1, w.A.toEquivariantModel.actOn_smul, ← w.A.toEquivariantModel.smul_eq_actOn]
    rw [← e1, e2, hNuEquivariant]
  have hBGammaBound : (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel (rename2 γ V)) ((w.A.pl ℓ).nu2 (β • (γ • basePoint8))) ≤ (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel (rename2 γ V)) ((w.A.pl ℓ).nu2 (β • basePoint8)) + √T * epsAux2 := by
    have h := LevelData.abs_b_sub_le_dist_points (w.A.pl ℓ) (partitionValue w.A.toEquivariantModel (rename2 γ V)) hGammaNuVolumeZero hNuVolumeZero
    have h' : norm2 (partitionValue w.A.toEquivariantModel (rename2 γ V)).center2 * dist ((w.A.pl ℓ).nu2 (β • (γ • basePoint8))) ((w.A.pl ℓ).nu2 (β • basePoint8)) ≤ √T * epsAux2 :=
      mul_le_mul (hLocNormBound (hV.rename2 γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel (rename2 γ V)) ((w.A.pl ℓ).nu2 (β • (γ • basePoint8))) - (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel (rename2 γ V)) ((w.A.pl ℓ).nu2 (β • basePoint8)))]
  have hBRenameLeY : (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel (rename2 γ V)) ((w.A.pl ℓ).nu2 (β • basePoint8)) ≤ (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel Y') ((w.A.pl ℓ).nu2 (β • basePoint8)) + 2 * entropyScale τ T * (β * norm2 basePoint8) := by
    have h := LevelData.abs_b_sub_le_dist_centered (w.A.pl ℓ) (partitionValue w.A.toEquivariantModel (rename2 γ V)) (partitionValue w.A.toEquivariantModel Y') hNuVolumeZero
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (partitionValue w.A.toEquivariantModel (rename2 γ V)).center2 (partitionValue w.A.toEquivariantModel Y').center2 ≤ 2 * entropyScale τ T :=
      le_trans (Filtration2.dist_truncation_le hm _ _) (partition_dist_le_of_disagreement w.A.toEquivariantModel (hV.rename2 γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.A.pl ℓ).nu2 (β • basePoint8)) ImportedChain.o ≤ β * norm2 basePoint8 := by
      rw [(w.A.pl ℓ).dist_center_origin, Filtration2.truncation_smul, MetricCone.normOf_smul]
      have h1 := Filtration2.normOf_truncation_sq hm basePoint8
      have h2 : norm2 basePoint8.center2 ≤ norm2 basePoint8 :=
        (sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (by rw [h1]; nlinarith [sq_nonneg basePoint8.mean2])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * entropyScale τ T := by unfold entropyScale; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel (rename2 γ V)) ((w.A.pl ℓ).nu2 (β • basePoint8)) - (w.A.pl ℓ).b (partitionValue w.A.toEquivariantModel Y') ((w.A.pl ℓ).nu2 (β • basePoint8)))]
  linarith

namespace LevelData

theorem largeRec_determined (L : LevelData) (hnNonneg : 0 < L.n) (j : ℕ) :
    determinedBy (L.largeRec j) fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω,
      fun i : Fin L.N => (L.modulus5 i ω, L.baseCondition3 i ω)) := by
  intro ω ω' h
  have hX : ∀ k (hk : k < L.n), L.X k ω = L.X k ω' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have hDataZ : L.Z ω = L.Z ω' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [largeRec, lift2, hDataZ]
  | succ j ih => simp only [largeRec, lift2, hX (L.n - (j + 1)) (by omega), ih]

theorem digitValue_range (L : LevelData) (hnNonneg : 0 < L.n) (x : SampleDomain) : 0 ≤ L.largeRecursionAtLevel 0 x ∧ L.largeRecursionAtLevel 0 x < L.M 0 := by
  obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
  have hM : L.M (L.n - (m + 1)) = L.M 0 := by rw [show L.n - (m + 1) = 0 by omega]
  have e : L.largeRecursionAtLevel 0 x = ((((lift2 (L.X (L.n - (m + 1))) x + (L.s : ℤ) * L.largeRec m x : ℤ) :
      ZMod (L.M (L.n - (m + 1)))).val : ℕ) : ℤ) := by
    show L.largeRec (L.n - 0) x = _
    rw [show L.n - 0 = m + 1 by omega]
    rfl
  refine ⟨by rw [e]; exact Nat.cast_nonneg _, ?_⟩
  rw [e, ← hM]
  exact_mod_cast ZMod.val_lt _

theorem reduceInteger_val_eq (L : LevelData) (hnNonneg : 0 < L.n) (x : SampleDomain) :
    ((project2 (L.M 0) (L.largeRecursionAtLevel 0) x).val : ℤ) = L.largeRecursionAtLevel 0 x := by
  obtain ⟨h0, h1⟩ := L.digitValue_range hnNonneg x
  unfold project2
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

end LevelData

namespace LevelData

theorem affine_transfer_estimate (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) {Lp : ℕ} (t : TowerConstants2 g Lp) (L : LevelData)
    {G₀ e₀ ε₀ : ℝ} (shiftedFamily4 : ∀ r k, w.RationalApproximantFamily sc.ω (L.stepModulus k) sc.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (stepFamily2 : ∀ r k, w.RationalApproximantFamily sc.ω (L.M k) sc.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc.τ ε₀) {n' : ℕ} (hn : L.n ≤ n')
    (hk : n' ≤ 2 * L.b * L.n + L.b₀) (hnNonneg : 0 < L.n) (gc : ℕ → RenamingGroup)
    (localValues2 : ℕ → SampleDomain → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)))
    (hMismatchBound6 : ∀ j < L.N, prob (fun ω => rename2 (gc j) (fun ω => L.largeRecursionAtLevel 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lift2 (localValues2 j) ω) ≤
      ((L.n : ℝ) + 2) / L.u)
    (hValuesLocal : ∀ j < L.N, Loc (localValues2 j))
    {distBound epsAux2 κ : ℝ} (hκ : 0 ≤ κ)
    (hEventually17 : dist ((w.A.pl L.q₀).nu2 (g.β.toNNReal • L.reducedCopySum w (fun r => (t.trunc r).toBoundedStep) stepFamily2))
      ((w.A.pl L.q₀).nu2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)) ≤ distBound)
    (hshift : ∀ j < L.N,
      dist ((w.A.pl L.q₀).nu2 (g.β.toNNReal • (gc j • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)))
        ((w.A.pl L.q₀).nu2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)) ≤ epsAux2)
    (hpos : ∀ k, 0 < k → k < L.n → -κ ≤ pairing2 (partitionValue w.A.toEquivariantModel fun ω =>
      (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((stepFamily2 (L.n - k) k).Y (project2 (L.M k) (L.largeRecursionAtLevel k))))
    (hT : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T)
    (hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2) :
    ∀ j < L.N,
      g.β * pairing2 (partitionValue w.A.toEquivariantModel fun ω =>
          (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
          ((stepFamily2 L.n 0).Y (project2 (L.M 0) (L.largeRecursionAtLevel 0))) -
        (g.β * (L.n * κ) + √sc.T * (distBound + epsAux2) +
          2 * entropyScale (((L.n : ℝ) + 2) / L.u) sc.T * g.β * norm2 (L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)) ≤
      (w.A.pl L.q₀).b (partitionValue w.A.toEquivariantModel fun ω =>
          (((localValues2 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((w.A.pl L.q₀).nu2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.beta_pos.le
  have hTwoLeQ : 2 ≤ (L.q₀ : ℕ) := L.q₀.2.two_le
  have hloc : Loc (L.largeRecursionAtLevel 0) := Loc.of_determined L.exists_uniform_multiplier_of_lifts.1 (L.largeRec_determined hnNonneg (L.n - 0))
  have hV : Loc (fun ω => (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    hloc.comp (fun z : ℤ => ((((z : ZMod (L.M 0))).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hY : Loc (fun ω => (((localValues2 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    (hValuesLocal j hj).comp (fun y => (((y.val / (L.q₀ : ℕ) ^ (n' - L.n)) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hτ : prob (fun ω => rename2 (gc j) (fun ω => (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ω ≠
      (((localValues2 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      ((L.n : ℝ) + 2) / L.u := by
    refine le_trans (FiniteProbability.prob_mono ?_) (hMismatchBound6 j hj)
    intro ω hNe heq
    apply hNe
    simp only [rename2, Function.comp, lift2] at heq ⊢
    have ha := L.reduceInteger_val_eq hnNonneg ((gc j).1.symm ω)
    rw [← ha] at heq
    have h1 : (project2 (L.M 0) (L.largeRecursionAtLevel 0) ((gc j).1.symm ω)).val / (L.q₀ : ℕ) ^ L.n = (localValues2 j ω).val := by
      exact_mod_cast heq
    congr 1
    rw [← Nat.add_sub_cancel' hn, pow_add, ← Nat.div_div_eq_div_mul, h1, Nat.add_sub_cancel' hn]
  have hLogCardBound : Real.log 2 + Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      sc.T := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    rw [Real.log_pow] at hT
    have hlq : Real.log 2 ≤ Real.log ((L.q₀ : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hTwoLeQ)
    have hLogQNonneg : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := le_trans (Real.log_nonneg (by norm_num)) hlq
    have he : ((2 * L.b * L.n + L.b₀ - n' : ℕ) : ℝ) + 1 ≤ ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) := by
      have : 2 * L.b * L.n + L.b₀ - n' + 1 ≤ 2 * L.b * L.n + L.b₀ := by omega
      exact_mod_cast this
    nlinarith
  have hIndexJ : ((g.β.toNNReal : ℝ≥0) : ℝ) * pairing2 (partitionValue w.A.toEquivariantModel fun ω =>
      (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((stepFamily2 L.n 0).Y (project2 (L.M 0) (L.largeRecursionAtLevel 0))) - g.β * (L.n * κ) ≤
      pairing2 (partitionValue w.A.toEquivariantModel fun ω =>
      (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (g.β.toNNReal • L.reducedCopySum w (fun r => (t.trunc r).toBoundedStep) stepFamily2) := by
    rw [MetricCone.inner_smul_right2, hβ]
    have hsum := sum_inner_le_inner_finset_box_sum (partitionValue w.A.toEquivariantModel fun ω =>
      (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (Finset.range L.n) (fun k => (stepFamily2 (L.n - k) k).Y (project2 (L.M k) (L.largeRecursionAtLevel k)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hnNonneg)] at hsum
    have hc := Finset.card_nsmul_le_sum ((Finset.range L.n).erase 0)
      (fun k => pairing2 (partitionValue w.A.toEquivariantModel fun ω =>
        (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((stepFamily2 (L.n - k) k).Y (project2 (L.M k) (L.largeRecursionAtLevel k)))) (-κ) (fun k hk => by
        obtain ⟨hKNeZero, hKMemRange⟩ := Finset.mem_erase.1 hk
        exact hpos k (Nat.pos_of_ne_zero hKNeZero) (Finset.mem_range.1 hKMemRange))
    have hcard : (((Finset.range L.n).erase 0).card : ℝ) ≤ L.n := by
      exact_mod_cast (Finset.card_erase_le).trans (Finset.card_range _).le
    rw [nsmul_eq_mul] at hc
    have hNegNKappaLeCard : -((L.n : ℝ) * κ) ≤ ((Finset.range L.n).erase 0).card * -κ := by nlinarith
    have hQuotientGram : pairing2 (partitionValue w.A.toEquivariantModel fun ω =>
        (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((stepFamily2 L.n 0).Y (project2 (L.M 0) (L.largeRecursionAtLevel 0))) - L.n * κ ≤
        pairing2 (partitionValue w.A.toEquivariantModel fun ω =>
        (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        (L.reducedCopySum w (fun r => (t.trunc r).toBoundedStep) stepFamily2) := by
      have := hsum
      simp only [Nat.sub_zero] at this
      exact le_trans (by linarith) this
    have := mul_le_mul_of_nonneg_left hQuotientGram g.beta_pos.le
    linarith
  have key := gram_transfer_lower_bound w L.q₀ hV hY (gc j) (L.reducedCopySum w (fun r => (t.trunc r).toBoundedStep) stepFamily2)
    (L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4) ((stepFamily2 L.n 0).Y (project2 (L.M 0) (L.largeRecursionAtLevel 0))) g.β.toNNReal hτ hu
    hLogCardBound hIndexJ hEventually17 (hshift j hj)
  rw [hβ] at key
  linarith

end LevelData
end ZeroEstimates
