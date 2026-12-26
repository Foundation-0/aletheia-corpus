/- Reading edition
Bounds norms of realization points built from modular digit combinations by combining
triangle inequalities, cross-energy estimates for tower profiles, and square-root entropy
bounds for partition elements.
-/

module

public import P.AuxiliaryBounds.F.FactorizationScalesFromBandApproximants
public import P.AuxiliaryBounds.M.MixedRadixCoordinateRenaming
public import P.AuxiliaryBounds.C.CombinedApproximantPerturbationBounds
public import P.AuxiliaryBounds.B.BandConstantProfileIntegrals
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates MixedRadixRenaming

variable {w : Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → RectangleRepresentation g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

def combineDigitCoords (ST : FactorizationScaleData w sc g S hi q J P s cS) (V₀ : SampleDomain → ∀ _ : σ, ZMod (ST.h ^ 2))
    (H : SampleDomain → ∀ _ : σ, ZMod ST.h) (L : SampleDomain → ∀ α, ZMod (ST.D α)) : SampleDomain → ∀ α, ZMod (ST.D α * ST.h ^ 2) :=
  fun ω α => (((V₀ ω α + (((H ω α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (L ω α).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def realizationPoint (ST : FactorizationScaleData w sc g S hi q J P s cS) (s₀ : ℝ≥0) (G : SampleDomain → ST.ResidueSpace) : w.A.M.F :=
  (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal)
        (fun α ω => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • partitionValue w.A.toEquivariantModel G

def entropyErrorBudget (ST : FactorizationScaleData w sc g S hi q J P s cS) : ℝ :=
  entropyScale (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.scale10.τ) ST.scale10.T

private theorem normFromZero_boxAdd_le {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h := dist_box_eq_of_compatible x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

private theorem nondegenerate_factors_of_nondegenerate (ST : FactorizationScaleData w sc g S hi q J P s cS) {G : SampleDomain → ST.ResidueSpace} (hG : Uniform2 G) :
    (Uniform2 fun ω α => (G ω).1 α) ∧
      Uniform2 fun ω α => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.ResidueSpace → (∀ α, ZMod (ST.hU2 α)) × ((∀ α, ZMod (ST.D α * ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h)) :=
    fun p => (p.1, fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, hLastEq⟩ := he
      subst hu hLastEq
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have hDivEq := congrArg (· / ST.D α) e1
        have hModEq := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α).val_lt, zero_add] at hDivEq
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α).val_lt] at hModEq
        have hWitness := ZMod.val_injective _ hDivEq
        exact ⟨add_right_cancel hWitness, ZMod.val_injective _ hModEq⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => (key α).1) (Prod.ext rfl (funext fun α => (key α).2)))
    · simp only [FactorizationScaleData.ResidueSpace, Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have hf := Locality.nondegenerate_comp_equiv hG (Equiv.ofBijective f hfb)
  exact ⟨Locality.nondegenerate_fst_of_pair hf, Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair hf)⟩

private theorem norm_weightedVanishingSum_le {sc₁ : InfiniteDepthScaling} {qq : σ → ℕ} [∀ α, NeZero (qq α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (hWeights7 : ∀ α, w.VanishingWeights sc₁ (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) {z : ℝ}
    (hg : ∀ α, crossEnergy sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z) (Y : ∀ α, SampleDomain → ZMod (qq α))
    (hY : Uniform2 fun ω α => Y α ω) : norm2 (w.weightedVanishingSum hWeights7 s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hsq := Setup2.norm_weightedVanishingSum_sq_le w hWeights7 hs hY
  have hsum : ∑ α, (crossEnergy sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ 2 * Fintype.card σ * z := by
    calc ∑ α, (crossEnergy sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ ∑ _α : σ, 2 * z :=
          Finset.sum_le_sum fun α _ => hg α
      _ = 2 * Fintype.card σ * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : norm2 (w.weightedVanishingSum hWeights7 s' Y) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) :=
    hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  calc norm2 (w.weightedVanishingSum hWeights7 s' Y) = √(norm2 (w.weightedVanishingSum hWeights7 s' Y) ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

private theorem one_le_log_modulus (ST : FactorizationScaleData w sc g S hi q J P s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hP2 : (2 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.two_le
  have hOneLeHeight : (1 : ℝ) ≤ ST.h := by
    have hT40GeOne2 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    exact hT40GeOne2.trans ST.hTPowLe16
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have hTPow11 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (200 : ℝ) ≤ q α := by
    have := ST.hScaledDLeQ α
    have hProductLower : (2 : ℝ) * 1 * 1 * 100 ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem crossEnergy_tower_le (ST : FactorizationScaleData w sc g S hi q J P s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    crossEnergy ST.scale10.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) k)
        (scaledTowerProfile g (S α) (hi α) (s α) P (s α) k) + 100 * ST.scale10.e * ST.scale10.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hspec := scaledTowerProfile_props sc.n g P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.scale10.n = sc.n := ST.hFieldsEq.2.1
  have hg : crossEnergy ST.scale10.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) k)
      (scaledTowerProfile g (S α) (hi α) (s α) P (s α) k) ≤ Real.log (q α) := by
    calc _ ≤ ST.scale10.n * (g.K * g.η) := selfPairing_le hspec.2.1 hspec.2.2 hspec.1.1
      _ ≤ Real.log (q α) := by rw [hn, ← mul_assoc]; exact ST.hLogQLower4 α
  have he : 100 * ST.scale10.e * ST.scale10.T ≤ 1 := by
    rw [ST.e'', ST.hFieldsEq.2.2.2.2]
    have hMulTLePowThirty : 200 * sc.T ≤ sc.T ^ 30 := by
      have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
      have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
      have h5 : sc.T ^ 2 * sc.T = sc.T ^ 3 := by ring
      linarith
    have hpos : 0 < sc.T ^ 30 := by positivity
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring,
      div_le_one hpos]
    exact hMulTLePowThirty
  have := one_le_log_modulus ST α
  linarith

private theorem norm_partitionElement_le (ST : FactorizationScaleData w sc g S hi q J P s cS) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) {G : SampleDomain → ST.ResidueSpace} (hG : Loc G) :
    norm2 (partitionValue w.A.toEquivariantModel G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hcard : (Fintype.card ST.ResidueSpace : ℝ) ≤ ∏ α, (q α : ℝ) ^ 4 := by
    simp only [FactorizationScaleData.ResidueSpace, Fintype.card_prod, Fintype.card_pi, ZMod.card]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun α _ => by positivity) fun α _ => ?_
    have hT40GeOne : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have hTPow11 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have hHeightNonneg : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have hCardNonneg : (0 : ℝ) ≤ ST.hU2 α := Nat.cast_nonneg _
    have hIndexLeQ : (ST.hU2 α : ℝ) ≤ q α := by nlinarith [ST.hDivMulLe3 α]
    have hHDLeQ : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.hScaledDLeQ α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ (P : ℕ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    calc (ST.hU2 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
          gcongr
      _ = (q α : ℝ) ^ 4 := by ring
  have hQNonneg2 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.ResidueSpace) := entropy_le_log_card hG
      _ ≤ Real.log (∏ α, (q α : ℝ) ^ 4) :=
          Real.log_le_log (by exact_mod_cast Fintype.card_pos) hcard
      _ = ∑ α, 4 * Real.log (q α) := by
          rw [Real.log_prod fun α _ => (pow_pos (hQNonneg2 α) 4).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by linarith [hq α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : norm2 (partitionValue w.A.toEquivariantModel G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [normFromZero_partitionElement_sq hG]; exact hH
  calc norm2 (partitionValue w.A.toEquivariantModel G) = √(norm2 (partitionValue w.A.toEquivariantModel G) ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem norm_partitionSum_le {z : ℝ} {v : σ → ℕ} [∀ α, NeZero (v α)] (hq : ∀ α, Real.log (q α) ≤ z)
    (hWitness : ∀ α, Real.log (v α) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) (A : ArithmeticModel)
    {Γ : σ → Type} (F : ∀ α, ZMod (q α) × Fin (v α) → Γ α) (X : SampleDomain → ∀ α, ZMod (q α))
    (Rx : SampleDomain → ∀ α, Fin (v α)) (hU : Uniform2 (pair2 X Rx)) :
    norm2 (coneSum Finset.univ fun α => s' α • partitionValue A.toEquivariantModel (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, SampleDomain → ZMod (q α) × Fin (v α) := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) ≃ (∀ α, ZMod (q α) × Fin (v α)) :=
    { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hZNondegenerate : Uniform2 fun ω α => Z α ω := Locality.nondegenerate_comp_equiv hU e
  have hI : mutuallyIndep Z := (nondegenerate_family_iff.mp hZNondegenerate).2
  have hL : ∀ α, Loc (Z α) := fun α => ((nondegenerate_family_iff.mp hZNondegenerate).1 α).1
  have hFDeterminedByZ : ∀ α, determinedBy (fun ω => F α (X ω α, Rx ω α)) (Z α) := fun α ω ω' h => by
    simp only [Z] at h
    dsimp only
    rw [h]
  have hFLocal : ∀ α, Loc (fun ω => F α (X ω α, Rx ω α)) := fun α => Loc.of_determined (hL α) (hFDeterminedByZ α)
  have hc : ∀ α, (s' α • partitionValue A.toEquivariantModel (fun ω => F α (X ω α, Rx ω α))).mean2 = 0 ∧
      Invariant2 (Z α) (s' α • partitionValue A.toEquivariantModel (fun ω => F α (X ω α, Rx ω α))) := fun α => by
    have hm : (partitionValue A.toEquivariantModel (fun ω => F α (X ω α, Rx ω α))).mean2 = 0 :=
      (A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted (hFLocal α))).1
    exact ⟨by rw [Filtration2.degree_smul, hm, mul_zero], (stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer (hFLocal α)).mono (hFDeterminedByZ α))⟩
  obtain ⟨-, hn, -⟩ := splitPowerCoordinates hI hc hc
  have hper : ∀ α, norm2 (s' α • partitionValue A.toEquivariantModel (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have hEntropyFLeZ : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := entropy_le_of_measurable (hL α) (hFDeterminedByZ α)
    have hEntropyZLeLogCard : H (Z α) ≤ Real.log (Fintype.card (ZMod (q α) × Fin (v α))) := entropy_le_log_card (hL α)
    have hQNonneg2 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hVPos : (0 : ℝ) < v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
    have hLogCardProdEq : Real.log (Fintype.card (ZMod (q α) × Fin (v α))) = Real.log (q α) + Real.log (v α) := by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, Nat.cast_mul, Real.log_mul hQNonneg2.ne' hVPos.ne']
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have hSPrimeSqLe : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have hPartitionNormSqLe : norm2 (partitionValue A.toEquivariantModel (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [normFromZero_partitionElement_sq (hFLocal α)]; linarith [hq α, hWitness α]
    rw [normOf_smul, mul_pow]
    have h0 : 0 ≤ norm2 (partitionValue A.toEquivariantModel (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * norm2 (partitionValue A.toEquivariantModel (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * norm2 (partitionValue A.toEquivariantModel (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right hSPrimeSqLe h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left hPartitionNormSqLe (sq_nonneg _)
  have h2 : norm2 (coneSum Finset.univ fun α => s' α • partitionValue A.toEquivariantModel (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(norm2 (coneSum Finset.univ fun α => s' α • partitionValue A.toEquivariantModel (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (normOf_nonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem realizationPoint_eqv_polar_fixed (ST : FactorizationScaleData w sc g S hi q J P s cS) (s₀ : ℝ≥0) :
    Eqv (realizationPoint ST s₀) ∧ ∀ G : SampleDomain → ST.ResidueSpace, Uniform2 G → (realizationPoint ST s₀ G).mean2 = 0 ∧ Invariant2 G (realizationPoint ST s₀ G) := by
  refine ⟨fun hForward G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := nondegenerate_factors_of_nondegenerate ST hG
    have e1 := Setup2.weightedVanishingSum_eqv w ST.frameData5 (fun α => (s α).toNNReal) hForward (fun ω α => (G ω).1 α) hu
    have e2 := Setup2.weightedVanishingSum_eqv w ST.excluded (fun α => (s α).toNNReal) hForward
      (fun ω α => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold realizationPoint
    rw [smul_box2, smul_box2, smul_comm hForward s₀, smul_partitionElement hForward hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := nondegenerate_factors_of_nondegenerate ST hG
    refine ⟨?_, ?_⟩
    · unfold realizationPoint
      have hm : (partitionValue w.A.toEquivariantModel G).mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hG.1)).1
      rw [Filtration2.degree_box, Filtration2.degree_box, Filtration2.degree_smul, Setup2.weightedVanishingSum_moment_zero w _ _ hu, Setup2.weightedVanishingSum_moment_zero w _ _ hy, hm]
      simp
    · unfold realizationPoint
      have h1 : Invariant2 G (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (Setup2.weightedVanishingSum_fixed w ST.frameData5 _ hu).mono fun ω ω' h => by dsimp only; rw [h]
      have h2 : Invariant2 G (w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) fun α ω =>
          combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (Setup2.weightedVanishingSum_fixed w ST.excluded _ hy).mono fun ω ω' h => by simp only [combineDigitCoords, h]
      have h3 : Invariant2 G (s₀ • partitionValue w.A.toEquivariantModel G) := (stabilizer_fixed_closed_subcone G).1.smul _ _ (partitionElement_fixedByStabilizer hG.1)
      exact (stabilizer_fixed_closed_subcone G).1.box _ ((stabilizer_fixed_closed_subcone G).1.box _ h1 _ h2) _ h3

theorem norm_combinedApproximant_le (ST : FactorizationScaleData w sc g S hi q J P s cS)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe2 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (X : ∀ α, SampleDomain → ZMod (q α)) (hX : Uniform2 fun ω α => X α ω) :
    norm2 (w.combinedApproximant J X) ≤ 3 * sc.T := by
  have hI : mutuallyIndep X := (nondegenerate_family_iff.mp hX).2
  have hc : ∀ α, ((J α).Y (X α)).mean2 = 0 ∧ Invariant2 (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).mean (X α) ((nondegenerate_family_iff.mp hX).1 α), (J α).fix (X α) ((nondegenerate_family_iff.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := splitPowerCoordinates hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hsq : norm2 (w.combinedApproximant J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold Setup2.combinedApproximant
    rw [hn]
    calc ∑ α, norm2 ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := Setup2.VanishingWeights.norm_le_of_boundedBy w (J α) ((nondegenerate_family_iff.mp hX).1 α)
          have h0 := normOf_nonneg ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := normOf_nonneg (w.combinedApproximant J X)
  nlinarith

theorem exists_pair_norm_bounds (ST : FactorizationScaleData w sc g S hi q J P s cS)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe2 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, SampleDomain → ZMod (ST.hU2 α)) (hU : Uniform2 fun ω α => U α ω)
    (Y : ∀ α, SampleDomain → ZMod (ST.D α * ST.h ^ 2)) (hY : Uniform2 fun ω α => Y α ω) :
    norm2 (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      norm2 (w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.beta_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hg : ∀ α (k : ℕ), crossEnergy ST.scale10.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) k)
      (scaledTowerProfile g (S α) (hi α) (s α) P (s α) k) + 100 * ST.scale10.e * ST.scale10.T ≤ 2 * z := fun α k =>
    (crossEnergy_tower_le ST hf hs0 α k).trans (by linarith [hq α])
  exact ⟨norm_weightedVanishingSum_le ST.frameData5 hs' (fun α => hg α 0) U hU, norm_weightedVanishingSum_le ST.excluded hs' (fun α => hg α 1) Y hY⟩

theorem norm_full_realization_le (ST : FactorizationScaleData w sc g S hi q J P s cS)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe2 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Ω : σ → ℕ) (hOmegaPos7 : ∀ α, 1 ≤ Ω α) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (hWitness : ∀ α, Real.log (v α) ≤ z) (X : SampleDomain → ∀ α, ZMod (q α)) (Rx : SampleDomain → ∀ α, Fin (v α)) (G : SampleDomain → ST.ResidueSpace)
    (hU : Uniform2 (pair2 (pair2 X Rx) G)) :
    norm2 ((coneSum Finset.univ fun α => (s α).toNNReal • partitionValue w.A.toEquivariantModel
              (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ realizationPoint ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      norm2 (realizationPoint ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : Uniform2 G := Locality.nondegenerate_snd_of_pair hU
  have hXR : Uniform2 (pair2 X Rx) := Locality.nondegenerate_fst_of_pair hU
  obtain ⟨hu, hy⟩ := nondegenerate_factors_of_nondegenerate ST hG
  obtain ⟨ha, hb⟩ := exists_pair_norm_bounds ST hImported4 hf hP hσ hs hs₀ hSZeroLe2 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := norm_partitionElement_le ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB := norm_partitionSum_le hq hWitness hs' w.A
    (fun α p => (((p.1.val : ℕ) : ZMod (P : ℕ)), p.1.val / Ω α, p.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have hSqrtTwoLe : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hSZeroNonneg : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : norm2 (realizationPoint ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold realizationPoint
    have e1 := normFromZero_boxAdd_le
      (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal)
        (fun α ω => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • partitionValue w.A.toEquivariantModel G)
    have e2 := normFromZero_boxAdd_le (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal)
        (fun α ω => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [normOf_smul] at e1
    rw [h2] at ha hb
    have hScaledNormGLe : (s₀ : ℝ) * norm2 (partitionValue w.A.toEquivariantModel G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF hSZeroNonneg
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg hSZeroNonneg hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have hBoxSumAux := normFromZero_boxAdd_le (coneSum Finset.univ fun α => (s α).toNNReal • partitionValue w.A.toEquivariantModel
    (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) (realizationPoint ST s₀ G)
  linarith

end ZeroEstimates
