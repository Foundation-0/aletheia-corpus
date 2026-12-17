/- Reading edition
Defines normal forms that relate theta modular forms under transformations, proves they
compose and are reflexive, bounds their phases, norms and Fourier expansions, and counts
them to prove a size bound.
-/

import P.AbelianHeights.M.ModularThetaFormInterfaces
import P.Periods.B.BoundedThetaNullAndFrameCoordinates
import P.Periods.T.ThetaChangesAlongPeriodTransformations

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open Transcendence.K Matrix Complex PeriodLatticeRealization HeightConstants ArithmeticCore.V.Vojta

namespace thetaNormalFormBound

variable {g M : ℕ} {δ : Type}

structure ThetaPhasePermutation (g M : ℕ) (δ : Type) where
  sub : CharacteristicPermutation g M
  perm : Equiv.Perm δ
  phase : δ → ℂ
  hPhasePow : ∀ j, phase j ^ (4 * M ^ 2) = 1

def ThetaPhasePermutation.AffineCompatible (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : ThetaPhasePermutation g M δ)
    (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ thetaConstant M Ω = c • t.sub.null W ∧
    ∀ j, Φ Ω j ^ 4 = c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4

def ThetaPhasePermutation.IsBiTotal (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : ThetaPhasePermutation g M δ) : Prop :=
  (∀ Ω, CellAssignment Ω → ∃ W, CellAssignment W ∧ t.AffineCompatible Φ k Ω W) ∧ ∀ W, CellAssignment W → ∃ Ω, CellAssignment Ω ∧ t.AffineCompatible Φ k Ω W

def ThetaPhasePermutation.value2 (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (n : ℕ) (t : ThetaPhasePermutation g M δ)
    (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) : ℂ :=
  (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4

def ThetaPhasePermutation.refl2 : ThetaPhasePermutation g M δ :=
  ⟨⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩, Equiv.refl δ, fun _ => 1,
    fun _ => one_pow _⟩

def ThetaPhasePermutation.trans (r s : ThetaPhasePermutation g M δ) : ThetaPhasePermutation g M δ :=
  ⟨⟨s.sub.map ∘ r.sub.map, fun b => r.sub.phase b * s.sub.phase (r.sub.map b), s.sub.surjective.comp r.sub.surjective,
    fun b => by rw [mul_pow, r.sub.hPhasePow, s.sub.hPhasePow, one_mul], fun χ h => s.sub.rowSupportSize _ (r.sub.rowSupportSize χ h)⟩,
    r.perm.trans s.perm, fun j => r.phase j * s.phase (r.perm j),
    fun j => by rw [mul_pow, r.hPhasePow, s.hPhasePow, one_mul]⟩

variable {Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ} {k : ℕ}

theorem ThetaPhasePermutation.refl_sub_null (W : Matrix (Fin g) (Fin g) ℂ) :
    (ThetaPhasePermutation.refl2 : ThetaPhasePermutation g M δ).sub.null W = thetaConstant M W :=
  funext fun _ => one_mul _

theorem ThetaPhasePermutation.refl_affineCompatible (Ω : Matrix (Fin g) (Fin g) ℂ) : (ThetaPhasePermutation.refl2 : ThetaPhasePermutation g M δ).AffineCompatible Φ k Ω Ω :=
  ⟨1, one_ne_zero, by rw [ThetaPhasePermutation.refl_sub_null, one_smul], fun j => by simp [ThetaPhasePermutation.refl2]⟩

theorem ThetaPhasePermutation.refl_biTotal : (ThetaPhasePermutation.refl2 : ThetaPhasePermutation g M δ).IsBiTotal Φ k :=
  ⟨fun Ω hPos22 => ⟨Ω, hPos22, ThetaPhasePermutation.refl_affineCompatible Ω⟩, fun Ω hPos22 => ⟨Ω, hPos22, ThetaPhasePermutation.refl_affineCompatible Ω⟩⟩

theorem ThetaPhasePermutation.AffineCompatible.trans {r s : ThetaPhasePermutation g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hr : r.AffineCompatible Φ k Ω W) (hs : s.AffineCompatible Φ k W Z) : (r.trans s).AffineCompatible Φ k Ω Z := by
  obtain ⟨c, c0, h₁, h₂⟩ := hr
  obtain ⟨d, d0, k₁, k₂⟩ := hs
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, fun j => ?_⟩
  · simp only [h₁, Pi.smul_apply, CharacteristicPermutation.null, k₁, smul_eq_mul, Function.comp_apply, ThetaPhasePermutation.trans]
    ring
  · rw [h₂ j, mul_pow _ (Φ W _), k₂]
    simp only [ThetaPhasePermutation.trans, Equiv.trans_apply]
    ring

theorem exists_affineCompatible_of_jets (hΦ : ModularTransformation M Φ k) (T : ShiftCompatibleCorrespondence (Fin g)) :
    ∃ t : ThetaPhasePermutation g M δ, ∀ Ω W κ, CellAssignment Ω → CellAssignment W → T.IsThetaTransformation Ω W κ → t.AffineCompatible Φ k Ω W := by
  obtain ⟨s, π, ζ, hζ, h⟩ := hΦ T
  exact ⟨⟨s, π, ζ, hζ⟩, fun Ω W κ hPos22 hW hT => ⟨κ, hT.1, (h Ω W κ hPos22 hW hT).1, (h Ω W κ hPos22 hW hT).2⟩⟩

theorem exists_biTotal_of_reflTransGen (hΦ : ModularTransformation M Φ k) {Ω W : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω)
    (c : Relation.ReflTransGen PeriodLatticeRealization.ForwardStep Ω W) : ∃ t : ThetaPhasePermutation g M δ, t.IsBiTotal Φ k ∧ t.AffineCompatible Φ k Ω W := by
  induction c with
  | refl => exact ⟨ThetaPhasePermutation.refl2, ThetaPhasePermutation.refl_biTotal, ThetaPhasePermutation.refl_affineCompatible _⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := PeriodLatticeRealization.ForwardStep.exists_correspondence st
    obtain ⟨s, hs⟩ := exists_affineCompatible_of_jets hΦ T
    have key (Z) (hDataZ : CellAssignment Z) : s.AffineCompatible Φ k Z (f Z) :=
      (hf Z hDataZ).2.2.elim fun κ hκ => hs _ _ κ hDataZ (hf Z hDataZ).1 hκ
    refine ⟨r.trans s, ⟨fun X hX => ?_, fun Z hDataZ => ?_⟩, r₂.trans (key _ (siegel_of_reflTransGen c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, e.trans (key Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z hDataZ).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, e.trans (key Y hY)⟩

theorem exists_common_scale_of_affine_compatible {t t' : ThetaPhasePermutation g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (ht : t.AffineCompatible Φ k Ω W)
    (ht' : t'.AffineCompatible Φ k Ω Z) (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ t.sub.null W = c • t'.sub.null Z ∧
      t.value2 Φ n W = c ^ (4 * k) • t'.value2 Φ n Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := ht
  obtain ⟨d, hd, k₁, k₂⟩ := ht'
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, funext fun j => ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · have e := (h₂ j).symm.trans (k₂ j)
    have c0 : c ^ (4 * k) ≠ 0 := pow_ne_zero _ hc
    simp only [ThetaPhasePermutation.value2, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ c0
    calc c ^ (4 * k) * (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4
        = (n : ℂ) ^ 4 * (c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4) := by ring
      _ = (n : ℂ) ^ 4 * (d ^ (4 * k) * (t'.phase j * Φ Z (t'.perm j)) ^ 4) := by rw [e]
      _ = c ^ (4 * k) * ((c⁻¹ * d) ^ (4 * k) * (t'.phase j * ((n : ℂ) * Φ Z (t'.perm j))) ^ 4) := by
        rw [mul_pow c⁻¹, inv_pow]
        field_simp

private theorem norm_phase_eq_one (hM : M ≠ 0) (s : CharacteristicPermutation g M) (b c : LayeredIndex (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖thetaCharacteristicPhase c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.hPhasePow b) (by positivity), norm_eq_one_of_pow_eq_one (theta_phase_pow_eq_one2 c) (by positivity)⟩

private theorem norm_null_eq_norm_thetaChar (hM : M ≠ 0) (s : CharacteristicPermutation g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω)
    (b : LayeredIndex (Fin g) M) : ‖s.null Ω b‖ = ‖thetaChar Ω (point2 (s.map b))‖ := by
  rw [CharacteristicPermutation.null, theta_constant_eq_phase_mul_char h.1, norm_mul, norm_mul, (norm_phase_eq_one hM s b b).1,
    (norm_phase_eq_one hM s b _).2, one_mul, one_mul]

private theorem thetaPhase_isOfFinOrder (hM : M ≠ 0) (b : LayeredIndex (Fin g) M) : IsOfFinOrder (thetaCharacteristicPhase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, theta_phase_pow_eq_one2 b⟩

private theorem phase_isOfFinOrder (hM : M ≠ 0) (s : CharacteristicPermutation g M) (b : LayeredIndex (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.hPhasePow b⟩

private theorem card_sym2_le (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem null_hasBoundedFourierExpansion (hM : M ≠ 0) (s : CharacteristicPermutation g M) (b : LayeredIndex (Fin g) M) :
    HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} (2 * g + 2) fun ξ => s.null (periodMatrixOfCoords M ξ) b :=
  (((bounded_theta_coordinate_expansion g M (s.map b) none).root_of_unity_mul (thetaPhase_isOfFinOrder hM (s.map b))).root_of_unity_mul
    (phase_isOfFinOrder hM s b)).congr fun ξ hξ => by
      rw [CharacteristicPermutation.null, theta_constant_eq_phase_mul_char hξ.1, jets_none_eq_theta hξ.1, Option.elim_none, one_mul]

private theorem norm_null_le_of_imag_lower_bound (hM : M ≠ 0) (s : CharacteristicPermutation g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : ImaginaryPartLowerBound (1 / (4 * (g + 1).factorial : ℕ)) (periodMatrixOfCoords M ξ)) (b : LayeredIndex (Fin g) M) :
    ‖s.null (periodMatrixOfCoords M ξ) b‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := by
  have hFactNe2 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.isSiegel_of_lowerBound (by positivity)
  generalize periodMatrixOfCoords M ξ = Ω at h k ⊢
  rw [norm_null_eq_norm_thetaChar hM _ k, ← quadratic_jet_none_eq_theta_char k.1]
  exact (norm_quadratic_jet_le hFactNe2 h _ _).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])

private theorem norm_phase (hM : M ≠ 0) (t : ThetaPhasePermutation g M δ) (j : δ) : ‖t.phase j‖ = 1 :=
  norm_eq_one_of_pow_eq_one (t.hPhasePow j) (by positivity)

private theorem norm_value_eq (hM : M ≠ 0) (t : ThetaPhasePermutation g M δ) (n : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) :
    ‖t.value2 Φ n W j‖ = ‖(n : ℂ) * Φ W (t.perm j)‖ ^ 4 := by
  rw [ThetaPhasePermutation.value2, norm_pow, norm_mul (t.phase j), norm_phase hM, one_mul]

private theorem has_fourier_exp [Fintype δ] {n A : ℕ} (hM : M ≠ 0) (hs : ScaledFourierBounds M Φ n A) (t : ThetaPhasePermutation g M δ)
    (j : δ) : HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} (4 * (A + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      t.value2 Φ n (periodMatrixOfCoords M ξ) j :=
  ((hs.exists_bound_comp_null_form (t.perm j)).root_of_unity_mul
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, t.hPhasePow j⟩)).pow 4

private theorem hCardFinite [Fintype δ] (hM : M ≠ 0) (p : ThetaPhasePermutation g M δ → Prop) :
    Finite {t // p t} ∧ Nat.card {t // p t} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) *
      (Fintype.card δ ^ Fintype.card δ * (4 * M ^ 2) ^ Fintype.card δ) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {t // p t} → (LayeredIndex (Fin g) M → LayeredIndex (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) × (δ → δ) ×
      (δ → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) := fun t =>
    (fun b => (t.1.sub.map b, ⟨t.1.sub.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.sub.hPhasePow b)⟩),
      t.1.perm, fun j => ⟨t.1.phase j, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.hPhasePow j)⟩)
  have inj : Function.Injective f := by
    rintro ⟨⟨s, π, ζ, hζ⟩, _⟩ ⟨⟨s', π', ζ', hζ'⟩, _⟩ e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hs : s = s' := CharacteristicPermutation.ext (funext fun b => congrArg Prod.fst (congrFun e₁ b))
      (funext fun b => congrArg (·.2.1) (congrFun e₁ b))
    have hπ : π = π' := Equiv.ext (congrFun e₂)
    have hz : ζ = ζ' := funext fun j => congrArg Subtype.val (congrFun e₃ j)
    subst hs hπ hz
    rfl
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (LayeredIndex (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have r : Nat.card (Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) ≤ 4 * M ^ 2 := by
    rw [Nat.card_eq_finsetCard]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  simp only [Nat.card_prod, Nat.card_fun, e, Nat.card_eq_fintype_card (α := δ)]
  gcongr

def thetaSystemSizeBound (g M A : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) +
  M ^ (2 * g) + (g + 1) ^ 2 + 4 * (A + (g + 1) ^ 2) + (2 * g + 2) + M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  12 ^ (4 * (g + 1).factorial * g) + A ^ 4 + A

theorem instanceSize_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g M A : ℕ) : thetaSystemSizeBound g M A ≤ G' (g + M + A) := by
  have h := hG.1
  have lv : ∀ {x : ℕ}, x ≤ g + M + A → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.le_growth_iterate _ _)
  have hLeThousand : ∀ {x : ℕ}, x ≤ 1000 → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.thousand_le_iterate _)
  have g2 := lv (x := g) (by omega)
  have M2 := lv (x := M) (by omega)
  have A2 := lv (x := A) (by omega)
  have hOneBound := hLeThousand (x := 1) (by norm_num)
  have hTwoBound4 := hLeThousand (x := 2) (by norm_num)
  have hFourBound4 := hLeThousand (x := 4) (by norm_num)
  have hTwelveBound := hLeThousand (x := 12) (by norm_num)
  have tg : 2 * g ≤ G^[3] (g + M + A) := h.val_prod_le_add hTwoBound4 g2
  have g1 : g + 1 ≤ G^[3] (g + M + A) := h.val_add_le g2 hOneBound
  have hMSqBound : M ^ 2 ≤ G^[3] (g + M + A) := h.twice_pow_le M2 hTwoBound4
  have A1 : A + 1 ≤ G^[3] (g + M + A) := h.val_add_le A2 hOneBound
  have hAFourBound : A ^ 4 ≤ G^[3] (g + M + A) := h.twice_pow_le A2 hFourBound4
  have hMPowBound : M ^ (2 * g) ≤ G^[4] (g + M + A) := h.twice_pow_le (h.up M2 (by norm_num)) tg
  have hFourMSqBound : 4 * M ^ 2 ≤ G^[4] (g + M + A) := h.val_prod_le_add (h.up hFourBound4 (by norm_num)) hMSqBound
  have hGSuccSqBound : (g + 1) ^ 2 ≤ G^[4] (g + M + A) := h.twice_pow_le g1 (h.up hTwoBound4 (by norm_num))
  have hTwoMulLe : 2 * g + 2 ≤ G^[4] (g + M + A) := h.val_add_le tg (h.up hTwoBound4 (by norm_num))
  have hFactorialBound : (g + 1).factorial ≤ G^[4] (g + M + A) := h.factorial_le_growth g1
  have hAPowBound : (A + 1) ^ A ≤ G^[4] (g + M + A) := h.twice_pow_le A1 (h.up A2 (by norm_num))
  have hFourMSqPowBound : (4 * M ^ 2) ^ A ≤ G^[5] (g + M + A) := h.twice_pow_le hFourMSqBound (h.up A2 (by norm_num))
  have hProdBound : M ^ (2 * g) * (4 * M ^ 2) ≤ G^[5] (g + M + A) := h.val_prod_le_add hMPowBound hFourMSqBound
  have TranscendenceBoundFromTangentKernel : (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) ≤ G^[6] (g + M + A) := h.twice_pow_le hProdBound (h.up hMPowBound (by norm_num))
  have HolomorphicTranscendenceDegreeRules : (A + 1) ^ A * (4 * M ^ 2) ^ A ≤ G^[6] (g + M + A) := h.val_prod_le_add (h.up hAPowBound (by norm_num)) hFourMSqPowBound
  have T1 := h.val_prod_le_add TranscendenceBoundFromTangentKernel HolomorphicTranscendenceDegreeRules
  have hASumBound : A + (g + 1) ^ 2 ≤ G^[5] (g + M + A) := h.val_add_le (h.up A2 (by norm_num)) hGSuccSqBound
  have hFourASumBound : 4 * (A + (g + 1) ^ 2) ≤ G^[6] (g + M + A) := h.val_prod_le_add (h.up hFourBound4 (by norm_num)) hASumBound
  have hMSqMulBound : M ^ 2 * (2 * g + 2) ≤ G^[5] (g + M + A) := h.val_prod_le_add (h.up hMSqBound (by norm_num)) hTwoMulLe
  have hFourFactBound : 4 * (g + 1).factorial ≤ G^[5] (g + M + A) := h.val_prod_le_add (h.up hFourBound4 (by norm_num)) hFactorialBound
  have hTripleProdBound : M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) ≤ G^[6] (g + M + A) := h.val_prod_le_add hMSqMulBound hFourFactBound
  have fg : 4 * (g + 1).factorial * g ≤ G^[6] (g + M + A) := h.val_prod_le_add hFourFactBound (h.up g2 (by norm_num))
  have hTwelvePowBound : 12 ^ (4 * (g + 1).factorial * g) ≤ G^[7] (g + M + A) := h.twice_pow_le (h.up hTwelveBound (by norm_num)) fg
  have s2 := h.val_add_le T1 (h.up hMPowBound (by norm_num))
  have hSumStart := h.val_add_le s2 (h.up hGSuccSqBound (by norm_num))
  have hSumStep := h.val_add_le hSumStart (h.up hFourASumBound (by norm_num))
  have hSumWithMul := h.val_add_le hSumStep (h.up hTwoMulLe (by norm_num))
  have hSumAcc := h.val_add_le hSumWithMul (h.up hTripleProdBound (by norm_num))
  have hSumAccMore := h.val_add_le hSumAcc (h.up hTwelvePowBound (by norm_num))
  have hSumNearFinal := h.val_add_le hSumAccMore (h.up hAFourBound (by norm_num))
  have hSumFinal := h.val_add_le hSumNearFinal (h.up A2 (by norm_num))
  exact hG.le hSumFinal (by norm_num)

end thetaNormalFormBound

open thetaNormalFormBound in
theorem thetaNormalFormBound_holds : thetaNormalFormBound := by
  intro G G' hG g M k n A δ _ Φ hL _ _ hΦ hs
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have hD := instanceSize_le_lift hG g M A
  generalize G' (g + M + A) = D at hD ⊢
  unfold thetaSystemSizeBound at hD
  generalize hT : 12 ^ (4 * (g + 1).factorial * g) = T at hD
  obtain ⟨fin, card⟩ := hCardFinite (g := g) (M := M) (δ := δ) hM (ThetaPhasePermutation.IsBiTotal Φ k)
  let := Fintype.ofFinite {t : ThetaPhasePermutation g M δ // t.IsBiTotal Φ k}
  have hFactNe2 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, IsSiegelReduced3 Ω → ImaginaryPartLowerBound (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (theta_reduction_domain_explicit g).hReduced17
  have one : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (by have := Nat.one_le_pow 2 (g + 1) (Nat.succ_pos g); omega)
  have hTwelvePowLe : ((12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ D := Nat.cast_le.2 (by rw [hT]; omega)
  have triple_form_le_uniformizer_neg_twice : (A : ℝ) ^ 4 ≤ D := by exact_mod_cast (show A ^ 4 ≤ D by omega)
  have unit : ∀ B, HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} B fun ξ => fourierMonomial (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 :=
    fun B => ((HasBoundedFourierExpansion.const IsOfFinOrder.one).congr fun ξ _ => by simp [fourierMonomial]).mono B.zero_le
  have detVectorAndImage : ∀ (t : ThetaPhasePermutation g M δ) {ξ : Sym2 (Fin g) → ℂ},
      ImaginaryPartLowerBound (1 / (4 * (g + 1).factorial : ℕ)) (periodMatrixOfCoords M ξ) → ∀ j, ‖t.value2 Φ n (periodMatrixOfCoords M ξ) j‖ ≤ D :=
    fun t ξ h j => (norm_value_eq hM t n _ j).trans_le ((pow_le_pow_left₀ (norm_nonneg _)
      (hs.norm_le _ (h.isSiegel_of_lowerBound (by positivity)) h _) 4).trans triple_form_le_uniformizer_neg_twice)
  let X : BihomogeneousSystem (Sym2 (Fin g)) (ThetaCharacteristic g M) Unit δ {t : ThetaPhasePermutation g M δ // t.IsBiTotal Φ k}
      (4 * k) 0 :=
    { domain := {ξ | CellAssignment (periodMatrixOfCoords M ξ)}
      reduced := {ξ | IsSiegelReduced3 (periodMatrixOfCoords M ξ)}
      base := fun t ξ => t.1.sub.null (periodMatrixOfCoords M ξ)
      fibre := fun _ _ => 1
      form := fun t ξ => t.1.value2 Φ n (periodMatrixOfCoords M ξ)
      denominator := 0
      size := fun ξ => imaginaryTrace2 (periodMatrixOfCoords M ξ)
      isOpen := isOpen_siegel_coords2
      isPreconnected := isPreconnected_siegel_coords
      hSiegel4 := fun ξ hξ => IsSiegelReduced3.siegelProof hξ
      hPeriodShift := fun ξ hξ t ht => siegel_add_const hξ ht
      leftFourier := fun t b => ⟨_, null_hasBoundedFourierExpansion hM t.1.sub b⟩
      rightFourier := fun _ _ => ⟨0, unit 0⟩
      hasBoundedFourierExpansion_frame := fun t j => ⟨_, (has_fourier_exp hM hs t.1 j).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun t t' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := t'.2.1 Ω h₁
        obtain ⟨compositeMap, rfl⟩ := exists_period_coords_of_is_symm hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := exists_common_scale_of_affine_compatible h₃ k₃ n
        exact ⟨compositeMap, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun t ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := exists_reduced_reachable h₁
        obtain ⟨u, k₃, k₄⟩ := exists_biTotal_of_reflTransGen hΦ h₁ k₂
        obtain ⟨compositeMap, rfl⟩ := exists_period_coords_of_is_symm hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := exists_common_scale_of_affine_compatible h₃ k₄ n
        exact ⟨⟨u, k₃⟩, compositeMap, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), D,
        {ξ | ImaginaryPartLowerBound (1 / (4 * (g + 1).factorial : ℕ)) (periodMatrixOfCoords M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => ImaginaryPartLowerBound.isSiegel_of_lowerBound (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift hFactNe2 hB ht,
        fun t ξ hξ => ⟨fun a => (norm_null_le_of_imag_lower_bound hM t.1.sub hξ a).trans hTwelvePowLe, fun _ => norm_one.trans_le one,
          detVectorAndImage t.1 hξ⟩⟩
      lower := fun t ξ hξ => by
        obtain ⟨b, hb⟩ := IsSiegelReduced3.exists_char_theta_norm_ge_half hξ hL
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        exact ⟨⟨a, hb.trans_eq (norm_null_eq_norm_thetaChar hM _ (IsSiegelReduced3.siegelProof hξ) a).symm⟩, (), by norm_num⟩
      compact := fun r => ⟨_, is_compact_period_preimage hM (isCompact_reduced_bounded_trace g r), fun ξ hξ => hξ.1.siegelProof,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      phaseBound := fun t ξ hξ u _ v hd _ => by
        refine eq_zero_of_period_matrix_eq_zero hM (IsSiegelReduced3.eq_zero_of_product_deriv_proportional hξ hL (period_matrix_is_symm v) (c := u)
          fun b => ?_)
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        have p := norm_phase_eq_one hM t.1.sub a (t.1.sub.map a)
        have p0 : t.1.sub.phase a * thetaCharacteristicPhase (t.1.sub.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (t.1.sub.phase a * thetaCharacteristicPhase (t.1.sub.map a))⁻¹
        simp only [CharacteristicPermutation.null, theta_constant_eq_phase_mul_char (period_matrix_is_symm _), ← mul_assoc (t.1.sub.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [period_matrix_add_smul] using k }
  have c₂ : Fintype.card (LayeredIndex (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have cS : Nat.card {t : ThetaPhasePermutation g M δ // t.IsBiTotal Φ k} ≤
      (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) := by
    refine card.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_))
    · exact (Nat.pow_le_pow_left (by have := hs.card_le; omega) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hs.card_le)
    · exact Nat.pow_le_pow_right (by positivity) hs.card_le
  have sized : X.Sized2 D :=
    { card := ⟨(card_sym2_le g).trans (by omega), by
        rw [show Fintype.card (ThetaCharacteristic g M) = _ from c₂]; omega, by simp; omega,
        by have := hs.card_le; omega, by rw [← Nat.card_eq_fintype_card]; omega⟩
      degree := by simp [X]
      base := fun t a => (null_hasBoundedFourierExpansion hM t.1.sub a).mono (by omega)
      fibre := fun _ _ => unit _
      form := fun t j => ((has_fourier_exp hM hs t.1 j).mono (by have := card_sym2_le g; omega)).congr
        fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift hFactNe2 (le_trans (by omega) hB) ht
        exact ⟨ImaginaryPartLowerBound.isSiegel_of_lowerBound (by positivity) k, fun s => ⟨fun a => (norm_null_le_of_imag_lower_bound hM s.1.sub k a).trans hTwelvePowLe,
          fun _ => norm_one.trans_le one, detVectorAndImage s.1 k⟩⟩ }
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    fun r hr => ?_, fun _ _ => rfl, rfl, ⟨ThetaPhasePermutation.refl2, ThetaPhasePermutation.refl_biTotal⟩, fun Ω hPos22 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.sub.rowSupportSize χ hχ (scaledShiftPoint 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_null_eq_norm_thetaChar hM _ (IsSiegelReduced3.siegelProof hξ) _).trans_le (IsSiegelReduced3.theta_norm_le_of_quarter_class hξ ha)⟩
  · obtain ⟨c, c0, hc⟩ := hr
    refine ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩
    obtain ⟨j, hj⟩ := hc _ hξ
    refine ⟨t.1.perm.symm j, ?_⟩
    change _ * Real.exp (-(_ * imaginaryTrace2 (periodMatrixOfCoords M ξ))) ≤ ‖t.1.value2 Φ n (periodMatrixOfCoords M ξ) (t.1.perm.symm j)‖
    rw [norm_value_eq hM, Equiv.apply_symm_apply, norm_mul, Complex.norm_natCast]
    have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hs.pos
    calc c ^ 4 * Real.exp (-(4 * r * imaginaryTrace2 (periodMatrixOfCoords M ξ)))
        = (c * Real.exp (-(r * imaginaryTrace2 (periodMatrixOfCoords M ξ)))) ^ 4 := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
      _ ≤ ‖Φ (periodMatrixOfCoords M ξ) j‖ ^ 4 := pow_le_pow_left₀ (by positivity) hj 4
      _ ≤ (n * ‖Φ (periodMatrixOfCoords M ξ) j‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) n1) 4
  · obtain ⟨ξ, rfl⟩ := exists_period_coords_of_is_symm hM hPos22.1
    exact ⟨ξ, hPos22, ThetaPhasePermutation.refl_sub_null _, funext fun j => by simp [X, ThetaPhasePermutation.value2, ThetaPhasePermutation.refl2]⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
