/- Reading edition
Defines flags from an integer grading with torus elements and upper and lower unipotent
families acting on them. Derives commutation relations, Weyl element swaps of standard and
opposite flags, and an SL2 representation.
-/

module
public import P.PrimeCoordinates.S.SignedGradedUnipotentFamilies

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open SubmoduleModel Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def GradedFlag (M : FiniteRankModel.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.toSubmoduleModel.endomorphismAlgebraˣ (GradedFlag M) where
  smul g w i := (w i).mapEnd g.1
  one_smul w := funext fun i => Sub.mapEnd_one (w i)
  mul_smul g g' w := funext fun i => Sub.mapEnd_mul g.1 g'.1 (w i)

theorem GradedFlag.smul_apply3 (g : M.toSubmoduleModel.endomorphismAlgebraˣ) (w : GradedFlag M) (i : ℤ) : (g • w) i = (w i).mapEnd g.1 := rfl

theorem GradedFlag.smul_eq_self {g : M.toSubmoduleModel.endomorphismAlgebraˣ} {w : GradedFlag M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => Stab.endo_map_eq_of_unit (h i)

namespace IntegerGrading
variable (G : IntegerGrading M)

def w₀ : GradedFlag M := G.upperTail
def oppositeFlag : GradedFlag M := fun i => G.lowerTail (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toSubmoduleModel.endomorphismAlgebraˣ where
  val := G.subst_computed_inputs fun i => (t : K) ^ c i
  inv := G.subst_computed_inputs fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.diagonal_mul2, ← G.diagonal_one2]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]
  inv_val := by
    rw [← G.diagonal_mul2, ← G.diagonal_one2]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]

theorem tor_val (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.subst_computed_inputs fun i => (t : K) ^ c i := rfl

theorem tor_mul (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  ext1
  simp [tor_val, ← diagonal_mul2, mul_zpow, Pi.mul_def]

theorem tor_add_weights (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  ext1
  simp [tor_val, ← diagonal_mul2, zpow_add₀ t.ne_zero, Pi.mul_def]

theorem tor_smul_upper_flag (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ :=
  GradedFlag.smul_eq_self fun i => by
    show Stab (G.subst_computed_inputs _) (G.upperTail i)
    rw [G.upper_tail_eq_graded_span]
    exact G.diagonal_stab_graded_span _ _

theorem tor_smul_opposite_flag (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.oppositeFlag = G.oppositeFlag :=
  GradedFlag.smul_eq_self fun i => by
    show Stab (G.subst_computed_inputs _) (G.lowerTail (-i))
    rw [G.lower_tail_eq_graded_span]
    exact G.diagonal_stab_graded_span _ _

variable {G} {n : M.toSubmoduleModel.endomorphismAlgebraˣ}

theorem swap_flags_mul_proj (h₀ : n • G.w₀ = G.oppositeFlag) (h₁ : n • G.oppositeFlag = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.mul_proj_eq_of_block_support (σ := fun b => -b - 1) (fun a c hac => ?_) (fun x y h => by simp only at h; omega) b
  have e₀ : (G.leadingCoefficientSpace (Set.Ici c)).mapEnd n.1 ≤ G.leadingCoefficientSpace (Set.Iio (-c)) := by
    rw [← G.upper_tail_eq_graded_span, ← G.lower_tail_eq_graded_span]; exact (congrFun h₀ c).le
  have e₁ : (G.leadingCoefficientSpace (Set.Iio (c + 1))).mapEnd n.1 ≤ G.leadingCoefficientSpace (Set.Ici (-c - 1)) := by
    rw [← G.upper_tail_eq_graded_span, ← G.lower_tail_eq_graded_span, show c + 1 = -(-c - 1) by ring]; exact (congrFun h₁ (-c - 1)).le
  rcases lt_or_ge a (-c) with h | h
  · exact G.map_graded_span_le_iff.1 e₁ a (by simp only [Set.mem_Ici, not_le]; omega) c (by simp)
  · exact G.map_graded_span_le_iff.1 e₀ a (by simp only [Set.mem_Iio, not_lt]; omega) c (by simp)

theorem swap_flags_mul_tor (h₀ : n • G.w₀ = G.oppositeFlag) (h₁ : n • G.oppositeFlag = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.ext_mul_proj fun j => ?_)
  simp only [Units.val_mul, tor_val, mul_assoc, diagonal_mul_proj, mul_smul_comm, swap_flags_mul_proj h₀ h₁]
  rw [← mul_assoc, diagonal_mul_proj, smul_mul_assoc, show -(-j - 1) - 1 = j by ring]
end IntegerGrading

namespace GradedSL2Data
variable (S : GradedSL2Data M)

def upperUnit (α : K) : M.toSubmoduleModel.endomorphismAlgebraˣ := S.upper_signed_family.scaleParameter α
def lowerUnit (β : K) : M.toSubmoduleModel.endomorphismAlgebraˣ := S.lower_signed_family.scaleParameter β

theorem upper_unit_add (α β : K) : S.upperUnit (α + β) = S.upperUnit α * S.upperUnit β := S.upper_signed_family.scale_parameter_add α β
theorem lower_unit_add (α β : K) : S.lowerUnit (α + β) = S.lowerUnit α * S.lowerUnit β := S.lower_signed_family.scale_parameter_add α β

theorem upper_unit_mul_torus_param (α : K) (t : Kˣ) : S.upperUnit (α * t) = (S.toIntegerGrading.tor id t)⁻¹ * S.upperUnit α * S.toIntegerGrading.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.upper_signed_family.diagonal_mul_scaled_eval (fun i l => by simp [zpow_add₀ t.ne_zero]) α)

theorem lower_unit_mul_inv_torus_param (β : K) (t : Kˣ) : S.lowerUnit (β * (t : K)⁻¹) = (S.toIntegerGrading.tor id t)⁻¹ * S.lowerUnit β * S.toIntegerGrading.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.lower_signed_family.diagonal_mul_scaled_eval (fun i l => by simp [zpow_add₀ t.ne_zero, _root_.zpow_neg, inv_pow]) β)

theorem lower_unit_is_unitriangular (β : K) : S.toIntegerGrading.IsLowerUnitriangular (S.v β) := fun a b hab => by
  rcases hab.lt_or_eq with h | rfl
  · rw [S.v_block_zero_of_lt β a b h, S.trace_zero_on_real_span a b h.ne]
  · rw [S.lower_signed_family.diagonal2, S.idem]

theorem upper_unit_smul_opposite_flag (α : K) : S.upperUnit α • S.toIntegerGrading.oppositeFlag = S.toIntegerGrading.oppositeFlag :=
  GradedFlag.smul_eq_self fun i => by
    show (S.toIntegerGrading.lowerTail (-i)).mapEnd (S.u α) ≤ S.toIntegerGrading.lowerTail (-i)
    rw [S.toIntegerGrading.lower_tail_eq_graded_span, S.toIntegerGrading.map_graded_span_le_iff]
    exact fun a ha b hb => S.u_block_zero_of_gt α a b (by simp only [Set.mem_Iio, not_lt] at ha hb; omega)

theorem lower_unit_smul_upper_flag (β : K) : S.lowerUnit β • S.toIntegerGrading.w₀ = S.toIntegerGrading.w₀ :=
  GradedFlag.smul_eq_self fun i => by
    show (S.toIntegerGrading.upperTail i).mapEnd (S.v β) ≤ S.toIntegerGrading.upperTail i
    rw [S.toIntegerGrading.upper_tail_eq_graded_span, S.toIntegerGrading.map_graded_span_le_iff]
    exact fun a ha b hb => S.v_block_zero_of_lt β a b (by simp only [Set.mem_Ici, not_le] at ha hb; omega)

theorem upper_smul_eq_inv_lower_smul {s : K} (hs : s ≠ 0) : S.upperUnit s • S.toIntegerGrading.w₀ = S.lowerUnit s⁻¹ • S.toIntegerGrading.oppositeFlag := by
  have hu := S.upper_unit_mul_torus_param 1 (Units.mk0 s hs)
  have hWitness := S.lower_unit_mul_inv_torus_param 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu hWitness
  simp only [hu, hWitness, mul_smul, IntegerGrading.tor_smul_upper_flag, IntegerGrading.tor_smul_opposite_flag]
  rw [show S.upperUnit 1 • S.toIntegerGrading.w₀ = S.lowerUnit 1 • S.toIntegerGrading.oppositeFlag from funext S.join]

theorem lower_smul_eq_inv_upper_smul {s : K} (hs : s ≠ 0) : S.lowerUnit s • S.toIntegerGrading.oppositeFlag = S.upperUnit s⁻¹ • S.toIntegerGrading.w₀ := by
  rw [S.upper_smul_eq_inv_lower_smul (inv_ne_zero hs), inv_inv]

theorem upper_unit_smul_smul (α β : K) (w : GradedFlag M) : S.upperUnit α • S.upperUnit β • w = S.upperUnit (α + β) • w := by
  rw [← mul_smul, ← S.upper_unit_add]

theorem lower_unit_smul_smul (α β : K) (w : GradedFlag M) : S.lowerUnit α • S.lowerUnit β • w = S.lowerUnit (α + β) • w := by
  rw [← mul_smul, ← S.lower_unit_add]

theorem upper_unit_zero_smul (w : GradedFlag M) : S.upperUnit 0 • w = w := by
  rw [show S.upperUnit 0 = 1 from S.upper_signed_family.scale_parameter_zero, one_smul]

theorem lower_unit_zero_smul (w : GradedFlag M) : S.lowerUnit 0 • w = w := by
  rw [show S.lowerUnit 0 = 1 from S.lower_signed_family.scale_parameter_zero, one_smul]

theorem weyl_smul_eq (t : K) (w : GradedFlag M) : weylElement S.upperUnit S.lowerUnit t • w = S.upperUnit t • S.lowerUnit (-t⁻¹) • S.upperUnit t • w := by
  rw [weylElement, mul_smul, mul_smul]

theorem weyl_smul_upper_flag {t : K} (ht : t ≠ 0) : weylElement S.upperUnit S.lowerUnit t • S.toIntegerGrading.w₀ = S.toIntegerGrading.oppositeFlag := by
  rw [S.weyl_smul_eq, S.upper_smul_eq_inv_lower_smul ht, S.lower_unit_smul_smul, neg_add_cancel, S.lower_unit_zero_smul, S.upper_unit_smul_opposite_flag]

theorem weyl_smul_opposite_flag {t : K} (ht : t ≠ 0) : weylElement S.upperUnit S.lowerUnit t • S.toIntegerGrading.oppositeFlag = S.toIntegerGrading.w₀ := by
  rw [S.weyl_smul_eq, S.upper_unit_smul_opposite_flag, S.lower_smul_eq_inv_upper_smul (neg_ne_zero.2 (inv_ne_zero ht)), inv_neg, inv_inv,
    S.upper_unit_smul_smul, add_neg_cancel, S.upper_unit_zero_smul]

theorem weyl_smul_upper_orbit {t : K} (ht : t ≠ 0) (a : K) :
    weylElement S.upperUnit S.lowerUnit t • S.upperUnit a • S.toIntegerGrading.w₀ = S.lowerUnit (-a / t ^ 2) • S.toIntegerGrading.oppositeFlag := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [S.upper_unit_zero_smul, S.weyl_smul_upper_flag ht, neg_zero, zero_div, S.lower_unit_zero_smul]
  rw [S.weyl_smul_eq, S.upper_unit_smul_smul]
  rcases eq_or_ne (t + a) 0 with h | h
  · rw [h, S.upper_unit_zero_smul, S.lower_unit_smul_upper_flag, S.upper_smul_eq_inv_lower_smul ht, eq_neg_of_add_eq_zero_right h]
    field_simp
  have hc : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
  have hx : t + (-a / (t * (t + a)))⁻¹ = (-a / t ^ 2)⁻¹ := by field_simp; ring
  rw [S.upper_smul_eq_inv_lower_smul h, S.lower_unit_smul_smul, hc, S.lower_smul_eq_inv_upper_smul (by simp [*]), S.upper_unit_smul_smul, hx,
    S.upper_smul_eq_inv_lower_smul (by simp [*]), inv_inv]

theorem weyl_mul_inv_weyl_one (t : Kˣ) :
    weylElement S.upperUnit S.lowerUnit t * (weylElement S.upperUnit S.lowerUnit 1)⁻¹ = S.toIntegerGrading.tor (fun i => -2 * i - 1) t := by
  have hu := S.upper_unit_mul_torus_param 1 t
  have hWitness := S.lower_unit_mul_inv_torus_param (-1) t
  simp only [one_mul, neg_one_mul] at hu hWitness
  have hs := IntegerGrading.swap_flags_mul_tor (S.weyl_smul_upper_flag one_ne_zero) (S.weyl_smul_opposite_flag one_ne_zero) id t
  calc _ = (S.toIntegerGrading.tor id t)⁻¹ * (weylElement S.upperUnit S.lowerUnit 1 * S.toIntegerGrading.tor id t) * (weylElement S.upperUnit S.lowerUnit 1)⁻¹ := by
        simp only [weylElement, inv_one, hu, hWitness]
        group
    _ = _ := by
        rw [hs, ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← IntegerGrading.tor_add_weights]
        congr 1
        funext i
        simp only [id, Pi.add_apply]
        ring

theorem conj_upper_unit_is_unitriangular {n : M.toSubmoduleModel.endomorphismAlgebraˣ} (h₀ : n • S.toIntegerGrading.w₀ = S.toIntegerGrading.oppositeFlag) (h₁ : n • S.toIntegerGrading.oppositeFlag = S.toIntegerGrading.w₀)
    (a : K) : S.toIntegerGrading.IsLowerUnitriangular (n * S.upperUnit a * n⁻¹).1 := fun i j hij => by
  have hl : S.π i * n.1 = n.1 * S.π (-i - 1) := by rw [IntegerGrading.swap_flags_mul_proj h₀ h₁, show -(-i - 1) - 1 = i by ring]
  have hr := IntegerGrading.swap_flags_mul_proj (inv_smul_eq_iff.2 h₁.symm) (inv_smul_eq_iff.2 h₀.symm) j
  have e : S.π i * (n * S.upperUnit a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
    show S.π i * (n.1 * S.u a * (n⁻¹).1) * S.π j = _
    simp only [← mul_assoc, hl]
    simp only [mul_assoc, hr]
  rcases hij.lt_or_eq with h | rfl
  · rw [e, S.u_block_zero_of_gt a _ _ (by omega), mul_zero, zero_mul, S.trace_zero_on_real_span i j h.ne]
  · rw [e, S.upper_signed_family.diagonal2, ← hl, mul_assoc, Units.mul_inv, mul_one, S.idem]

theorem weyl_mul_upper_unit {t : K} (ht : t ≠ 0) (a : K) :
    weylElement S.upperUnit S.lowerUnit t * S.upperUnit a = S.lowerUnit (-a / t ^ 2) * weylElement S.upperUnit S.lowerUnit t := by
  have h₀ := S.weyl_smul_upper_flag ht
  have fix : ((S.lowerUnit (-a / t ^ 2))⁻¹ * (weylElement S.upperUnit S.lowerUnit t * S.upperUnit a * (weylElement S.upperUnit S.lowerUnit t)⁻¹)) • S.toIntegerGrading.oppositeFlag =
      S.toIntegerGrading.oppositeFlag := by
    simp only [mul_smul]
    rw [inv_smul_eq_iff.2 h₀.symm, S.weyl_smul_upper_orbit ht, inv_smul_smul]
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one]
  refine Units.ext <| IntegerGrading.IsLowerUnitriangular.eq_one_of_stabilizes_grading ((S.lower_unit_is_unitriangular (-(-a / t ^ 2))).mul (S.conj_upper_unit_is_unitriangular h₀ (S.weyl_smul_opposite_flag ht) a))
    fun k => ?_
  have e := congrFun fix (-k)
  change (S.toIntegerGrading.lowerTail (-(-k))).mapEnd _ = S.toIntegerGrading.lowerTail (-(-k)) at e
  rw [neg_neg] at e
  exact e.le

theorem weyl_mul_lower_unit {t : K} (ht : t ≠ 0) (b : K) :
    weylElement S.upperUnit S.lowerUnit t * S.lowerUnit b = S.upperUnit (-(t ^ 2 * b)) * weylElement S.upperUnit S.lowerUnit t := by
  have hn : weylElement S.upperUnit S.lowerUnit (-t) = (weylElement S.upperUnit S.lowerUnit t)⁻¹ := by
    simp only [weylElement, upperUnit, lowerUnit, inv_neg, neg_neg, S.upper_signed_family.scale_parameter_neg, S.lower_signed_family.scale_parameter_neg]
    group
  have h := S.weyl_mul_upper_unit (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [hn, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq] at h
  exact h.symm

theorem exists_measurable_rep : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ, (∀ α, ρ (lowerUnipotent α) = S.upperUnit α) ∧
    (∀ β, ρ (upperUnipotent β) = S.lowerUnit β) ∧ ∀ t : Kˣ, ρ (diagonalTorus t) = S.toIntegerGrading.tor (fun i => -2 * i - 1) t := by
  have e := fun x (hx : x ≠ 0) => S.weyl_mul_inv_weyl_one (Units.mk0 x hx)
  simp only [Units.val_mk0] at e
  obtain ⟨ρ, hl, hu⟩ := exists_hom_of_unipotent_relations S.upperUnit S.lowerUnit S.upper_unit_add S.lower_unit_add (fun t ht a => S.weyl_mul_upper_unit ht a)
    (fun t ht b => S.weyl_mul_lower_unit ht b) fun s hs t ht => by
      rw [e s hs, e t ht, e (s * t) (mul_ne_zero hs ht), ← IntegerGrading.tor_mul]
      congr 1; ext; simp
  refine ⟨ρ, hl, hu, fun t => ?_⟩
  rw [← S.weyl_mul_inv_weyl_one t, ← _root_.AuxiliaryTheory.PrimeCoordinates.weyl_mul_inv_weyl_one t, map_mul, map_inv]
  simp only [weylElement, map_mul, hl, hu]
end GradedSL2Data
end AuxiliaryTheory.PrimeCoordinates
