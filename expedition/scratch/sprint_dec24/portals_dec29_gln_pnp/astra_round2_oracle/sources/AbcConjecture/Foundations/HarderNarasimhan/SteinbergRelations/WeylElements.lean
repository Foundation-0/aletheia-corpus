module

public import AbcConjecture.Foundations.HarderNarasimhan.SteinbergRelations.RootGroup

@[expose] public section

noncomputable section
namespace AbcFoundations.JetTheory
open PP Matrix
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def Flag (M : FiniteLengthSystem.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.toPP.defEndˣ (Flag M) where
  smul g w i := (w i).mapEnd g.1
  one_smul w := funext fun i => Sub.mapEnd_one (w i)
  mul_smul g g' w := funext fun i => Sub.mapEnd_mul g.1 g'.1 (w i)

theorem Flag.smul_apply (g : M.toPP.defEndˣ) (w : Flag M) (i : ℤ) : (g • w) i = (w i).mapEnd g.1 := rfl

theorem Flag.smul_eq {g : M.toPP.defEndˣ} {w : Flag M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => (h i).unit_eq

namespace IntGrading
variable (G : IntGrading M)

def w₀ : Flag M := G.ge
def wInf : Flag M := fun i => G.lt (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toPP.defEndˣ where
  val := G.fn fun i => (t : K) ^ c i
  inv := G.fn fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.fn_mul, ← G.fn_one]
    congr 1
    funext i
    simp [zpow_ne_zero]
  inv_val := by
    rw [← G.fn_mul, ← G.fn_one]
    congr 1
    funext i
    simp [zpow_ne_zero]

theorem tor_val (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.fn fun i => (t : K) ^ c i := rfl

theorem tor_mul (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  refine Units.ext ?_
  rw [Units.val_mul, tor_val, tor_val, tor_val, ← G.fn_mul]
  congr 1
  funext i
  simp [mul_zpow]

theorem tor_add (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  refine Units.ext ?_
  rw [Units.val_mul, tor_val, tor_val, tor_val, ← G.fn_mul]
  congr 1
  funext i
  simp [zpow_add₀]

theorem tor_smul_w₀ (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ := Flag.smul_eq fun _ => G.stab_fn_cell _ _

theorem tor_smul_wInf (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.wInf = G.wInf := Flag.smul_eq fun _ => G.stab_fn_cell _ _

variable {G} {n : M.toPP.defEndˣ}

theorem swap_mul_π (h₀ : n • G.w₀ = G.wInf) (h₁ : n • G.wInf = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.mul_π_of_blocks (σ := fun b => -b - 1) (fun a b hab => ?_) (fun a b e => by simpa using e) b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine (G.mapEnd_cell_le_iff (s := Set.Iio (-(-b - 1))) (t := Set.Ici (-b - 1))).1
      (congrFun h₁ (-b - 1)).le a (not_le.2 hlt) b ?_
    simp
  · refine (G.mapEnd_cell_le_iff (s := Set.Ici b) (t := Set.Iio (-b))).1 (congrFun h₀ b).le a ?_ b Set.self_mem_Ici
    simp only [Set.mem_Iio]
    omega

theorem swap_mul_tor (h₀ : n • G.w₀ = G.wInf) (h₁ : n • G.wInf = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.ext_right fun b => ?_)
  simp only [Units.val_mul, tor_val, mul_assoc, G.fn_mul_π, mul_smul_comm, swap_mul_π h₀ h₁]
  rw [← mul_assoc, G.fn_mul_π, smul_mul_assoc]
  simp
end IntGrading

namespace PreSL2Structure
variable (S : PreSL2Structure M)

def uu (α : K) : M.toPP.defEndˣ := S.rootGroup_one.unit α
def vv (β : K) : M.toPP.defEndˣ := S.rootGroup_neg_one.unit β

theorem rootElement_add (α β : K) : S.uu (α + β) = S.uu α * S.uu β := S.rootGroup_one.unit_add α β
theorem oppositeRootElement_add (α β : K) : S.vv (α + β) = S.vv α * S.vv β := S.rootGroup_neg_one.unit_add α β

theorem rootElement_mul_eq_conj (α : K) (t : Kˣ) : S.uu (α * t) = (S.toIntGrading.tor id t)⁻¹ * S.uu α * S.toIntGrading.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.rootGroup_one.fn_mul_u (fun i l => by simp [zpow_add₀]) α)

theorem oppositeRootElement_mul_inv_eq_conj (β : K) (t : Kˣ) : S.vv (β * (t : K)⁻¹) = (S.toIntGrading.tor id t)⁻¹ * S.vv β * S.toIntGrading.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.rootGroup_neg_one.fn_mul_u (fun i l => by simp [zpow_add₀]) β)

theorem uni_v (β : K) : S.toIntGrading.Uni (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [S.rootGroup_neg_one.diag, S.idem]
  · rw [S.v_low β a b hlt, S.orth a b hlt.ne]

theorem u_smul_flagInfty (α : K) : S.uu α • S.toIntGrading.wInf = S.toIntGrading.wInf :=
  Flag.smul_eq fun _ => S.toIntGrading.mapEnd_lt_le_lt_iff.2 fun a ha b hb => S.u_up α a b (hb.trans_le ha)

theorem v_smul_flagZero (β : K) : S.vv β • S.toIntGrading.w₀ = S.toIntGrading.w₀ := Flag.smul_eq (S.uni_v β).stab

theorem u_smul_flagZero {s : K} (hs : s ≠ 0) : S.uu s • S.toIntGrading.w₀ = S.vv s⁻¹ • S.toIntGrading.wInf := by
  have join : S.uu 1 • S.toIntGrading.w₀ = S.vv 1 • S.toIntGrading.wInf := funext S.join
  have hu := S.rootElement_mul_eq_conj 1 (Units.mk0 s hs)
  have hv := S.oppositeRootElement_mul_inv_eq_conj 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu hv
  rw [hu, hv, mul_smul, mul_smul, mul_smul, mul_smul, IntGrading.tor_smul_w₀, IntGrading.tor_smul_wInf, join]

theorem v_smul_flagInfty {s : K} (hs : s ≠ 0) : S.vv s • S.toIntGrading.wInf = S.uu s⁻¹ • S.toIntGrading.w₀ := by
  rw [S.u_smul_flagZero (inv_ne_zero hs), inv_inv]

theorem u_smul_u_smul_flag (α β : K) (w : Flag M) : S.uu α • S.uu β • w = S.uu (α + β) • w := by rw [rootElement_add, mul_smul]

theorem v_smul_v_smul_flag (α β : K) (w : Flag M) : S.vv α • S.vv β • w = S.vv (α + β) • w := by rw [oppositeRootElement_add, mul_smul]

theorem u_zero_smul_flag (w : Flag M) : S.uu 0 • w = w := by rw [uu, S.rootGroup_one.unit_zero, one_smul]

theorem v_zero_smul_flag (w : Flag M) : S.vv 0 • w = w := by rw [vv, S.rootGroup_neg_one.unit_zero, one_smul]

theorem weyl_smul (t : K) (w : Flag M) : weyl S.uu S.vv t • w = S.uu t • S.vv (-t⁻¹) • S.uu t • w := by
  rw [weyl, mul_smul, mul_smul]

theorem weyl_smul_w₀ {t : K} (ht : t ≠ 0) : weyl S.uu S.vv t • S.toIntGrading.w₀ = S.toIntGrading.wInf := by
  rw [weyl_smul, S.u_smul_flagZero ht, v_smul_v_smul_flag, neg_add_cancel, v_zero_smul_flag, u_smul_flagInfty]

theorem weyl_smul_wInf {t : K} (ht : t ≠ 0) : weyl S.uu S.vv t • S.toIntGrading.wInf = S.toIntGrading.w₀ := by
  rw [weyl_smul, u_smul_flagInfty, S.v_smul_flagInfty (neg_ne_zero.2 (inv_ne_zero ht)), u_smul_u_smul_flag, inv_neg, inv_inv,
    add_neg_cancel, u_zero_smul_flag]

theorem weyl_smul_rootElement_smul {t : K} (ht : t ≠ 0) (a : K) :
    weyl S.uu S.vv t • S.uu a • S.toIntGrading.w₀ = S.vv (-a / t ^ 2) • S.toIntGrading.wInf := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [u_zero_smul_flag, S.weyl_smul_w₀ ht, neg_zero, zero_div, v_zero_smul_flag]
  rw [weyl_smul, u_smul_u_smul_flag]
  rcases eq_or_ne (t + a) 0 with h₀ | h₀
  · rw [h₀, u_zero_smul_flag, v_smul_flagZero, S.u_smul_flagZero ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
    rw [S.u_smul_flagZero h₀, v_smul_v_smul_flag, e, S.v_smul_flagInfty (by simp [*]), u_smul_u_smul_flag, S.v_smul_flagInfty (by simp [*])]
    congr 2
    field_simp
    ring

theorem weyl_mul_inv (t : Kˣ) :
    weyl S.uu S.vv t * (weyl S.uu S.vv 1)⁻¹ = S.toIntGrading.tor (fun i => -2 * i - 1) t := by
  have conj : weyl S.uu S.vv t = (S.toIntGrading.tor id t)⁻¹ * weyl S.uu S.vv 1 * S.toIntGrading.tor id t := by
    have hu := S.rootElement_mul_eq_conj 1 t
    have hv := S.oppositeRootElement_mul_inv_eq_conj (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at hv
    rw [weyl, weyl, hu, hv, inv_one]
    group
  rw [conj, mul_assoc _ (weyl _ _ _), IntGrading.swap_mul_tor (S.weyl_smul_w₀ one_ne_zero) (S.weyl_smul_wInf one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← IntGrading.tor_add]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring

theorem uni_conj {n : M.toPP.defEndˣ} (h₀ : n • S.toIntGrading.w₀ = S.toIntGrading.wInf) (h₁ : n • S.toIntGrading.wInf = S.toIntGrading.w₀)
    (a : K) : S.toIntGrading.Uni (n * S.uu a * n⁻¹).1 := by
  have conj : ∀ i, S.π i = n.1 * S.π (-i - 1) * (n⁻¹).1 := fun i => by
    rw [IntGrading.swap_mul_π h₀ h₁, Units.mul_inv_cancel_right]
    simp
  intro i j hij
  have blk : S.π (-i - 1) * S.u a * S.π (-j - 1) = S.π (-i - 1) * S.π (-j - 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [S.rootGroup_one.diag, S.idem]
    · rw [S.u_up a _ _ (by omega), S.orth _ _ (by omega)]
  calc S.π i * (n * S.uu a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = S.π i * S.π j := by
        rw [blk, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem weyl_mul_rootElement {t : K} (ht : t ≠ 0) (a : K) :
    weyl S.uu S.vv t * S.uu a = S.vv (-a / t ^ 2) * weyl S.uu S.vv t := by
  set n := weyl S.uu S.vv t
  have h₀ : n • S.toIntGrading.w₀ = S.toIntGrading.wInf := S.weyl_smul_w₀ ht
  have fix : ((S.vv (-a / t ^ 2))⁻¹ * (n * S.uu a * n⁻¹)) • S.toIntGrading.wInf = S.toIntGrading.wInf := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, S.weyl_smul_rootElement_smul ht, inv_smul_smul]
  have one : (S.vv (-a / t ^ 2))⁻¹ * (n * S.uu a * n⁻¹) = 1 := by
    refine Units.ext (IntGrading.Uni.eq_one ((S.uni_v _).mul (S.uni_conj h₀ (S.weyl_smul_wInf ht) a)) fun i => ?_)
    simpa only [Stab, Flag.smul_apply, IntGrading.wInf, neg_neg] using (congrFun fix (-i)).le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]

theorem weyl_mul_oppositeRootElement {t : K} (ht : t ≠ 0) (b : K) :
    weyl S.uu S.vv t * S.vv b = S.uu (-(t ^ 2 * b)) * weyl S.uu S.vv t := by
  have inv : weyl S.uu S.vv (-t) = (weyl S.uu S.vv t)⁻¹ := by
    simp only [weyl, uu, vv, inv_neg, RootGroup.unit_neg]
    group
  have h := S.weyl_mul_rootElement (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [inv, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]

theorem exists_rep : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toPP.defEndˣ, (∀ α, ρ (lowerM α) = S.uu α) ∧
    (∀ β, ρ (upperM β) = S.vv β) ∧ ∀ t : Kˣ, ρ (diagonalSL2 t) = S.toIntGrading.tor (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, hv⟩ := steinberg S.uu S.vv S.rootElement_add S.oppositeRootElement_add (fun _ => S.weyl_mul_rootElement) (fun _ => S.weyl_mul_oppositeRootElement)
    fun s hs t ht => by
      have h := S.toIntGrading.tor_mul (fun i => -2 * i - 1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← S.weyl_mul_inv, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, hv, fun t => ?_⟩
  rw [← S.weyl_mul_inv, ← JetTheory.weyl_mul_inv]
  simp only [weyl, map_mul, map_inv, hu, hv]
end PreSL2Structure
end AbcFoundations.JetTheory
