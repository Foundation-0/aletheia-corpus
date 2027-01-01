import Ising.Shared.Pressure.Curvature.Box
import Ising.Shared.Pressure.Curvature.Torus

/-!
# θ-curvature: the torus pressure has the free-box limit

The upstream statement defines the thermodynamic pressure as the limit of the torus pressures
`ψ_L = L⁻³ log Z_L` along even `L`; the library's `pressure` is the limit over free boxes. They
agree: reduction modulo `L` identifies the cube `[0, L)³` with the torus `(ℤ/L)³`, the torus
bonds are the cube bonds together with the wrap-around bonds (`L²` in each direction), and each
wrap-around bond changes the energy by at most `|K_d|` (`curvTheta_energy_toTorus`). Hence
`|log Z_L^{per} - log Z_L^{free}| ≤ Σ_d |K_d| (L³ - |bonds_d|)` (`curvTheta_log_torusZ_sub`),
and (`curvTheta_tendsto_torusF`, `curvTheta_tendsto_torusF_even`)

`f_L(θ) → f(θ) = ψ(K(θ)) - log 2 - Σ_d log cosh K_d(θ)` as `L → ∞` (along all `L`, hence along
the even `L`).
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- Reduction of `ℤ³` modulo `L`. -/
def curvTheta_toTorus (L : ℕ) : Site →+ (Fin 3 → ZMod L) where
  toFun x d := ((x d : ℤ) : ZMod L)
  map_zero' := by
    funext d
    simp
  map_add' x y := by
    funext d
    simp

/-- The coordinates of the reduction modulo `L`. -/
theorem curvTheta_toTorus_apply (L : ℕ) (x : Site) (d : Fin 3) :
    curvTheta_toTorus L x d = ((x d : ℤ) : ZMod L) := rfl

/-- Reduction modulo `L` maps unit vectors to the unit steps of the torus. -/
theorem curvTheta_toTorus_unitVec (L : ℕ) (d : Fin 3) :
    curvTheta_toTorus L (unitVec d) = curvTheta_tUnit L d := by
  funext c
  rw [curvTheta_toTorus_apply]
  by_cases h : c = d
  · subst h
    simp [unitVec, curvTheta_tUnit]
  · simp [unitVec, curvTheta_tUnit, h]

/-- Reduction modulo `L` is injective on the cube `[0, L)³`. -/
theorem curvTheta_toTorus_injOn (L : ℕ) : Set.InjOn (curvTheta_toTorus L) (box fun _ ↦ L) := by
  intro x hx y hy h
  rw [Finset.mem_coe, curvTheta_mem_box] at hx hy
  funext d
  have h1 := congrFun h d
  rw [curvTheta_toTorus_apply, curvTheta_toTorus_apply, ZMod.intCast_eq_intCast_iff] at h1
  unfold Int.ModEq at h1
  rwa [Int.emod_eq_of_lt (hx d).1 (hx d).2, Int.emod_eq_of_lt (hy d).1 (hy d).2] at h1

/-- Reduction modulo `L` maps the cube `[0, L)³` onto the torus. -/
theorem curvTheta_toTorus_image (L : ℕ) [NeZero L] :
    (box fun _ ↦ L).image (curvTheta_toTorus L) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn (curvTheta_toTorus_injOn L), card_box_eq_prod]
  simp [ZMod.card]

/-- Spins are preserved by the reduction modulo `L`. -/
theorem curvTheta_spin_toTorus (L : ℕ) {S : Finset Site} (hS : S ⊆ box fun _ ↦ L) {x : Site}
    (hx : x ∈ box fun _ ↦ L) :
    spin (S.image (curvTheta_toTorus L)) (curvTheta_toTorus L x) = spin S x := by
  have key : curvTheta_toTorus L x ∈ S.image (curvTheta_toTorus L) ↔ x ∈ S := by
    constructor
    · intro h
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 h
      rwa [← curvTheta_toTorus_injOn L (hS hy) hx hxy]
    · exact Finset.mem_image_of_mem _
  simp only [spin, key]

/-- Spin configurations of the torus correspond to those of the cube. -/
theorem curvTheta_sum_toTorus (L : ℕ) [NeZero L] (F : Finset (Fin 3 → ZMod L) → ℝ) :
    ∑ S' ∈ (Finset.univ : Finset (Fin 3 → ZMod L)).powerset, F S' =
      ∑ S ∈ (box fun _ ↦ L).powerset, F (S.image (curvTheta_toTorus L)) := by
  symm
  refine Finset.sum_bij' (fun S _ ↦ S.image (curvTheta_toTorus L))
    (fun S' _ ↦ (box fun _ ↦ L).filter (fun x ↦ curvTheta_toTorus L x ∈ S')) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact Finset.mem_powerset.2 (Finset.subset_univ _)
  · intro S' _
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · intro S hS
    have hS' := Finset.mem_powerset.1 hS
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 h
      rwa [← curvTheta_toTorus_injOn L (hS' hy) hx hxy]
    · intro hx
      exact ⟨hS' hx, Finset.mem_image_of_mem _ hx⟩
  · intro S' _
    ext v
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hv
      have hv' : v ∈ (box fun _ ↦ L).image (curvTheta_toTorus L) := by
        rw [curvTheta_toTorus_image]
        exact Finset.mem_univ v
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv'
      exact ⟨x, ⟨hx, hv⟩, rfl⟩
  · intro S _
    rfl

/-- A spin has absolute value `1`. -/
theorem curvTheta_abs_spin {β : Type*} [DecidableEq β] (S : Finset β) (x : β) :
    |spin S x| = 1 := by
  rcases spin_eq_one_or_neg_one S x with h | h <;> simp [h]

/-- **Wrap-around bonds.** The torus energy of the reduced configuration differs from the free
cube energy by at most `Σ_d |K_d| · #{x : x + e_d ∉ [0, L)³}`. -/
theorem curvTheta_energy_toTorus (L : ℕ) [NeZero L] (K : Fin 3 → ℝ) {S : Finset Site}
    (hS : S ⊆ box fun _ ↦ L) :
    |∑ d, K d * ∑ v : Fin 3 → ZMod L, spin (S.image (curvTheta_toTorus L)) v *
        spin (S.image (curvTheta_toTorus L)) (v + Pi.single d 1) -
      coerc_wEnergy (box fun _ ↦ L) K S| ≤
      ∑ d, |K d| *
        (((box fun _ ↦ L).filter (fun x ↦ ¬x + unitVec d ∈ box fun _ ↦ L)).card : ℝ) := by
  set B := box fun _ ↦ L with hB
  set ι := curvTheta_toTorus L
  set S' := S.image ι
  have ht : ∑ d, K d * ∑ v : Fin 3 → ZMod L, spin S' v * spin S' (v + Pi.single d 1) =
      ∑ d, ∑ x ∈ B, K d * (spin S' (ι x) * spin S' (ι (x + unitVec d))) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← curvTheta_toTorus_image L, Finset.sum_image (curvTheta_toTorus_injOn L),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_add, curvTheta_toTorus_unitVec]
    rfl
  have hb : coerc_wEnergy B K S =
      ∑ d, ∑ x ∈ B, if x + unitVec d ∈ B then K d * bondSpin (x, d) S else 0 := by
    unfold coerc_wEnergy bonds
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  rw [ht, hb, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ x ∈ B, |K d * (spin S' (ι x) * spin S' (ι (x + unitVec d))) -
      (if x + unitVec d ∈ B then K d * bondSpin (x, d) S else 0)| ≤
      if x + unitVec d ∈ B then 0 else |K d| := by
    intro x hx
    split_ifs with h
    · rw [curvTheta_spin_toTorus L hS hx, curvTheta_spin_toTorus L hS h, bondSpin]
      simp
    · rw [sub_zero, abs_mul, abs_mul, curvTheta_abs_spin, curvTheta_abs_spin, mul_one, mul_one]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Torus versus free cube.**
`|log Z_L^{per}(K) - log Z_{[0, L)³}(K)| ≤ Σ_d |K_d| · #{x : x + e_d ∉ [0, L)³}`. -/
theorem curvTheta_log_torusZ_sub (L : ℕ) [NeZero L] (K : Fin 3 → ℝ) :
    |Real.log (curvTheta_torusZ L K) - Real.log (partitionFn (box fun _ ↦ L) K 0)| ≤
      ∑ d, |K d| *
        (((box fun _ ↦ L).filter (fun x ↦ ¬x + unitVec d ∈ box fun _ ↦ L)).card : ℝ) := by
  set C := ∑ d, |K d| *
    (((box fun _ ↦ L).filter (fun x ↦ ¬x + unitVec d ∈ box fun _ ↦ L)).card : ℝ) with hC
  have hZt : curvTheta_torusZ L K = ∑ S ∈ (box fun _ ↦ L).powerset,
      Real.exp (∑ d, K d * ∑ v : Fin 3 → ZMod L, spin (S.image (curvTheta_toTorus L)) v *
        spin (S.image (curvTheta_toTorus L)) (v + Pi.single d 1)) := by
    rw [curvTheta_torusZ, curvTheta_sum_toTorus L]
  have hE := fun S (hS : S ∈ (box fun _ ↦ L).powerset) ↦
    abs_sub_le_iff.1 (curvTheta_energy_toTorus L K (Finset.mem_powerset.1 hS))
  have hZb := coerc_partitionFn_eq (box fun _ ↦ L) K
  have hpt : 0 < curvTheta_torusZ L K := by
    rw [hZt]
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset _⟩
  have hpb := partitionFn_pos (box fun _ ↦ L) K 0
  have h1 : curvTheta_torusZ L K ≤ Real.exp C * partitionFn (box fun _ ↦ L) K 0 := by
    rw [hZt, hZb, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(hE S hS).1])
  have h2 : partitionFn (box fun _ ↦ L) K 0 ≤ Real.exp C * curvTheta_torusZ L K := by
    rw [hZt, hZb, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(hE S hS).2])
  have l1 := Real.log_le_log hpt h1
  have l2 := Real.log_le_log hpb h2
  rw [Real.log_mul (Real.exp_pos _).ne' hpb.ne', Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' hpt.ne', Real.log_exp] at l2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **The torus pressure has the free-box limit:** `L⁻³ log Z_L^{per}(K) → ψ(K)`. -/
theorem curvTheta_tendsto_torus_pressure (K : Fin 3 → ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (curvTheta_torusZ (n + 1) K) / ((n + 1) ^ 3 : ℕ))
      atTop (𝓝 (pressure K 0)) := by
  set D : ℕ → Fin 3 → ℕ := fun n _ ↦ n + 1 with hD
  have hDt : Tendsto D atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b ↦ ⟨Finset.univ.sup b, fun n hn d ↦ ?_⟩
    have := Finset.le_sup (f := b) (Finset.mem_univ d)
    show b d ≤ n + 1
    omega
  have hN : ∀ n : ℕ, (((D n 0 * D n 1 * D n 2 : ℕ) : ℝ)) = (((n + 1) ^ 3 : ℕ) : ℝ) := by
    intro n
    simp only [hD]
    push_cast
    ring
  have h1 := (tendsto_pressure K 0).comp hDt
  -- the wrap-around correction
  have hcnt : ∀ (n : ℕ) (d : Fin 3),
      ((((box (D n)).filter (fun x ↦ ¬x + unitVec d ∈ box (D n))).card : ℝ)) /
          ((D n 0 * D n 1 * D n 2 : ℕ) : ℝ) =
        1 - (((bonds (box (D n))).filter (fun b ↦ b.2 = d)).card : ℝ) /
          ((D n 0 * D n 1 * D n 2 : ℕ) : ℝ) := by
    intro n d
    have hpos : (0 : ℝ) < ((D n 0 * D n 1 * D n 2 : ℕ) : ℝ) := by
      simp only [hD]
      positivity
    have hc := Finset.card_filter_add_card_filter_not (s := box (D n))
      (fun x ↦ x + unitVec d ∈ box (D n))
    rw [← coerc_card_dir, card_box] at hc
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne']
    exact_mod_cast (by omega : ((box (D n)).filter (fun x ↦ ¬x + unitVec d ∈ box (D n))).card +
      ((bonds (box (D n))).filter (fun b ↦ b.2 = d)).card = D n 0 * D n 1 * D n 2)
  have h2 : Tendsto (fun n : ℕ ↦ ∑ d, |K d| *
      ((((box (D n)).filter (fun x ↦ ¬x + unitVec d ∈ box (D n))).card : ℝ)) /
        ((D n 0 * D n 1 * D n 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun d _ ↦
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((coerc_tendsto_card_dir_div d).comp hDt)).const_mul
        |K d|
    simp only [sub_self, mul_zero, Finset.sum_const_zero] at h
    refine h.congr fun n ↦ ?_
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_div_assoc, hcnt n d]
    rfl
  have h3 : Tendsto (fun n : ℕ ↦ (Real.log (curvTheta_torusZ (n + 1) K) -
      Real.log (partitionFn (box (D n)) K 0)) / ((D n 0 * D n 1 * D n 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_) h2
    have hpos : (0 : ℝ) < ((D n 0 * D n 1 * D n 2 : ℕ) : ℝ) := by
      simp only [hD]
      positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (curvTheta_log_torusZ_sub (n + 1) K) hpos.le
  have h4 := h1.add h3
  rw [add_zero] at h4
  refine h4.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [← add_div, hN]
  ring_nf

/-- **The reduced torus pressures converge to the thermodynamic reduced pressure**:
`f_L(θ) → f(θ)` as `L → ∞`. -/
theorem curvTheta_tendsto_torusF (θ : Fin 3 → ℝ) :
    Tendsto (fun n : ℕ ↦ curvTheta_torusF (n + 1) θ) atTop (𝓝 (curvTheta_f θ)) := by
  unfold curvTheta_torusF curvTheta_f
  exact ((curvTheta_tendsto_torus_pressure _).sub_const _).sub_const _

/-- **Along the even tori**, `f_L(θ) → f(θ)` (`L = 2n + 4`): the thermodynamic reduced pressure
of the upstream statement, defined through even tori, is `curvTheta_f`. -/
theorem curvTheta_tendsto_torusF_even (θ : Fin 3 → ℝ) :
    Tendsto (fun n : ℕ ↦ curvTheta_torusF (2 * n + 4) θ) atTop (𝓝 (curvTheta_f θ)) :=
  (curvTheta_tendsto_torusF θ).comp
    (tendsto_atTop_mono (fun n ↦ by show n ≤ 2 * n + 3; omega) tendsto_id :
      Tendsto (fun n : ℕ ↦ 2 * n + 3) _ _)

end

end Ising3D
