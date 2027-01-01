import Ising.Shared.Pressure.ZeroField.Definitions
import Ising.Shared.Criticality.InfraredBounds.Torus
import Ising.Shared.Pressure.Convergence.PressureBetaDeriv

/-!
# Zero-field reductions, stage Z2: torus basics

* `zeroField_torus_log_hasDerivAt`: `d/dK log Z_L = Σ_e ⟨σσ⟩_e` on the torus `(ℤ/L)³`.
* `zeroField_torus_gibbs_perm`, `zeroField_torus_pair_eq`: the torus Gibbs state is invariant
  under coordinate permutations, and all bonds have the same correlation.
* `zeroField_torus_hasDerivAt`: `p_L'(K) = 3 ⟨σ₀ σ_{e₁}⟩_L` on the torus of side `L ≥ 3`
  (LOOP-THERMAL-BRIDGE (3), torus form).
* `zeroField_torus_log_sub_le`: `|log Z_L^{per} - log Z_L^{free}| ≤ 3 |K| L²` (the free cube
  `[0, L)³` is the torus without its `3L²` wrap-around bonds; `zeroField_torus_card_edges`,
  `zeroField_torus_card_latticeEdges`, `zeroField_torus_sum_image_of_injOn`).
* `zeroField_torus_pressure_tendsto`: along even tori the torus pressure is `ψ(K)`.
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-- The torus partition function is positive. -/
theorem zeroField_torusZ_pos (L : ℕ) [NeZero L] (K : ℝ) : 0 < zeroField_torusZ L K :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset _⟩

/-! ### The thermal derivative on the torus -/

/-- The derivative of `log Z_L` on the torus is the sum of the bond correlations. -/
theorem zeroField_torus_log_hasDerivAt (L : ℕ) [NeZero L] (K : ℝ) :
    HasDerivAt (fun K ↦ Real.log (zeroField_torusZ L K))
      (∑ e ∈ infraEdges L, infraGibbs L K (fun S ↦ pairSpin S e)) K := by
  set H : Finset (InfraSite L) → ℝ := fun S ↦ ∑ e ∈ infraEdges L, pairSpin S e with hH
  have hB : ∀ (K' : ℝ) (S : Finset (InfraSite L)),
      Real.exp (∑ e ∈ infraEdges L, K' * pairSpin S e) = Real.exp (K' * H S) := fun K' S ↦ by
    rw [hH, Finset.mul_sum]
  have hE : ∀ S, HasDerivAt (fun K' ↦ Real.exp (K' * H S)) (H S * Real.exp (K * H S)) K := by
    intro S
    simpa [mul_comm] using ((hasDerivAt_id K).mul_const (H S)).exp
  have hZ : HasDerivAt (fun K' ↦ zeroField_torusZ L K')
      (∑ S ∈ (Finset.univ : Finset (InfraSite L)).powerset, H S * Real.exp (K * H S)) K := by
    simp only [zeroField_torusZ, hB]
    exact HasDerivAt.fun_sum fun S _ ↦ hE S
  convert hZ.log (zeroField_torusZ_pos L K).ne' using 1
  simp only [infraGibbs, graphGibbs, zeroField_torusZ, ← Finset.sum_div, hB]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rfl

/-- Permuting the coordinates of a torus site. -/
def zeroField_torus_perm (L : ℕ) (σ : Equiv.Perm (Fin 3)) (y : InfraSite L) : InfraSite L :=
  fun j ↦ y (σ j)

/-- Permuting the coordinates is injective. -/
theorem zeroField_torus_perm_injective (L : ℕ) (σ : Equiv.Perm (Fin 3)) :
    Function.Injective (zeroField_torus_perm L σ) := fun y z h ↦
  funext fun j ↦ by simpa [zeroField_torus_perm] using congrFun h (σ.symm j)

/-- Permuting the coordinates of a translate by a unit vector. -/
theorem zeroField_torus_perm_add_unit (L : ℕ) (σ : Equiv.Perm (Fin 3)) (y : InfraSite L)
    (d : Fin 3) :
    zeroField_torus_perm L σ (y + infraUnit L d) =
      zeroField_torus_perm L σ y + infraUnit L (σ.symm d) := by
  funext j
  simp only [zeroField_torus_perm, Pi.add_apply, infraUnit, Pi.single_apply,
    Equiv.eq_symm_apply]

/-- Permuting the coordinates maps the bonds of the torus onto themselves. -/
theorem zeroField_torus_perm_edges (L : ℕ) [NeZero L] (σ : Equiv.Perm (Fin 3)) :
    (infraEdges L).image (Sym2.map (zeroField_torus_perm L σ)) = infraEdges L := by
  ext e
  constructor
  · intro he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he'
    rw [Sym2.map_mk, zeroField_torus_perm_add_unit]
    exact infraEdges_mk_add_mem L _ _
  · intro he
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
    refine Finset.mem_image.2 ⟨s(zeroField_torus_perm L σ.symm p.1,
      zeroField_torus_perm L σ.symm p.1 + infraUnit L (σ p.2)),
      infraEdges_mk_add_mem L _ _, ?_⟩
    rw [Sym2.map_mk, zeroField_torus_perm_add_unit, Equiv.symm_apply_apply]
    have h : zeroField_torus_perm L σ (zeroField_torus_perm L σ.symm p.1) = p.1 := by
      funext j
      simp [zeroField_torus_perm]
    rw [h]

/-- **Coordinate-permutation invariance of the torus Gibbs state**, for an arbitrary
observable. -/
theorem zeroField_torus_gibbs_perm (L : ℕ) [NeZero L] (K : ℝ) (σ : Equiv.Perm (Fin 3))
    (B : Finset (InfraSite L) → ℝ) :
    infraGibbs L K (fun S ↦ B (S.image (zeroField_torus_perm L σ))) = infraGibbs L K B := by
  have h := bubbleSymm_graphGibbs_image_obs (zeroField_torus_perm L σ)
    (zeroField_torus_perm_injective L σ) (Finset.univ : Finset (InfraSite L)) (infraEdges L) K B
  rw [zeroField_torus_perm_edges, Finset.image_univ_of_surjective
    ((Finite.injective_iff_surjective).1 (zeroField_torus_perm_injective L σ))] at h
  exact h.symm

/-- All bonds of the torus have the same correlation (translations and coordinate
permutations). -/
theorem zeroField_torus_pair_eq (L : ℕ) [NeZero L] (K : ℝ) (x : InfraSite L) (i : Fin 3) :
    infraGibbs L K (fun S ↦ pairSpin S s(x, x + infraUnit L i)) =
      infraGibbs L K (fun S ↦ pairSpin S s(0, infraUnit L 0)) := by
  have h1 : infraGibbs L K (fun S ↦ pairSpin S s(x, x + infraUnit L i)) =
      infraGibbs L K (fun S ↦ spin S 0 * spin S (infraUnit L i)) := by
    have h := infraGibbs_translate L K x 0 (infraUnit L i)
    rw [zero_add, add_comm (infraUnit L i) x] at h
    exact h
  have h2 : infraGibbs L K (fun S ↦ spin S 0 * spin S (infraUnit L i)) =
      infraGibbs L K (fun S ↦ spin S 0 * spin S (infraUnit L 0)) := by
    rw [← zeroField_torus_gibbs_perm L K (Equiv.swap 0 i)
      (fun S ↦ spin S 0 * spin S (infraUnit L 0))]
    congr 1
    funext S
    have e0 : zeroField_torus_perm L (Equiv.swap 0 i) 0 = 0 := rfl
    have e1 : zeroField_torus_perm L (Equiv.swap 0 i) (infraUnit L i) = infraUnit L 0 := by
      funext j
      simp [zeroField_torus_perm, infraUnit, Pi.single_apply, Equiv.swap_apply_eq_iff]
    have hinj := zeroField_torus_perm_injective L (Equiv.swap 0 i)
    rw [← bubbleSymm_spin_image hinj S 0, ← bubbleSymm_spin_image hinj S (infraUnit L i), e0, e1]
  rw [h1, h2]
  rfl

/-- The torus `(ℤ/L)³` has `L³` sites. -/
theorem zeroField_torus_card (L : ℕ) [NeZero L] : Fintype.card (InfraSite L) = L ^ 3 := by
  simp [ZMod.card]

/-- **(LOOP-THERMAL-BRIDGE (3), torus)** `p_L'(K) = 3 c_L(K)`, `c_L = ⟨σ₀ σ_{e₁}⟩_L`,
`L ≥ 3`. -/
theorem zeroField_torus_hasDerivAt (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K : ℝ) :
    HasDerivAt (fun K ↦ Real.log (zeroField_torusZ L K) / ((L : ℝ) ^ 3))
      (3 * infraGibbs L K (fun S ↦ pairSpin S s(0, infraUnit L 0))) K := by
  have h := (zeroField_torus_log_hasDerivAt L K).div_const ((L : ℝ) ^ 3)
  convert h using 1
  rw [infraEdges_sum L hL]
  simp only [zeroField_torus_pair_eq, Finset.sum_const, Finset.card_univ, zeroField_torus_card,
    Fintype.card_fin, nsmul_eq_mul]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast
  field_simp

/-! ### The torus pressure -/

/-- A pair spin is `±1` in absolute value. -/
theorem zeroField_torus_abs_pairSpin {V : Type*} [DecidableEq V] (S : Finset V) (e : Sym2 V) :
    |pairSpin S e| = 1 := by
  induction e using Sym2.ind with
  | h x y =>
    show |spin S x * spin S y| = 1
    rw [abs_mul, abs_spin, abs_spin, mul_one]

/-- **Relabelling a partition sum** along a map injective on the vertex set; the induced map on
the bonds is injective on the bond set. -/
theorem zeroField_torus_sum_image_of_injOn {V W : Type*} [DecidableEq V] [DecidableEq W]
    (φ : V → W) (Vs : Finset V) (hφ : Set.InjOn φ Vs) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (β : ℝ) :
    Set.InjOn (Sym2.map φ) (E : Set (Sym2 V)) ∧
      ∑ T ∈ (Vs.image φ).powerset, Real.exp (∑ e ∈ E.image (Sym2.map φ), β * pairSpin T e) =
        ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, β * pairSpin S e) := by
  have hspin : ∀ S ⊆ Vs, ∀ x ∈ Vs, spin (S.image φ) (φ x) = spin S x :=
    fun S hS x hx ↦ infra_spin_image_of_injOn hφ hS hx
  have hp : ∀ S ⊆ Vs, ∀ e ∈ E, pairSpin (S.image φ) (Sym2.map φ e) = pairSpin S e := by
    intro S hS e he
    have hv := hE e he
    induction e using Sym2.ind with
    | h x y =>
      simp only [pairSpin, Sym2.map_mk, Sym2.lift_mk]
      rw [hspin S hS x (hv x (Sym2.mem_mk_left x y)), hspin S hS y (hv y (Sym2.mem_mk_right x y))]
  have hinjE : Set.InjOn (Sym2.map φ) (E : Set (Sym2 V)) := by
    intro e he e' he' h
    have hv := hE e he
    have hv' := hE e' he'
    induction e using Sym2.ind with
    | h x y =>
      induction e' using Sym2.ind with
      | h x' y' =>
        have hx := hv x (Sym2.mem_mk_left x y)
        have hy := hv y (Sym2.mem_mk_right x y)
        have hx' := hv' x' (Sym2.mem_mk_left x' y')
        have hy' := hv' y' (Sym2.mem_mk_right x' y')
        simp only [Sym2.map_mk] at h
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hφ hx hx' h1, hφ hy hy' h2]
        · rw [hφ hx hy' h1, hφ hy hx' h2, Sym2.eq_swap]
  have hinjS : Set.InjOn (Finset.image φ) (Vs.powerset : Set (Finset V)) := by
    intro A hA B hB h
    rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
    ext x
    constructor
    · intro hx
      have : φ x ∈ B.image φ := h ▸ Finset.mem_image_of_mem φ hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
      rwa [← hφ (hB hy) (hA hx) hxy]
    · intro hx
      have : φ x ∈ A.image φ := h ▸ Finset.mem_image_of_mem φ hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
      rwa [← hφ (hA hy) (hB hx) hxy]
  refine ⟨hinjE, ?_⟩
  rw [Finset.powerset_image, Finset.sum_image hinjS]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.sum_image hinjE]
  congr 1
  exact Finset.sum_congr rfl fun e he ↦ by rw [hp S (Finset.mem_powerset.1 hS) e he]

/-- Reduction modulo `L` is injective on the free cube `[0, L)³`. -/
theorem zeroField_torus_embed_injOn (L : ℕ) :
    Set.InjOn (infraEmbed L) ((box fun _ ↦ L : Finset Site) : Set Site) := by
  intro x hx y hy h
  simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Ico] at hx hy
  funext i
  have h1 : ((x i : ℤ) : ZMod L) = ((y i : ℤ) : ZMod L) := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have hxi := hx i
  have hyi := hy i
  have h2 : |y i - x i| < (L : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have h3 := Int.eq_zero_of_abs_lt_dvd h1 h2
  omega

/-- Reduction modulo `L` maps the free cube `[0, L)³` onto the torus. -/
theorem zeroField_torus_embed_image (L : ℕ) [NeZero L] :
    (box fun _ ↦ L).image (infraEmbed L) = (Finset.univ : Finset (InfraSite L)) := by
  refine Finset.eq_univ_iff_forall.2 fun z ↦ Finset.mem_image.2
    ⟨fun i ↦ ((z i).val : ℤ), ?_, ?_⟩
  · simp only [box, Fintype.mem_piFinset, Finset.mem_Ico]
    exact fun i ↦ ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (z i)⟩
  · funext i
    simp [infraEmbed]

/-- The bonds of the free cube reduce to bonds of the torus. -/
theorem zeroField_torus_embed_edges_subset (L : ℕ) [NeZero L] :
    (latticeEdges (box fun _ ↦ L)).image (Sym2.map (infraEmbed L)) ⊆ infraEdges L := by
  intro e he
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he'
  rw [Sym2.map_mk, infraEmbed_add, infraEmbed_unitVec]
  exact infraEdges_mk_add_mem L _ _

/-- The torus has `3L³` bonds, `L ≥ 3`. -/
theorem zeroField_torus_card_edges (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (infraEdges L).card = 3 * L ^ 3 := by
  rw [infraEdges, Finset.card_image_of_injective _ (infra_bond_injective L hL), Finset.card_univ,
    Fintype.card_prod, zeroField_torus_card, Fintype.card_fin, mul_comm]

/-- The free cube `[0, L)³` has `3L²(L - 1)` bonds. -/
theorem zeroField_torus_card_latticeEdges (L : ℕ) :
    (latticeEdges (box fun _ ↦ L)).card + 3 * L ^ 2 = 3 * L ^ 3 := by
  rw [latticeEdges, Finset.card_image_of_injective _ bond_sym2_injective, card_bonds_box,
    Fin.sum_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    simp
    ring

/-- **Torus against free cube**: the logarithms of the partition functions of the torus
`(ℤ/L)³` and of the free cube `[0, L)³` differ by at most `3 |K| L²` (the `3L²` wrap-around
bonds). -/
theorem zeroField_torus_log_sub_le (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K : ℝ) :
    |Real.log (zeroField_torusZ L K) - Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) 0)| ≤
      |K| * (3 * (L : ℝ) ^ 2) := by
  set Λ : Finset Site := box fun _ ↦ L with hΛ
  set E₀ := (latticeEdges Λ).image (Sym2.map (infraEmbed L)) with hE₀
  obtain ⟨hinjE, hsum⟩ := zeroField_torus_sum_image_of_injOn (infraEmbed L) Λ
    (zeroField_torus_embed_injOn L) (latticeEdges Λ)
    (fun e he ↦ (latticeEdges_valid Λ e he).2) K
  have hsub : E₀ ⊆ infraEdges L := zeroField_torus_embed_edges_subset L
  have hbox : partitionFn Λ (fun _ ↦ K) 0 =
      ∑ T ∈ (Finset.univ : Finset (InfraSite L)).powerset,
        Real.exp (∑ e ∈ E₀, K * pairSpin T e) := by
    rw [← zeroField_torus_embed_image L, hE₀, hsum]
    unfold partitionFn
    exact Finset.sum_congr rfl fun S _ ↦ boltzmann_eq_exp_latticeEdges Λ K S
  have hcard : (infraEdges L \ E₀).card = 3 * L ^ 2 := by
    rw [Finset.card_sdiff_of_subset hsub, zeroField_torus_card_edges L hL, hE₀,
      Finset.card_image_of_injOn hinjE]
    have h3 : (latticeEdges Λ).card + 3 * L ^ 2 = 3 * L ^ 3 :=
      zeroField_torus_card_latticeEdges L
    omega
  rw [hbox]
  unfold zeroField_torusZ
  refine abs_log_sum_exp_sub_log_sum_exp_le ⟨∅, Finset.empty_mem_powerset _⟩ fun T _ ↦ ?_
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  calc |∑ e ∈ infraEdges L \ E₀, K * pairSpin T e|
      ≤ ∑ e ∈ infraEdges L \ E₀, |K * pairSpin T e| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _e ∈ infraEdges L \ E₀, |K| := Finset.sum_congr rfl fun e _ ↦ by
        rw [abs_mul, zeroField_torus_abs_pairSpin, mul_one]
    _ = |K| * (3 * (L : ℝ) ^ 2) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring

/-- **(torus pressure)** along even tori the torus pressure is `ψ(K)`. -/
theorem zeroField_torus_pressure_tendsto {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun m : ℕ ↦ Real.log (zeroField_torusZ (2 * m + 4) K) / ((2 * m + 4 : ℕ) : ℝ) ^ 3)
      atTop (𝓝 (isoPressure K)) := by
  have hseq : Tendsto (fun m : ℕ ↦ 2 * m + 4) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m + 4 by omega) tendsto_id
  have hdiag : Tendsto (fun L : ℕ ↦ (fun _ : Fin 3 ↦ L)) atTop atTop :=
    tendsto_atTop_atTop.2 fun M ↦ ⟨Finset.univ.sup M, fun L hL i ↦
      (Finset.le_sup (Finset.mem_univ i)).trans hL⟩
  have hp : Tendsto (fun L : ℕ ↦
      Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3) atTop
      (𝓝 (isoPressure K)) := by
    refine ((tendsto_pressure (fun _ ↦ K) 0).comp hdiag).congr fun L ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    ring_nf
  have hp' := hp.comp hseq
  have herr : Tendsto (fun m : ℕ ↦ 3 * K / ((2 * m + 4 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (3 * K)).comp hseq
  have hlow : Tendsto (fun m : ℕ ↦
      Real.log (partitionFn (box fun _ ↦ 2 * m + 4) (fun _ ↦ K) 0) /
        ((2 * m + 4 : ℕ) : ℝ) ^ 3 - 3 * K / ((2 * m + 4 : ℕ) : ℝ)) atTop
      (𝓝 (isoPressure K)) := by
    simpa using hp'.sub herr
  have hupp : Tendsto (fun m : ℕ ↦
      Real.log (partitionFn (box fun _ ↦ 2 * m + 4) (fun _ ↦ K) 0) /
        ((2 * m + 4 : ℕ) : ℝ) ^ 3 + 3 * K / ((2 * m + 4 : ℕ) : ℝ)) atTop
      (𝓝 (isoPressure K)) := by
    simpa using hp'.add herr
  have hbound : ∀ m : ℕ,
      |Real.log (zeroField_torusZ (2 * m + 4) K) / ((2 * m + 4 : ℕ) : ℝ) ^ 3 -
        Real.log (partitionFn (box fun _ ↦ 2 * m + 4) (fun _ ↦ K) 0) /
          ((2 * m + 4 : ℕ) : ℝ) ^ 3| ≤ 3 * K / ((2 * m + 4 : ℕ) : ℝ) := by
    intro m
    have h := zeroField_torus_log_sub_le (2 * m + 4) (by omega) K
    have hL : (0 : ℝ) < ((2 * m + 4 : ℕ) : ℝ) := by positivity
    rw [abs_of_nonneg hK] at h
    rw [← sub_div, abs_div, abs_of_pos (pow_pos hL 3), div_le_div_iff₀ (pow_pos hL 3) hL]
    calc _ ≤ K * (3 * ((2 * m + 4 : ℕ) : ℝ) ^ 2) * ((2 * m + 4 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h hL.le
      _ = _ := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun m ↦ ?_) (fun m ↦ ?_)
  · linarith [(abs_le.1 (hbound m)).1]
  · linarith [(abs_le.1 (hbound m)).2]

end

end Ising3D
