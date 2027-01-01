import Ising.PaperII.Moments.Tori.Definitions
import Ising.Shared.Pressure.ZeroField.Torus
import Ising.Shared.Pressure.Convergence.PressureExists

/-!
# Stage ExAH: the torus pressure in a uniform field

Tex 651 of `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`: "The same
surface-to-volume argument as in appendix app:bulk identifies the periodic and open-boundary
bulk pressures in a uniform field."

The free cube `[0, L)³` is the torus `T_L` without its `3 L²` wrap-around bonds, each worth at
most `|K|` in the exponent, and the field term is the same on both sides. Hence
`|log Z_{T_L}(K, h) - log Z_{[0,L)³}(K, h)| ≤ 3 |K| L²` (`exAH_torus_log_sub_le`) and
`L^{-3} log Z_{T_L}(K, h) → ψ₃(K, h) = pressure (fun _ ↦ K) h` for all real `K`, `h`
(`exAH_torus_field_pressure`), in particular along the even tori
(`exAH_torus_field_pressure_even`).
-/

open Filter Topology

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The torus partition function in a field is positive. -/
theorem exAH_Z_pos (L : ℕ) [NeZero L] (K h : ℝ) : 0 < exAH_Z L K h :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.mem_univ _⟩

/-- At isotropic coupling the Boltzmann weight in a field `h` is
`exp(Σ_{e ∈ latticeEdges Λ} β σ_e + h Σ_{x ∈ Λ} σ_x)`. -/
theorem exAH_pr_boltzmann_eq_exp (Λ : Finset Site) (β h : ℝ) (S : Finset Site) :
    boltzmann Λ (fun _ ↦ β) h S =
      Real.exp (∑ e ∈ latticeEdges Λ, β * pairSpin S e + h * ∑ x ∈ Λ, spin S x) := by
  rw [boltzmann, latticeEdges, Finset.sum_image fun b _ c _ h ↦ bond_sym2_injective h]
  simp [pairSpin, mul_assoc]

/-- **Relabelling a partition sum in a field** along a map `φ` injective on the vertex set: the
sum over the configurations on `φ(Vs)` of `exp(Σ_{e ∈ φ(E)} β σ_e + h Σ_{y ∈ φ(Vs)} σ_y)` is the
sum over the configurations on `Vs` of `exp(Σ_{e ∈ E} β σ_e + h Σ_{x ∈ Vs} σ_x)`. -/
theorem exAH_pr_sum_image_of_injOn {V W : Type*} [DecidableEq V] [DecidableEq W]
    (φ : V → W) (Vs : Finset V) (hφ : Set.InjOn φ Vs) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (β h : ℝ) :
    ∑ T ∈ (Vs.image φ).powerset,
        Real.exp (∑ e ∈ E.image (Sym2.map φ), β * pairSpin T e +
          h * ∑ y ∈ Vs.image φ, spin T y) =
      ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, β * pairSpin S e + h * ∑ x ∈ Vs, spin S x) := by
  have hspin : ∀ S ⊆ Vs, ∀ x ∈ Vs, spin (S.image φ) (φ x) = spin S x :=
    fun S hS x hx ↦ infra_spin_image_of_injOn hφ hS hx
  have hp : ∀ S ⊆ Vs, ∀ e ∈ E, pairSpin (S.image φ) (Sym2.map φ e) = pairSpin S e := by
    intro S hS e he
    have hv := hE e he
    induction e using Sym2.ind with
    | h x y =>
      simp only [pairSpin, Sym2.map_mk, Sym2.lift_mk]
      rw [hspin S hS x (hv x (Sym2.mem_mk_left x y)), hspin S hS y (hv y (Sym2.mem_mk_right x y))]
  have hinjE : Set.InjOn (Sym2.map φ) (E : Set (Sym2 V)) :=
    (zeroField_torus_sum_image_of_injOn φ Vs hφ E hE β).1
  have hinjS : Set.InjOn (Finset.image φ) (Vs.powerset : Set (Finset V)) := by
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
    ext x
    constructor
    · intro hx
      have : φ x ∈ B.image φ := hAB ▸ Finset.mem_image_of_mem φ hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
      rwa [← hφ (hB hy) (hA hx) hxy]
    · intro hx
      have : φ x ∈ A.image φ := hAB ▸ Finset.mem_image_of_mem φ hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
      rwa [← hφ (hA hy) (hB hx) hxy]
  rw [Finset.powerset_image, Finset.sum_image hinjS]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS' := Finset.mem_powerset.1 hS
  rw [Finset.sum_image hinjE, Finset.sum_image hφ,
    Finset.sum_congr rfl fun e he ↦ by rw [hp S hS' e he],
    Finset.sum_congr rfl fun x hx ↦ hspin S hS' x hx]

/-- **Torus against free cube in a field**: the logarithms of the partition functions of the
torus `(ℤ/L)³` and of the free cube `[0, L)³` in the same field differ by at most `3 |K| L²`. -/
theorem exAH_torus_log_sub_le (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K h : ℝ) :
    |Real.log (exAH_Z L K h) - Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) h)| ≤
      |K| * (3 * (L : ℝ) ^ 2) := by
  set Λ : Finset Site := box fun _ ↦ L with hΛ
  set E₀ := (latticeEdges Λ).image (Sym2.map (infraEmbed L)) with hE₀
  have hinjE := (zeroField_torus_sum_image_of_injOn (infraEmbed L) Λ
    (zeroField_torus_embed_injOn L) (latticeEdges Λ)
    (fun e he ↦ (latticeEdges_valid Λ e he).2) K).1
  have hsum := exAH_pr_sum_image_of_injOn (infraEmbed L) Λ
    (zeroField_torus_embed_injOn L) (latticeEdges Λ)
    (fun e he ↦ (latticeEdges_valid Λ e he).2) K h
  have hsub : E₀ ⊆ infraEdges L := zeroField_torus_embed_edges_subset L
  have hbox : partitionFn Λ (fun _ ↦ K) h =
      ∑ T ∈ (Finset.univ : Finset (InfraSite L)).powerset,
        Real.exp (∑ e ∈ E₀, K * pairSpin T e + h * ∑ x : InfraSite L, spin T x) := by
    rw [← zeroField_torus_embed_image L, hE₀, hsum]
    unfold partitionFn
    exact Finset.sum_congr rfl fun S _ ↦ exAH_pr_boltzmann_eq_exp Λ K h S
  have hcard : (infraEdges L \ E₀).card = 3 * L ^ 2 := by
    rw [Finset.card_sdiff_of_subset hsub, zeroField_torus_card_edges L hL, hE₀,
      Finset.card_image_of_injOn hinjE]
    have h3 : (latticeEdges Λ).card + 3 * L ^ 2 = 3 * L ^ 3 :=
      zeroField_torus_card_latticeEdges L
    omega
  rw [hbox, exAH_Z_eq_edges L hL]
  refine abs_log_sum_exp_sub_log_sum_exp_le ⟨∅, Finset.empty_mem_powerset _⟩ fun T _ ↦ ?_
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  calc |∑ e ∈ infraEdges L \ E₀, K * pairSpin T e|
      ≤ ∑ e ∈ infraEdges L \ E₀, |K * pairSpin T e| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _e ∈ infraEdges L \ E₀, |K| := Finset.sum_congr rfl fun e _ ↦ by
        rw [abs_mul, zeroField_torus_abs_pairSpin, mul_one]
    _ = |K| * (3 * (L : ℝ) ^ 2) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring

/-- The surface-to-volume estimate per site: for `L ≥ 3` the torus and free-cube pressures in
the same field differ by at most `3 |K| / L`. -/
theorem exAH_pr_pressure_sub_le (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K h : ℝ) :
    |Real.log (exAH_Z L K h) / (L : ℝ) ^ 3 -
        Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) h) / (L : ℝ) ^ 3| ≤
      3 * |K| / (L : ℝ) := by
  have h1 := exAH_torus_log_sub_le L hL K h
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hL0 3), div_le_div_iff₀ (pow_pos hL0 3) hL0]
  calc _ ≤ |K| * (3 * (L : ℝ) ^ 2) * (L : ℝ) := mul_le_mul_of_nonneg_right h1 hL0.le
    _ = _ := by ring

/-- The free-cube pressure in a field along the cubes `[0, L)³`:
`L^{-3} log Z_{[0,L)³}(K, h) → ψ₃(K, h)`. -/
theorem exAH_pr_cube_tendsto (K h : ℝ) :
    Tendsto (fun L : ℕ ↦
      Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) h) / (L : ℝ) ^ 3) atTop
      (𝓝 (pressure (fun _ ↦ K) h)) := by
  have hdiag : Tendsto (fun L : ℕ ↦ (fun _ : Fin 3 ↦ L)) atTop atTop :=
    tendsto_atTop_atTop.2 fun M ↦ ⟨Finset.univ.sup M, fun L hL i ↦
      (Finset.le_sup (Finset.mem_univ i)).trans hL⟩
  refine ((tendsto_pressure (fun _ ↦ K) h).comp hdiag).congr fun L ↦ ?_
  simp only [Function.comp_apply]
  push_cast
  ring_nf

/-- The torus pressure in a field along an arbitrary sequence of sides `ℓ n → ∞`:
`ℓ_n^{-3} log Z_{T_{ℓ_n}}(K, h) → ψ₃(K, h)`. -/
theorem exAH_pr_tendsto_of_seq (K h : ℝ) (ℓ : ℕ → ℕ) [∀ n, NeZero (ℓ n)]
    (hℓ : Tendsto ℓ atTop atTop) :
    Tendsto (fun n : ℕ ↦ Real.log (exAH_Z (ℓ n) K h) / ((ℓ n : ℕ) : ℝ) ^ 3) atTop
      (𝓝 (pressure (fun _ ↦ K) h)) := by
  have hp : Tendsto (fun n : ℕ ↦
      Real.log (partitionFn (box fun _ ↦ ℓ n) (fun _ ↦ K) h) / ((ℓ n : ℕ) : ℝ) ^ 3) atTop
      (𝓝 (pressure (fun _ ↦ K) h)) := (exAH_pr_cube_tendsto K h).comp hℓ
  have herr : Tendsto (fun n : ℕ ↦ 3 * |K| / ((ℓ n : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (3 * |K|)).comp hℓ
  have hlow : Tendsto (fun n : ℕ ↦
      Real.log (partitionFn (box fun _ ↦ ℓ n) (fun _ ↦ K) h) / ((ℓ n : ℕ) : ℝ) ^ 3 -
        3 * |K| / ((ℓ n : ℕ) : ℝ)) atTop (𝓝 (pressure (fun _ ↦ K) h)) := by
    have h0 := hp.sub herr
    rwa [sub_zero] at h0
  have hupp : Tendsto (fun n : ℕ ↦
      Real.log (partitionFn (box fun _ ↦ ℓ n) (fun _ ↦ K) h) / ((ℓ n : ℕ) : ℝ) ^ 3 +
        3 * |K| / ((ℓ n : ℕ) : ℝ)) atTop (𝓝 (pressure (fun _ ↦ K) h)) := by
    have h0 := hp.add herr
    rwa [add_zero] at h0
  have hev : ∀ᶠ n in atTop, 3 ≤ ℓ n := hℓ.eventually_ge_atTop 3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hev] with n hn
    linarith [(abs_le.1 (exAH_pr_pressure_sub_le (ℓ n) hn K h)).1]
  · filter_upwards [hev] with n hn
    linarith [(abs_le.1 (exAH_pr_pressure_sub_le (ℓ n) hn K h)).2]

/-- **The periodic and open-boundary bulk pressures in a uniform field coincide** (tex 651):
`L^{-3} log Z_{T_L}(K, h) → ψ₃(K, h)` as `L → ∞`, for all real `K` and `h`. The tori are indexed
by `L + 1 ≥ 1`. -/
theorem exAH_torus_field_pressure (K h : ℝ) :
    Tendsto (fun L : ℕ ↦ Real.log (exAH_Z (L + 1) K h) / ((L + 1 : ℕ) : ℝ) ^ 3) atTop
      (𝓝 (pressure (fun _ ↦ K) h)) :=
  exAH_pr_tendsto_of_seq K h (fun L ↦ L + 1) (tendsto_add_atTop_nat 1)

/-- The torus pressure in a field along the even tori `L = 2m + 4`. -/
theorem exAH_torus_field_pressure_even (K h : ℝ) :
    Tendsto (fun m : ℕ ↦ Real.log (exAH_Z (2 * m + 4) K h) / ((2 * m + 4 : ℕ) : ℝ) ^ 3) atTop
      (𝓝 (pressure (fun _ ↦ K) h)) :=
  exAH_pr_tendsto_of_seq K h (fun m ↦ 2 * m + 4)
    (tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m + 4 by omega) tendsto_id)

end

end Ising3D
