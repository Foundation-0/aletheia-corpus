import Ising.Shared.Arithmetic.MeromorphicFunctions.Series

/-!
# Theorem 1.4: transfers between the germs

Transcendence over `Mer(ℂ)` passes along the relations
`H = (-u/J - 3z)/(1 - z²)`, `G² = (1 - z²)³ 𝒵² / 4` and `P = (P - log 2) + log 2`.
In the ring of germs at `0`, these express `H`, `G²` and `P - log 2` through `u`, `𝒵` and `P`
with meromorphic coefficients, and algebraic elements over the domain `artMerMer` of meromorphic
germs are closed under sums, products and roots (`IsAlgebraic.add`, `.mul`, `.of_pow`).
-/

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial

namespace Ising3D

/-! ## Meromorphic coefficients -/

/-- The germ of the identity function is meromorphic. -/
theorem artMer_X_mem_mer : artMerGerm X ∈ artMerMer := by
  rw [artMerGerm_X]
  exact artMer_coe_mem_mer MeromorphicOn.id

/-- Constant germs are meromorphic. -/
theorem artMer_C_mem_mer (a : ℂ) : artMerGerm (C a) ∈ artMerMer := by
  rw [artMerGerm_C]
  exact artMer_coe_mem_mer (MeromorphicOn.const a)

/-- Affine transfer: if `φ = a + b ψ` with meromorphic `a, b` and `b` invertible among the
meromorphic germs, then `ψ` is algebraic over `artMerMer` when `φ` is. -/
theorem artMer_isAlgebraic_of_affine {φ ψ : Germ (𝓝[≠] (0 : ℂ)) ℂ} (a b b' : artMerMer)
    (hb : (b' : Germ (𝓝[≠] (0 : ℂ)) ℂ) * b = 1) (h : φ = a + b * ψ)
    (hφ : IsAlgebraic artMerMer φ) : IsAlgebraic artMerMer ψ := by
  have e : ψ = algebraMap artMerMer _ b' * (φ - algebraMap artMerMer _ a) := by
    rw [artMer_algebraMap_mer, artMer_algebraMap_mer, h, add_sub_cancel_left, ← mul_assoc, hb,
      one_mul]
  rw [e]
  exact (isAlgebraic_algebraMap b').mul (hφ.sub (isAlgebraic_algebraMap a))

/-- A function meromorphic on `ℂ` and nonzero at `0`, continuous at `0`, has its germ inverted
by the germ of its pointwise inverse. -/
theorem artMer_inv_mul_eq_one {c : ℂ → ℂ} (hc : ContinuousAt c 0) (h0 : c 0 ≠ 0) :
    ((c⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) * (c : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1 := by
  rw [← Germ.coe_mul, ← Germ.coe_one]
  refine Germ.coe_eq.mpr ((hc.eventually_ne h0).filter_mono nhdsWithin_le_nhds |>.mono ?_)
  intro z hz
  simp [inv_mul_cancel₀ hz]

/-- A differentiable function on `ℂ` is meromorphic on `ℂ`. -/
theorem artMer_mer_of_differentiable {c : ℂ → ℂ} (hc : Differentiable ℂ c) :
    MeromorphicOn c Set.univ := fun z _ ↦ (hc.analyticAt z).meromorphicAt

/-! ## The three transfers -/

/-- **Transfer `H → u`.** For `J ≠ 0`, `u = -J(3z + (1 - z²) H)` is transcendental over
`Mer(ℂ)` if `H` is: `H = (u + 3Jz) · (-(J(1 - z²)))⁻¹`. -/
theorem artMer_transfer_energy (hH : artMerTranscendental artMerH) (J : ℂ) (hJ : J ≠ 0) :
    artMerTranscendental (artMerEnergy J) := by
  rw [artMer_transcendental_iff] at hH ⊢
  intro hu
  apply hH
  have g3X : artMerGeom (3 * X : ℂ⟦X⟧) := artMer_geom_mul (artMer_geom_ofNat 3) artMer_geom_X
  have gX2 : artMerGeom (X ^ 2 : ℂ⟦X⟧) := artMer_geom_pow artMer_geom_X 2
  have gW : artMerGeom (1 - X ^ 2 : ℂ⟦X⟧) := artMer_geom_sub artMer_geom_one gX2
  have gWH : artMerGeom ((1 - X ^ 2) * artMerH) := artMer_geom_mul gW artMer_geom_H
  have gY : artMerGeom (3 * X + (1 - X ^ 2) * artMerH) := artMer_geom_add g3X gWH
  have hgerm : artMerGerm (artMerEnergy J) =
      -(artMerGerm (C J) * (3 * artMerGerm X + (1 - artMerGerm X ^ 2) * artMerGerm artMerH)) := by
    rw [artMerEnergy, artMerGerm_neg, artMerGerm_mul (artMer_geom_C J) gY, artMerGerm_add g3X gWH,
      artMerGerm_mul (artMer_geom_ofNat 3) artMer_geom_X, artMerGerm_mul gW artMer_geom_H,
      artMerGerm_sub artMer_geom_one gX2, artMerGerm_pow artMer_geom_X, artMerGerm_one,
      artMerGerm_ofNat]
  set gX := artMerGerm X
  set gC := artMerGerm (C J)
  have hX := artMer_X_mem_mer
  have hC := artMer_C_mem_mer J
  have ha : -(gC * (3 * gX)) ∈ artMerMer :=
    artMerMer.neg_mem (artMerMer.mul_mem hC (artMerMer.mul_mem (by
      rw [artMer_germ_ofNat 3]; exact artMer_coe_mem_mer (MeromorphicOn.const _)) hX))
  have hb : -(gC * (1 - gX ^ 2)) ∈ artMerMer :=
    artMerMer.neg_mem (artMerMer.mul_mem hC
      (artMerMer.sub_mem artMerMer.one_mem (artMerMer.pow_mem hX 2)))
  set f : ℂ → ℂ := fun z ↦ -(J * (1 - z ^ 2)) with hf
  have hfd : Differentiable ℂ f := by fun_prop
  have hfb : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = -(gC * (1 - gX ^ 2)) := by
    rw [show gC = ((fun _ : ℂ ↦ J) : Germ (𝓝[≠] (0 : ℂ)) ℂ) from artMerGerm_C J,
      show gX = ((fun z : ℂ ↦ z) : Germ (𝓝[≠] (0 : ℂ)) ℂ) from artMerGerm_X]
    rfl
  have hinv : ((f⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) * (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1 :=
    artMer_inv_mul_eq_one hfd.continuous.continuousAt (by simp [hf, hJ])
  refine artMer_isAlgebraic_of_affine (φ := artMerGerm (artMerEnergy J)) ⟨_, ha⟩ ⟨_, hb⟩
    ⟨_, artMer_coe_mem_mer (artMer_mer_of_differentiable hfd).inv⟩ ?_ ?_ hu
  · show ((f⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) * -(gC * (1 - gX ^ 2)) = 1
    rw [← hfb]
    exact hinv
  · show artMerGerm (artMerEnergy J) = -(gC * (3 * gX)) + -(gC * (1 - gX ^ 2)) * artMerGerm artMerH
    rw [hgerm]
    ring

/-- **Transfer `G → 𝒵`.** If `𝒵² (1 - z²)³ = 4 G²` and `G` is transcendental over `Mer(ℂ)`, so
is `𝒵`: `G² = (4⁻¹ (1 - z²)³) 𝒵²` and roots of algebraic germs are algebraic. -/
theorem artMer_transfer_partition (hG : artMerTranscendental artMerG) (Zs : ℂ⟦X⟧)
    (hZ : Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerG ^ 2) : artMerTranscendental Zs := by
  rw [artMer_transcendental_iff] at hG ⊢
  intro hZs
  apply hG
  have gZ := artMer_geom_Zs Zs hZ
  have hgerm := congrArg artMerGerm hZ
  rw [artMerGerm_mul (artMer_geom_pow gZ 2) (artMer_geom_pow (artMer_geom_sub artMer_geom_one
      (artMer_geom_pow artMer_geom_X 2)) 3), artMerGerm_pow gZ, artMerGerm_pow (artMer_geom_sub
      artMer_geom_one (artMer_geom_pow artMer_geom_X 2)), artMerGerm_sub artMer_geom_one
      (artMer_geom_pow artMer_geom_X 2), artMerGerm_one, artMerGerm_pow artMer_geom_X,
    artMerGerm_mul (artMer_geom_ofNat 4) (artMer_geom_pow artMer_geom_G 2), artMerGerm_ofNat,
    artMerGerm_pow artMer_geom_G] at hgerm
  set gX := artMerGerm X
  have hW : (1 - gX ^ 2) ^ 3 ∈ artMerMer :=
    artMerMer.pow_mem (artMerMer.sub_mem artMerMer.one_mem (artMerMer.pow_mem artMer_X_mem_mer 2)) 3
  have h4 : IsAlgebraic artMerMer (4 * artMerGerm artMerG ^ 2) := by
    rw [← hgerm]
    exact (hZs.pow 2).mul (isAlgebraic_algebraMap (⟨_, hW⟩ : artMerMer))
  have hc4 : (((fun _ : ℂ ↦ (4 : ℂ))⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) *
      ((fun _ : ℂ ↦ (4 : ℂ)) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1 :=
    artMer_inv_mul_eq_one continuousAt_const (by norm_num)
  have hmem : (((fun _ : ℂ ↦ (4 : ℂ))⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) ∈ artMerMer :=
    artMer_coe_mem_mer (MeromorphicOn.const _).inv
  have hG2 : IsAlgebraic artMerMer (artMerGerm artMerG ^ 2) := by
    have e : artMerGerm artMerG ^ 2 = algebraMap artMerMer _ ⟨_, hmem⟩ *
        (4 * artMerGerm artMerG ^ 2) := by
      rw [artMer_algebraMap_mer, ← mul_assoc]
      rw [artMer_germ_ofNat 4]
      change _ = ((((fun _ : ℂ ↦ (4 : ℂ))⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) *
        ((fun _ : ℂ ↦ (4 : ℂ)) : Germ (𝓝[≠] (0 : ℂ)) ℂ)) * _
      rw [hc4, one_mul]
    rw [e]
    exact (isAlgebraic_algebraMap _).mul h4
  exact hG2.of_pow two_pos

/-- **Transfer `P - log 2 → P`.** `P = (P - log 2) + log 2`. -/
theorem artMer_transfer_pressure (hP : artMerTranscendental (artMerP - C (Real.log 2 : ℂ))) :
    artMerTranscendental artMerP := by
  rw [artMer_transcendental_iff] at hP ⊢
  intro hP'
  apply hP
  have hgerm : artMerGerm artMerP =
      artMerGerm (artMerP - C (Real.log 2 : ℂ)) + artMerGerm (C (Real.log 2 : ℂ)) := by
    rw [← artMerGerm_add artMer_geom_P.1 (artMer_geom_C _), sub_add_cancel]
  have e : artMerGerm (artMerP - C (Real.log 2 : ℂ)) =
      artMerGerm artMerP - algebraMap artMerMer _ ⟨_, artMer_C_mem_mer (Real.log 2 : ℂ)⟩ := by
    rw [artMer_algebraMap_mer, hgerm, add_sub_cancel_right]
  rw [e]
  exact hP'.sub (isAlgebraic_algebraMap _)

/-- **Stage M3 (transfer).** Transcendence over `Mer(ℂ)` passes from `H` to `u` (`J ≠ 0`), from
`G` to every `𝒵` with `𝒵²(1 - z²)³ = 4G²`, and from `P - log 2` to `P` (Proposition 9.3 is
applied to `F`, `H`, `G` and `P - log 2 = F - (3/2) log(1 - z²)` directly). -/
theorem artMer_transfer :
    (artMerTranscendental artMerH →
      ∀ J : ℂ, J ≠ 0 → artMerTranscendental (artMerEnergy J)) ∧
      (artMerTranscendental artMerG → ∀ Zs : ℂ⟦X⟧,
        Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerG ^ 2 → artMerTranscendental Zs) ∧
      (artMerTranscendental (artMerP - C (Real.log 2 : ℂ)) →
        artMerTranscendental artMerP) :=
  ⟨artMer_transfer_energy, artMer_transfer_partition, artMer_transfer_pressure⟩

end Ising3D
