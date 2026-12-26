/- Reading edition
Restricts equivariant maps to subgroups and composes them to derive the left intermediate
consequence from the shared intermediate hypothesis.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section

namespace TorsionPoints2.P.RestrictedHomComposition
open Matrix

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem mono {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} (h : a ∈ Hom L L' ⊤) :
    a ∈ Hom L L' Δ := by
  obtain ⟨h1, h2⟩ := h
  show intMatrixCast4 ℝ a * L.j = L'.j * intMatrixCast4 ℝ a ∧ ∀ s ∈ Δ, intMatrixCast4 ProfiniteIntegers a * L.ρ s = L'.ρ s * intMatrixCast4 ProfiniteIntegers a
  exact ⟨h1, fun s _ => h2 s (Subgroup.mem_top s)⟩

theorem comp {L₁ : LatticeRepresentationData Γ ι} {L₂ : LatticeRepresentationData Γ κ} {L₃ : LatticeRepresentationData Γ μ} {Δ : Subgroup Γ} {a : Matrix μ κ ℤ}
    {b : Matrix κ ι ℤ} (ha : a ∈ Hom L₂ L₃ Δ) (hb : b ∈ Hom L₁ L₂ Δ) : a * b ∈ Hom L₁ L₃ Δ := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨hCommJ, hCommRest⟩ := hb
  show intMatrixCast4 ℝ (a * b) * L₁.j = L₃.j * intMatrixCast4 ℝ (a * b) ∧
    ∀ s ∈ Δ, intMatrixCast4 ProfiniteIntegers (a * b) * L₁.ρ s = L₃.ρ s * intMatrixCast4 ProfiniteIntegers (a * b)
  refine ⟨?_, fun s hs => ?_⟩
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, hCommJ, ← Matrix.mul_assoc, a1, Matrix.mul_assoc]
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, hCommRest s hs, ← Matrix.mul_assoc, a2 s hs, Matrix.mul_assoc]

end TorsionPoints2.P.RestrictedHomComposition

open TorsionPoints2 TorsionPoints2.P.RestrictedHomComposition Matrix in
theorem TorsionPoints2.P.change_support_weight_bound (hS : StableSublatticeRealization) : RigidityFromProjectionBound := by
  intro Γ ι _ _ _ L Δ X hF n H hH
  obtain ⟨L₁, T, hT, T', hT', h1, h2, hΛ⟩ := hS Γ ι L n H hH
  obtain ⟨N, hNX, hNSpec, hP⟩ := hF L₁ ⟨rfl, T, hT, n, n.pos, T', h1⟩
  refine ⟨N, hNSpec, hNX, fun x hx => ?_⟩
  have hq : ∀ i, ∃ q : ι → ℤ, x *ᵥ (fun b => T b i) = (n : ℕ) • (T *ᵥ q) := by
    intro i
    have hc : (fun b => T b i) = T *ᵥ Pi.single i 1 := by
      ext b; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    obtain ⟨m', hm', he⟩ := hx (fun b => T b i) ((hΛ _).2 ⟨_, hc⟩)
    obtain ⟨q, rfl⟩ := (hΛ m').1 hm'
    exact ⟨q, he⟩
  choose q hq using hq
  let x₁ : Matrix ι ι ℤ := Matrix.of fun a i => q i a
  have hxT : x * T = (n : ℕ) • (T * x₁) := by
    ext a i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, x₁] using congrFun (hq i) a
  have h3 : T * x₁ * T' = x := by
    have e : (n : ℕ) • (T * x₁ * T') = (n : ℕ) • x := by
      rw [← smul_mul_assoc, ← hxT, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.mul_one]
    ext a b
    have := congrFun (congrFun e a) b
    simpa [n.ne_zero] using this
  obtain ⟨y₁, hy₁, hy⟩ := hP x₁
  refine ⟨T * y₁ * T', comp (comp (mono hT) hy₁) (mono hT'), fun m hm => ?_, fun z hz => ?_⟩
  · obtain ⟨q', rfl⟩ := (hΛ m).1 hm
    refine ⟨T *ᵥ (y₁ *ᵥ q'), (hΛ _).2 ⟨_, rfl⟩, ?_⟩
    have e : T * y₁ * T' * T = (n : ℕ) • (T * y₁) := by
      rw [Matrix.mul_assoc (T * y₁), h1, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, e, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  · have hz₁ : T' * z * T ∈ Hom L₁ L₁ Δ := comp (comp (mono hT') hz) (mono hT)
    rw [← h3, show (N • (T * x₁ * T') - T * y₁ * T') * z = T * ((N • x₁ - y₁) * (T' * z)) by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, smul_mul_assoc, Matrix.mul_smul],
      Matrix.trace_mul_comm, Matrix.mul_assoc]
    exact hy _ hz₁
