import ZilberPink.Siegel.GaloisConjugation.CongruenceNearness
import ZilberPink.Siegel.GaloisConjugation.Conjugation

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace P1

theorem toR_mul (A B : Mat g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem nondeg (h5 : L5) {𝔩 : Lie g} {x : Pt g} (n : Nor 𝔩 x) {C : Mat g ℚ} (hC : C ∈ 𝔩)
    (h : ∀ Y ∈ 𝔩, (C * Y).trace = 0) : C = 0 := by
  have := (h5 g 𝔩 x n).2.1 (toR C) (Submodule.subset_span ⟨C, hC, rfl⟩) fun Z hZ => by
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨Y, hY, rfl⟩ := hZ
      have e : (toR (C * Y)).trace = ((C * Y).trace : ℚ) := by simp [toR, Matrix.trace]
      have := h Y hY
      change (toR C * toR Y).trace = 0
      rw [← toR_mul, e, this, Rat.cast_zero]
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, trace_add, a, b, add_zero]
    | smul _ _ _ a => rw [mul_smul_comm, trace_smul, a, smul_zero]
  ext i j
  exact Rat.cast_eq_zero.1 (congrFun (congrFun this i) j)

def conds (𝔩 : Lie g) : Set ((Mat g ℚ →ₗ[ℚ] Mat g ℚ) × Submodule ℚ (Mat g ℚ)) :=
  {p | p = (symplecticDefectMap g, ⊥) ∨ ∃ Y : Mat g ℤ, IsSymplecticLie Y ∧ (toQ Y ∈ 𝔩 ∧ p = (br (toQ Y), 𝔩.toSubmodule) ∨
    (∀ A ∈ 𝔩, toQ Y * A = A * toQ Y) ∧ p = (br (toQ Y), ⊥))}
def nn (𝔩 : Lie g) : Submodule ℚ (Mat g ℚ) := ⨅ p ∈ conds 𝔩, p.2.comap p.1
theorem mem_nn {𝔩 : Lie g} {A : Mat g ℚ} : A ∈ nn 𝔩 ↔ ∀ p ∈ conds 𝔩, p.1 A ∈ p.2 := by
  simp [nn, Submodule.mem_iInf]
theorem mem_of_natCast_smul_mem_submodule {U : Submodule ℚ (Mat g ℚ)} {D : ℕ} (hD : 0 < D) {A : Mat g ℚ} (h : (D : ℚ) • A ∈ U) : A ∈ U :=
  (U.smul_mem_iff (Nat.cast_ne_zero.2 hD.ne')).1 h

theorem commutator_mem_of_mem_nn (h5 : L5) {𝔩 : Lie g} {x : Pt g} (n : Nor 𝔩 x) {A B : Mat g ℚ} (hA : A ∈ nn 𝔩) (hB : B ∈ nn 𝔩) :
    A * B - B * A ∈ 𝔩 := by
  have norm : ∀ C ∈ nn 𝔩, ∀ Y ∈ 𝔩, C * Y - Y * C ∈ 𝔩 := fun C hC Y hY => by
    obtain ⟨D, hD, Y', e⟩ := int_mul Y
    have m : toQ Y' ∈ 𝔩 := e ▸ 𝔩.smul_mem _ hY
    have := mem_nn.1 hC _ (Or.inr ⟨Y', isSymplecticLie_toQ_iff.1 (n.2.1 _ m), Or.inl ⟨m, rfl⟩⟩)
    refine mem_of_natCast_smul_mem_submodule (U := 𝔩.toSubmodule) hD ?_
    rwa [bracketMap_apply, e, mul_smul_comm, smul_mul_assoc, ← smul_sub] at this
  obtain ⟨N, hN, den⟩ := (h5 g 𝔩 x n).2.2.1
  obtain ⟨D, hD, B', e⟩ := int_mul B
  obtain ⟨C, hC, tr0⟩ := den B'
  have mB : (N : ℚ) • toQ B' ∈ nn 𝔩 := (nn 𝔩).smul_mem _ (e ▸ (nn 𝔩).smul_mem _ hB)
  have eP : toQ ((N : ℤ) • B' - C) = (N : ℚ) • toQ B' - toQ C := by rw [toQ_sub, toQ_smul, Int.cast_natCast]
  have sP : IsSymplecticLie ((N : ℤ) • B' - C) := by
    rw [← isSymplecticLie_toQ_iff, eP]
    have a : symplecticDefectMap g ((N : ℚ) • toQ B') = 0 := mem_nn.1 mB _ (Or.inl rfl)
    have b : symplecticDefectMap g (toQ C) = 0 := n.2.1 _ hC
    have : symplecticDefectMap g ((N : ℚ) • toQ B' - toQ C) = 0 := by rw [map_sub, a, b, sub_zero]
    exact this
  have cP : ∀ Y ∈ 𝔩, toQ ((N : ℤ) • B' - C) * Y = Y * toQ ((N : ℤ) • B' - C) := fun Y hY => by
    rw [eP, ← sub_eq_zero]
    refine nondeg h5 n ?_ fun Y' hY' => ?_
    · have := 𝔩.sub_mem (norm _ mB Y hY) (𝔩.lie_mem hC hY)
      convert this using 1
      rw [LieRing.of_associative_ring_bracket]; noncomm_ring
    · have := tr0 _ (𝔩.lie_mem hY hY')
      rw [LieRing.of_associative_ring_bracket] at this
      generalize (N : ℚ) • toQ B' - toQ C = P at *
      rw [mul_sub, trace_sub] at this
      rw [sub_mul, trace_sub, mul_assoc P, mul_assoc Y, trace_mul_comm Y, mul_assoc P]
      exact this
  have z : br (toQ ((N : ℤ) • B' - C)) A = 0 := mem_nn.1 hA _ (Or.inr ⟨_, sP, Or.inr ⟨cP, rfl⟩⟩)
  rw [bracketMap_apply, eP, e] at z
  refine mem_of_natCast_smul_mem_submodule (U := 𝔩.toSubmodule) hD (mem_of_natCast_smul_mem_submodule hN ?_)
  have : (N : ℚ) • (D : ℚ) • (A * B - B * A) = A * toQ C - toQ C * A := by
    rw [← sub_eq_zero, ← z]
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; abel
  rw [this]; exact norm A hA _ hC

theorem conj_id {R ι : Type} [Ring R] [Fintype ι] (u v A Y : R) (δ δ' β β' : ι → R) (D : ℤ) (n : ι → ℤ)
    (uv : u * v = 1) (hδ : ∀ i, δ' i * δ i = 1) (vu : v * u = 1) (hβ : ∀ i, β i * β' i = 1)
    (e : ∀ i, u * δ i = β i * u)
    (h : D • (A * (v * Y * u) - v * Y * u * A) = ∑ i, n i • (δ i * (v * Y * u) * δ' i - v * Y * u)) :
    D • (u * A * v * Y - Y * (u * A * v)) = ∑ i, n i • (β i * Y * β' i - Y) := by
  have uv' : ∀ z, u * (v * z) = z := fun z => by rw [← mul_assoc, uv, one_mul]
  have e1 : ∀ i, β i = u * δ i * v := fun i => by rw [e, mul_assoc, uv, mul_one]
  have e2 : ∀ i, β' i = u * δ' i * v := fun i => by
    have : u * δ' i * v * β i = 1 := by
      rw [e1, mul_assoc (u * δ' i), ← mul_assoc v, ← mul_assoc v, vu, one_mul, mul_assoc u, ← mul_assoc (δ' i),
        hδ, one_mul, uv]
    rw [← mul_one (u * δ' i * v), ← hβ i, ← mul_assoc, this, one_mul]
  have := congrArg (fun z => u * z * v) h
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, uv, uv',
    mul_one] at this
  simp only [e2, mul_assoc]
  simp only [e1, mul_assoc]
  exact this

theorem c5 (h5 : L5) (h10 : TightHullExists) (c0 : C0) (c2 : C2) (c3a : C3a) (c3 : C3) : C5 := by
  intro g M 𝒯 ρ x' x u 𝔩 𝔩' B l mk ht gen hx' into ht' mono
  obtain ⟨⟨u', mk', hu'⟩, rig⟩ := c0 g ρ x' x u mk
  have bet : ∀ δ ∈ stab g M, act δ.1 x' ∈ B → ∀ N, 0 < N → ∃ β : Sp g, Cong N (u N * δ.1) (β.1 * u N) ∧
      IsConjugateLieAlgebra (toQ β.1) 𝔩 𝔩 ∧ ∀ z : Mat g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → toQ β.1 * z = z * toQ β.1 := by
    intro δ hδ hB N hN
    have p4 : 0 < 4 * N := by omega
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := into _ p4 _ hB
    obtain ⟨β, rfl, cβ⟩ := rig δ q u₁ m₁
    have k : ∀ K, 0 < K → K ∣ 4 * N → Cong K (u K * δ.1) (β.1 * u K) := fun K a b =>
      cong_trans (cong_mul (cong_symm (cong_of_dvd_of_marks mk m₁ p4 b c₁)) (cong_refl _ _)) (cβ K a)
    obtain ⟨a, b⟩ := c2 g 𝔩 x β ht (gen.2 β hq)
    refine ⟨β, k N hN (Dvd.intro_left 4 rfl), a, b ?_⟩
    have e1 := cong_iff.1 (k 4 (by norm_num) (Dvd.intro N rfl))
    have e2 := cong_iff.1 (hu' 4 (by norm_num)).2.1
    rw [map_mul, map_mul] at e1
    rw [map_mul, map_one] at e2
    have e3 : rd 4 β.1 = rd 4 (u 4) * rd 4 δ.1 * rd 4 (u' 4) := by rw [e1, mul_assoc, e2, mul_one]
    refine (lvl_four l hδ).imp (fun h => ?_) fun h => ?_ <;> rw [cong_iff] at h ⊢ <;> rw [e3, h] <;> simp [e2]
  have k1 : Carry u 𝔩'.toSubmodule (nn 𝔩) := by
    intro N hN A hA
    have sA : IsSymplecticLie A := isSymplecticLie_toQ_iff.1 (ht'.1.2.1 _ hA)
    obtain ⟨n, c, δ, hδ, ad⟩ := mono _ hA
    obtain ⟨F, hF, r, hr⟩ := den_ex c
    have adZ : ∀ Y : Mat g ℤ, IsSymplecticLie Y →
        (F : ℤ) • (A * Y - Y * A) = ∑ i, r i • ((δ i).1 * Y * (δ i)⁻¹.1 - Y) := fun Y hY => by
      apply toQ_inj
      simp only [toQ_sum, toQ_smul, toQ_sub, toQ_mul, ad _ (isSymplecticLie_toQ_iff.2 hY), Finset.smul_sum, smul_smul, ← hr,
        Int.cast_natCast]
    have main : ∀ Y : Mat g ℤ, IsSymplecticLie Y → ∀ K, 0 < K → ∃ β : Fin n → Sp g, (∀ i, IsConjugateLieAlgebra (toQ (β i).1) 𝔩 𝔩 ∧
        ∀ z : Mat g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → toQ (β i).1 * z = z * toQ (β i).1) ∧ ∃ Z : Mat g ℤ,
        ((F * 2 : ℕ) : ℚ) • br (toQ Y) (toQ (u K * A * u' K)) - (K : ℚ) • toQ Z =
          ∑ i, ((r i * 2 : ℤ) : ℚ) • (toQ (β i).1 * toQ Y * (toQ (β i).1)⁻¹ - toQ Y) := by
      intro Y hY K hK
      choose β hβ using fun i => bet (δ i) (hδ i).1 ((hδ i).2 x' hx') K hK
      have e := congrArg (rd K) (adZ _ (isSymplecticLie_add_J_mul_transpose_mul_J (u' K * Y * u K)))
      have w : rd K (u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ) =
          (2 : ℤ) • (rd K (u' K) * rd K Y * rd K (u K)) := by
        have j : rd K (J (Fin g) ℤ) = J (Fin g) (ZMod K) := map_J _
        have t : rd K (u' K * Y * u K)ᵀ = (rd K (u' K * Y * u K))ᵀ := rfl
        rw [map_add, map_mul (rd K) _ (J (Fin g) ℤ), map_mul (rd K) (J (Fin g) ℤ), j, t,
          J_mul_transpose_mul_J_of_isSymplecticLie (isSymplecticLie_rd_conj_of_mark mk' hK (hu' K hK).1 hY), two_zsmul, map_mul, map_mul]
      generalize u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ = W at e w
      simp only [map_zsmul, map_sum, map_sub, map_mul, w, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul] at e
      have e' := conj_id (rd K (u K)) (rd K (u' K)) (rd K A) (rd K Y) (fun i => rd K (δ i).1)
        (fun i => rd K (δ i)⁻¹.1) (fun i => rd K (β i).1) (fun i => rd K (β i)⁻¹.1) _ _
        (by simpa using cong_iff.1 (hu' K hK).2.1) (fun i => by rw [← map_mul, symplectic_inv_mul_val, map_one])
        (by simpa using cong_iff.1 (hu' K hK).1) (fun i => by rw [← map_mul, symplectic_val_mul_inv₂, map_one])
        (fun i => by simpa using cong_iff.1 (hβ i).1) e
      have cg : Cong K (((F : ℤ) * 2) • (u K * A * u' K * Y - Y * (u K * A * u' K)))
          (∑ i, (r i * 2) • ((β i).1 * Y * (β i)⁻¹.1 - Y)) := by
        rw [cong_iff]
        simp only [map_zsmul, map_sum, map_sub, map_mul]
        exact e'
      obtain ⟨Z, hZ⟩ := cong_ex cg
      refine ⟨β, fun i => (hβ i).2, Z, ?_⟩
      generalize u K * A * u' K = A' at hZ ⊢
      simp only [toQ_sum, toQ_smul, toQ_sub, toQ_mul] at hZ
      simp only [toQ_inv, bracketMap_apply]
      rw [← hZ]; push_cast; rfl
    obtain ⟨D, hD, h⟩ := near c3a (conds 𝔩) (fun K => u K * A * u' K) (by
      rintro _ (rfl | ⟨Y, hY, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩)
      · exact ⟨1, one_pos, fun K hK => exists_spm_toQ_sub_smul_mem_bot (isSymplecticLie_rd_conj_of_mark mk hK (hu' K hK).2.1 sA)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        exact ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.sub_mem _ (((hβ i).1 _).1 m) m)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        refine ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_⟩
        rw [(hβ i).2 _ m, toQ_inv, mul_assoc, ← toQ_mul, symplectic_val_mul_inv₂, toQ_one, mul_one, sub_self]
        exact Submodule.zero_mem _)
    obtain ⟨C, hC, cC⟩ := h N hN
    have p := Nat.mul_pos hD hN
    have d : N ∣ D * N := Dvd.intro_left D rfl
    refine ⟨C, mem_nn.2 hC, ?_⟩
    have a := cong_mul (cong_mul (cong_symm (mk.coh N _ p d)) (cong_refl N A)) (cong_dvd d (hu' _ p).1)
    rw [mul_one, ← mul_assoc] at a
    exact cong_trans (cong_symm a) (cong_mul cC (cong_symm (mk.coh N _ p d)))
  intro N hN A hA
  obtain ⟨C, hC, cC⟩ := (c3 g u mk.coh (mark_inv c0 mk) _ _ k1).2.2 N hN A (((h10 g 𝔩' x').2 ht').2.1 _ hA)
  refine ⟨C, (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ hC, cC⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact commutator_mem_of_mem_nn h5 ht.1 ha hb

end P1
end SiegelZilberPink
