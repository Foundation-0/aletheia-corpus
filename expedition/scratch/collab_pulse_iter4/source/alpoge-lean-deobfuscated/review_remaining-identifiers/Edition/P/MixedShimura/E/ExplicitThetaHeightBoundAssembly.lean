/- Reading edition
Combines tropical majorant bounds, valuation estimates with exponent 144, and explicit
tower constants to assemble uniform height and degree bounds for theta evaluations under
the stated hypotheses.
-/

import P.MixedShimura.E.EffectiveReductionStepStatements
import P.MixedShimura.Q.QuasiQuadraticHeightsAndValuations
import P.MixedShimura.M.MixedArithmeticRescaling
import P.MixedShimura.P.ProjectorTraceIdentities
import P.MixedShimura.H.HeightFieldExtensionsAndShifts
import P.MixedShimura.H.HeightsPolarizationAndTranslates
set_option autoImplicit false
noncomputable section
section
namespace MixedShimura2.ValuationGaloisDescent
theorem tropical_bound_exponent_le_six : Special2.QuasiQuadraticNormEstimates := by
  refine ⟨6, le_rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
  have hPhiLe : ∀ a b m, b = a + j m → φ b ≤ ψ a := fun a b m e => e ▸ S.le a m
  have hPhiNegLe : ∀ a b m, b = -(a + j m) → φ b ≤ ψ a := fun a b m e => by rw [e, S.even]; exact S.le a m
  have remaining_condition : ∀ a m, ψ (a + j m) = ψ a := fun a m => le_antisymm
    (by obtain ⟨k, hk⟩ := S.ex (a + j m); rw [← hk]; exact hPhiLe _ _ (m + k) (by rw [map_add, add_assoc]))
    (by obtain ⟨k, hk⟩ := S.ex a; rw [← hk]; exact hPhiLe _ _ (k - m) (by rw [map_sub]; abel))
  have ev : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨k, hk⟩ := S.ex (-a); rw [← hk]; exact hPhiNegLe _ _ (-k) (by rw [map_neg]; abel)
  have K0 : K ≠ 0 := (zero_lt_one.trans_le S.one.1).ne'
  have relativeMass : lam ≠ 0 := (zero_lt_one.trans_le S.one.2).ne'
  have c0 := mul_ne_zero K0 relativeMass
  have kl : K * (lam * lam) ≤ K * lam * (K * lam) := by
    rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_mul_of_one_le_left' S.one.1))
  have up : ∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ K * lam * (K * lam) * (ψ P * ψ P * ψ Q * ψ Q) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex (P + Q)
    obtain ⟨b, hb⟩ := S.ex (P - Q)
    obtain ⟨c, hc⟩ := S.cls (a + b)
    obtain ⟨d, hd⟩ := S.cls 0
    obtain ⟨m, hm⟩ := S.exists_complex_compatible_form (P + Q + j a) (P - Q + j b) (j (a + b + (2 : ℤ) • c)) (j (0 + (2 : ℤ) • d))
      (-P - j (a + b + c + d)) (by simp only [map_add, map_zsmul, map_zero]; module)
    rw [ha, hb] at hm
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (hPhiLe Q (P + Q + j a + (-P - j (a + b + c + d)) + H • j m) (H • m - b - c - d) (by
        simp only [map_add, map_sub, map_zsmul]; module))
      (hPhiNegLe Q (P - Q + j b + (-P - j (a + b + c + d)) + H • j m) (a + c + d - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (hPhiNegLe P (j (a + b + (2 : ℤ) • c) + (-P - j (a + b + c + d)) + H • j m) (d - c - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (hPhiNegLe P (j (0 + (2 : ℤ) • d) + (-P - j (a + b + c + d)) + H • j m) (a + b + c - d - H • m) (by
        simp only [map_add, map_sub, map_zsmul, map_zero]; module))
    calc _ ≤ ψ (P + Q) * ψ (P - Q) * ((lam * _) * (lam * _)) := le_mul_of_one_le_right' (one_le_mul hc hd)
      _ = lam * lam * (ψ (P + Q) * ψ (P - Q) * φ (j (a + b + (2 : ℤ) • c)) * φ (j (0 + (2 : ℤ) • d))) := by ac_rfl
      _ ≤ lam * lam * (K * (ψ Q * ψ Q * ψ P * ψ P)) := mul_le_mul' le_rfl (hm.trans (mul_le_mul' le_rfl e))
      _ = K * (lam * lam) * (ψ P * ψ P * ψ Q * ψ Q) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have lo : ∀ P Q, ψ P * ψ P * ψ Q * ψ Q ≤ K * lam * (K * lam) * (ψ (P + Q) * ψ (P - Q)) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex P
    obtain ⟨b, hb⟩ := S.ex Q
    obtain ⟨m, hm⟩ := S.exists_complex_compatible_form (P + j a) (P + j a) (Q + j b) (-(Q + j b)) (-(P + j a)) (by module)
    rw [S.even, ha, hb] at hm
    have z := (hPhiLe 0 (P + j a + -(P + j a) + H • j m) (H • m) (by rw [map_zsmul]; module)).trans S.up
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul' z z)
      (hPhiNegLe (P - Q) (Q + j b + -(P + j a) + H • j m) (a - b - H • m) (by simp only [map_sub, map_zsmul]; module)))
      (hPhiNegLe (P + Q) (-(Q + j b) + -(P + j a) + H • j m) (a + b - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module))
    calc _ ≤ K * (lam * lam * ψ (P - Q) * ψ (P + Q)) := hm.trans (mul_le_mul' le_rfl e)
      _ = K * (lam * lam) * (ψ (P + Q) * ψ (P - Q)) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have c1 : 1 ≤ K * lam := one_le_mul S.one.1 S.one.2
  simp only [mul_assoc _ K lam]
  generalize K * lam = c at c0 c1 up lo
  have cp : 0 ≤ size2 c := degree_one2 (Γ := Γ) ▸ (dim_le_dim_iff_of_ne_zero one_ne_zero c0).2 c1
  have Q : ApproximateParallelogramLaw (fun a => size2 (ψ a)) (size2 c + size2 c) := ⟨add_nonneg cp cp,
    fun a => congrArg size2 (le_antisymm (ev a) (by simpa using ev (-a))),
    fun P Q => by simpa [degree_mul2, h0, c0] using (dim_le_dim_iff_of_ne_zero (by simp [h0]) (by simp [h0, c0])).2 (up P Q),
    fun P Q => by simpa [degree_mul2, h0, c0] using (dim_le_dim_iff_of_ne_zero (by simp [h0]) (by simp [h0, c0])).2 (lo P Q)⟩
  have hSqLeSixth : c * c ≤ c ^ 6 := by rw [← sq]; exact pow_le_pow_right₀ c1 (by norm_num)
  have sq' : ∀ a b : Γ, (a * b) ^ 2 = a * a * b * b := fun a b => by rw [sq]; ac_rfl
  refine ⟨fun P Q => ⟨sq' _ _ ▸ (up P Q).trans (mul_le_mul' hSqLeSixth le_rfl), sq' _ _ ▸ (lo P Q).trans (mul_le_mul' hSqLeSixth le_rfl)⟩,
    fun P x n hn ⟨m, hm⟩ => ?_, fun P n => ⟨?_, ?_⟩, fun r p B m n hParams h1 h2 hm => ?_⟩
  · rw [← dim_le_dim_iff_of_ne_zero (h0 _) (by simp [h0, c0]), degree_mul2 (by simp [c0]) (h0 _), dim_pow_of_ne_zero c0]
    have := Q.tor hn (x := x) (fun a k => by
      rw [mul_comm, mul_smul, natCast_zsmul, ← hm, ← map_zsmul, remaining_condition]) P
    linear_combination (norm := (apply le_of_eq; module)) this
  · rw [← dim_le_dim_iff_of_ne_zero (by simp [h0]) (by simp [h0, c0]), degree_mul2 (by simp [c0]) (h0 _), dim_pow_of_ne_zero c0, dim_pow_of_ne_zero (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.neg2.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · rw [← dim_le_dim_iff_of_ne_zero (h0 _) (by simp [h0, c0]), degree_mul2 (by simp [c0]) (by simp [h0]), dim_pow_of_ne_zero c0, dim_pow_of_ne_zero (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · have hBNeZero : B ≠ 0 := (zero_lt_one.trans_le hParams).ne'
    have bp : 0 ≤ size2 B := degree_one2 (Γ := Γ) ▸ (dim_le_dim_iff_of_ne_zero one_ne_zero hBNeZero).2 hParams
    have t : ∀ a, ψ a ≤ B ∧ 1 ≤ B * ψ a → size2 (ψ a) ≤ size2 B ∧ -size2 (ψ a) ≤ size2 B := fun a h => by
      have := (dim_le_dim_iff_of_ne_zero one_ne_zero (mul_ne_zero hBNeZero (h0 a))).2 h.2
      rw [degree_one2, degree_mul2 hBNeZero (h0 a)] at this
      exact ⟨(dim_le_dim_iff_of_ne_zero (h0 a) hBNeZero).2 h.1, by linear_combination (norm := (apply le_of_eq; module)) this⟩
    have hNeZero58 := mul_ne_zero hBNeZero c0
    constructor
    · rw [← dim_le_dim_iff_of_ne_zero (h0 _) (pow_ne_zero _ hNeZero58), dim_pow_of_ne_zero hNeZero58, degree_mul2 hBNeZero c0]
      linear_combination (norm := (apply le_of_eq; module)) Q.sum2 p bp (fun i => t _ (h1 i)) (fun i i' c => t _ (h2 i i' c)) n m hm +
        nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
    · rw [← dim_le_dim_iff_of_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ hNeZero58) (h0 _)), degree_one2, degree_mul2 (pow_ne_zero _ hNeZero58) (h0 _),
        dim_pow_of_ne_zero hNeZero58, degree_mul2 hBNeZero c0]
      have := Q.neg2.sum2 p bp (fun i => by simpa using (t _ (h1 i)).symm)
        (fun i i' c => by simpa using (t _ (h2 i i' c)).symm) n m hm
      linear_combination (norm := (apply le_of_eq; module)) this + nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
end MixedShimura2.ValuationGaloisDescent
end
section
namespace MixedShimura2.Special2.K
open Matrix Complex Siegel2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover)
variable {g r M : ℕ}
theorem valuation_bound_exponent_le_144 (hyPolar : ThetaTorsionAxiomsStatement) (tr : QuasiQuadraticNormEstimates) : ∃ e : ℕ, e ≤ 144 ∧ ∀ g r M (c₀ : LayeredIndex g M), 4 ∣ M → 0 < M → ∀ T ∈ siegelBlockMatrices g r,
    MixedShimura2.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, hom_isSaturated_mono (M * L) c₀ T a ∈ A) →
    (∀ k, intToComplex (2 * (M * L)) k ∈ A ∧ ν (intToComplex (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (SymplecticIndex g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : AuxVar2 (g + r), ∃ m : AuxVar2 g, ν (hom_isSaturated_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • toGeometricPoint3 m)) ≠ 0) →
    (∀ c, ν (F.embed2 (MixedShimura2.co M) (none, c₀) T c) ≤ B) →
    (∃ U, isCoveringSet U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.embed2 (MixedShimura2.co M) (none, c₀) T c)) → ∀ (a : AuxVar2 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (hom_isSaturated_mono (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : AuxVar2 g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (hom_isSaturated_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • toGeometricPoint3 m)) := by
  obtain ⟨e, heLe2, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), by nlinarith, ?_⟩
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB hFixed hWeighted mul hDegree nz hInd ⟨U, ⟨⟨U₀, hNeg, hSq⟩, hScaled⟩, lo⟩ a n hn
  have relativeMass : 0 < M * L := Nat.mul_pos hM hL
  have S := theta_axioms_of_mem hyPolar relativeMass c₀ hT n0
  have co := scaled_value_eq_normalized_coefficient hM hL c₀ T
  generalize hom_isSaturated_mono (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have hLEq : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : AuxVar2 (g + r) → Γ := fun a => ν (u a)
  have hPhiEq : ∀ {a b k}, u a = intToComplex (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (hWeighted k).1 _ (hFixed b), (hWeighted k).2, one_mul]
  have red : ∀ (a : AuxVar2 (g + r)) (m : AuxVar2 g), ∃ c : SymplecticIndex g → Fin 4, φ (a + l • toGeometricPoint3 m) = φ (a + l • toGeometricPoint3 fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (hPhiEq (S.remaining_condition _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, to_geometric_point_add, embed_zsmul]; module
  choose cm hMaxBound12 using fun a : AuxVar2 (g + r) => Finite.exists_max fun c : SymplecticIndex g → Fin 4 => φ (a + l • toGeometricPoint3 fun i => ((c i : ℕ) : ℤ))
  let ψ : AuxVar2 (g + r) → Γ := fun a => φ (a + l • toGeometricPoint3 fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : AuxVar2 (g + r)) (m : AuxVar2 g), φ (a + l • toGeometricPoint3 m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (hMaxBound12 a c)
  have hPhiLePsi : ∀ a, φ a ≤ ψ a := fun a => by simpa [show toGeometricPoint3 (r := r) (0 : AuxVar2 g) = 0 from (geometricPointLinear r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (pairIndicator3 o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := hInd (o, fun i => ⟨q * cm ((-(4 * l)) • up (pairIndicator3 o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [hLEq, mul_smul, ← embed_zsmul, ← hLEq]
    rfl
  have hSmulZero : (-(4 * l)) • up (g := g) (pairIndicator3 (none : UpperIndex r)) = 0 :=
    ext_of_four_parts (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, pairIndicator3])
  obtain ⟨-, t2, hEstimate13, hBound⟩ := tr _ _ Γ (l • geometricPointLinear r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have hProdMem : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (hFixed a) (hFixed b)) (hFixed c)) (hFixed d), by
          rw [mul _ (mul_mem (mul_mem (hFixed a) (hFixed b)) (hFixed c)) _ (hFixed d), mul _ (mul_mem (hFixed a) (hFixed b)) _ (hFixed c),
            mul _ (hFixed a) _ (hFixed b)]⟩
      obtain ⟨i, hi⟩ := hDegree _ (hProdMem a b c d).1 _ (fun i => mul_mem (hWeighted _).1 (hProdMem _ _ _ _).1) (S.exists_complex_compatible_form a b c d y h)
      rw [(hProdMem _ _ _ _).2, mul _ (hWeighted _).1 _ (hProdMem _ _ _ _).1, (hWeighted _).2, one_mul, (hProdMem _ _ _ _).2, mul_smul] at hi
      exact ⟨basisThreePointLimit i, hi⟩, le, fun a => ⟨_, rfl⟩, hSmulZero ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := hNeg.2 m
      choose k hk using h
      have := lo _ (hSq c hc)
      rw [← co, hSmulZero, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • toGeometricPoint3 _
      rw [← embed_zsmul, ← embed_zsmul, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have hOneLeZ2 : 1 ≤ K * B := one_le_mul hK hB
  have hPsiBounds : ∀ o, ψ ((-(4 * l)) • up (pairIndicator3 o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (pairIndicator3 o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ hOneLeZ2)), by
      obtain ⟨c, hc⟩ := hScaled o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((hPhiLePsi _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • toGeometricPoint3 _ = _
      rw [embed_zsmul, ← hl']; module⟩
  have e1 : ∀ i : Fin r, pairIndicator3 (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [pairIndicator3, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (pairIndicator3 (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine ext_of_four_parts (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, pairIndicator3, a1, h.ne]
    · simp [up, pairIndicator3, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := hBound r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ hOneLeZ2)) (fun i => e1 i ▸ hPsiBounds _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ hPsiBounds _
      · rw [add_comm]; exact e2 i' i h ▸ hPsiBounds _) (by simpa [hN'] using hn)
  have hSumEq : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [up_eq_sum_single fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [hSumEq] at s1 s2
  have sh : ∀ m : AuxVar2 g, φ (N • a + l • toGeometricPoint3 m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • toGeometricPoint3 m) := fun m => by
    obtain ⟨k, hk⟩ := exists_phase_of_low_shift S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • toGeometricPoint3 m + (2 * (2 * l)) • toGeometricPoint3 (prob a))
    refine Eq.trans (congrArg φ ?_) ((hPhiEq hk).trans (hPhiEq (S.remaining_condition _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', aux_var_decomposition a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨hAdLeft, hAdRight⟩ := hEstimate13 a N
  have hPos13 : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ hOneLeZ2 ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero hPos13
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(hPhiLePsi a).trans (le_of_pow_le_pow_left₀ hPos13 zero_le' (hAdLeft.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' hPos13).1 (s2.trans ((mul_le_mul' le_rfl hAdRight).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl
end MixedShimura2.Special2.K
end
section
namespace MixedShimura2.Special2.K
open Matrix Complex Siegel2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover)
open MixedShimura2.MixedArithmeticBounds (thetaFourierTerm supCoordinateValuation RulePiece)
open Siegel2.FrobeniusProjectiveFiltration (encodedChartWitness)
variable {g r M : ℕ}
theorem frobenius_step_of_ext : MixedArithmeticBounds.Ext → PointedDifferentialAlgebra.GaloisTransportExistence2 := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, -, hBound2, gc⟩, -, hComp10, -⟩ g
  rintro M ⟨c, 𝒯, G⟩ r T k σ ⟨hT, _, hz, hk⟩ hσ
  have hM := G.grading_rep.1
  have B := hBound2 g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.is_galois_of_algebraic_alg_closed σ (by
    rw [Siegel2.IsKeyConsistent.thetaComparison_eq_pow_four, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : SubFamily (g + r), FixesLowVectors ε ∧ CongruentMod (2 * M) (castBlock ε.1) 1 ∧ act2 γ.1 T₁ = act2 ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.hLiftCongr γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, IsKeyConsistent.nearInteger_neg_of_neg_one a, (IsKeyConsistent.action_neg2 _ _).symm⟩
  have hArithmeticAction : GaloisThetaTransport2 σ T (act2 ε.1 T₁) fun N => ε.1 * u N := ((hComp10 g r).1 _ _ _ _ m).2.1 _ _ _
    ((hComp10 g r).2 ε e0 (CongruenceAndGaloisLifting.matrix_congr_of_dvd (G.grading_rep.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ hArithmeticAction⟩
theorem uniform_height_of_ext : MixedArithmeticBounds.Ext → MixedArithmeticBounds.ThetaQuotientPowerBounds := by
  rintro ⟨-, -, -, -, -, ⟨-, b1, -⟩, -⟩ g R₀ hR hg
  obtain ⟨e, heLe2, gb⟩ := valuation_bound_exponent_le_144 IsKeyConsistent.theta_value_property_holds ValuationGaloisDescent.tropical_bound_exponent_le_six
  replace heLe2 : e ≤ R₀ := heLe2.trans (le_trans (by norm_num) hR)
  refine ⟨(Fintype.card (SymplecticIndex g → Fin 2) + (g + 1)) * e, (GrowthBounds.le_E_succ_of_Le (k := 0) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))), fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((b1 g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × PreservesUpper g r M × PreservesUpper g r M => ν (![1, 1 / 2] p.1 * coordinateRatio (MixedShimura2.co M T) p.2)
  obtain ⟨R, hREq⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * coordinateRatio (MixedShimura2.co M T) p.2) := ⟨_, rfl⟩
  rw [← hREq] at hR
  have hCoordRatioLe : ∀ a b, ν (MixedShimura2.co M T a / MixedShimura2.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := hCoordRatioLe (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [coordinateRatio, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have relativeMass : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (SymplecticIndex g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, root_of_unity_pow_eq_one2 relativeMass, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (map_sum_le_pow_card_mul hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (theta_axioms_of_mem IsKeyConsistent.theta_value_property_holds relativeMass c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [embed_zsmul, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => hCoordRatioLe _ _)
    ((exists_subset_of_nonzero_coefficients h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.embed2, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (hCoordRatioLe (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (toGeometricPoint3 x + up (-(N : ℤ) • m))) n (sum_abs_upper_tail_zsmul_le M (by
      simp only [Pi.smul_apply, Pi.add_apply, geometric_point_inr_nat_add, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [truncated_theta_smul_eq hM, IsKeyConsistent.truncatedPower_eq_ratio, ← rank_structure_rescale four_pos, ← rank_structure_of_scaled_point b1 hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (SymplecticIndex g → Fin 2))))).trans ?_))
  rw [hREq, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × PreservesUpper g r M × PreservesUpper g r M => ν ((![1, 1 / 2] p.1 * coordinateRatio (MixedShimura2.co M T) p.2) ^ _))
    (Finset.mem_univ p)
theorem uniform_bound_of_ext : MixedArithmeticBounds.Ext → MixedArithmeticBounds.ThetaTorsionFieldDegreeBound := by
  rintro ⟨-, -, -, -, -, ⟨-, b1, -⟩, -⟩ g r M hM R₀ hR hg hr hMReal
  classical
  obtain ⟨c, hcPos3, hc⟩ := (((NatPowerBound.const 2).mul (NatPowerBound.id2.pow 2)).mul (((NatPowerBound.const 2).mul (((NatPowerBound.const M).mul NatPowerBound.id2).pow 2)).pow
    (Fintype.card (SymplecticIndex (g + r) × SymplecticIndex (g + r))))).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 0) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  refine ⟨c, hcPos3, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have relativeMass : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := FrobeniusInputs.isPrimitiveRoot_ex_inv p2
  let s : AuxVar2 (g + r) → ℂ := fun a => rankStructure T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := LayeredIndex g M × (SymplecticIndex g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → AuxVar2 (g + r) := fun p => (M : ℤ) • (toGeometricPoint3 (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → AuxVar2 (g + r) := fun p => (N : ℤ) • IsKeyConsistent.charVector (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := ThetaMatrixArithmetic.paired_row_product_of_base_input ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (SymplecticIndex (g + r) × SymplecticIndex (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (mulVecFixingUpperTail d.2 (a₁ p)) / s (mulVecFixingUpperTail d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := exists_digit_reduction (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (mulVecFixingUpperTail d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (IsKeyConsistent.target_matches hT.1 relativeMass (hd a).1 (hd a).2))
    obtain ⟨i, hi, hRootPowEq⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact hRootPowEq
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have exists_injective_family_of_distinct_fibers : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : SymplecticIndex g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (exists_injective_family_of_distinct_fibers _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (exists_injective_family_of_distinct_fibers _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((b1 g r).1 T hT).2.2.2 M (none, c₀)).2, rank_structure_of_scaled_point b1 hT hN, IsKeyConsistent.coeff_eq_theta hM, rank_structure_rescale hN M, mul_comm N,
      IsKeyConsistent.target_matches hT.1 hN (b := toGeometricPoint3 (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨toGeometricPoint3 y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          to_geometric_point_add, embed_zsmul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), rank_structure_rescale hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))
end MixedShimura2.Special2.K
end
section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 MixedShimura2.MixedArithmeticBounds MixedShimura2.MixedArithmeticBounds.I
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio GlobalSections2)
open ThetaMatrixArithmetic (survives augmentedCoords twistedTranslate)
variable {g r : ℕ}
theorem height_one_half_le_one (h0 : GlobalSections2) (h1 : HeightAxioms) : projectiveHeight ![(1 : ℂ), 1 / 2] ≤ (1 : ℕ) := by
  have := PointedDifferentialAlgebra.binaryEquiv ⊥
  have a := PointedDifferentialAlgebra.height_zpow2 h0 ⊥ (x := 2) (by simp) (-1)
  have b := PointedDifferentialAlgebra.height_zpow2 h0 ⊥ (x := 2) (by simp) 0
  have c := ((h1.1 _ _ ![(1 : ℂ), 2] ![(1 : ℂ), 1] 1 fun Γ _ ν t p => by
    have x : (1 : Γ) ≤ supCoordinateValuation ν ![(1 : ℂ), 1] := le_trans (by simp) (le_digitIndex ν _ 0)
    have y := p.2 1 1
    rw [one_add_one_eq_two, max_self, map_one, mul_one] at y
    refine le_trans (Finset.sup_le fun i _ => ?_) (le_mul_of_one_le_right' x)
    fin_cases i
    · simpa using p.1
    · simpa using y).2 ((h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨0, by simp⟩, fun i j => by
      fin_cases i <;> fin_cases j <;> simpa using isAlgebraic_one⟩) (Function.ne_iff.2 ⟨0, by simp⟩)).2
  simp only [PointedDifferentialAlgebra.gradingPoly, _root_.zpow_neg_one, zpow_zero, Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.cast_one, Nat.cast_zero,
    one_mul, zero_mul] at a b c ⊢
  rw [one_div, a]
  linarith
def explicitEvaluationBounds (g r M b : ℕ) : Prop := (∀ T ∈ siegelBlockMatrices g r, co M T ≠ 0) ∧ ∃ c C : ℕ, c ≤ b ∧ C ≤ b ∧ ∀ (T : CoordinateFamily (g + r)) k, PointedDifferentialAlgebra.isDefinedAtLevel M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : ComplexSubfield) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ HasBoundedAnnihilatingPolynomial Z ∧
      projectiveHeight Z ≤ C + projectiveHeight (coordinateRatio (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, withinBounds k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (thetaFourierTerm T (survives N x) m / ϑ)
theorem explicit_evaluation_bounds (E : Ext) (h0 : GlobalSections2) (h1 : HeightAxioms) {g r M R₀ : ℕ} (hRelation3 : PointedDifferentialAlgebra.TaggedIndex g M) (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (hM : M ≤ R₀) : explicitEvaluationBounds g r M (GrowthBounds.E 2 R₀) := by
  have hWeight := Special2.K.frobenius_step_of_ext E g M hRelation3
  obtain ⟨c₁, 𝒯, G⟩ := hRelation3
  have M0 := G.grading_rep.1
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ siegelBlockMatrices g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, b1, he⟩ := Special2.K.uniform_height_of_ext E g R₀ hR hg
  obtain ⟨c, hcPos, hc⟩ := Special2.K.uniform_bound_of_ext E g r M M0 R₀ hR hg hr hM
  have hC := height_one_half_le_one h0 h1
  refine ⟨ne, e + c, 1, (GrowthBounds.le_E_succ_of_Le (k := 1) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))), (GrowthBounds.le_E_succ_of_Le (k := 1) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))), fun T k hTSpec16 N n 𝓜 hPos13 hm => ?_⟩
  have := hTSpec16.2.1
  have := PointedDifferentialAlgebra.binaryEquiv k
  obtain ⟨c₀, n0⟩ := (off T hTSpec16.1).2 none
  have one : coordinateRatio (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T hTSpec16.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, hkLe9, z, hWitness⟩ := hc T k N 𝓜 hPos13 fun σ f => hWeight r T k σ hTSpec16 f
  have a2 : HasBoundedAnnihilatingPolynomial ![(1 : ℂ), 1 / 2] := (bounded_annihilators_of_field_coordinates (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨hOneLeZ2, hSpec⟩ := h1.2.2 _ _ _ _ a2 (bounded_annihilators_of_field_coordinates h0 (ne T hTSpec16.1) hTSpec16.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    hkLe9.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, hOneLeZ2, by rw [hSpec]; linarith,
    fun x m h => ⟨hWitness c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × PreservesUpper g r M × PreservesUpper g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (le_digitIndex ν _ 0).trans (he r M G.grading_rep.2.1 M0 T hTSpec16.1 c₀ n0 N n x m hPos13 (hm m h) Γ ν t p)
  rw [coeffNorm_pow_le3] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (le_digitIndex ν _ (0, (none, c₀), (none, c₀)))) l))
end MixedShimura2.ValuationGaloisDescent
end
section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 MixedShimura2.MixedArithmeticBounds MixedShimura2.MixedArithmeticBounds.I
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio GlobalSections2)
open ThetaMatrixArithmetic (survives augmentedCoords twistedTranslate)
variable {g r : ℕ}
theorem hBranchBound : Ext → GlobalSections2 → HeightAxioms → ThetaSymmetry → PointedDifferentialAlgebra.SymplecticActionHeightBound := by
  intro E h0 h1 equivC g M hRelation3 r R₀ hR hg hr hM
  have M0 : 0 < M := hRelation3.elim fun _ x => x.elim fun _ y => y.grading_rep.1
  obtain ⟨ne, c, C, hNeZero58, hCBound14, V⟩ := explicit_evaluation_bounds E h0 h1 hRelation3 hR hg hr hM
  obtain ⟨c₁, hcPos3, b₁⟩ := (((((IsPowerBounded.const (2 * M)).mul (IsPowerBounded.id2.pow 2)).add IsPowerBounded.eq_zero_of_zsmul_eq_zero).pow c).add
    (((IsPowerBounded.const (c * (r ^ 2 + 1))).mul (IsPowerBounded.const (C + 1 + Fintype.card (PreservesUpper g r M)))).add
      ((IsPowerBounded.eq_zero_of_zsmul_eq_zero.mul IsPowerBounded.id2).pow (Fintype.card (SymplecticIndex g))))).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 2) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  refine ⟨c₁, hcPos3, fun T k α D hTSpec16 hDSpec ⟨D_one_pos, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.zero_add_shift_eq_mixed_add_zero.2.1 g r).1 ℚ).1 α).1 hDSpec
  have hT := hTSpec16.1
  have hτ : tau2 T ∈ siegelProof g := hT.2
  obtain ⟨eT, hETSpec, -⟩ := (E.zero_add_shift_eq_mixed_add_zero.2.2.1 g r).1 T hT
  have e' := ((E.zero_add_shift_eq_mixed_add_zero.2.2.1 g r).2.1 _ hτ (lowerUnit T) _ hETSpec).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', hTransformSpec, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, hEstimate13, -⟩ := (E.zero_add_shift_eq_mixed_add_zero.2.2.1 g r).2.1 _ hτ' (toR γ * lowerUnit T + realMatrix b)
    (hSignSq T + local_rules (realMatrix s + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ * lowerUnit T))) (hETSpec.add (IsSymm.map
    ((hs.map _).add ((((E.zero_add_shift_eq_mixed_add_zero.1 g r).1 ℝ 0 0 0 0 0 (realMatrix b) (toR γ * lowerUnit T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have hDRatNeZero : (D : ℚ) ≠ 0 := by exact_mod_cast D_one_pos.ne'
  have hDNeZero2 : (D : ℝ) ≠ 0 := by exact_mod_cast D_one_pos.ne'
  have en : ∀ p q, jacobiBlockMatrix γ b s (e3 g r p) (e3 g r q) = A (e3 g r p) (e3 g r q) / D := fun p q => by
    have := congrFun (congrFun hA (e3 g r p)) (e3 g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ hDRatNeZero]
  let A₀ : MatrixFamily g ℤ := of fun i j => A (e3 g r (.inl i)) (e3 g r (.inl j))
  let B : MixedShimura2.IsPowerProductForm g r ℤ := of fun i j => A (e3 g r (.inl i)) (e3 g r (.inr (.inr j)))
  let S : ReducedFourVertexData r ℤ := of fun i j => A (e3 g r (.inr (.inl i))) (e3 g r (.inr (.inr j)))
  have a0 : intToRat A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [jacobiBlockMatrix, matrixBlock, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ hDRatNeZero]; rfl
  have exists_injective_family_of_distinct_fibers : ∀ i j, realMatrix b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [jacobiBlockMatrix, matrixBlock, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [realMatrix, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, intQuadraticForm (local_rules (realMatrix s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : realMatrix s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((realMatrix b)ᵀ * J (Fin g) ℝ * realMatrix b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [jacobiBlockMatrix, matrixBlock, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← toR_J2, realMatrix, map_apply, this]
      simp only [toR, realMatrix, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := sympForm_antisymm2 (realMatrix b *ᵥ augmentedCoords m) (realMatrix b *ᵥ augmentedCoords m)
    rw [quadExp_localRules, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, quad_form_eq_sympForm,
      show symplecticPairing2 (realMatrix b *ᵥ augmentedCoords m) (realMatrix b *ᵥ augmentedCoords m) = 0 by linarith, smul_zero, add_zero]
    simp only [augmentedCoords, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : MatrixFamily g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have hRatCastEqMapMatrix : ∀ X : MatrixFamily g ℤ, intToRat X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), toR_J2] at this
  have hComp10 : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (intToRat A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have hGammaInvEntry : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : MatrixFamily g ℤ) i j / D := fun i j => by
    have : toR (intToRat (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [hRatCastEqMapMatrix, map_neg, map_mul, map_mul, ← hRatCastEqMapMatrix (J _ _), cast_J2, tr, map_neg, map_mul, map_mul, ← tr (J _ _), toR_J2,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, intToRat, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ hDNeZero2]
  obtain ⟨σ, n, x, hSigmaNe5, key⟩ := equivC.1 g A₀ D D_one_pos (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change intToRat _ = intToRat _
      have : intToRat A₀ᵀ = (intToRat A₀)ᵀ := rfl
      rw [hRatCastEqMapMatrix, hRatCastEqMapMatrix, map_mul, map_mul, map_zsmul, ← hRatCastEqMapMatrix, ← hRatCastEqMapMatrix, ← hRatCastEqMapMatrix, this, a0, cast_J2, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, hTransformSpec, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ hComp10))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ hDNeZero2] at key
  have hPos13 : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, hThetaSpec4, fd, le, hkLe9, hNBound25, hRoot33, hDataZ, ok⟩ := V T k hTSpec16 (2 * M * D ^ 2) r (Finset.univ.image pairSupportIndicator)
    (Nat.pos_of_ne_zero hPos13) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [pairSupportIndicator]
      · simp only [pairSupportIndicator, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 hEstimate13
  obtain ⟨hHeight20, ht⟩ := isAlgebraic_height_le_of_bounded (k := k') h1 hRoot33 (div_ne_zero hSigmaNe5 hThetaSpec4) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := exists_rescale_of_dvd (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := exists_rescale_of_dvd (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ pairSupportIndicator p.1)
    rw [← mulVec_rescale_eq B exists_injective_family_of_distinct_fibers, survives_one2] at e2
    obtain ⟨a₃, e3⟩ := exists_rescale_of_dvd (N := D * (M * D)) ⟨2, by ring⟩ hPos13 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← mulVec_rescale_eq _ hGammaInvEntry] at e3
    have hSumEqGammaMulVec : survives (M * D) a₁ + survives (M * D) a₂ = toR γ *ᵥ survives (2 * M * D ^ 2) a₃ := by
      rw [← e3, mulVec_mulVec, hComp10, one_mulVec, scaledChar_add]
    choose x' hx using fun m => exists_rescale_of_dvd (N := 2 * D ^ 2) ⟨M, by ring⟩ hPos13 (x m)
    have sh := lowerTail_shift_factor (rationalSymplecticAction γ (tau2 T)) (survives (M * D) a₁) (realMatrix b) (toR γ * lowerUnit T) (hSignSq T + local_rules (realMatrix s)) (pairSupportIndicator p.1)
    rw [e2, hSumEqGammaMulVec, lower_tail_eq_ex_mul _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, quadExp_add (hSignSq T) (local_rules (realMatrix s)), add_div, s0,
      Siegel2.ValuationGaloisDescent.ex_add] at sh
    have fin : σ / ϑ * co M (rationalSymplecticAction (jacobiBlockMatrix γ b s) T) p = ∑ m, ex ((-symplecticPairing2 (survives (M * D) a₁) (survives (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((pairSupportIndicator p.1 ⬝ᵥ S *ᵥ pairSupportIndicator p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-symplecticPairing2 (survives (2 * M * D ^ 2) (x' m)) (survives (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (thetaFourierTerm T (survives (2 * M * D ^ 2) (x' m + a₃)) (pairSupportIndicator p.1) / ϑ)))) := by
      have hShiftEq : local_rules (realMatrix s + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ * lowerUnit T)) =
          local_rules (realMatrix s) + local_rules ((2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ * lowerUnit T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [coord_eq_evalCoeffs E M m', thetaFourierTerm, t1, t2, hEstimate13, e1, hShiftEq, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have k1_2 := congrArg (· * (ex ((-symplecticPairing2 (survives (M * D) a₁) (survives (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-symplecticPairing2 (toR γ *ᵥ survives (2 * M * D ^ 2) a₃) (toR γ *ᵥ lowerUnit T *ᵥ augmentedCoords (pairSupportIndicator p.1)) / 2 : ℝ) : ℂ) *
        (ex (intQuadraticForm (hSignSq T) (pairSupportIndicator p.1) / 2) * ex ((pairSupportIndicator p.1 ⬝ᵥ S *ᵥ pairSupportIndicator p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (survives (2 * M * D ^ 2) a₃ + lowerUnit T *ᵥ augmentedCoords (pairSupportIndicator p.1)))
      simp only [Finset.sum_mul] at k1_2
      refine Eq.trans (by ring) (k1_2.trans (Finset.sum_congr rfl fun m _ => ?_))
      have hIdem4 : MixedShimura2.hIdem4 (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := symplectic_shift_cocycle (tau2 T) (survives (2 * M * D ^ 2) (x' m)) (lowerUnit T *ᵥ augmentedCoords (pairSupportIndicator p.1)) (survives (2 * M * D ^ 2) a₃) g2
      rw [hIdem4, hx, thetaFourierTerm, scaledChar_add, ← intQuadraticForm]
      linear_combination (ex ((-symplecticPairing2 (survives (M * D) a₁) (survives (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (intQuadraticForm (hSignSq T) (pairSupportIndicator p.1) / 2) * ex ((pairSupportIndicator p.1 ⬝ᵥ S *ᵥ pairSupportIndicator p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact withinBounds.sum2 _ fun m => withinBounds.exists_root_of_pow_eq N2 hNBound25 (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, exp_halfForm_pow_eq_one (by positivity),
        one_pow]) (withinBounds.exists_root_of_pow_eq N2 hNBound25 (exp_div_pow_eq_one ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (withinBounds.exists_root_of_pow_eq N2 hNBound25
          (exp_div_pow_eq_one ⟨M ^ 2, by ring⟩ N2 _) (withinBounds.exists_root_of_pow_eq N2 hNBound25 (exp_halfForm_pow_eq_one hPos13 _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := hTSpec16.2.1
  obtain ⟨al, hAlSpec⟩ := bounded_annihilators_of_field_coordinates h0 (ne T hT) hTSpec16.2.2.2
  have p0 := height_nonneg_of_annihilated h0 al
  have p1 := height_roots_le_card_mul h0 h1 al hAlSpec
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have rowSchedule := (b₁ (D + 2) (by linarith)).2
  have hScaledDPowLe : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have complement_mul_add : ((Finset.univ : Finset (SymplecticIndex g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (SymplecticIndex g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht rowSchedule
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at rowSchedule
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card (PreservesUpper g r M) := Nat.cast_nonneg _
  have theta_structure_properties : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (SymplecticIndex g) := by positivity
  have hPowNonneg17 : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, hkLe9.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le hTSpec16.2.2.1, hHeight20⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := hScaledDPowLe.trans (le_trans (le_add_of_nonneg_right (by positivity)) rowSchedule)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right rowSchedule (by linarith))
    have := mul_le_mul_of_nonneg_left (hDataZ.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg theta_structure_properties p0, mul_nonneg hPowNonneg17 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 hCardNonneg]
end MixedShimura2.ValuationGaloisDescent
end
section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 MixedShimura2.MixedArithmeticBounds MixedShimura2.MixedArithmeticBounds.I
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio GlobalSections2)
open MixedShimura2.PointedDifferentialAlgebra (flattenMatrix)
open ThetaMatrixArithmetic (survives augmentedCoords twistedTranslate queryKey)
variable {g r : ℕ}
theorem height_bound_of_nonvanishing (nz : ThetaNonvanishing4) : Ext → GlobalSections2 → HeightAxioms → ThetaSymmetry → PointedDifferentialAlgebra.InvariantSubspaceProjectorDescription → TraceExponentialHeightBound := by
  intro E h0 h1 equivC consequence_of_common_and_shared g M hRelation3 r R₀ hR hg hr hM
  obtain ⟨ne, c, C, hNeZero58, hCBound14, V⟩ := explicit_evaluation_bounds E h0 h1 hRelation3 hR hg hr hM
  obtain ⟨e, be, consequence_of_common_and_shared⟩ := consequence_of_common_and_shared g r R₀ hR hg hr
  obtain ⟨c₁, hcPos3, b₁⟩ := ((IsPowerBounded.eq_zero_of_zsmul_eq_zero.add (((((IsPowerBounded.const 4).mul ((IsPowerBounded.id2.pow e).pow 2)).mul IsPowerBounded.id2).add IsPowerBounded.eq_zero_of_zsmul_eq_zero).pow c)).add
    ((((IsPowerBounded.const (2 * r * c)).mul ((((IsPowerBounded.const r).mul IsPowerBounded.id2).pow 2).add IsPowerBounded.one2)).mul (IsPowerBounded.const (C + 2))).add
      ((IsPowerBounded.eq_zero_of_zsmul_eq_zero.mul (IsPowerBounded.id2.pow e)).pow (Fintype.card (SymplecticIndex g × Fin r))))).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 2) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  refine ⟨c₁, hcPos3, fun T k X Y q v₀ U pt q0 hqZero sp st mem => ?_⟩
  have hT := pt.1
  have hτ : tau2 T ∈ siegelProof g := hT.2
  have hYNonneg : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have hBeta := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at hBeta
  obtain ⟨D, P, hD, pj, hU⟩ := consequence_of_common_and_shared _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have D_one_pos := pj.1
  have hDNeZero2 : (D : ℝ) ≠ 0 := by exact_mod_cast D_one_pos.ne'
  have theta_structure_properties : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (SymplecticIndex g × Fin r) := by positivity
  have hPowNonneg17 : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have hNonneg : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ hChiBound => ?_⟩
  have a1 : ThetaMatrixArithmetic.realMatrix (queryKey ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • ThetaMatrixArithmetic.realMatrix (queryKey P) - (D : ℝ) • 1 := by
    ext i j
    simp only [ThetaMatrixArithmetic.realMatrix, queryKey, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have hScheduleNeg : ∀ {R : Type} [CommRing R] (A : MatrixFamily g R), rowSchedule (Fin r) (-A) = -rowSchedule (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, hSigmaNe5, key⟩ := equivC.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨D_one_pos, by
    have hTransposeEq : Pᵀ * rowSchedule (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (rowSchedule (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [hScheduleNeg, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, hTransposeEq]
    rw [pj.2.2.1]; module, by
    have : rowSchedule (Fin r) (hcLe2 (tau2 T)) * ThetaMatrixArithmetic.realMatrix (queryKey P) = ThetaMatrixArithmetic.realMatrix (queryKey P) * rowSchedule (Fin r) (hcLe2 (tau2 T)) := pj.2.2.2
    change _ * ThetaMatrixArithmetic.realMatrix _ = ThetaMatrixArithmetic.realMatrix _ * _
    rw [a1, hScheduleNeg]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show MixedShimura2.realMatrix (queryKey ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have hPos13 : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, hThetaSpec4, fd, le, hkLe9, hNBound25, hRoot33, hDataZ, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero hPos13)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have exists_injective_family_of_distinct_fibers : ∀ i j, realMatrix (hqFixed q v₀) i j = v₀ i j / q := fun i j => by simp [realMatrix, hqFixed, div_eq_inv_mul]
  have hKey : ∀ (A : ReducedFourVertexData r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : SymplecticIndex g × Fin r → ℤ,
      withinBounds k' Z (r * a) (r * a) ((∏ j, twistedTranslate (-J (Fin g) ℤ) (survives N' fun i => x (i, j)) (ThetaAndLieBounds.realOrder (tau2 T))
        fun i => flattenMatrix ((lowerUnit T + realMatrix (hqFixed q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := withinBounds.abelianProd (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => lowerTail (tau2 T) (survives N' fun i => x (i, j)) ((lowerUnit T + realMatrix (hqFixed q v₀)) *ᵥ augmentedCoords fun i => A i j) *
        ex (intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := exists_rescale_of_dvd d hPos13 fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := exists_rescale_of_dvd (N := q * 1) ⟨4 * D ^ 2, by ring⟩ hPos13 (v₀ *ᵥ fun i => A i j)
      rw [← mulVec_rescale_eq v₀ exists_injective_family_of_distinct_fibers, survives_one2] at e2
      rw [shiftedCentralBlock, lowerTail_shift_factor, e1, e2, ← scaledChar_add, mul_div_assoc]
      exact withinBounds.exists_root_of_pow_eq N2 hNBound25 (exp_halfForm_pow_eq_one hPos13 _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ex_sum3, ← Finset.sum_div] at this
    simp only [thetaTranslate_eq_lowerTail]
    exact this
  have hTheta := ((ThetaAndLieBounds.theta_standard_rational E.fr.hOneLeL4 E.fr.hSetup (ThetaAndLieBounds.dist2 E.fr.hOneLeL4) g).2 _ hτ).1
  have hNz := nz _ _ _ _ g hTheta (ThetaAndLieBounds.two_pow_d_le_D g _ hτ)
  have two : ∀ A B : ReducedFourVertexData r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • ThetaMatrixArithmetic.realMatrix (queryKey P) - (D : ℝ) • 1) *ᵥ flattenMatrix ((lowerUnit T + realMatrix (hqFixed q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        flattenMatrix ((lowerUnit T + realMatrix (hqFixed q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ withinBounds k' Z (r * a) (r * a) F ∧
      withinBounds k' Z (r * a + (Finset.univ : Finset (SymplecticIndex g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => hNz fun i => flattenMatrix ((lowerUnit T + realMatrix (hqFixed q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, k1_2⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have k2 := k1_2 (flattenMatrix ((lowerUnit T + realMatrix (hqFixed q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at k2
    refine ⟨_, _, ?_, hKey B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      withinBounds.sum2 _ fun m => withinBounds.exists_root_of_pow_eq N2 hNBound25 (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (hKey A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (ex_ne_zero4 _)) (pow_ne_zero _ hThetaSpec4)
      have : survives 2 (fun i => ((η j i : ℕ) : ℤ)) = ThetaMatrixArithmetic.cellsFromWires (η j) := by ext i; simp [survives, ThetaMatrixArithmetic.cellsFromWires]
      rw [this]; exact mul_ne_zero (expTwoPiI_ne_zero _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← k2]
      ring
  obtain ⟨r1, r2⟩ := real_projector_eigen_and_kills pj hU hχ mem
  have va : ∀ a b : MixedShimura2.IsPowerProductForm g r ℝ, flattenMatrix (a + b) = flattenMatrix a + flattenMatrix b := fun _ _ => rfl
  have hFlattenSub : ∀ a b : MixedShimura2.IsPowerProductForm g r ℝ, flattenMatrix (a - b) = flattenMatrix a - flattenMatrix b := fun _ _ => rfl
  have hMapCast : ∀ (R : Type) [CommRing R] (A : ReducedFourVertexData r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have hOneBound : ∀ i j, |(1 : ReducedFourVertexData r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, hFBound, hGBound, hFG, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [hOneBound i j, hChiBound i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [hOneBound i j, hChiBound i j])) (by
      rw [hMapCast, hMapCast, map_add, map_sub, map_one, ← hMapCast, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), hFlattenSub,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ hDNeZero2]
      module)
  obtain ⟨F', G', hFZeroBound, hGZeroBound, hFGZero, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [hMapCast, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (ex_ne_zero4 _)] at e2
  have hyPolar : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) fun i => (1 + χ) i j) / 2 =
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * shiftedCentralBlock T (hqFixed q v₀)).trace +
      (∑ j, intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [sum_quadExp_eq_trace, sum_quadExp_eq_trace, hMapCast, hMapCast ℂ (1 - χ), map_add, map_sub, map_one, ← hMapCast]
    simp only [transpose_add, transpose_sub, transpose_one, hyPolar, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (shiftedCentralBlock T (hqFixed q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, Siegel2.ValuationGaloisDescent.ex_add, ← mul_assoc, mul_left_inj' (ex_ne_zero4 _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨hHeight20, ht⟩ := isAlgebraic_height_le_of_bounded (k := k') (x := ![1, β]) h1 hRoot33 (mul_ne_zero (mul_ne_zero hSigmaNe5 hFZeroBound) hFBound)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact hFGZero.mul hGBound, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact hFG.mul hGZeroBound⟩)
  have := pt.2.1
  have p0 := height_nonneg_of_annihilated h0 (bounded_annihilators_of_field_coordinates h0 (ne T hT) pt.2.2.2.1).2
  have hqLe : (q : ℝ) ≤ Y + 2 := by exact_mod_cast hqZero.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, hkLe9.trans (Nat.mul_le_mul_left _ ?_), by simpa using hHeight20 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have complement_mul_add : ((Finset.univ : Finset (SymplecticIndex g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (SymplecticIndex g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have haEq6 : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [haEq6, Nat.cast_add C] at hBeta
    generalize r * a = b at ht hBeta
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hBeta (by linarith))
    have := mul_le_mul_of_nonneg_left hDataZ e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg theta_structure_properties p0, mul_nonneg hPowNonneg17 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]
end MixedShimura2.ValuationGaloisDescent
end
section
namespace MixedShimura2.Assembly7
open Matrix Complex Siegel2 MixedShimura2.PointedDifferentialAlgebra
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio GlobalSections2)
open MixedShimura2.MixedArithmeticBounds (firstRadius HeightAxioms Le hqFixed shiftedCentralBlock)
open MixedShimura2.B (quadraticFormValue normExponent pairSupportIndicator realPeriodCoords intVecToReal)
variable {g r M : ℕ}
theorem final_height_assembly : MixedArithmeticBounds.Ext → GlobalSections2 → HeightAxioms → SymmetricOrthogonalProjectorBounds → ProductDecompositionCriterion → MixedArithmeticBounds.TraceExponentialHeightBound → CornerReductionHeightBound := by
  intro X h0 h1 hTwo hds beta g₁
  intro M hRelation3 g₀ r R₀ hR hg₀ hg₁ hr hMReal
  obtain ⟨c₂, hcTwoPos, hb⟩ := beta g₁ M hRelation3 r R₀ hR hg₁ hr hMReal
  obtain ⟨hM, hd⟩ : 0 < M ∧ 2 * 2 ∣ M := hRelation3.elim fun _ x => x.elim fun _ y => ⟨y.grading_rep.1, y.grading_rep.2.1⟩
  obtain ⟨c₁, hcOneBound, ho⟩ := hTwo r R₀ hR hr
  have hSpec2 := X.zero_add_shift_eq_mixed_add_zero.2.2.1
  have hCoeffExistsNeZero : ∀ {g : ℕ}, ∀ T ∈ siegelBlockMatrices g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (tau2 T) hT.2).1 (lowerUnit T *ᵥ normExponent o))
    exact ⟨i, by rw [B.coord_eq_levelTheta_mul_exp hT]; exact mul_ne_zero hi (B.ex_ne_zero _)⟩
  have hCoeffNeZero : ∀ {g : ℕ}, ∀ T ∈ siegelBlockMatrices g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := hCoeffExistsNeZero T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, haEq6⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (PreservesUpper g₁ r M) * Fintype.card (PreservesUpper (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a), by rw [haEq6, eA]; exact (GrowthBounds.le_E_succ_of_Le (k := 4) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨k1_2, k2, hLower, hFirstTerm⟩ ⟨⟨_, hAtomTight, hTU, tb⟩, _, sU, hRatSympBilin⟩ ad hWitness => ?_⟩
  choose c hc using hCoeffExistsNeZero T₁ t₁
  obtain ⟨S₁, hSOneSpec, q₁⟩ := exists_symm_of_vanishing_none (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) hSpec2 t₀ hSOneSpec.neg
  obtain ⟨u₁, hLeMul, hShiftDifference, u4, hShiftComparison2⟩ := shift (M := M) hSpec2 t₁ hSOneSpec
  have hNegSOneBound := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ hSOneSpec.neg
  rw [neg_neg] at hNegSOneBound
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [hNegSOneBound] at hz
  have hη : ∀ o, co M (T₁ + idempotent_combination_mul g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [hShiftComparison2, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← hLeMul] at ad
  rw [← hShiftDifference] at hWitness
  have hCoeffNone := hc none
  clear hLeMul hShiftDifference hShiftComparison2 q₁ hNegSOneBound hc
  generalize co M T₁ (none, c none) = η at hη hCoeffNone
  generalize T₁ + idempotent_combination_mul g₁ S₁ = T at u₁ u4 hz hη ad hWitness
  have hj : ∀ o x y, ∃ j, co M (T₀ + idempotent_combination_mul g₀ (-S₁)) (o, x) * co M T (o, y) = co M (diagonalPullProduct T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + idempotent_combination_mul g₀ (-S₁)) i = co M (diagonalPullProduct T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = coordinateRatio (co M (diagonalPullProduct T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := hCoeffExistsNeZero _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [coordinateRatio, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := slice_dimension_reduction h0 hFirstTerm (hCoeffNeZero _ k1_2)
  have z0 := projectiveHeight_nonneg h0 az
  obtain ⟨hXShift, hXBound⟩ := projective_height_le_of_scaled_coords h1 az (hCoeffNeZero _ u₀) hCoeffNone hx
  obtain ⟨ar, pr⟩ := MixedShimura2.MixedArithmeticBounds.I.products_height_le_card_mul h1 az z0
  obtain ⟨ay, hYBound⟩ := projective_height_le_of_scaled_coords h1 ar (hCoeffNeZero _ u₁) (inv_ne_zero hCoeffNone) hy
  obtain ⟨hYAux, hYEstimate⟩ := MixedShimura2.MixedArithmeticBounds.I.products_height_le_card_mul h1 ay (projectiveHeight_nonneg h0 ay)
  have hShiftedCoeff : firstRadius k (co M (T₀ + idempotent_combination_mul g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ hCoeffNone, e, e']; exact hFirstTerm j j'
  have ry : firstRadius k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero hCoeffNone), e, e']; exact div_mem (hFirstTerm _ _) (hFirstTerm _ _)
  obtain ⟨D, χ, D_one_pos, D1, hχ, hL⟩ := ho L Y hAtomTight hRatSympBilin
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D_one_pos.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : CoordinateFamily r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * hSignSq T).trace := ⟨_, rfl⟩
  have hSTwoSymm : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have hYAddTwoPos : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [haEq6, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) hYAddTwoPos
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have hZeroQuotientMap : realMatrix (hqFixed 1 (0 : MixedShimura2.IsPowerProductForm g₁ r ℤ)) = 0 := by ext i j; simp [realMatrix, hqFixed]
  have step : ∀ (p : Fin r × Fin r) (K : ComplexSubfield), FiniteDimensional ℚ K → k ≤ K → ∃ K' : ComplexSubfield, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      HasBoundedAnnihilatingPolynomial ![1, ex (S₂ p.1 p.2 / 2)] ∧ projectiveHeight ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (projectiveHeight (coordinateRatio (co M T)) + 1) := by
    intro p K degreeBound23 hMemK2
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, degreeBound23, hMemK2 hLower, fun i j => hMemK2 (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos hYAddTwoPos))
      (sU.trans (Submodule.span_mono fun w ⟨hWidthBound, Z, hALePow2, hOneLePow17⟩ => ⟨hWidthBound, Z, fun i j => (hALePow2 i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), hOneLePow17⟩))
      (fun w hw => by
        have := ad.2.2
        generalize hcLe2 (tau2 T) = evalSup at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, hTU b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [hZeroQuotientMap, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have hZeroQuotientEq : shiftedCentralBlock T (hqFixed 1 0) = hSignSq T := by
      rw [shiftedCentralBlock, hZeroQuotientMap]; ext i j; simp [scaledBoxBudget, local_rules]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * shiftedCentralBlock T (hqFixed 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.ex_pow_eq_ex_mul, hZeroQuotientEq, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have hPos13 : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := exists_field_containing_root K₁ hPos13 m₁
    have hExpPair : HasBoundedAnnihilatingPolynomial ![1, ex (S₂ p.1 p.2 / 2)] := slice_dimension_reduction h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, hExpPair, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ hExpPair).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (projectiveHeight_nonneg h0 hExpPair) (Nat.one_le_cast.2 hPos13)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [projectiveHeight_nonneg h0 hYAux]))))
  obtain ⟨K, degreeBound23, hMemK2, hKBound, hKSpec⟩ := exists_extension_finrank_le_pow_card k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → PreservesUpper g₀ r M → ℂ := fun p i => ex (realPeriodCoords (normExponent i.1) p.1 * (S₂ p.1 p.2 * realPeriodCoords (normExponent i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, realPeriodCoords (normExponent i.1) j = 0 ∨ realPeriodCoords (normExponent i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [realPeriodCoords, normExponent, intVecToReal, pairSupportIndicator]
      · simp only [realPeriodCoords, normExponent, intVecToReal, pairSupportIndicator, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.ex_zero]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.ex_zero]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, hShiftComparison⟩ := shift (M := M) hSpec2 t₀ (hSOneSpec.neg.add hSTwoSymm)
  have hCoeffShiftProd : co M (T₀ + idempotent_combination_mul g₀ (-S₁ + S₂)) = fun i => co M (T₀ + idempotent_combination_mul g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [hShiftComparison, (shift hSpec2 t₀ hSOneSpec.neg).2.2.2.2, B.quadValue_add, add_div, B.ex_add, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, quadraticFormValue, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have hPairCard : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, hSOneSpec.neg.add hSTwoSymm, ?_, hMemK2, hKBound.trans ?_, ⟨v₀, degreeBound23, hMemK2 hLower, fun i j => ?_⟩, ?_⟩
  · have := (baseChangeSubmodule ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (hSignSq T) ((hSpec2 g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [hPairCard, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hYAddTwoPos (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, hKSpec p hp]
    rw [hCoeffShiftProd, mul_div_mul_comm]
    exact mul_mem (hMemK2 (hShiftedCoeff i j)) (div_mem (m i) (m j))
  · rw [hCoeffShiftProd]
    refine (projective_height_mul_prod_choices_le h1 hXShift (hCoeffNeZero _ u₀) (fun p => (step p k k2 le_rfl).elim fun _ h => h.2) (fun _ _ => B.ex_ne_zero _) he
      Finset.univ).2.trans ?_
    have hWidthBound : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have hALePow2 : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have hOneLePow17 := one_le_pow₀ (n := a) hWidthBound
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hALePow2 (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ hWidthBound (Nat.le_add_left _ _)))) (by linarith))
    have hMulEstimate := hYEstimate.trans (mul_le_mul_of_nonneg_left (hYBound.trans pr) (Nat.cast_nonneg _))
    rw [hPairCard, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at hMulEstimate
    generalize Fintype.card (PreservesUpper g₁ r M) * Fintype.card (PreservesUpper (g₀ + g₁) r M) = q at hMulEstimate ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at hOneLePow17 ⊢
    have hCoeffAddOneLe : projectiveHeight (coordinateRatio (co M T)) + 1 ≤ ((q : ℝ) + 1) * (projectiveHeight (co M (diagonalPullProduct T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left hCoeffAddOneLe (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans hOneLePow17)),
      mul_le_mul_of_nonneg_right hOneLePow17 z0]
end MixedShimura2.Assembly7
end
