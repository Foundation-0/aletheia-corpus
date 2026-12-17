/- Reading edition
Pins down explicit exponents six and 144 in tropical and valuation bounds for truncated
theta values, then derives integral denominator bounds and assembles a height statement.
-/

import P.MixedShimura.E.ExplicitBoundStatementsAndCardinalities
import P.MixedShimura.Q.QuasiQuadraticHeightsAndValuations
import P.MixedShimura.T.ThetaCoordinateValuationBounds
import P.MixedShimura.I.IntegralThetaValueBounds
import P.MixedShimura.T.ThetaFieldIntegrality
set_option autoImplicit false
noncomputable section

section
namespace MixedShimura2.ValuationGaloisDescent
theorem tropical_bound_exponent_eq_six : Special2.QuasiParallelogramBoundStatement := by
  refine ⟨6, rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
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
    have hMulNeZero := mul_ne_zero hBNeZero c0
    constructor
    · rw [← dim_le_dim_iff_of_ne_zero (h0 _) (pow_ne_zero _ hMulNeZero), dim_pow_of_ne_zero hMulNeZero, degree_mul2 hBNeZero c0]
      linear_combination (norm := (apply le_of_eq; module)) Q.sum2 p bp (fun i => t _ (h1 i)) (fun i i' c => t _ (h2 i i' c)) n m hm +
        nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
    · rw [← dim_le_dim_iff_of_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ hMulNeZero) (h0 _)), degree_one2, degree_mul2 (pow_ne_zero _ hMulNeZero) (h0 _),
        dim_pow_of_ne_zero hMulNeZero, degree_mul2 hBNeZero c0]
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
theorem valuation_bound_exponent_eq_144 (hyPolar : ThetaTorsionAxiomsStatement) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : LayeredIndex g M), 4 ∣ M → 0 < M → ∀ T ∈ siegelBlockMatrices g r,
    MixedShimura2.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, hom_isSaturated_mono (M * L) c₀ T a ∈ A) →
    (∀ k, intToComplex (2 * (M * L)) k ∈ A ∧ ν (intToComplex (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (SymplecticIndex g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : AuxVar2 (g + r), ∃ m : AuxVar2 g, ν (hom_isSaturated_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • toGeometricPoint3 m)) ≠ 0) →
    (∀ c, ν (F.embed2 (MixedShimura2.co M) (none, c₀) T c) ≤ B) →
    (∃ U, isCoveringSet U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.embed2 (MixedShimura2.co M) (none, c₀) T c)) → ∀ (a : AuxVar2 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (hom_isSaturated_mono (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : AuxVar2 g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (hom_isSaturated_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • toGeometricPoint3 m)) := by
  obtain ⟨e, hEDef17, tr⟩ := ValuationGaloisDescent.tropical_bound_exponent_eq_six
  refine ⟨3 * ((e + 2) * e), by rw [hEDef17], ?_⟩
  clear hEDef17
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB hMemA9 hMem104 mul hDegree nz hInd ⟨U, ⟨⟨U₀, hNeg, hSq⟩, hScaled⟩, lo⟩ a n hn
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
    simp only [φ]; rw [h, mul _ (hMem104 k).1 _ (hMemA9 b), (hMem104 k).2, one_mul]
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
  have w0 : (-(4 * l)) • up (g := g) (pairIndicator3 (none : UpperIndex r)) = 0 :=
    ext_of_four_parts (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, pairIndicator3])
  obtain ⟨-, t2, hTrace, hBound⟩ := tr _ _ Γ (l • geometricPointLinear r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have hProdMem : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (hMemA9 a) (hMemA9 b)) (hMemA9 c)) (hMemA9 d), by
          rw [mul _ (mul_mem (mul_mem (hMemA9 a) (hMemA9 b)) (hMemA9 c)) _ (hMemA9 d), mul _ (mul_mem (hMemA9 a) (hMemA9 b)) _ (hMemA9 c),
            mul _ (hMemA9 a) _ (hMemA9 b)]⟩
      obtain ⟨i, hi⟩ := hDegree _ (hProdMem a b c d).1 _ (fun i => mul_mem (hMem104 _).1 (hProdMem _ _ _ _).1) (S.exists_complex_compatible_form a b c d y h)
      rw [(hProdMem _ _ _ _).2, mul _ (hMem104 _).1 _ (hProdMem _ _ _ _).1, (hMem104 _).2, one_mul, (hProdMem _ _ _ _).2, mul_smul] at hi
      exact ⟨basisThreePointLimit i, hi⟩, le, fun a => ⟨_, rfl⟩, w0 ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := hNeg.2 m
      choose k hk using h
      have := lo _ (hSq c hc)
      rw [← co, w0, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • toGeometricPoint3 _
      rw [← embed_zsmul, ← embed_zsmul, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have hOneLeKB : 1 ≤ K * B := one_le_mul hK hB
  have hPlaceLPos : ∀ o, ψ ((-(4 * l)) • up (pairIndicator3 o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (pairIndicator3 o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ hOneLeKB)), by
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
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ hOneLeKB)) (fun i => e1 i ▸ hPlaceLPos _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ hPlaceLPos _
      · rw [add_comm]; exact e2 i' i h ▸ hPlaceLPos _) (by simpa [hN'] using hn)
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
  obtain ⟨hAdLeft, hAdRight⟩ := hTrace a N
  have hPos13 : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ hOneLeKB ?_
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
theorem valuationSubring_bound_exponent (hyPolar : ThetaTorsionAxiomsStatement) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : LayeredIndex g M), 4 ∣ M → 0 < M → ∀ T ∈ siegelBlockMatrices g r,
    MixedShimura2.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.embed2 (MixedShimura2.co M) (none, c₀) T c) ≤ B) →
    (∃ U, isCoveringSet U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.embed2 (MixedShimura2.co M) (none, c₀) T c)) → ∀ (a : AuxVar2 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (hom_isSaturated_mono (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : AuxVar2 g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (hom_isSaturated_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • toGeometricPoint3 m)) := by
  obtain ⟨e, hEDef17, h⟩ := valuation_bound_exponent_eq_144 hyPolar
  refine ⟨e, hEDef17, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have relativeMass : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, root_of_unity_pow_eq_one2 relativeMass, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (theta_axioms_of_mem hyPolar relativeMass c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [embed_zsmul, ← mul_smul, mul_comm _ (2 : ℤ)])⟩
end MixedShimura2.Special2.K
end
section
namespace MixedShimura2.Special2.K
open Matrix Complex Siegel2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion Control encodedChartWitness one_le_two_pow2)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem integral_denominator_bound (hyPolar : ThetaTorsionAxiomsStatement) (r : ℕ) : ∃ E : ℕ, E = 288 * (r ^ 2 + 1) ∧ ∀ g M m (c₀ : LayeredIndex g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ siegelBlockMatrices g r,
    MixedShimura2.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : PreservesUpper g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.embed2 (MixedShimura2.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, diagonalEqualizer T (N * ξ i) X (2 ^ X)) → w ≠ 0 → diagonalEqualizer T w 1 1 → 0 < D →
    (∃ U, isCoveringSet U ∧ ∀ c ∈ U, ∃ f, HasPermutationExpansion f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : AuxVar2 (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = hom_isSaturated_mono L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ integralHull T ∧ diagonalEqualizer T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, hEDef17, heProp⟩ := valuationSubring_bound_exponent hyPolar
  obtain ⟨e', hePrimeEq, gb⟩ := valuation_bound_exponent_eq_144 hyPolar
  refine ⟨(e + e') * (r ^ 2 + 1), by rw [hEDef17, hePrimeEq], ?_⟩
  clear hEDef17 hePrimeEq
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx hPos13 hXAux hξ w0 hw hDPos ⟨U, hU, inv⟩ hY L a y hL ha hy
  have hJWNeZero : j w ≠ 0 := (map_ne_zero j).2 w0
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = intPolyEval (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have hNNeZero : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hPos13.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have b1 : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O hNNeZero)).2 (FrobeniusProjectiveFiltration.valuation_natCast_le_one20 _ N)
    have b2 : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O hJWNeZero)).2 ((O.valuation_le_one_iff _).2 h2))
    have hValXiLe : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O hNNeZero), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact heProp g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ b1) b2) (fun c => hx c ▸ (hValXiLe _).trans
        ((le_self_pow₀ b1 hDPos.ne').trans (le_mul_of_one_le_right' b2))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, hfEq5⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O hJWNeZero) X), mul_one, ← map_pow,
        ← map_pow j, ← hfEq5, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (FrobeniusProjectiveFiltration.valuation_eval_le_pow_totalDegree b1 hValXiLe (FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.weight_polynomial_matrix_bound _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize hEDef15 : e' * (r ^ 2 + 1) = E' at hY
  have hScaledMem : (2 * N) ^ Y * w ^ Y * y ∈ integralHull T := FrobeniusProjectiveFiltration.mem_integral_hull_iff.2 fun O hO => by
    obtain ⟨O, rfl⟩ := ValuationGaloisDescent.exists_valuationSubring_comap2 j O
    have h2 : j w ∈ O := FrobeniusProjectiveFiltration.mem_integral_hull_iff.1 hw.1 _ hO
    have := (vb O (fun i => FrobeniusProjectiveFiltration.mem_integral_hull_iff.1 (hξ i).1 _ hO) h2 _ r (sum_abs_upper_tail_zsmul_le M ha)).1
    rw [truncated_theta_smul_eq hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (pow_mul_inv_pow_le_one (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (pow_mul_inv_pow_le_one (pos O hNNeZero) (FrobeniusProjectiveFiltration.valuation_natCast_le_one20 _ N) (show D * E ≤ Y by omega)))
      (pow_mul_inv_pow_le_one (pos O hJWNeZero) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨hScaledMem, mul_mem hw.1 hScaledMem, fun φ ρ r1 r2 => ?_⟩
  by_cases hAtZero3 : val φ w = 0
  · rw [FrobeniusProjectiveFiltration.val_mul52 φ hw.mem_adjoin (FrobeniusProjectiveFiltration.rational_hull_of_integral hScaledMem), hAtZero3, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := exists_subring_extension_of_valuations (j.comp (integralClosureSubring T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.mem_adjoin⟩ hJWNeZero
    (by rwa [← FrobeniusProjectiveFiltration.val_of_cleared_denominator])
  replace hψ : ∀ b ∈ integralClosureSubring T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (FrobeniusProjectiveFiltration.val_of_cleared_denominator φ hb).symm⟩
  have relativeMass : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : integralClosureSubring T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : AuxVar2 (g + r), hom_isSaturated_mono (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : AuxVar2 g, 1 ≤ O.valuation (hom_isSaturated_mono (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • toGeometricPoint3 m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => FrobeniusProjectiveFiltration.valuation_eq_one_of_mem_of_inv_mem15 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, FrobeniusProjectiveFiltration.rat_mem_rational_hull T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).mem_adjoin⟩) (h1 ⟨w, hw.mem_adjoin⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N hPos13.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      FrobeniusProjectiveFiltration.valuation_eq_one_of_mem_of_inv_mem15 hJWNeZero (h1 ⟨w, hw.mem_adjoin⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have hMemA9 : ∀ a, hom_isSaturated_mono (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have hXiMem : ∀ i, ξ i ∈ integralClosureSubring T := fun i => FrobeniusProjectiveFiltration.mem_of_natCast_mul_mem hPos13 (hξ i).mem_adjoin
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 hAtZero3
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have hOneLeBound : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (one_le_two_pow2 X) (one_le_pow₀ r1)
  have hNormXiLe : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (FrobeniusProjectiveFiltration.norm_val_le_norm_val_natMul φ hPos13 (hXiMem i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, hOmegaGeOne, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have hBoundLeB : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ hOneLeBound hDPos.ne').trans (le_mul_of_one_le_left (by positivity) (one_le_two_pow2 D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOmegaGeOne))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (hOneLeBound.trans hBoundLeB)) hMemA9 (fun k => by
      have hMem104 := mem _ fun O _ _ => root_of_unity_mem_valuation relativeMass k O
      exact ⟨hMem104, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← FrobeniusProjectiveFiltration.valuation_pow2 ψ hMem104, root_of_unity_pow_eq_one2 relativeMass, FrobeniusProjectiveFiltration.val_one2]) (by positivity))⟩)
    (fun p hp q hq => by simp only [FrobeniusProjectiveFiltration.val_mul52 ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, FrobeniusProjectiveFiltration.val_mul52 ψ (natCast_mem A _) hp, FrobeniusProjectiveFiltration.val_natCast2,
        FrobeniusProjectiveFiltration.val_sum12 ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, hMemA9 _⟩,
        (FrobeniusProjectiveFiltration.val_of_cleared_denominator ψ (hMemA9 _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (hXiMem _)).2]; exact (hNormXiLe _).trans hBoundLeB)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, hfEq5⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) hfEq5
      simp only [FrobeniusProjectiveFiltration.val_mul52 φ (hXiMem _) (FrobeniusProjectiveFiltration.aeval_mem _ hXiMem f), FrobeniusProjectiveFiltration.val_aeval6 φ hXiMem, FrobeniusProjectiveFiltration.valuation_pow2 φ hw.mem_adjoin, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (hXiMem _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ hOneLeBound hNormXiLe⟩ _ r (sum_abs_upper_tail_zsmul_le M ha)).1
  have hScaledA := hMemA9 ((M : ℤ) • a)
  rw [truncated_theta_smul_eq hM, ← hy] at this hScaledA
  rw [hEDef15, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have hProdMem2 : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ integralClosureSubring T := mul_mem hw.mem_adjoin (mul_mem (natCast_mem _ _) (pow_mem hw.mem_adjoin Y))
  rw [← (hψ _ (mul_mem hw.mem_adjoin (FrobeniusProjectiveFiltration.rational_hull_of_integral hScaledMem))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, FrobeniusProjectiveFiltration.val_mul52 ψ (hψ _ hProdMem2).1 hScaledA, (hψ _ hProdMem2).2, FrobeniusProjectiveFiltration.val_mul52 φ hw.mem_adjoin (mul_mem (natCast_mem _ _)
    (pow_mem hw.mem_adjoin Y)), FrobeniusProjectiveFiltration.val_mul52 φ (natCast_mem _ _) (pow_mem hw.mem_adjoin Y), FrobeniusProjectiveFiltration.valuation_pow2 φ hw.mem_adjoin, FrobeniusProjectiveFiltration.val_natCast2, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hXAux) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at hOneLeBound
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]
end MixedShimura2.Special2.K
end
section
namespace MixedShimura2.Special2.K
open Matrix Complex Siegel2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion Control encodedChartWitness one_le_two_pow2)
open Siegel2.uniformHeightOrSubspace.I (boundedPoly_prod)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem height_assembly (hyPolar : ThetaTorsionAxiomsStatement) (theta_values_galois_transform : GaloisThetaActionStatement) (aut : F.domainAutomorphismProperties) : FieldGenerationStatement := by
  intro g r M m n lv R₀ hB₀ hg₀ hr₀ hnBound hm₀ _
  classical
  have M0 := pos_of_level_witness lv
  obtain ⟨E, hEDef17, hE⟩ := integral_denominator_bound hyPolar r
  let boundFn : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (PreservesUpper g r M) + g + X) * E
  let q := Fintype.card (SymplecticIndex (g + r) × SymplecticIndex (g + r))
  have hPolyBounded : GrowthBounds.PolyBoundedBy _ boundFn := ((((((((GrowthBounds.PolyBoundedBy.const 2).mul (GrowthBounds.PolyBoundedBy.id2.mul GrowthBounds.PolyBoundedBy.id2)).add ((GrowthBounds.PolyBoundedBy.const 2).mul GrowthBounds.PolyBoundedBy.id2)).add (GrowthBounds.PolyBoundedBy.const 1)).add
    (GrowthBounds.PolyBoundedBy.const _)).add (GrowthBounds.PolyBoundedBy.const g)).add GrowthBounds.PolyBoundedBy.id2).mul (GrowthBounds.PolyBoundedBy.const E))
  have b1 := (GrowthBounds.PolyBoundedBy.const 32).mul (GrowthBounds.PolyBoundedBy.id2.pow 2)
  have b2 := (GrowthBounds.PolyBoundedBy.const (8 * M ^ 2)).mul (b1.pow q)
  obtain ⟨c, hcPos, hc⟩ := GrowthBounds.PolyBoundedBy.ex <| (((((hPolyBounded.add (GrowthBounds.PolyBoundedBy.const 1)).add (GrowthBounds.PolyBoundedBy.id2.mul hPolyBounded)).add ((((GrowthBounds.PolyBoundedBy.const 2).mul GrowthBounds.PolyBoundedBy.id2).add (GrowthBounds.PolyBoundedBy.const 3)).mul
    hPolyBounded)).add GrowthBounds.PolyBoundedBy.id2).add (GrowthBounds.PolyBoundedBy.id2.mul (b1.mul (b2.mul b2)))).add ((GrowthBounds.PolyBoundedBy.const (m + 1)).add ((GrowthBounds.PolyBoundedBy.const 2).mul
      ((((GrowthBounds.PolyBoundedBy.const 4).mul GrowthBounds.PolyBoundedBy.id2).pow (g + g)).mul ((((GrowthBounds.PolyBoundedBy.const 8).mul GrowthBounds.PolyBoundedBy.id2).add (GrowthBounds.PolyBoundedBy.const 1)).pow r))))
  have hZpBound := ZilberPink3.R.card_paired_coord_index_le hB₀ hg₀ hr₀ hnBound
  have hqLeTower : q ≤ GrowthBounds.E 2 R₀ := ZilberPink3.R.card_symplectic_index_sq_le (hB₀.E 1) (ZilberPink3.R.add_le_E_one hB₀ hg₀ hr₀)
  refine ⟨c, (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 2) hB₀ ?_) (by norm_num); rw [hcPos, hEDef17]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)), ?_⟩
  clear hcPos hEDef17 hZpBound hqLeTower
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨hTwoLeX, hNPos, ⟨Q, sQ, ratIntEquiv⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, hSupMax, hSplit, hWeightedSum⟩, ok⟩
  have c1 := hc X hTwoLeX
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have relativeMass := odd.pos
  obtain ⟨hOk, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have w0 : w ≠ 0 ∧ diagonalEqualizer T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨hNPos.basis.1.ne_zero 0, diagonalEqualizer.coord3 0⟩, ⟨one_ne_zero, diagonalEqualizer.one2.mono zero_le_one le_rfl⟩]
  let U : Bool → AuxVar2 (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have hCondSpec : ∀ b, cond b G.T' G.T ∈ siegelBlockMatrices g r ∧ MixedShimura2.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.embed2 (MixedShimura2.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = hom_isSaturated_mono l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (hWeightedSum c).1, fun a => (sU a).1⟩, ⟨s2, hSupMax, fun c => (hWeightedSum c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : BoundedWittIndex l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (hCondSpec b).1 (hCondSpec b).2.1 _ L T ξ G.j
    _ w N X _ (boundFn X) (hCondSpec b).2.2.1 hNPos.pos hNPos.le hNPos.hs w0.1 w0.2 (by omega)
    (by simpa only [← ratIntEquiv] using exists_covering_polynomial_relation ty sQ le_rfl b) le_rfl l a _ relativeMass (sum_abs_upper_coord_le ha) ((hCondSpec b).2.2.2 a)
  generalize boundFn X = Y at hU c1
  have hZetaMem : ∀ k, G.ζ l k ∈ integralHull T := fun k => FrobeniusProjectiveFiltration.mem_integral_hull_iff.2 fun O _ => by
    obtain ⟨O, rfl⟩ := ValuationGaloisDescent.exists_valuationSubring_comap2 G.j O
    exact ValuationSubring.mem_comap.2 (hOk k ▸ root_of_unity_mem_valuation relativeMass k O)
  have int : ∀ b a, BoundedWittIndex l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ integralHull T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (FrobeniusProjectiveFiltration.var_mem_integral_hull T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (baseKernel T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | BoundedWittIndex l a} ∪ G.U' l '' {a | BoundedWittIndex l a})
  have hCountable4 : ∀ E : IntermediateField (baseKernel T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, FrobeniusProjectiveFiltration.var_mem_adjoin T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have hPos13 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hNPos.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × AuxBoxIndex g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if BoundedWittIndex l (boxIndexToAuxVar p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (boxIndexToAuxVar p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (baseKernel T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (baseKernel T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (baseKernel T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, hOk, hOk, FrobeniusInputs.rootOfUnity_eq_ex_pow, FrobeniusInputs.rootOfUnity_eq_ex_pow, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, BoundedWittIndex l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := exists_box_representative2 relativeMass (theta_axioms_of_mem hyPolar relativeMass c₀ (hCondSpec b).1 (hCondSpec b).2.1) ha
        rw [← hOk, ← (hCondSpec b).2.2.2, ← (hCondSpec b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero w0.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero hPos13)))
          (pow_ne_zero _ w0.1)) (mul_assoc w _ _ ▸ hCountable4 E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ hPos13 (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (hCountable4 (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (baseKernel T) L := hNPos.basis.isAlgebraic_field
  have fd : FiniteDimensional (baseKernel T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨hZetaMem, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have hPlaceLPos : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨hPlaceLPos.ne'⟩
    have pr := FrobeniusInputs.isPrimitiveRoot_ex_inv hPlaceLPos
    have hCountable4 : Countable (baseKernel T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have hCountable : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (baseKernel T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (baseKernel T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | BoundedWittIndex l a} ∪ G.U' l '' {a | BoundedWittIndex l a})
    have e : G.K l T ξ = K.restrictScalars (baseKernel T) := by
      rw [IntermediateField.adjoin_adjoin_left, PairedEvaluationData.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have hFinDimBase : FiniteDimensional (baseKernel T) K := fd
    have hFinDim : FiniteDimensional E K := Module.Finite.right (baseKernel T) E K
    have rk := FrobeniusInputs.finrank_le_card_of_embedding_labels (D := Fin (32 * l ^ 2) × extendedDegree g r M l × extendedDegree g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = slotDegree c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = slotDegree c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := FrobeniusInputs.exists_complex_aut_extending aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := exists_galois_slot_formula theta_values_galois_transform hyPolar lv relativeMass s1 n1 (σ := s) (hSplit ▸ fx _) fun c => (hWeightedSum c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := exists_galois_slot_formula      theta_values_galois_transform hyPolar lv relativeMass s2 hSupMax (σ := s) (hSplit ▸ fx _) fun c => (hWeightedSum c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, hOk, FrobeniusInputs.rootOfUnity_eq_ex_pow, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (baseKernel T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have b1 : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have b2 : Fintype.card (extendedDegree g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b1 _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (hNPos.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul b1 (Nat.mul_le_mul b2 b2)))
  · intro l' hl'
    obtain ⟨hOkLeft, hOkRight⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right relativeMass
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [hOk, hOkLeft, intToComplex, intToComplex]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, bounded_witt_index_smul ha p, G.j.injective (by rw [(sU _).1, (hOkRight _).1, truncated_theta_smul_eq p0])⟩))
    · exact sub _ (.inr ⟨_, bounded_witt_index_smul ha p, G.j.injective (by rw [(sU _).2, (hOkRight _).2, truncated_theta_smul_eq p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (hNPos.hs i).mono (by omega) ((Control.htPos2 X).le (by omega))
    · refine diagonalEqualizer.mono (D := 0) (B := 1) ⟨hZetaMem 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (one_le_two_pow2 _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← FrobeniusProjectiveFiltration.valuation_pow2 φ (FrobeniusProjectiveFiltration.rational_hull_of_integral (hZetaMem 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, hOk, root_of_unity_pow_eq_one2 relativeMass, map_one]), FrobeniusProjectiveFiltration.val_one2]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((Control.htPos2 _).le (by omega))
      · exact diagonalEqualizer.topPath (by positivity)
end MixedShimura2.Special2.K
end
