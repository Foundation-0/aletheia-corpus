/- Reading edition
Studies elements of the unipotent monoid fixing the complement of an idempotent,
nonvanishing of projected minors for centralizer elements, and conjugation of bounded
p-adic subgroups into uniformly bounded position.
-/

import P.PureShimura.G.GradedLieBlocksAndUnipotentMonoid
import P.PureShimura.G.GeometricStabilizerLieReduction
set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.TriBits
open Matrix Set PureShimura2.FiniteGrowthAlgebra.evalSup
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : LinearAdMaps n K} {g g' ω ω' ε : SquareMatrix n K} {h s : Vec2 n K} {c d : Fin n → ℤ}
variable (A ε) in
def SymplecticGrowth : Set (SquareMatrix n K) := {x | x ∈ rowProfile A ∧ (1 - ε) * x = 1 - ε}
variable (K d) in
abbrev supportProjection : SquareMatrix n K := indicator2 K fun a => d a ≠ 0
theorem restrictedDet_smul (t : K) (g : SquareMatrix n K) : compressionDet (supportProjection K d) (t • g) = t ^ (Finset.univ.filter fun a => d a ≠ 0).card * compressionDet (supportProjection K d) g := by
  rw [← one_mul g, ← smul_mul_assoc, compress_mul indicator_mul_self (Or.inl (by rw [mul_smul_comm, mul_one, smul_mul_assoc, indicator_mul_self])), one_mul, compressionDet,
    mul_smul_comm, mul_one, smul_mul_assoc, indicator_mul_self, show t • supportProjection K d + (1 - supportProjection K d) = diagonal fun a => if d a ≠ 0 then t else 1 by
      ext a b; by_cases e : a = b <;> by_cases f : d b = 0 <;> simp [indicator2, e, f], det_diagonal, Finset.prod_ite]
  simp
variable (A) in
def AdmissibleSubspaceSequence {t : K} (t0 : t ≠ 0) : AddSubgroup (Fin n → ℤ) where
  carrier := {c | tau2 t c ∈ rowProfile A}
  zero_mem' := show tau2 t 0 ∈ rowProfile A from tau_zero (n := n) t ▸ one_mem _
  add_mem' := fun {a b} p q => show tau2 t (a + b) ∈ rowProfile A from tau_mul t0 a b ▸ mul_mem p q
  neg_mem' := fun {a} p => by
    obtain ⟨g, q, r⟩ := exists_right_inverse_mem p
    rwa [← left_inv_eq_right_inv (by rw [tau_mul t0, neg_add_cancel, tau_zero] : tau2 t (-a) * tau2 t a = 1) r] at q
variable (σ : SubFamily A ε h d)
include σ
theorem SubFamily.eq : ε * supportProjection K d = supportProjection K d := Matrix.ext_of_mulVec_single fun b => by
  rw [← mulVec_mulVec, supportProjection, indicator2, diagonal_mulVec_single2]
  split_ifs with f
  · rw [one_smul, σ.proj_mulVec_of_weight_ne_zero (single_mem_weightPoly b) f]
  · rw [zero_smul, mulVec_zero]
theorem SubFamily.proj_mul_centralizer_eq_mul_proj (w : ω ∈ bracketCentralizer A) : supportProjection K d * ω = supportProjection K d * ω * supportProjection K d :=
  indicator_mul_eq_sandwich fun a b p q => σ.toIsNondegenerateLieBracket.centralizer_mem_block_zero w σ.self_mem_weights.1 a b (by rwa [not_not.1 q, sub_zero])
theorem SubFamily.realMatrix (w : ω ∈ bracketCentralizer A) : ω * supportProjection K d = supportProjection K d * ω * supportProjection K d :=
  mul_indicator_eq_sandwich fun a b p q => σ.toIsNondegenerateLieBracket.centralizer_mem_block_zero w σ.self_mem_weights.1 a b (by rwa [not_not.1 p, zero_sub, mem_singleton_iff, neg_eq_zero])
theorem SubFamily.mem6 (k : g ∈ rowProfile A) (z : ∀ a b, d a = 0 → d b = 0 → (g - 1) a b = 0) : g ∈ SymplecticGrowth A ε := by
  have e1 : (1 - ε) * (1 - supportProjection K d) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.eq, one_mul, sub_self, sub_zero]
  have e2 : (1 - supportProjection K d) * (1 - ε) = 1 - ε := by rw [sub_mul, one_mul, mul_sub, σ.proj_mul_centralizer_eq_mul_proj σ.lieCenter, ← σ.realMatrix σ.lieCenter, σ.eq, mul_one, sub_self, sub_zero]
  have hComplIdem : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.idem, one_mul, sub_self, sub_zero]
  have hComplSandwich : (1 - supportProjection K d) * (g - 1) * (1 - supportProjection K d) = 0 := Matrix.ext fun a b => by
    rw [supportProjection, indicator2, ← diagonal_one, diagonal_sub, mul_diagonal, diagonal_mul, diagonal_one]
    by_cases p : d a = 0 <;> by_cases q : d b = 0 <;> simp [p, q, z, -Matrix.sub_apply]
  refine ⟨k, sub_eq_zero.1 ?_⟩
  rw [← mul_sub_one, ← hComplIdem, mul_assoc, ((centralizer_commute_unipotentMonoid k (sub_mem (one_mem _) σ.lieCenter)).sub_right (.one_right _)).eq]
  calc _ = (1 - ε) * (1 - supportProjection K d) * ((g - 1) * ((1 - supportProjection K d) * (1 - ε))) := by rw [e1, e2]
    _ = (1 - ε) * ((1 - supportProjection K d) * (g - 1) * (1 - supportProjection K d)) * (1 - ε) := by simp only [mul_assoc]
    _ = 0 := by rw [hComplSandwich, mul_zero, zero_mul]
theorem SubFamily.projMinor_ne_zero_of_centralizer (w : ω ∈ bracketCentralizer A) (z : ω * supportProjection K d ≠ 0) : compressionDet (supportProjection K d) ω ≠ 0 := fun e => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
  have e1 := congrArg (supportProjection K d *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, indicator_mul_self, mul_one, sub_self, add_zero, mulVec_zero] at e1
  rw [add_mulVec, e1, zero_add, sub_mulVec, one_mulVec, sub_eq_zero] at e
  rw [← σ.realMatrix w, ← mulVec_mulVec, ← e] at e1
  exact z (by rw [← σ.eq, ← mul_assoc, σ.kerFixedField ω w v (by rw [e, mulVec_mulVec, σ.eq]) v0 e1, zero_mul])
theorem SubFamily.mem_block_zero_of_fixes (a : harm A g) (f : ∀ s, IsKernelCompatible A h s → g *ᵥ s = s) (p : c ∈ extendedDegree A d) : g ∈ Condition K c {0} := by
  obtain ⟨s, k, e⟩ := σ.monomialDominance p
  exact mem_block_zero_of_commute_diag (by rw [← e, a, f s k])
theorem SubFamily.exists_centralizer_family_multiplicative (ex : SubdataAndModularForms.sl2TripleExpIdentities) (a1 : harm A g) (e : g * g' = 1) (a2 : ∀ ω ∈ bracketCentralizer A, Commute ω g) (f : ∀ s, IsKernelCompatible A h s → g *ᵥ s = s) :
    ∃ ω : Fin n → SquareMatrix n K, (∀ a, ω a ∈ bracketCentralizer A ∧ compressionDet (supportProjection K d) (ω a) ≠ 0 ∧ (d a = 0 → ω a = 1) ∧ g *ᵥ ε *ᵥ Pi.single a 1 = ω a *ᵥ ε *ᵥ Pi.single a 1) ∧
      ∀ i a b, A (Pi.single i 1) a b ≠ 0 → compressionDet (supportProjection K d) (ω a) = compressionDet (supportProjection K d) (ω i) * compressionDet (supportProjection K d) (ω b) := by
  have l := σ.toIsNondegenerateLieBracket
  have hCommute : ∀ ω ∈ bracketCentralizer A, ∀ y, g *ᵥ ω *ᵥ y = ω *ᵥ g *ᵥ y := fun ω w y => by rw [mulVec_mulVec, ← (a2 ω w).eq, mulVec_mulVec]
  have hIdemApply : ∀ y, ε *ᵥ ε *ᵥ y = ε *ᵥ y := fun y => by rw [mulVec_mulVec, σ.idem]
  have : ∀ a, ∃ ω ∈ bracketCentralizer A, compressionDet (supportProjection K d) ω ≠ 0 ∧ (d a = 0 → ω = 1) ∧ ∀ y ∈ LaurentPoly A d (· a), g *ᵥ ε *ᵥ y = ω *ᵥ ε *ᵥ y := fun a => by
    by_cases z : d a = 0
    · refine ⟨1, one_mem _, by rw [minorDet_one indicator_mul_self]; exact one_ne_zero, fun _ => rfl, fun y p => ?_⟩
      rw [one_mulVec]
      exact Submodule.span_induction (p := fun v _ => g *ᵥ v = v) (by rintro _ ⟨ω, w, s, k, rfl⟩; rw [hCommute ω w, f s k]) (mulVec_zero _)
        (fun _ _ _ _ p q => by rw [mulVec_add, p, q]) (fun _ _ _ p => by rw [mulVec_smul, p])
        (σ.exists_iterated_contraction _ (hIdemApply y) (by rw [mulVec_centralizer_comm σ.lieCenter, σ.mulVec_eq_zero_iff_mem_weight_zero.2 (z ▸ mem_weightSpace_iff.1 p d σ.self_mem_weights), mulVec_zero]))
    have r := (σ.exists_root_of_pow_eq ex one_ne_zero z).1
    obtain ⟨ω, w, q⟩ := r _ (mulVec_mem_of_block_zero (fun c => σ.mem_block_zero_of_fixes a1 f) (single_mem_weightPoly a))
    refine ⟨ω, w, σ.projMinor_ne_zero_of_centralizer w fun y => ?_, fun y => (z y).elim, fun y p => ?_⟩
    · have := congrArg (fun B => g' *ᵥ B *ᵥ Pi.single a 1) y
      simp only [← mulVec_mulVec, indicator2, diagonal_mulVec_single2, if_pos z, one_smul, ← q, zero_mulVec, mulVec_zero] at this
      rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec] at this
      simpa using this
    · obtain ⟨φ, u, v⟩ := r y p
      rw [σ.proj_mulVec_of_weight_ne_zero p z, v, hCommute φ u, q, l.centralizer_mulVec_comm u w]
  choose ω hWidthBound hPointMem12 hPointEq9 hPointSpec12 using this
  refine ⟨ω, fun a => ⟨hWidthBound a, hPointMem12 a, hPointEq9 a, hPointSpec12 a _ (single_mem_weightPoly a)⟩, fun i a b z => ?_⟩
  by_cases k : d i = 0 ∧ d b = 0
  · rw [hPointEq9 i k.1, hPointEq9 b k.2, hPointEq9 a (by rw [σ.self_mem_weights.1 i a b z, k.1, k.2, add_zero]), minorDet_one indicator_mul_self, one_mul]
  have hBasisMem : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ LaurentPoly A d (· a) := bracket_mem_weightSpace_add (single_mem_weightPoly i) (single_mem_weightPoly b) fun c p => (p.1 i a b z).symm
  have y2 : ε *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := (not_and_or.1 k).elim
    (fun k => by rw [mulVec_mulVec, ← l.apply_mulVec_centralizer σ.lieCenter, σ.proj_mulVec_of_weight_ne_zero (single_mem_weightPoly i) k]) fun k => by rw [← mulVec_centralizer_comm σ.lieCenter, σ.proj_mulVec_of_weight_ne_zero (single_mem_weightPoly b) k]
  have hProjInvariant : A (ε *ᵥ Pi.single i 1) *ᵥ ε *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := by
    rw [l.apply_mulVec_centralizer σ.lieCenter, ← mulVec_mulVec, mulVec_centralizer_comm σ.lieCenter, y2, y2]
  have hProjApply := a1.monoElt (ε *ᵥ Pi.single i 1) (ε *ᵥ Pi.single b 1)
  rw [hPointSpec12 i _ (single_mem_weightPoly i), hPointSpec12 b _ (single_mem_weightPoly b), l.apply_mulVec_centralizer (hWidthBound i), ← mulVec_mulVec, mulVec_centralizer_comm (hWidthBound b), hProjInvariant, ← y2, hPointSpec12 a _ hBasisMem, y2, mulVec_mulVec _ (ω i),
    ← sub_eq_zero, ← sub_mulVec] at hProjApply
  have := σ.kerFixedField _ (sub_mem (hWidthBound a) (mul_mem (hWidthBound i) (hWidthBound b))) _ y2 (fun y => z (by simpa using congrFun y a)) hProjApply
  rw [sub_mul, sub_eq_zero] at this
  have q : ∀ ω, compressionDet (supportProjection K d) (ω * ε) = compressionDet (supportProjection K d) ω := fun ω => by rw [compressionDet, mul_assoc, mul_assoc, σ.eq, compressionDet, mul_assoc]
  rw [← q, this, q, compress_mul indicator_mul_self (Or.inl (σ.proj_mul_centralizer_eq_mul_proj (hWidthBound i)))]
theorem SubFamily.apply_mulVec_eq_hDist_comp (a : harm A g) (e : g * g' = 1) (z : g *ᵥ h = h) {f : Fin n → Fin n} (p : ∀ a, g a (f a) ≠ 0) (k : IsKernelCompatible A h s)
    (q : A s = hDist7 K c) : A (g *ᵥ s) = hDist7 K (c ∘ f) := by
  have r := a s
  rw [q] at r
  obtain ⟨c', q'⟩ := σ.commute_iff _ ⟨weightControlled_of_conj_diag e r, fun b y => by
    have : A h *ᵥ g' *ᵥ b = 0 := by
      rw [← one_mulVec (A h *ᵥ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a.monoElt, z, mulVec_mulVec b, e, one_mulVec, y, mulVec_zero]
    rw [← one_mulVec b, ← e, ← mulVec_mulVec, ← a.monoElt, k.2 _ this, mulVec_zero]⟩
  rw [q'] at r ⊢
  refine congrArg _ (funext fun s => ?_)
  have := partitionEntropy r s (f s)
  rw [hDist7, hDist7, mul_diagonal, diagonal_mul, mul_comm] at this
  exact (Int.cast_injective (mul_right_cancel₀ (p s) this)).symm
end
theorem coeffValLe_mul3 {K : Type} [NormedField K] {a b : SquareMatrix n K} {c c' : ℝ} (p : EntriesBounded2 c a) (q : EntriesBounded2 c' b) : EntriesBounded2 (n * (c * c')) (a * b) := fun i j => by
  rw [Matrix.mul_apply]
  simpa using norm_sum_le_of_le Finset.univ fun k _ => norm_mul_le_of_le (p i k) (q k j)

variable {p : ℕ} [Fact p.Prime] {A : LinearAdMaps n ℚ_[p]} {ε : SquareMatrix n ℚ_[p]} {h : Vec2 n ℚ_[p]} {d : Fin n → ℤ} (σ : SubFamily A ε h d) (ex : SubdataAndModularForms.sl2TripleExpIdentities)
include σ ex
theorem SubFamily.tor {ι : Type} {m m' : ι → SquareMatrix n ℚ_[p]} (a : ∀ i, harm A (m i) ∧ m i * m' i = 1 ∧ (∀ ω ∈ bracketCentralizer A, Commute ω (m i)) ∧
    ∀ s, IsKernelCompatible A h s → m i *ᵥ s = s) (b : TwistedWronskianAutomorphy fun i => (1 - ε) * m i) :
    ∃ c : ι → Fin n → ℤ, (∀ i, tau2 (p : ℚ_[p]) (c i) ∈ SymplecticGrowth A ε) ∧ TwistedWronskianAutomorphy fun i => tau2 (p : ℚ_[p]) (-c i + -c i) * m i := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : ∀ a, ∃ η ∈ extendedDegree A d, η ∈ AdmissibleSubspaceSequence A p0 ∧ ∀ c ∈ extendedDegree A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b ∧ (∑ b, η b * η b = 0 → c a = 0) :=
    fun a => by
      by_cases z : d a = 0
      · exact ⟨0, zero_mem _, zero_mem _, fun c q => by simp [q.2 a z]⟩
      obtain ⟨η, hFirstBound20, hSecondBound20, hThirdBound5, hFourthBound4⟩ := (σ.exists_root_of_pow_eq ex p0 z).2
      exact ⟨η, hFirstBound20, hThirdBound5, fun c q => ⟨hFourthBound4 c q, fun y => by
        have := (Finset.sum_mul_self_eq_zero_iff _ _).1 y a (Finset.mem_univ a); omega⟩⟩
  choose η h1 h2 h3 using this
  obtain ⟨C, hC⟩ := exists_translate_bounded_below _ η h1 (fun c q a => h3 a c q) (Finset.univ.filter fun a => d a ≠ 0).card
  choose ω hWidthBound hPointMem12 using fun i => σ.exists_centralizer_family_multiplicative ex (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2
  choose k hk using fun i => hC (fun a => (compressionDet (supportProjection _ d) (ω i a)).valuation) ⟨fun s a b z => by
    simp only [hPointMem12 i s a b z, Padic.valuation_mul (hWidthBound i s).2.1 (hWidthBound i b).2.1], fun a z => by
      simp only [(hWidthBound i a).2.2.1 z, minorDet_one indicator_mul_self, Padic.valuation_one]⟩
  have c1 : ∀ i, ∑ a, k i a • η a ∈ extendedDegree A d := fun i => sum_mem fun a _ => zsmul_mem (h1 a) _
  have c2 : ∀ i, ∑ a, k i a • η a ∈ AdmissibleSubspaceSequence A p0 := fun i => sum_mem fun a _ => zsmul_mem (h2 a) _
  obtain ⟨c, hc⟩ : ∃ c : ι → Fin n → ℤ, ∀ i, ∑ a, k i a • η a = c i := ⟨_, fun _ => rfl⟩
  simp only [hc] at c1 c2 hk
  refine ⟨c, fun i => σ.mem6 (c2 i) fun s t y _ => by simp [tau2, diagonal_apply, one_apply, (c1 i).2 s y], fun s t => ?_⟩
  have e : ∀ i, (tau2 (p : ℚ_[p]) (-c i + -c i) * m i) s t = (p : ℚ_[p]) ^ (-(2 * c i t)) * m i s t := fun i => by
    rw [tau2, diagonal_mul]
    by_cases y : c i s - c i t = 0
    · rw [Pi.add_apply, Pi.neg_apply, sub_eq_zero.1 y, two_mul, neg_add]
    · rw [σ.mem_block_zero_of_fixes (a i).1 (a i).2.2.2 (c1 i) s t y, mul_zero, mul_zero]
  have f := fun i => congrFun (hWidthBound i t).2.2.2 s
  simp only [e]
  by_cases z : d t = 0
  · convert add_mem (const_mem_bounded2 (ε s t)) (b s t) using 2 with i
    have := f i
    rw [(hWidthBound i t).2.2.1 z, one_mulVec, mulVec_mulVec, ← ((a i).2.2.1 ε σ.lieCenter).eq, mulVec_single_one, mulVec_single_one] at this
    rw [(c1 i).2 t z, Pi.add_apply]
    beta_reduce
    rw [sub_mul, one_mul, Matrix.sub_apply, show (ε * m i) s t = ε s t from this]
    simp
  have hCardNe := Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ t, z⟩ : t ∈ Finset.univ.filter fun a => d a ≠ 0)
  have q : ∀ ω, compressionDet (supportProjection ℚ_[p] d) (ω * supportProjection _ d) = compressionDet (supportProjection _ d) ω := fun ω => by rw [compressionDet, mul_assoc, mul_assoc, indicator_mul_self, compressionDet, mul_assoc]
  convert hCompact2 ((bracketCentralizer A).toSubmodule.map (LinearMap.mulRight ℚ_[p] (supportProjection _ d))) (δ := compressionDet (supportProjection _ d)) (Continuous.matrix_det
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const)) hCardNe restrictedDet_smul
    (by rintro _ ⟨x, x1, rfl⟩ y; exact (q x).trans_ne (σ.projMinor_ne_zero_of_centralizer x1 y)) (g := fun i => (p : ℚ_[p]) ^ (-(2 * c i t)) • (ω i t * supportProjection _ d))
    (fun i => Submodule.smul_mem _ _ ⟨_, (hWidthBound i t).1, rfl⟩) ⟨p ^ C, fun i => ?_⟩ s t using 2 with i
  · have := f i
    rw [σ.proj_mulVec_of_weight_ne_zero (single_mem_weightPoly t) z, mulVec_single_one, mulVec_single_one] at this
    beta_reduce
    rw [Matrix.smul_apply, supportProjection, indicator2, mul_diagonal, if_pos z, mul_one, show m i s t = ω i t s t from this, smul_eq_mul]
  have y := pow_ne_zero (Finset.univ.filter fun a => d a ≠ 0).card (zpow_ne_zero (-(2 * c i t)) p0)
  have := hk i hCardNe t
  show ‖compressionDet _ _‖ ≤ _
  rw [restrictedDet_smul, q, Padic.norm_eq_zpow_neg_valuation (mul_ne_zero y (hWidthBound i t).2.1), Padic.valuation_mul y (hWidthBound i t).2.1, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p]
  exact zpow_le_zpow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos) (by linarith)
theorem SubFamily.exists_uniform_bounded_conj_of_subgroup (fx : BoundedSubgroupConjugation) (G : Subgroup (SquareMatrix n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, harm A g.1 ∧ ∀ ω ∈ bracketCentralizer A, Commute ω g.1)
    (g2 : ∀ g : (SquareMatrix n ℚ_[p])ˣ, g.1 ∈ SymplecticGrowth A ε → g ∈ G) (hComp10 : TwistedWronskianAutomorphy fun g : G => (1 - ε) * g.1.1) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, EntriesBounded2 R g.1) → ∃ x ∈ SymplecticGrowth A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, EntriesBounded2 C (x * g.1 * x') := by
  have l := σ.toIsNondegenerateLieBracket
  have un : ∀ x ∈ SymplecticGrowth A ε, ∃ g : G, g.1.1 = x := fun x a => let ⟨y, _, e⟩ := exists_right_inverse_mem a.1
    ⟨⟨⟨x, y, e, mul_eq_one_comm.1 e⟩, g2 _ a⟩, rfl⟩
  obtain ⟨P, u, u', m, v, v', fin, bu, bv, c⟩ := l.hundred_le_lam σ.inducedMap G (fun g a => (g1 g a).1) fun j z s => by
    have k := (isNilpotent_single_of_weight_ne_zero σ.self_mem_weights.1 z).smul s
    obtain ⟨g, e⟩ := un _ ⟨exp_smul_mem_unipotentMonoid (isNilpotent_single_of_weight_ne_zero σ.self_mem_weights.1 z) s, by
      obtain ⟨c, e, -⟩ := exp_mulVec_of_sq_nilpotent k
      have : (1 - ε) * s • A (Pi.single j 1) = 0 := by rw [mul_smul_comm, sub_mul, one_mul, ← l.apply_mulVec_centralizer σ.lieCenter, σ.proj_mulVec_of_weight_ne_zero (single_mem_weightPoly j) z, sub_self, smul_zero]
      rw [e, mul_add, mul_add, ← mul_assoc, ← mul_assoc, this, mul_one, zero_mul, zero_mul, add_zero, add_zero]⟩
    exact ⟨g.1, g.2, by rw [e, map_smul]⟩
  choose U hU using fun g => un _ (σ.mem6 (Submonoid.subset_closure (l.exists_exp_of_nilpotent (c g).hu.1 (isNilpotent_of_mem_negative_block (c g).hu.2.1))) fun a b y z =>
    (c g).hu.2.1 a b (by simp [y, z]))
  choose V hV using fun g => un _ (σ.mem6 (Submonoid.subset_closure (l.exists_exp_of_nilpotent (c g).hWitness.1 (isNilpotent_of_mem_negative_block (c g).hWitness.2.1))) fun a b y z =>
    (c g).hWitness.2.1 a b (by simp [y, z]))
  have hm : ∀ g : G, harm A g.1.1 := fun g => (g1 _ g.2).1
  have hMulInv : ∀ g : G, g.1.1 * g⁻¹.1.1 = 1 := fun g => g.1.mul_inv
  have hMulVal : ∀ a b : G, (a * b).1.1 = a.1.1 * b.1.1 := fun _ _ => rfl
  have hFixed : ∀ g, ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 *ᵥ h = h := fun g => by
    have e : ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 = m g := by
      rw [hMulVal, hMulVal, (c g).eq, hV, ← hU, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (hMulInv _), one_mul, mul_assoc, mul_eq_one_comm.1 (c g).hWitness.2.2,
        mul_one]
    generalize (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w at e
    have : w.1.1 * A h = A h * w.1.1 := by
      rw [e, σ.inducedMap]; ext a b
      rw [hDist7, mul_diagonal, diagonal_mul]
      by_cases z : d a = d b
      · rw [z, mul_comm]
      · rw [(c g).hm a b z, mul_zero, zero_mul]
    exact sub_eq_zero.1 (l.inj (by rw [map_sub, sub_eq_zero]; exact w.1.isUnit.mul_right_cancel ((hm w h).symm.trans this)))
  have : ∀ f : Fin n → Fin n, ∃ r : G, ∀ w : G, w.1.1 *ᵥ h = h → (∀ a, w.1.1 a (f a) ≠ 0) → ∀ s, IsKernelCompatible A h s → (r⁻¹ * w).1.1 *ᵥ s = s :=
    fun f => by
      by_cases k : ∃ r : G, r.1.1 *ᵥ h = h ∧ ∀ a, r.1.1 a (f a) ≠ 0
      · obtain ⟨r, r1, r2⟩ := k
        refine ⟨r, fun w a b s k => ?_⟩
        obtain ⟨c, q⟩ := σ.commute_iff s k
        rw [hMulVal, ← mulVec_mulVec, show w.1.1 *ᵥ s = r.1.1 *ᵥ s from sub_eq_zero.1 (l.inj (by
          rw [map_sub, σ.apply_mulVec_eq_hDist_comp (hm w) (hMulInv w) a b k q, σ.apply_mulVec_eq_hDist_comp (hm r) (hMulInv r) r1 r2 k q, sub_self])), mulVec_mulVec,
          mul_eq_one_comm.1 (hMulInv r), one_mulVec]
      · exact ⟨1, fun w a b => (k ⟨w, a, b⟩).elim⟩
  choose r hr using this
  have : ∀ (w : G) a, ∃ b, w.1.1 a b ≠ 0 := fun w a => by
    by_contra! z
    have := partitionEntropy (hMulInv w) a a
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun b _ => by rw [z, zero_mul], one_apply_eq] at this
    exact zero_ne_one this
  choose f hf using this
  obtain ⟨w, hw⟩ : ∃ w : G → G, ∀ g, (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w g := ⟨_, fun _ => rfl⟩
  simp only [hw] at hFixed
  obtain ⟨t, t1, t2⟩ := σ.tor ex (m := fun g => ((r (f (w g)))⁻¹ * w g).1.1) (fun g => ⟨hm _, hMulInv _, (g1 _ (Subtype.mem _)).2,
    hr _ _ (hFixed g) (hf _)⟩) fun a b => let ⟨C, e⟩ := hComp10 a b; ⟨C, fun g => e _⟩
  choose T hT using fun g => un _ (t1 g)
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have bi : ∀ {F : G → G}, TwistedWronskianAutomorphy (fun g => (F g).1.1) → TwistedWronskianAutomorphy fun g => (F g)⁻¹.1.1 := fun b => l.bounded_inverses_of_bounded_automorphisms (fun _ => hm _) (fun _ => hMulInv _) b
  obtain ⟨a, b, hBoundA, hBoundB, e⟩ : ∃ a b : G → G, TwistedWronskianAutomorphy (fun g => (a g).1.1) ∧ TwistedWronskianAutomorphy (fun g => (b g).1.1) ∧ ∀ g, g = a g * T g ^ 2 * b g := by
    refine ⟨fun g => (P g).1⁻¹ * U g * r (f (w g)), fun g => (T g)⁻¹ * (T g)⁻¹ * ((r (f (w g)))⁻¹ * w g) * (V g)⁻¹ * (P g).2⁻¹,
      ((bi (.fin (fin.image fun q => q.1.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)).mul (funext hU ▸ bu)).mul
        (.fin (finite_range fun f => (r f).1.1) fun g => ⟨_, rfl⟩), TwistedWronskianAutomorphy.mul (TwistedWronskianAutomorphy.mul ?_ (bi (funext hV ▸ bv)))
        (bi (.fin (fin.image fun q => q.2.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)), fun g => ?_⟩
    · convert t2 using 2 with g
      rw [← tau_mul p0, left_inv_eq_right_inv (by rw [hT, tau_mul p0, neg_add_cancel, tau_zero] : tau2 _ (-t g) * (T g).1.1 = 1) (hMulInv _)]
      rfl
    · beta_reduce
      generalize r (f (w g)) = R
      rw [← hw]; group
  obtain ⟨C1, hFirstBound20⟩ := boundedFamily_iff_exists_bound.1 hBoundA
  obtain ⟨boundInvA, hSecondBound20⟩ := boundedFamily_iff_exists_bound.1 (bi hBoundA)
  obtain ⟨boundB, hThirdBound5⟩ := boundedFamily_iff_exists_bound.1 hBoundB
  obtain ⟨boundInvB, hFourthBound4⟩ := boundedFamily_iff_exists_bound.1 (bi hBoundB)
  obtain ⟨C, hC⟩ := fx _ n G (max (max C1 boundInvA) (max boundB boundInvB)) fun g k => ⟨_, (a ⟨g, k⟩).2, _, (T ⟨g, k⟩).2, _, (b ⟨g, k⟩).2,
    hT _ ▸ isDiag_diagonal _, congrArg Subtype.val (e ⟨g, k⟩), fun i j => le_max_of_le_left (le_max_of_le_left (hFirstBound20 _ i j)),
    fun i j => le_max_of_le_left (le_max_of_le_right (hSecondBound20 _ i j)), fun i j => le_max_of_le_right (le_max_of_le_left (hThirdBound5 _ i j)),
    fun i j => le_max_of_le_right (le_max_of_le_right (hFourthBound4 _ i j))⟩
  refine ⟨n * (n * (n * (boundInvB * boundInvA) * C) * (n * (C1 * boundB))), fun Δ k R => ?_⟩
  obtain ⟨z, hzMem, hzProp⟩ := hC Δ k R
  obtain ⟨y, rfl⟩ : ∃ y : G, z = y⁻¹.1 := ⟨⟨z, hzMem⟩⁻¹, rfl⟩
  obtain ⟨x, x1, hxProp⟩ := (hm (b y)⁻¹).segmentProfile (hMulInv _) (mul_mem (t1 y).1 (t1 y).1)
  have e1 : ((b y)⁻¹ * (T y * T y) * b y).1.1 = x := by rw [hMulVal, hMulVal, hMulVal, hT, hxProp, mul_assoc, mul_eq_one_comm.1 (hMulInv _), mul_one]
  refine ⟨_, ⟨e1 ▸ x1, ?_⟩, _, hMulInv ((b y)⁻¹ * (T y * T y) * b y), fun g q => ?_⟩
  · have cm := fun g : G => ((g1 _ g.2).2 _ (sub_mem (one_mem _) σ.lieCenter)).eq
    rw [hMulVal, hMulVal, hMulVal, hT, ← mul_assoc, ← mul_assoc, cm, mul_assoc _ (1 - ε), ← mul_assoc (1 - ε), (t1 y).2, (t1 y).2, mul_assoc, cm,
      ← mul_assoc, mul_eq_one_comm.1 (hMulInv _), one_mul]
  · convert coeffValLe_mul3 (coeffValLe_mul3 (coeffValLe_mul3 (hFourthBound4 y) (hSecondBound20 y)) (hzProp g q)) (coeffValLe_mul3 (hFirstBound20 y) (hThirdBound5 y)) using 1
    have : ∀ a T b x : G, b⁻¹ * (T * T) * b * x * (b⁻¹ * (T * T) * b)⁻¹ =
        b⁻¹ * a⁻¹ * ((a * T ^ 2 * b)⁻¹⁻¹ * x * (a * T ^ 2 * b)⁻¹) * (a * b) := fun a T b x => by
      simp only [pow_two, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    have := this (a y) (T y) (b y) ⟨g, k q⟩
    rw [← e y] at this
    exact congrArg (fun g : G => g.1.1) this

end PureShimura2.GeometricPointStabilizers.TriBits
