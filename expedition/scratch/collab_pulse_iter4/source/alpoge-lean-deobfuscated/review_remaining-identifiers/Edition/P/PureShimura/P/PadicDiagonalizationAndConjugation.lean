/- Reading edition
Simultaneously diagonalizes integer-eigenvalue matrices, transports structure under change
of basis, and proves closure of p-adic integral matrices, supporting conjugation of
bounded p-adic subgroups into a uniform bound.
-/

import P.PureShimura.S.SymplecticGrowthAndTorusBounds
import P.PureShimura.R.RegularElementsAndCongruenceSpans
set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.TriBits
open Matrix Set PureShimura2.FiniteGrowthAlgebra.evalSup Filter Topology
open IsNilpotent (exp)
open E (UniformResiduesBelowDepth FormAlgebra toPadicSquareMatrix)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A A' : LinearAdMaps n K} {B B' g ω ε T : SquareMatrix n K} {h s y : Vec2 n K}
theorem right_independent_of_basis_change {κ : Type} {W : κ → Submodule K (Vec2 n K)} (t : ⨆ k, W k = ⊤) : ∃ B B' : SquareMatrix n K, B * B' = 1 ∧ ∀ b, ∃ k, B *ᵥ Pi.single b 1 ∈ W k := by
  rw [Submodule.iSup_eq_span] at t
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (⋃ k, (W k : Set (Vec2 n K)))
  have e : n = Module.finrank K (Submodule.span K (⋃ k, (W k : Set (Vec2 n K)))) := by rw [t]; simp
  obtain ⟨B', q⟩ := (linearIndependent_cols_iff_isUnit (A := (of (f ∘ Fin.cast e))ᵀ).1 (f2.comp _ (Fin.cast_injective e))).exists_right_inv
  exact ⟨_, B', q, fun b => by rw [mulVec_single_one]; exact mem_iUnion.1 (f1 (Fin.cast e b))⟩
theorem exists_diagonal_intertwiner (k : ∀ b, ∃ c : ℤ, T *ᵥ B *ᵥ Pi.single b 1 = (c : K) • B *ᵥ Pi.single b 1) : ∃ c, B * hDist7 K c = T * B := by
  choose c hc using k
  exact ⟨c, Matrix.ext_of_mulVec_single fun b => by rw [← mulVec_mulVec, ← mulVec_mulVec, hc, hDist7, diagonal_mulVec_single2, mulVec_smul]⟩
theorem WeightControlled.commute_iff (t : WeightControlled T) : ∃ B B' c, B * B' = 1 ∧ B * hDist7 K c = T * B :=
  let ⟨B, B', e, k⟩ := right_independent_of_basis_change t; let ⟨c, f⟩ := exists_diagonal_intertwiner fun b => (k b).imp fun _ => Module.End.mem_eigenspace_iff.1; ⟨B, B', c, e, f⟩
theorem WeightControlled.gen (t : WeightControlled T) {μ : K} (a : y ∈ Module.End.maxGenEigenspace T.mulVecLin μ) : ∃ c : ℤ, T *ᵥ y = (c : K) • y := by
  obtain ⟨B, B', c, e, f⟩ := t.commute_iff
  obtain ⟨k, a⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 a
  obtain ⟨w, rfl⟩ : ∃ w, y = B *ᵥ w := ⟨B' *ᵥ y, by rw [mulVec_mulVec, e, one_mulVec]⟩
  have : ∀ k : ℕ, ((T.mulVecLin - μ • 1 : Module.End K _) ^ k) (B *ᵥ w) = B *ᵥ fun b => (c b - μ) ^ k * w b := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, LinearMap.smul_apply,
        Module.End.one_apply, ← mulVec_smul, ← mulVec_sub]
      congr 1; funext b
      rw [Pi.sub_apply, hDist7, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; ring
  have z := congrArg (B' *ᵥ ·) ((this k).symm.trans a)
  simp only [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, mulVec_zero] at z
  have q : ∀ b, w b ≠ 0 → (c b : K) = μ := fun b p => sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 (congrFun z b)).resolve_right p)).1
  by_cases w0 : w = 0
  · exact ⟨0, by simp [w0]⟩
  obtain ⟨b, p⟩ := Function.ne_iff.1 w0
  exact ⟨c b, by rw [mulVec_mulVec, ← f, ← mulVec_mulVec, mem_weightSpace_iff_diag_mulVec.1 (show w ∈ IsIrreducibleClosed K c {c b} from fun a r => by_contra fun t =>
    r (Int.cast_injective ((q a t).trans (q b p).symm))), mulVec_smul]⟩
theorem IsNondegenerateLieBracket.exists_common_diagonalization (l : IsNondegenerateLieBracket A) (h : Vec2 n K) : ∃ B B' : SquareMatrix n K, B * B' = 1 ∧ ∀ s, IsKernelCompatible A h s → ∃ c, B * hDist7 K c = A s * B := by
  have hh : A h *ᵥ h = 0 := funext fun a => self_eq_neg.1 (congrFun (l.alt h h) a)
  obtain ⟨B, B', e, k⟩ := right_independent_of_basis_change (Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo
    (fun s : {s // IsKernelCompatible A h s} => (A s.1).mulVecLin) (fun s t μ => Module.End.mapsTo_maxGenEigenspace_of_comm (LinearMap.ext fun v => by
      show A t.1 *ᵥ A s.1 *ᵥ v = A s.1 *ᵥ A t.1 *ᵥ v
      rw [mulVec_mulVec, mulVec_mulVec, sub_eq_zero.1 ((l.monoElt _ _).symm.trans (by
        rw [t.2.2 s.1 (by rw [l.alt, s.2.2 h hh, neg_zero]), map_zero]))]) μ)
    fun s => eq_top_iff.2 (s.2.1.ge.trans (iSup_le fun i => le_iSup_of_le (i : K) Module.End.eigenspace_le_maxGenEigenspace)))
  exact ⟨B, B', e, fun s p => exists_diagonal_intertwiner fun b => let ⟨_, q⟩ := k b; p.1.gen ((Submodule.mem_iInf _).1 q ⟨s, p⟩)⟩
def powAct (e : B * B' = 1) : SquareMatrix n K →+* SquareMatrix n K where
  toFun g := B' * g * B
  map_one' := by rw [mul_one, mul_eq_one_comm.1 e]
  map_mul' a b := by rw [mul_assoc (B' * a), ← mul_assoc B, ← mul_assoc B, e, one_mul, mul_assoc, mul_assoc, mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]
section
variable {e : B * B' = 1}
theorem pow_act_apply (g) : powAct e g = B' * g * B := rfl
theorem pow_act_mulVec (g y) : powAct e g *ᵥ B' *ᵥ y = B' *ᵥ g *ᵥ y := by rw [pow_act_apply, mulVec_mulVec, mul_assoc, e, mul_one, mulVec_mulVec]
theorem conj_conj_eq_self {e' : B' * B = 1} (g) : powAct e' (powAct e g) = g := by rw [pow_act_apply, pow_act_apply, ← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]
variable (e)
include e
theorem mulVec_mulVec_cancel (y : Vec2 n K) : B *ᵥ B' *ᵥ y = y := by rw [mulVec_mulVec, e, one_mulVec]
theorem exists_eq_mulVec (x : Vec2 n K) : ∃ y, x = B' *ᵥ y := ⟨_, (mulVec_mulVec_cancel (mul_eq_one_comm.1 e) x).symm⟩
theorem inj {y' : Vec2 n K} (z : B' *ᵥ y = B' *ᵥ y') : y = y' := by rw [← mulVec_mulVec_cancel e y, z, mulVec_mulVec_cancel e]
theorem eq_zero_of_mulVec_eq_zero2 (z : B' *ᵥ y = 0) : y = 0 := inj e (z.trans (mulVec_zero _).symm)
variable (A A') in
def UniformPowerComparison : Prop := ∀ y, A' (B' *ᵥ y) = powAct e (A y)
theorem exists_conjugated_structure (A : LinearAdMaps n K) : ∃ A', UniformPowerComparison A A' e := ⟨mulLeftLin B' (rightMulAction2 B (hP5 B A)), fun y => by rw [leftMulOp_apply, rightMulOp_apply, precompOp_apply, mulVec_mulVec_cancel e, pow_act_apply, mul_assoc]⟩
variable {e} (ρ : UniformPowerComparison A A' e)
include ρ
theorem UniformPowerComparison.symm (e' : B' * B = 1) : UniformPowerComparison A' A e' := fun x => by rw [← mulVec_mulVec_cancel e' x, ρ, conj_conj_eq_self, mulVec_mulVec_cancel e']
theorem UniformPowerComparison.map10 (a : harm A g) : harm A' (powAct e g) := fun x => by
  obtain ⟨y, rfl⟩ := exists_eq_mulVec e x; rw [pow_act_mulVec, ρ, ρ, ← map_mul, ← map_mul, a]
theorem UniformPowerComparison.map_mem6 (a : ω ∈ bracketCentralizer A) : powAct e ω ∈ bracketCentralizer A' := mem_centralizer_iff3.2 fun x => by
  obtain ⟨y, rfl⟩ := exists_eq_mulVec e x; rw [ρ, ← map_mul, ← map_mul, mem_centralizer_iff3.1 a]
theorem UniformPowerComparison.mem6 (a : g ∈ SymplecticGrowth A ε) : powAct e g ∈ SymplecticGrowth A' (powAct e ε) := ⟨unipotentMonoid_induction (P := fun g => powAct e g ∈ rowProfile A') (by rw [map_one]; exact one_mem _)
  (fun z p => Submonoid.subset_closure ⟨B' *ᵥ z, by rw [ρ]; exact ⟨p.map _, p.map_exp _⟩⟩) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) a.1,
  by rw [← map_one (powAct e), ← map_sub, ← map_mul, a.2]⟩
theorem UniformPowerComparison.monomialDominance (a : IsKernelCompatible A h s) : IsKernelCompatible A' (B' *ᵥ h) (B' *ᵥ s) := by
  obtain ⟨C, C', c, p, q⟩ := a.1.commute_iff
  refine ⟨weightControlled_of_conj_diag (g := B' * C) (g' := C' * B) (c := c) (by rw [mul_assoc, ← mul_assoc C, p, one_mul, mul_eq_one_comm.1 e]) (by
    rw [ρ, pow_act_apply, mul_assoc, q, mul_assoc, ← mul_assoc B, e, one_mul, mul_assoc]), fun x z => ?_⟩
  obtain ⟨y, rfl⟩ := exists_eq_mulVec e x
  rw [ρ, pow_act_mulVec] at z ⊢
  rw [a.2 y (eq_zero_of_mulVec_eq_zero2 e z), mulVec_zero]
theorem UniformPowerComparison.la (l : IsNondegenerateLieBracket A) : IsNondegenerateLieBracket A' := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x z => ?_⟩ <;> obtain ⟨x, rfl⟩ := exists_eq_mulVec e x
  · obtain ⟨y, rfl⟩ := exists_eq_mulVec e y; rw [ρ, ρ, pow_act_mulVec, pow_act_mulVec, l.alt, mulVec_neg]
  · obtain ⟨y, rfl⟩ := exists_eq_mulVec e y; rw [ρ, pow_act_mulVec, ρ, ρ, l.monoElt, map_sub (powAct e), map_mul (powAct e), map_mul (powAct e)]
  · rw [l.nd x fun y => by rw [← z (B' *ᵥ y), ρ, ρ, ← map_mul (powAct e), pow_act_apply, trace_mul_cycle, e, one_mul], mulVec_zero]
end
theorem commute_of_rational_centralizer {Λ : LieLattice2 n} (a : ∀ α : SquareMatrix n ℚ, (∀ z, α * ad Λ ℚ z = ad Λ ℚ z * α) → g * α.map Rat.cast = α.map Rat.cast * g)
    (w : ω ∈ bracketCentralizer (L.adLinear Λ K)) : Commute ω g := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have m : ∀ (φ : K →ₗ[ℚ] ℚ) (q : ℚ) x, φ (q * x) = q * φ x := fun φ q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  rw [show ω = ∑ i ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support, b i • (ω.map (b.coord i)).map Rat.cast from
    Matrix.ext fun s t => by
      rw [Matrix.sum_apply, ← b.linearCombination_repr (ω s t), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (s, t))) _ (by simp)]
      exact Finset.sum_congr rfl fun i _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Commute.sum_left _ _ _ fun i _ => Commute.smul_left (a _ fun z => Matrix.ext fun s t => ?_).symm _
  have e : L.adLinear Λ K (fun i => (z i : K)) = (ad Λ ℚ z).map Rat.cast := Matrix.ext fun s t => by
    rw [← L.ad_eq_ad_linear]; simp [ad, Matrix.sum_apply]
  have := congrArg (b.coord i) (partitionEntropy (e ▸ mem_centralizer_iff3.1 w fun i => (z i : K)) s t)
  simp only [Matrix.mul_apply, map_sum, map_apply, mul_comm (ω _ _), m] at this ⊢
  rw [this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end

variable {p : ℕ} [Fact p.Prime]
theorem exists_conjugate_bounded (ex : SubdataAndModularForms.sl2TripleExpIdentities) (fx : BoundedSubgroupConjugation) {A : LinearAdMaps n ℚ_[p]} {ε : SquareMatrix n ℚ_[p]} {h : Vec2 n ℚ_[p]} (l : IsNondegenerateLieBracket A) (t : WeightControlled (A h)) (lieCenter : ε ∈ bracketCentralizer A)
    (idem : ε * ε = ε) (fix : ε *ᵥ h = h) (kerFixedField : ∀ ω ∈ bracketCentralizer A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0)
    (exists_iterated_contraction : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span ℚ_[p] {v | ∃ ω ∈ bracketCentralizer A, ∃ s, IsKernelCompatible A h s ∧ v = ω *ᵥ s})
    (G : Subgroup (SquareMatrix n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, harm A g.1 ∧ ∀ ω ∈ bracketCentralizer A, Commute ω g.1)
    (g2 : ∀ g : (SquareMatrix n ℚ_[p])ˣ, g.1 ∈ SymplecticGrowth A ε → g ∈ G) (hComp10 : ∀ g ∈ G, EntriesBounded2 1 ((1 - ε) * g.1)) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, EntriesBounded2 R g.1) → ∃ x ∈ SymplecticGrowth A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, EntriesBounded2 C (x * g.1 * x') := by
  obtain ⟨B, B', e, k⟩ := l.exists_common_diagonalization h
  have e' := mul_eq_one_comm.1 e
  obtain ⟨A', ρ⟩ := exists_conjugated_structure e A
  have ρ' := ρ.symm e'
  have hSolMap : ∀ s, IsKernelCompatible A h s → ∃ c, A' (B' *ᵥ s) = hDist7 _ c := fun s q => (k s q).imp fun c f => by
    rw [ρ, pow_act_apply, mul_assoc, ← f, ← mul_assoc, e', one_mul]
  obtain ⟨d, hd⟩ := hSolMap h ⟨t, fun _ => id⟩
  have σ : SubFamily A' (powAct e ε) (B' *ᵥ h) d := by
    refine ⟨ρ.la l, hd, ρ.map_mem6 lieCenter, by rw [← map_mul, idem], by rw [pow_act_mulVec, fix], fun ω w y a b c => ?_, fun y a b => ?_, fun y a => ?_⟩ <;>
      obtain ⟨y, rfl⟩ := exists_eq_mulVec e y
    · rw [← conj_conj_eq_self (e := e') (e' := e) ω] at c ⊢
      rw [pow_act_mulVec] at a c
      rw [← map_mul, kerFixedField _ (ρ'.map_mem6 w) y (inj e a) (fun z => b (by rw [z, mulVec_zero])) (eq_zero_of_mulVec_eq_zero2 e c), map_zero]
    · rw [ρ] at b
      rw [pow_act_mulVec] at a b
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span B'.mulVecLin (exists_iterated_contraction y (inj e a) (eq_zero_of_mulVec_eq_zero2 e b)))
      rintro _ ⟨_, ⟨ω, w, s, q, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨_, ρ.map_mem6 w, _, ρ.monomialDominance q, (pow_act_mulVec ω s).symm⟩
    · exact hSolMap y (by simpa only [mulVec_mulVec_cancel e] using ρ'.monomialDominance a)
  obtain ⟨c, b⟩ := boundedFamily_iff_exists_bound.1 (TwistedWronskianAutomorphy.const (ι := Unit) B)
  obtain ⟨c', b'⟩ := boundedFamily_iff_exists_bound.1 (TwistedWronskianAutomorphy.const (ι := Unit) B')
  obtain ⟨φ, p1⟩ : ∃ φ : (SquareMatrix n ℚ_[p])ˣ →* (SquareMatrix n ℚ_[p])ˣ, ∀ g, (φ g).1 = powAct e' g.1 := ⟨Units.map (powAct e').toMonoidHom, fun _ => rfl⟩
  obtain ⟨ψ, hPsiEq⟩ : ∃ φ : (SquareMatrix n ℚ_[p])ˣ →* (SquareMatrix n ℚ_[p])ˣ, ∀ g, (φ g).1 = powAct e g.1 := ⟨Units.map (powAct e).toMonoidHom, fun _ => rfl⟩
  have p2 : ∀ g, g.1 = powAct e (φ g).1 := fun g => by rw [p1, conj_conj_eq_self]
  have hPowActMem : ∀ x ∈ SymplecticGrowth A' (powAct e ε), powAct e' x ∈ SymplecticGrowth A ε := fun x q => by have := ρ'.mem6 q; rwa [conj_conj_eq_self] at this
  have hPowActCoeff : ∀ {R g}, EntriesBounded2 R g → EntriesBounded2 (n * (n * (c' * R) * c)) (powAct e g) := fun q => coeffValLe_mul3 (coeffValLe_mul3 (b' ()) q) (b ())
  obtain ⟨C, hC⟩ := σ.exists_uniform_bounded_conj_of_subgroup ex fx (G.comap φ) (fun g q => by
      rw [p2 g]
      refine ⟨ρ.map10 (g1 _ q).1, fun ω w => ?_⟩
      rw [← conj_conj_eq_self (e := e') (e' := e) ω]
      exact ((g1 _ q).2 _ (ρ'.map_mem6 w)).map (powAct e))
    (fun g q => g2 (φ g) (by rw [p1]; exact hPowActMem _ q)) (boundedFamily_iff_exists_bound.2 ⟨n * (n * (c' * 1) * c), fun g => by
      rw [p2 g.1, ← map_one (powAct e), ← map_sub, ← map_mul]
      exact hPowActCoeff (hComp10 _ g.2)⟩)
  refine ⟨n * (n * (c * C) * c'), fun Δ q ⟨R, r⟩ => ?_⟩
  obtain ⟨x, x1, x', scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := hC (Δ.comap φ) (Subgroup.comap_mono q) ⟨n * (n * (c' * R) * c), fun g a => by rw [p2 g]; exact hPowActCoeff (r _ a)⟩
  refine ⟨powAct e' x, hPowActMem x x1, powAct e' x', by rw [← map_mul, scaled_C_zero_add_beta_le_C_zero_aux, map_one], fun g a => ?_⟩
  rw [← conj_conj_eq_self (e := e) (e' := e') g.1, ← map_mul, ← map_mul, ← hPsiEq]
  exact coeffValLe_mul3 (coeffValLe_mul3 (b ()) (cubic_constant_bound_le_n (ψ g) (by
    rwa [Subgroup.mem_comap, show φ (ψ g) = g from Units.ext (by rw [p1, hPsiEq, conj_conj_eq_self])]))) (b' ())
theorem coeff_val_le_one_mul {a b : SquareMatrix n ℚ_[p]} (s : EntriesBounded2 1 a) (t : EntriesBounded2 1 b) : EntriesBounded2 1 (a * b) := mul_mem13 (S := PadicInt.subring p) s t
theorem coeff_val_le_one_add {a b : SquareMatrix n ℚ_[p]} (s : EntriesBounded2 1 a) (t : EntriesBounded2 1 b) : EntriesBounded2 1 (a + b) := fun i j => (PadicInt.subring p).add_mem (s i j) (t i j)
theorem coeff_val_le_one_one : EntriesBounded2 1 (1 : SquareMatrix n ℚ_[p]) := fun i j => by rw [one_apply]; split_ifs <;> simp
theorem eventually_coeff_val_le_one_sub {F : SquareMatrix n ℚ_[p] → SquareMatrix n ℚ_[p]} {x} (c : ContinuousAt F x) : ∀ᶠ g in 𝓝 x, EntriesBounded2 1 (F g - F x) :=
  eventually_all.2 fun i => eventually_all.2 fun j => (Metric.tendsto_nhds.1 (((continuous_apply_apply i j).tendsto _).comp c) 1
    one_pos).mono fun _ q => ((dist_eq_norm _ _).symm.trans_lt q).le
theorem local_lift_of_symplectic_diag (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) {D : Datum2} (s : W.isIrreducibleDatum D) : E.SourceSlot D := fun a z => by
  obtain ⟨⟨U, c1, c2, hConnSpec⟩, -⟩ := exists_iterated_contraction D
  obtain ⟨t, y, -⟩ := hConnSpec _ (mem_connectedComponentIn D.mem)
  rcases s.2 U fun x v q => by
    obtain ⟨u, p, w, r, rfl⟩ := Submodule.mem_sup.1 (show x ∈ U ⊔ D.lieCenter U by rw [c1.sup_eq_top]; trivial)
    rw [L.ad_add, add_mulVec, L.ad_mul_vec_antisymm w, L.mem_centralizer_iff2.1 r v q, neg_zero, add_zero]
    exact t.1.2.1 u p v q with rfl | rfl
  · exact (s.1 ((L.realSpan_le_iff (W := ⊥)).2 (fun x q => by rw [(Submodule.mem_bot ℚ).1 q]; exact funext fun _ => Rat.cast_zero) y)).elim
  · exact (Submodule.eq_bot_iff _).1 (eq_bot_of_top_isCompl c1) a ((c2 a).2 z)

theorem ad_single_eq_structure_constant {Λ : LieLattice2 n} {R : Type} [CommRing R] (i) : ad Λ R (Pi.single i 1) = (Λ.c i).map (Int.cast : ℤ → R) := by simp [ad, Pi.single_apply]
theorem padic_conjugation_assembly (ex : SubdataAndModularForms.sl2TripleExpIdentities) (fx : BoundedSubgroupConjugation) (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) : ConjugationBoundOfFrame := by
  intro D p _ M ε hFirstAssum hSecondAssum cp _ ⟨⟨idem, lieCenter, hCentral⟩, be⟩ _ ⟨h, fix, t, sp⟩
  have l : IsNondegenerateLieBracket (L.adLinear D.L ℚ_[p]) := ⟨L.ad_mul_vec_antisymm, L.ad_bracket_eq_commutator, fun y z => auxNode (L.killing_det_ne_zero D.mem) fun x => (L.killing_eq_trace_ad_mul x y).trans (z x)⟩
  have ce : ε ∈ bracketCentralizer (L.adLinear D.L ℚ_[p]) := mem_centralizer_iff3.2 fun x => (lieCenter x).symm
  have c1 := sub_mem (one_mem _) ce
  have hIdemCompl : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, idem, one_mul, sub_self, sub_zero]
  have hComplCoeff : EntriesBounded2 1 (1 - ε) := fun i j => (PadicInt.subring p).sub_mem (coeff_val_le_one_one i j) (be i j)
  have hMulClosed : ∀ {a b : SquareMatrix D.n ℚ_[p]}, Commute (1 - ε) a → EntriesBounded2 1 ((1 - ε) * a) → EntriesBounded2 1 ((1 - ε) * b) → EntriesBounded2 1 ((1 - ε) * (a * b)) := fun c s t => by
    have := coeff_val_le_one_mul s t
    rwa [mul_assoc, ← mul_assoc _ (1 - ε), ← c.eq, ← mul_assoc, ← mul_assoc, hIdemCompl, mul_assoc] at this
  have hFixedOfInv : ∀ {x x' : SquareMatrix D.n ℚ_[p]}, (1 - ε) * x = 1 - ε → x * x' = 1 → (1 - ε) * x' = 1 - ε := fun a b => by
    conv_lhs => rw [← a, mul_assoc, b, mul_one]
  let G : Subgroup (SquareMatrix D.n ℚ_[p])ˣ :=
    { carrier := {g | (harm (L.adLinear D.L ℚ_[p]) g.1 ∧ ∀ ω ∈ bracketCentralizer (L.adLinear D.L ℚ_[p]), Commute ω g.1) ∧ EntriesBounded2 1 ((1 - ε) * g.1) ∧ EntriesBounded2 1 ((1 - ε) * g⁻¹.1)}
      one_mem' := ⟨⟨l.segmentProfile (one_mem _), fun ω _ => .one_right ω⟩, coeff_val_le_one_mul hComplCoeff coeff_val_le_one_one, coeff_val_le_one_mul hComplCoeff coeff_val_le_one_one⟩
      mul_mem' := fun a b => ⟨⟨a.1.1.mul b.1.1, fun ω w => (a.1.2 ω w).mul_right (b.1.2 ω w)⟩, hMulClosed (a.1.2 _ c1) a.2.1 b.2.1,
        hMulClosed (b.1.2 _ c1).units_inv_right b.2.2 a.2.2⟩
      inv_mem' := fun {g} a => ⟨⟨a.1.1.inv2 g.mul_inv, fun ω w => (a.1.2 ω w).units_inv_right⟩, a.2.2, a.2.1⟩ }
  obtain ⟨C, hC⟩ := exists_conjugate_bounded ex fx l t ce idem fix (fun ω w y a b c => Matrix.ext_of_mulVec_single fun j => by
      rw [← mulVec_mulVec, zero_mulVec]
      refine (hCentral.2 (y := LinearMap.ker ω.mulVecLin ⊓ LinearMap.range ε.mulVecLin) ⟨fun z => b ((Submodule.eq_bot_iff _).1 z y ⟨c, y, a⟩),
        eq_top_iff.2 (le_iInf₂ ?_)⟩ inf_le_right ⟨_, rfl⟩).1
      rintro _ ⟨q, v, rfl⟩ x -
      refine ⟨?_, ad D.L _ v *ᵥ x, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (l.apply_mulVec_centralizer ce v).symm)⟩
      show ω *ᵥ L.adLinear D.L ℚ_[p] (ε *ᵥ v) *ᵥ x = 0
      rw [mulVec_mulVec, ← l.apply_mulVec_centralizer w, show ω *ᵥ ε *ᵥ v = 0 from q, map_zero, zero_mulVec])
    (fun b x y => Submodule.span_mono (by
      rintro _ ⟨ω, w, s, s1, -, s2, rfl⟩
      refine ⟨_, mem_centralizer_iff3.2 fun x => ?_, s, ⟨s1, s2⟩, rfl⟩
      rw [eq_sum_single_smul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, show L.adLinear D.L ℚ_[p] (Pi.single i 1) = E.TorsionApproximation.ratMatrixCastHom _ (ad D.L ℚ (Pi.single i 1)) by
        rw [← L.ad_eq_ad_linear, ad_single_eq_structure_constant, ad_single_eq_structure_constant]; ext; simp]
      exact congrArg _ ((map_mul (E.TorsionApproximation.ratMatrixCastHom _) _ ω).symm.trans ((congrArg _ (w _).symm).trans (map_mul (E.TorsionApproximation.ratMatrixCastHom _) ω _)))) (sp b x y))
    G (fun _ a => a.1) (fun g a => ⟨⟨l.segmentProfile a.1, fun ω => centralizer_commute_unipotentMonoid a.1⟩, a.2.symm ▸ hComplCoeff, (hFixedOfInv a.2 g.mul_inv).symm ▸ hComplCoeff⟩) fun _ a => a.2.1
  refine ⟨D.n * (D.n * (1 * C) * 1), fun 𝒞 R a => ?_⟩
  obtain ⟨x, x1, x', scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := hC 𝒞 (fun g q => ⟨⟨(a g q).1.2, fun ω => commute_of_rational_centralizer (a g q).2.1⟩, (a g q).2.2, (a _ (inv_mem q)).2.2⟩) R
  have cl : x ∈ (E.TorsionApproximation.modular_uniform_below_budget p D M).topologicalClosure := unipotentMonoid_induction (P := (· ∈ (E.TorsionApproximation.modular_uniform_below_budget p D M).topologicalClosure)) (one_mem _)
    (fun z k => (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun η q => by
      obtain ⟨α, s, r⟩ := approximate_nilpotent_ad_exp D p M z (local_lift_of_symplectic_diag exists_iterated_contraction hFirstAssum) (by omega) cp k η q
      exact ⟨_, ⟨α, s, rfl⟩, (dist_pi_lt_iff q).2 fun i => (dist_pi_lt_iff q).2 fun j => (dist_eq_norm' _ _).trans_lt (r i j)⟩)
    (fun _ _ => mul_mem) x1.1
  have ci : ContinuousAt Inv.inv x := continuousAt_matrix_inv x (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_det_of_right_inverse scaled_C_zero_add_beta_le_C_zero_aux).ne_zero)
  obtain ⟨_, ⟨β, s, rfl⟩, r1, r2, hNearSpec, hNearAux⟩ := ((mem_closure_iff_frequently.1 cl).and_eventually ((eventually_coeff_val_le_one_sub continuousAt_id).and ((eventually_coeff_val_le_one_sub ci).and
    ((eventually_coeff_val_le_one_sub (F := (· * x')) (continuousAt_id.mul continuousAt_const)).and (eventually_coeff_val_le_one_sub (F := fun g => x * g⁻¹) (continuousAt_const.mul ci)))))).exists
  obtain ⟨-, β', -, i, -⟩ := (E.TorsionApproximation.mem_congruence_iff2 (Fact.out : p.Prime).pos).1 s
  have iq : (E.TorsionApproximation.ratMatrixCastHom ℚ_[p] β)⁻¹ = toPadicSquareMatrix β⁻¹ := by
    rw [inv_eq_right_inv i]; exact inv_eq_right_inv ((map_mul (E.TorsionApproximation.ratMatrixCastHom _) β β').symm.trans (by rw [i, map_one]))
  simp only [iq, inv_eq_right_inv scaled_C_zero_add_beta_le_C_zero_aux, scaled_C_zero_add_beta_le_C_zero_aux, id] at r1 r2 hNearSpec hNearAux
  have hShiftCoeff : ∀ {a b : SquareMatrix D.n ℚ_[p]}, (1 - ε) * b = 1 - ε → EntriesBounded2 1 (a - b) → EntriesBounded2 1 (ε + (1 - ε) * a) := fun q r => by
    convert coeff_val_le_one_add coeff_val_le_one_one (coeff_val_le_one_mul hComplCoeff r) using 1; rw [mul_sub, q]; abel
  refine ⟨β, ⟨s, hShiftCoeff x1.2 r1, hShiftCoeff (hFixedOfInv x1.2 scaled_C_zero_add_beta_le_C_zero_aux) r2⟩, fun g q => ?_⟩
  convert coeffValLe_mul3 (coeffValLe_mul3 (coeff_val_le_one_add hNearSpec coeff_val_le_one_one) (cubic_constant_bound_le_n g q)) (coeff_val_le_one_add hNearAux coeff_val_le_one_one) using 1
  have hLeftInv : ∀ a, x' * (x * a) = a := fun a => by rw [← mul_assoc, mul_eq_one_comm.1 scaled_C_zero_add_beta_le_C_zero_aux, one_mul]
  simp only [sub_add_cancel, mul_assoc, hLeftInv]
  rfl

end PureShimura2.GeometricPointStabilizers.TriBits
