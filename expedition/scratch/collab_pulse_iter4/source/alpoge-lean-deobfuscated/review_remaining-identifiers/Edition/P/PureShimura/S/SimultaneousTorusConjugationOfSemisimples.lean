/- Reading edition
Shows that semisimple elements and commuting semisimple families can be conjugated into a
torus by an algebraic conjugator, with Galois twists landing in the normalizer, assuming
separability input.
-/

import P.PureShimura.T.TorusCentralizersInSemisimpleLie
import P.PureShimura.C.CharpolyTrailingDegreeAndEigenvalueBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryField
open Matrix PureShimura2.L PureShimura2.LatticeModel FiniteGrowthAlgebra
open Transfer4 (WeightedLieData)

variable {n l : ℕ} {H : WeightedLieData n l} (σ : Std H)
include σ
theorem mem_fieldClosure_of_diagonal_ad {w : SquareMatrix n ℂ} (hm : harm H.L w) {y y' d} (e : w *ᵥ y = y') (c : y ∈ supportedOn2 H ℂ {0}) (a : ad H.L ℂ y' = diagonal d)
    (r : ∀ i, H.wt i ≠ 0 → d i ≠ 0) : w ∈ PrimeFieldClosure2 H ℂ {0} := fun z p i q => by
  obtain ⟨t, ht⟩ := σ.ad_weight_zero_eq_diagonal c
  have := congrFun (hm.monoElt y z) i
  rw [e, a, mulVec_diagonal, show ad H.L ℂ y *ᵥ z = 0 from funext fun j => by
    rw [ht, degree4, mulVec_diagonal]
    exact mul_eq_zero.2 ((eq_or_ne (H.wt j) 0).imp (fun s => by simp [s, dotProduct]) (p j)), mulVec_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (r i q)
theorem withinBounds_top_of_charZero (c : ℕ) (k : Type) [Field k] [CharZero k] : withinBounds c (⊤ : Subring k) :=
  ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
open Classical in
theorem exists_conj_diagonal_of_semisimple (hSignSq : FiniteGrowthAlgebra.tripleNormLimit) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {x : Vec2 n k} (s : IsSemisimpleMatrix (structureMatrix3 H.L.c k x)) :
    ∃ r ∈ G H ⊤ (⊤ : Subring k), ∃ r' ∈ G H ⊤ (⊤ : Subring k), r * r' = 1 ∧ r *ᵥ x ∈ supportedOn2 H k {0} ∧ ∃ t, ad H.L k (r *ᵥ x) = degree4 H t ∧
      l ≤ (structureMatrix3 H.L.c k x).charpoly.natTrailingDegree ∧ ((structureMatrix3 H.L.c k x).charpoly.natTrailingDegree ≤ l →
        ∀ i, H.wt i ≠ 0 → (fun j => (H.wt i j : k)) ⬝ᵥ t ≠ 0) := by
  obtain ⟨c, -, hc⟩ := hSignSq n l H σ
  have γ := (std_properties σ k).1
  obtain ⟨r, r1, r2⟩ := (hc ⊤ k (withinBounds_top_of_charZero σ c k)).2.1 x s
  rw [K_eq_G_top γ.two] at r1
  obtain ⟨r', hPowLe45, hRespectsZero, hAdjoint⟩ := γ.G_le_units r1
  obtain ⟨t, ht⟩ := σ.ad_weight_zero_eq_diagonal r2
  have q := trailingDegree_charpoly_eq_card_zero (A := structureMatrix3 H.L.c k x) hAdjoint (show ad H.L k x * r' = r' * degree4 H t by
    rw [← ht, harm.ad_mulVec_eq_conj (γ.mem_lieAut_of_mem_G r1).2 hRespectsZero, ← mul_assoc, ← mul_assoc, hAdjoint, one_mul])
  have u : (Finset.univ.filter fun i => H.wt i = 0) ⊆ Finset.univ.filter fun i => (fun j => (H.wt i j : k)) ⬝ᵥ t = 0 :=
    Finset.monotone_filter_right _ fun i _ p => by simp [p, dotProduct]
  rw [q]
  exact ⟨r, r1, r', hPowLe45, hRespectsZero, r2, t, ht, σ.rank.ge.trans (Finset.card_le_card u), fun p i a b => a (Finset.mem_filter.1
    ((Finset.eq_of_subset_of_card_le u (p.trans σ.rank.ge)).ge (Finset.mem_filter.2 ⟨Finset.mem_univ i, b⟩))).2⟩
theorem exists_algebraic_torus_conj_of_diagonalizable (hSignSq : FiniteGrowthAlgebra.tripleNormLimit) (F : Subfield ℂ) (g : SquareMatrix n F) (hg : g.map (algebraMap F ℂ) ∈ G H ⊤ (⊤ : Subring ℂ)) {P P' d} (e : P * P' = 1)
    (f : g.map (algebraMap F ℂ) * P = P * diagonal d) : ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧
      ∀ b ∈ G H ⊤ (⊤ : Subring ℂ), (∀ v, g.map (algebraMap F ℂ) *ᵥ v = v → b *ᵥ v = v) → ϱ⁻¹ * b * ϱ ∈ T H ⊤ := by
  classical
  obtain ⟨c, -, hc⟩ := hSignSq n l H σ
  obtain ⟨γ, -, μ⟩ := std_properties σ ℂ
  obtain ⟨s, s1, t, t1, u, u1, s2, hgDecomp⟩ := (hc ⊤ ℂ (withinBounds_top_of_charZero σ c ℂ)).1 _ hg
  obtain ⟨s', hsPrimeMem, -, hsPrimeEq⟩ := γ.G_le_units s1
  obtain ⟨y₁, d₁, hy1Prop, y2, hy2Prop, -⟩ := γ.reg2
  obtain ⟨w, -, rfl⟩ := SecondAuxIndex.mem_torus_iff.1 t1
  have v1 := hBoxFixed e f hsPrimeEq s2 hgDecomp (isNilpotent_of_mem_positive (ρ := 1) (mem_of_subset2 ((SecondAuxIndex.mem_upper_iff_homogeneous γ.toTaggedIndex).1 u1).2 fun v p => p.2)) (v := y₁) (funext fun i => by
    rw [SecondAuxIndex.torusElement2, mulVec_diagonal]
    exact (eq_or_ne (H.wt i) 0).elim (fun p => by simp [p, SecondAuxIndex.selectCoordinateBlock_zero]) fun p => by rw [y2 i p, mul_zero])
  obtain ⟨y, hyMem, hyEq⟩ := exists_kernel_trailingDegree_le (c := H.L.c) (g - 1) (v := s' *ᵥ y₁) (by rwa [map_sub_one, sub_one_mulVec_eq_zero_iff])
  rw [trailingDegree_charpoly_eq_card_zero (A := structureMatrix3 H.L.c ℂ _) (d := d₁) hsPrimeEq (hy1Prop ▸ ((γ.mem_lieAut_of_mem_G hsPrimeMem).2 y₁).symm :)] at hyEq
  replace hyEq := hyEq.trans ((Finset.card_le_card (Finset.monotone_filter_right _ fun i _ p => by_contra fun q =>
    (hy2Prop i q).ne_zero p)).trans σ.rank.le)
  let k := algebraicClosure F ℂ
  have : IsAlgClosed k := (algebraicClosure.isAlgClosure F ℂ).isAlgClosed
  rw [← trailingDegree_charpoly_map (algebraMap F k), ad_map_ringHom] at hyEq
  obtain ⟨r, r1, r', r2, hPowLe45, hRespectsZero, t, hAdjoint, -, hSpecR⟩ := exists_conj_diagonal_of_semisimple σ hSignSq ((of_killing_det_ne_zero σ.killingMatrix2).reg2 fun x p =>
    let ⟨_, _, _, _, _, _, _, _, q, _⟩ := exists_conj_diagonal_of_semisimple σ hSignSq p; hyEq.trans q)
  let ψ := algebraMap k ℂ
  have two := (std_properties σ k).1.two
  replace r1 : r.map ψ ∈ _ := map_mem_group ψ two r1
  replace r2 : r'.map ψ ∈ _ := map_mem_group ψ two r2
  have al : ∀ i j, IsAlgebraic F (r'.map ψ i j) := fun i j => mem_algebraicClosure_iff.1 (r' i j).2
  replace hPowLe45 : r.map ψ * r'.map ψ = 1 := by rw [← Matrix.map_mul, hPowLe45]; simp
  have z : ψ ∘ (r *ᵥ algebraMap F k ∘ y) = r.map ψ *ᵥ algebraMap F ℂ ∘ y := map_comp_mulVec2 ψ _ _
  replace hRespectsZero : r.map ψ *ᵥ algebraMap F ℂ ∘ y ∈ supportedOn2 H ℂ {0} := z ▸ fun i p => (congrArg ψ (hRespectsZero i p)).trans ψ.map_zero
  let χ : (Fin l → ℤ) →+ ℂ := .mk' (fun v => ψ ((fun j => (v j : k)) ⬝ᵥ t)) fun a b => by
    simp only [Pi.add_apply, Int.cast_add, dotProduct, add_mul, Finset.sum_add_distrib, map_add]
  replace hAdjoint : ad H.L ℂ (r.map ψ *ᵥ algebraMap F ℂ ∘ y) = diagonal fun i => χ (H.wt i) :=
    z ▸ (ad_map_ringHom (c := H.L.c) ψ _).symm.trans ((congrArg (Matrix.map · ψ) hAdjoint).trans (diagonal_map ψ.map_zero))
  replace hSpecR : ∀ i, H.wt i ≠ 0 → χ (H.wt i) ≠ 0 := fun i p => (map_ne_zero ψ).2 (hSpecR hyEq i p)
  replace hyMem := (down2 (algebraMap F ℂ)).2 hyMem
  rw [map_sub_one, sub_one_mulVec_eq_zero_iff] at hyMem
  have hFixed : ∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → τ.toRingHom ∘ algebraMap F ℂ ∘ y = algebraMap F ℂ ∘ y := fun τ p => funext fun i => p _
  clear z hyEq
  generalize algebraMap F ℂ ∘ y = Y, r.map ψ = R, r'.map ψ = ϱ at *
  have hFixY : ϱ *ᵥ R *ᵥ Y = Y := by rw [mulVec_mulVec, mul_eq_one_comm.1 hPowLe45, one_mulVec]
  refine ⟨ϱ, r2, al, fun τ p => ?_, fun b p q => ?_⟩ <;> rw [inv_eq_left_inv hPowLe45]
  · have m : R * ϱ.map τ.toRingHom ∈ _ := mul_mem r1 (map_mem_group τ.toRingHom γ.two r2)
    have m' : R.map τ.toRingHom * ϱ ∈ _ := mul_mem (map_mem_group τ.toRingHom γ.two r1) r2
    obtain ⟨ω, hω⟩ := γ.degree_le_of_bounded_shear μ (γ.mem_lieAut_of_mem_G m).2 (g' := R.map τ.toRingHom * ϱ)
      (SecondAuxIndex.mul_inv_pair hPowLe45 (by rw [← Matrix.map_mul, mul_eq_one_comm.1 hPowLe45]; simp))
      (mem_fieldClosure_of_diagonal_ad σ (γ.mem_lieAut_of_mem_G m).2 (y := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, ← map_comp_mulVec2, hFixY, hFixed τ p])
        (fun i q => (congrArg τ (hRespectsZero i q)).trans τ.map_zero) hAdjoint hSpecR)
      (mem_fieldClosure_of_diagonal_ad σ (γ.mem_lieAut_of_mem_G m').2 (y' := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, hFixY, map_comp_mulVec2, hFixed τ p]) hRespectsZero
        ((ad_map_ringHom (c := H.L.c) _ _).symm.trans ((congrArg (Matrix.map · τ.toRingHom) hAdjoint).trans (diagonal_map τ.toRingHom.map_zero)))
        fun i q => (map_ne_zero τ.toRingHom).2 (hSpecR i q))
    exact ⟨m, fun j q => (hω.ex γ.toTaggedIndex m j).imp fun i s => hω.mapVector q s.1⟩
  · have m := mul_mem (mul_mem r1 p) r2
    refine mem_torus_of_weight_condition σ χ (fun i s m m0 => smul_ne_zero m0.ne' (hSpecR i s)) m fun a a' s => mul_left_cancel₀ s ?_
    have := congrFun₂ ((γ.mem_lieAut_of_mem_G m).2 (R *ᵥ Y)) a a'
    rw [← mulVec_mulVec, ← mulVec_mulVec, hFixY, q Y hyMem, hAdjoint, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm
theorem exists_common_torus_conjugator (hSignSq : FiniteGrowthAlgebra.tripleNormLimit) (F : Subfield ℂ) {κ : Type} [Fintype κ] (j : Option κ → SquareMatrix n ℂ)
    (m : ∀ a, j a ∈ G H ⊤ ⊤ ⊓ MonoidHom.mrange (algebraMap F ℂ).mapMatrix) (cm : ∀ a b, j a * j b = j b * j a) (s : ∀ a, IsSemisimpleMatrix (j a))
    {p : ℕ} (v : Transfer4.RulePiece p) (hp : n + 1 < p) (hProd5 : ∀ a i i', v.ν (((j (some a) - 1) ^ n) i i') ≤ (p : ℝ)⁻¹) :
    ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧ ∀ a, ϱ⁻¹ * j a * ϱ ∈ T H ⊤ := by
  obtain ⟨P, P', d, u, f⟩ := exists_simultaneous_diagonalization3 j cm s
  obtain ⟨_, ⟨g1, g, rfl⟩, γ, g2, hGammaEq⟩ := exists_common_diagonal_element _ (m none) (f none) (fun a => j (some a)) (fun a => d (some a)) Finset.univ fun a _ =>
    ⟨m _, f _, fun i _ => eq_one_of_root_of_unity_near_one v.add7 v.hp.1 v.hp.2 hp (eigenvalue_le_of_entries_le v.add7 u (pow_mul_eq_mul_diagonal_pow (sub_one_mul_eq_mul_diagonal_sub_one (f _)) n) (hProd5 a) i)⟩
  obtain ⟨ϱ, r1, r2, hPowLe45, hRespectsZero⟩ := exists_algebraic_torus_conj_of_diagonalizable σ hSignSq F g g1 u g2
  refine ⟨ϱ, r1, r2, hPowLe45, fun a => hRespectsZero _ (m a).1 fun v t => sub_one_mulVec_eq_zero_iff.1 (mulVec_eq_zero_of_diag_zero_imp u (sub_one_mul_eq_mul_diagonal_sub_one g2) (sub_one_mul_eq_mul_diagonal_sub_one (f a))
    (fun i s => sub_eq_zero.2 ?_) (sub_one_mulVec_eq_zero_iff.2 t))⟩
  cases a
  exacts [(hGammaEq i (sub_eq_zero.1 s)).1, (hGammaEq i (sub_eq_zero.1 s)).2 _ (Finset.mem_univ _)]
omit σ
theorem additional_joint_input_proof {p : ℕ} (e : Loc p) (w : IsDVRWithUniformizer e.W e.ϖ) (a : e.K) (q : e.v.ν a < 1) : e.v.ν a ≤ (p : ℝ)⁻¹ := by
  obtain ⟨-, hWidth, hWidthBound⟩ := w
  have m : ∀ a : e.K, a ∈ e.W ↔ e.v.ν a ≤ 1 := fun a => e.hMemIff14 a
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (hWidthBound.le ((IsLocalRing.mem_maximalIdeal ⟨a, (m a).2 q.le⟩).2 fun z => by
    obtain ⟨u, hu⟩ := z.exists_left_inv
    have : u.1.1 * a.1 = 1 := congrArg (fun x : e.W => x.1.1) hu
    have := congrArg e.v.ν this
    rw [map_mul, map_one] at this
    exact this.not_lt (mul_lt_one_of_nonneg_of_lt_one_right ((m _).1 u.2) (e.v.ν.nonneg _) q)))
  rw [← show u.1.1 * e.ϖ.1.1 = a.1 from congrArg (fun x : e.W => x.1.1) hu, map_mul, e.hϖ, ← e.v.hp.2]
  exact mul_le_of_le_one_left (e.v.ν.nonneg _) ((m _).1 u.2)
theorem tor (hSignSq : FiniteGrowthAlgebra.tripleNormLimit) (boundedFibers : boundedFiberWitnesses) : ConditionalRationalTorsionBound := fun s => ⟨s.s.N + 1, Nat.succ_pos _, fun p e he hp b S hb hSB fb hS => by
  subst he
  have σ := e.hH.1
  obtain ⟨hWidthBound, -, -, -, -, -, -, hOutputLast⟩ := boundedFibers.2 p e
  have hGLeTop : G e.H ⊤ e.W.toSubring ≤ G e.H ⊤ ⊤ :=
    sup_le (add_bound_le_pow fun ν u _ _ => T_le_G (torusElt_mem_T ν trivial trivial)) (unipotentSubmonoid_le fun i a b _ _ => rootElt_mem_G a b trivial)
  let j : Option S → SquareMatrix e.s.N e.K := fun a => a.elim b Subtype.val
  have hj : ∀ a, j a ∈ G e.H ⊤ ⊤ ∧ LatticeModel.tripleNormLimit (j a) ∧ (j a).map e.σ = j a := by
    rintro (_ | ⟨a, m⟩)
    exacts [⟨hb, hSB, fb⟩, ⟨hGLeTop (hS a m).1, (hS a m).2.1, (hS a m).2.2.1⟩]
  have cm : ∀ a a', j a * j a' = j a' * j a := by
    rintro (_ | ⟨a, m⟩) (_ | ⟨a', m'⟩)
    exacts [rfl, (hS a' m').2.2.2.1.symm, (hS a m).2.2.2.1, (hS a m).2.2.2.2.1 a' m']
  obtain ⟨ϱ, r1, r2, hPowLe45, hRespectsZero⟩ := exists_common_torus_conjugator σ hSignSq (e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) (fun a => (j a).map e.K.subtype)
    (fun a => ⟨map_mem_group e.K.subtype two_ne_zero.isUnit (hj a).1, of fun i i' => ⟨j a i i', (j a i i').2,
      (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ (hj a).2.2 i i'))⟩, Matrix.ext fun _ _ => rfl⟩)
    (fun a a' => by rw [← Matrix.map_mul, cm, Matrix.map_mul]) (fun a => semisimple_map_of_separable_minpoly _ (hj a).2.1) e.v hp fun a i i' => by
      rw [← map_sub_one, ← Matrix.map_pow]; exact additional_joint_input_proof e hWidthBound _ ((hS _ a.2).2.2.2.2.2 i i')
  refine ⟨ϱ, ⟨r1, r2, fun τ t => hPowLe45 τ fun a => sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_))⟩,
    ⟨fb, hRespectsZero none⟩, fun a m => ⟨(hS a m).2.2.1, hRespectsZero (some ⟨a, m⟩)⟩⟩
  obtain ⟨x, hx⟩ := (hOutputLast ⟨a.1, a.2.1⟩).1 (Subtype.ext ((e.hK.1 _).trans a.2.2)) ε ε0
  rw [show τ a - a = τ (a - x) - (a - x) by simp, zero_add]
  exact (closedBallAddSubgroup e.v.add7 ε0.le).sub_mem ((t _).trans_le hx.le) hx.le⟩

end PureShimura2.BinaryField
