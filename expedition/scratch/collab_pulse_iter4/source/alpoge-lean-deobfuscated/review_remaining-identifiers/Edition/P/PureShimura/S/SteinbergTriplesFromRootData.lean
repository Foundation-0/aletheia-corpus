/- Reading edition
Constructs Steinberg-type triples of nilpotent elements from Chevalley-style generators
with symmetric connected Cartan data, after embedding the coefficient field into ℚ_r for
some prime r ≥ 16.
-/

import P.PureShimura.P.PadicSubgroupContainsCongruence
import P.PureShimura.G.GaloisTwistedSplitGadgets
import P.PureShimura.D.DegreeBoundsForAlgebraicElements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open Matrix PureShimura2.L PureShimura2.LT.A Polynomial IntermediateField
variable {D : Datum2} {K K' : Type} [Field K] [Field K']

theorem exists_prime_embedding_padic [CharZero K] [FiniteDimensional ℚ K] : ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ Nonempty (K →+* ℚ_[r]) := by
  have den : ∀ p : ℚ[X], ∃ N : ℤ, N ≠ 0 ∧ ∃ q : ℤ[X], q.map (algebraMap ℤ ℚ) = N * p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b =>
      obtain ⟨x, x0, u, a⟩ := a
      obtain ⟨y, hyPos, w, b⟩ := b
      exact ⟨x * y, mul_ne_zero x0 hyPos, y * u + x * w, by simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_intCast, a, b]; push_cast; ring⟩
    | monomial k a => exact ⟨a.den, by simp, monomial k a.num, by
        rw [map_monomial, ← map_intCast (C : ℚ →+* ℚ[X]), C_mul_monomial, Int.cast_natCast, Rat.den_mul_eq_num]; rfl⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic α)).exists_integral_multiple
  have top : ⊤ ≤ ℚ⟮d • α⟯ := hα ▸ adjoin_simple_le_iff.2 (by
    have := mul_mem (inv_mem (intCast_mem _ d)) (mem_adjoin_simple_self ℚ (d • α))
    rwa [show (d : K)⁻¹ * d • α = α by rw [zsmul_eq_mul, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 d0)]] at this)
  generalize d • α = θ at i top
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  have sp : ((minpoly ℤ θ).map (algebraMap ℤ ℚ)).Separable := e ▸ Algebra.IsSeparable.isSeparable ℚ θ
  obtain ⟨c, h⟩ := H.AuxiliaryAlgebra.paired_common_condition_proof _ (minpoly.monic i) (minpoly.natDegree_pos i) sp
  obtain ⟨u, w, b⟩ := sp
  obtain ⟨x, x0, u, hu⟩ := den u
  obtain ⟨y, hyPos, w, hw⟩ := den w
  replace b : y * u * minpoly ℤ θ + x * w * derivative (minpoly ℤ θ) = (x * y : ℤ) := map_injective _ (algebraMap ℤ ℚ).injective_int (by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_intCast, hu, hw, ← derivative_map]
    push_cast; linear_combination (x * y : ℚ[X]) * b)
  obtain ⟨l, a, lp, l1, hLAux, -, -, hPairConclusion⟩ := h ((x * y).natAbs + 16) _ (by omega) (mul_ne_zero x0 hyPos) (by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.le_add_right _ 16).trans Nat.lt_two_pow_self.le)
  have := Fact.mk lp
  have ev : ∀ p : ℤ[X], ‖aeval (a : ℤ_[l]) p‖ < 1 ↔ (l : ℤ) ∣ p.eval a := fun p => by
    rw [show aeval (a : ℤ_[l]) p = (p.eval a : ℤ) from aeval_algebraMap_apply_eq_algebraMap_eval a p, PadicInt.norm_int_lt_one_iff_dvd]
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := minpoly ℤ θ) (a := (a : ℤ_[l])) (by
    rw [(PadicInt.norm_le_one _).eq_or_lt.resolve_right (mt (ev (derivative _)).1 fun k => hLAux (by
      have := congrArg (eval a) b
      rw [eval_add, eval_mul, eval_mul (q := derivative _), eval_intCast, Int.cast_id] at this
      exact this ▸ (hPairConclusion.mul_left _).add (k.mul_left _))), one_pow]
    exact (ev _).2 hPairConclusion)
  exact ⟨l, this, by omega, ⟨((adjoin.powerBasis (i.tower_top (A := ℚ))).lift (algebraMap ℤ_[l] ℚ_[l] z) (by
    rw [adjoin.powerBasis_gen, minpoly_gen, e, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero])).toRingHom.comp
      ((RingHom.id K).codRestrict ℚ⟮θ⟯ fun _ => top trivial)⟩⟩

section
variable {V V' : Type} [AddCommGroup V] [AddCommGroup V'] {b : V → V → V} {b' : V' → V' → V'} {Z : Fin 3 → Fin 3 → V} (Φ : V →+ V')
theorem IsTranslationBound.map (h : IsTranslationBound b Z) {P : V → Prop} (m : ∀ i j, P (Z i j)) (c : ∀ x y, P x → P y → P (b x y) ∧ b' (Φ x) (Φ y) = Φ (b x y)) :
    IsTranslationBound b' fun i j => Φ (Z i j) := fun i j d => ⟨by
  rw [(c _ _ (m _ _) (m _ _)).2, (c _ _ (m _ _) (c _ _ (m _ _) (m _ _)).1).2, (h i j d).1, map_neg, map_add], fun k p q => by
  simp only [(c _ _ (m _ _) (m _ _)).2, (h i j d).2 k p q, map_zero, and_self]⟩
theorem IsTranslationBound.isTranslationBound_of_injective_hom (h : IsTranslationBound b' fun i j => Φ (Z i j)) (n : Function.Injective Φ) (c : ∀ x y, b' (Φ x) (Φ y) = Φ (b x y)) : IsTranslationBound b Z :=
  fun i j d => by simpa only [c, ← map_add, ← map_neg, n.eq_iff, map_eq_zero_iff Φ n] using h i j d
end
theorem ad_map_ringHom (φ : K →+* K') (x y : Vec2 D.n K) : ad D.L K' (φ ∘ x) *ᵥ φ ∘ y = φ ∘ (ad D.L K x *ᵥ y) := _root_.funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem eq_top_of_base_and_generator_mem {n : ℕ} {W : Submodule K (Vec2 n K)} (h : ∀ i, Pi.single i 1 ∈ W) : W = ⊤ := eq_top_iff.2 fun x _ =>
  pi_eq_sum_univ' x ▸ sum_mem fun i _ => W.smul_mem _ (h i)
theorem hBetaLe5.up {Z} (h : hBetaLe5 D Z) (φ : K →+* K') : hBetaLe5 D fun i j => φ ∘ Z i j :=
  ⟨h.rel.map (φ.toAddMonoidHom.compLeft _) (P := fun _ => True) (fun _ _ => trivial) fun x y _ _ => ⟨trivial, ad_map_ringHom φ x y⟩, fun W a b =>
    eq_top_of_base_and_generator_mem fun i => Set.mem_of_eq_of_mem (_root_.funext fun k => by simp [Pi.single_apply]) ((h.all (W.comap
      (⟨(φ.toAddMonoidHom.compLeft _).toAddHom, fun c x => _root_.funext fun _ => map_mul φ _ _⟩ : _ →ₛₗ[φ] _)) a fun x y m =>
        show φ ∘ _ ∈ W from ad_map_ringHom φ x y ▸ b _ _ m).ge (x := Pi.single i 1) trivial)⟩
theorem hBetaLe5.torsionValues_of_algebraMap [Algebra K K'] {Z} (h : hBetaLe5 D fun i j => algebraMap K K' ∘ Z i j) : hBetaLe5 D (K := K) Z := by
  refine ⟨h.rel.isTranslationBound_of_injective_hom ((algebraMap K K').toAddMonoidHom.compLeft _) (algebraMap K K').injective.comp_left (ad_map_ringHom _), fun W a b => ?_⟩
  obtain ⟨U, hU⟩ : ∃ U : Submodule K' (Vec2 D.n K'), ∀ v, v ∈ U ↔ ∀ l : K' →ₗ[K] K, l ∘ v ∈ W :=
    ⟨⟨⟨⟨{v | ∀ l : K' →ₗ[K] K, l ∘ v ∈ W}, fun p q l => Set.mem_of_eq_of_mem (_root_.funext fun _ => map_add l _ _) (W.add_mem (p l) (q l))⟩, fun l =>
      Set.mem_of_eq_of_mem (_root_.funext fun _ => map_zero l) W.zero_mem⟩, fun c v p l => p (l ∘ₗ LinearMap.mulLeft K c)⟩, fun _ => Iff.rfl⟩
  have k : ∀ (l : K' →ₗ[K] K) (x : Vec2 D.n K), l ∘ algebraMap K K' ∘ x = l 1 • x := fun l x => _root_.funext fun i => by
    simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  have := h.all U ((hU _).2 fun l => k l _ ▸ W.smul_mem _ a) fun y => (eq_top_of_base_and_generator_mem (W := (E.LevelThreeApproximation.SymplecticGrowth (U : Set _) U).comap (adLinear D.L K'))
    fun i v m => (hU _).2 fun l => Set.mem_of_eq_of_mem (_root_.funext fun p => by
      simp [← ad_eq_ad_linear, ad, mulVec, dotProduct, Pi.single_apply, ← zsmul_eq_mul]) (b (Pi.single i 1) _ ((hU v).1 m l))).ge (x := y) trivial
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := K'))
  exact eq_top_iff.2 fun x _ => by simpa only [k, e, one_smul] using (hU _).1 (this.ge (x := algebraMap K K' ∘ x) trivial) l

theorem sl2_triple_lowest_weight_relations {e f y : Vec2 D.n ℂ} (h1 : B D.L (B D.L e f) e = (2 : ℂ) • e) (h2 : B D.L (B D.L e f) f = -(2 : ℂ) • f) (h3 : B D.L f y = 0)
    (h4 : B D.L (B D.L e f) y = -y) : B D.L e (B D.L e y) = 0 ∧ B D.L f (B D.L e y) = y := by
  have k : B D.L f (B D.L e y) = y := by rw [map_log_jacobian_det, h3, bracket_antisymm f e, map_zero, add_zero, map_neg, LinearMap.neg_apply, h4, neg_neg]
  have c : ∀ u v, B D.L u * B D.L v - B D.L v * B D.L u = B D.L (B D.L u v) := fun u v =>
    LinearMap.ext fun w => sub_eq_of_eq_add (map_log_jacobian_det u v w)
  have n : ∀ {u} {m : ℤ}, m ≠ 0 → B D.L (B D.L e f) u = (m : ℂ) • u → IsNilpotent (B D.L u) := fun m0 h =>
    (isNilpotent_ad_of_nonzero_weight m0 (E.TorsionApproximation.mem_eigenspace_iff3.2 h)).map toLinAlgEquiv'
  refine ⟨inj (c f e) (by rw [c, bracket_antisymm f e, map_neg, LinearMap.neg_apply, h2, neg_smul, neg_neg, two_smul, map_add])
    (by rw [c, bracket_antisymm f e, map_neg, LinearMap.neg_apply, h1, two_smul, map_neg, map_add]) (n (m := -2) (by decide) (by simpa using h2))
    (n (m := 2) (by decide) (by simpa using h1)) _ ?_, k⟩
  rw [map_log_jacobian_det, k, bracket_antisymm f e, map_neg, LinearMap.neg_apply, map_log_jacobian_det, h1, h4, two_smul]
  simp
theorem isTranslationBound_of_root_pair {E r A} {e f : Fin r → Vec2 D.n ℂ} {c} (t : IsSplitGadget D.L E A e f c) {i j} (d : i ≠ j) (a : A i j = -1) (a' : A j i = -1) :
    IsTranslationBound (B D.L · ·) ![![0, e i, B D.L (e i) (e j)], ![f i, 0, e j], ![B D.L (f j) (f i), f j, 0]] := by
  have hOffDiagPairingZero : ∀ i j, i ≠ j → B D.L (f i) (e j) = 0 := fun i j d => by rw [bracket_antisymm, t.hEq6 j i d.symm, neg_zero]
  have s : ∀ i j, i ≠ j → A j i = -1 → _ := fun i j d a => sl2_triple_lowest_weight_relations (t.bracket_h_e_self i) (by simpa [t.two] using t.basisThreePointLimit i i) (hOffDiagPairingZero i j d) (by simp [t.he, a])
  have s' : ∀ i j, i ≠ j → A j i = -1 → _ := fun i j d a => sl2_triple_lowest_weight_relations (e := f i) (f := e i) (y := f j) (by simp [bracket_antisymm (f i) (e i), t.basisThreePointLimit, t.two])
    (by simp [bracket_antisymm (f i) (e i), t.bracket_h_e_self]) (t.hEq6 i j d) (by simp [bracket_antisymm (f i) (e i), t.basisThreePointLimit, a])
  obtain ⟨a1, a2⟩ := s i j d a'
  obtain ⟨hLeftPairing, hRightPairing⟩ := s j i d.symm a
  obtain ⟨c1, c2⟩ := s' j i d.symm a
  obtain ⟨d1, d2⟩ := s' i j d a'
  rw [bracket_antisymm (e j) (e i), map_neg, neg_eq_iff_eq_neg] at hLeftPairing hRightPairing
  rw [bracket_antisymm (f i) (f j), map_neg, neg_eq_iff_eq_neg] at d1 d2
  have u : B D.L (B D.L (e i) (e j)) (B D.L (f j) (f i)) = B D.L (e i) (f i) + B D.L (e j) (f j) := by
    rw [map_log_jacobian_det, bracket_antisymm _ (f j), hRightPairing, bracket_antisymm _ (f i), bracket_antisymm (B D.L _ _) (f i), a2, map_neg, map_neg, map_neg, bracket_antisymm (f j), bracket_antisymm (f i)]; simp
  have v : ∀ k, B D.L (B D.L (e i) (e j)) (B D.L (e k) (f k)) = -(A i k + A j k : ℂ) • B D.L (e i) (e j) ∧
      B D.L (B D.L (f j) (f i)) (B D.L (e k) (f k)) = (A i k + A j k : ℂ) • B D.L (f j) (f i) := fun k => by
    constructor <;> rw [bracket_antisymm, map_log_jacobian_det] <;> simp only [t.he, t.basisThreePointLimit, map_smul, LinearMap.smul_apply] <;> module
  have w : ∀ k, B D.L (e k) (B D.L (e k) (f k)) = -(e k + e k) ∧ B D.L (f k) (B D.L (f k) (e k)) = -(f k + f k) := fun k =>
    ⟨by rw [bracket_antisymm, t.bracket_h_e_self, two_smul], by rw [bracket_antisymm (f k) (e k), map_neg, ← bracket_antisymm, t.basisThreePointLimit, t.two, neg_smul, Int.cast_ofNat, two_smul]⟩
  intro p q n
  fin_cases p <;> fin_cases q <;> first | exact (n rfl).elim | simp [Fin.forall_fin_succ, w, a1, a2, hLeftPairing, hRightPairing, c1, c2, d1, d2, t.hEq6 _ _ d,
    t.hEq6 _ _ d.symm, hOffDiagPairingZero _ _ d, hOffDiagPairingZero _ _ d.symm, bracket_antisymm (B D.L (e i) (e j)) (e _), bracket_antisymm (B D.L (e i) (e j)) (f _), bracket_antisymm (B D.L (f j) (f i)) (e _),
    bracket_antisymm (B D.L (f j) (f i)) (f _), bracket_antisymm (B D.L (f j) (f i)) (B D.L (e i) (e j)), u, v, a, a', t.two]
  all_goals module
theorem generators_mem_of_invariant_submodule {E r A} {e f : Fin r → Vec2 D.n ℂ} {c} (t : IsSplitGadget D.L E A e f c) (isActiveSlot : Lie.eligible A) (hyPolar : ∀ i j, A i j = A j i)
    {U : Submodule ℂ (Vec2 D.n ℂ)} (b : ∀ w ∈ U, ∀ x, B D.L w x ∈ U) {i} (h : e i ∈ U) (k) : e k ∈ U ∧ f k ∈ U := by
  have := (isActiveSlot.con {k | e k ∈ U} ⟨i, h⟩ fun k p l n => by
    have := b _ (b _ p (f k)) (e l)
    rwa [t.he, U.smul_mem_iff (Int.cast_ne_zero.2 ((hyPolar l k).trans_ne n))] at this).ge (Set.mem_univ k)
  have a := b _ (b _ this (f k)) (f k)
  rw [t.basisThreePointLimit, U.smul_mem_iff (by simp [t.two])] at a
  exact ⟨this, a⟩
theorem forall_entries_three_by_three_matrix {V : Type} (P : V → Prop) {o a b c d e f : V} (_ : P o) (_ : P a) (_ : P b) (_ : P c) (_ : P d) (_ : P e) (_ : P f) (p q) :
    P (![![o, a, b], ![c, o, d], ![e, f, o]] p q) := by fin_cases p <;> fin_cases q <;> assumption
theorem exists_padic_torsion_values_of_frame (h : hasBoundedFullSymmetricFrame D) : ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ ∃ Z, hBetaLe5 D (K := ℚ_[r]) Z := by
  obtain ⟨J, -, E, r, A, P, cm, F, hyPolar, r2⟩ := h
  have t := degree_blockSum_ge P
  have hASymm : ∀ i j, A i j = A j i := fun i j => congrFun₂ hyPolar j i
  obtain ⟨i, j, d, a⟩ : ∃ i j, i ≠ j ∧ A i j = -1 := by
    by_contra! n
    obtain ⟨w, hWitnessMem, p⟩ := P.isActiveSlot.1.pos
    refine absurd ((P.isActiveSlot.1.con {⟨0, by omega⟩} ⟨_, rfl⟩ fun i a j b => (by_contra fun d : i ≠ j => ?_ : i = j) ▸ a).ge
      (Set.mem_univ ⟨1, r2⟩)) (by simp)
    have := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun e => by simpa [d] using congrFun e i
    simp only [star_trivial, mulVec_add, add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, mulVec_single_one, col_apply,
      mul_diagonal, t.two, hASymm j i] at this
    have : A i j ≤ -2 := by have := P.isActiveSlot.1.neg i j d; have := n i j d; omega
    nlinarith [hWitnessMem i, hWitnessMem j]
  obtain ⟨θ, hTheta, -, hSelfAdj, pl, T, T1, hSizeBounds⟩ := sum_product_of_injective_placement cm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Vec2 D.n ℂ →+ Vec2 D.n ℂ, ∀ x, Φ x = ∑ σ ∈ T, S σ x :=
    ⟨.mk' (fun x => ∑ σ ∈ T, S σ x) fun _ _ => by simp only [map_add, Finset.sum_add_distrib], fun _ => rfl⟩
  have one : ∀ σ ∈ T, ∀ x ∈ generatedLieSubmodule D.L P.e P.f, ∀ y ∈ generatedLieSubmodule D.L P.e P.f, B D.L (S σ x) (Φ y) = S σ (B D.L x y) := fun σ m x a y b => by
    rw [hΦ, map_sum, Finset.sum_eq_single_of_mem σ m fun ρ m' n => t.stabilizer_proj_eq_of_cond_indep F (fun p => n (hSizeBounds _ m _ m' (p θ hTheta hSelfAdj)).symm) a b, galoisMap_bracket]
  have hMatrixRelation := isTranslationBound_of_root_pair t d a (hASymm j i ▸ a)
  generalize hDataZ : ![![0, P.e i, B D.L (P.e i) (P.e j)], ![P.f i, 0, P.e j], ![B D.L (P.f j) (P.f i), P.f j, 0]] = Z at hMatrixRelation
  have mZ : ∀ p q, Z p q ∈ generatedLieSubmodule D.L P.e P.f ∧ Support2 E (Z p q) := hDataZ ▸ forall_entries_three_by_three_matrix (fun x => x ∈ generatedLieSubmodule D.L P.e P.f ∧ Support2 E x)
    ⟨zero_mem _, fun _ => zero_mem E⟩ ⟨e_mem_generated i, t.hMemSmul i⟩ ⟨bracket_mem_generated (e_mem_generated i) (e_mem_generated j), (t.hMemSmul i).monoElt (t.hMemSmul j)⟩ ⟨f_mem_generated i, t.hMem54 i⟩ ⟨e_mem_generated j, t.hMemSmul j⟩
    ⟨bracket_mem_generated (f_mem_generated j) (f_mem_generated i), (t.hMem54 j).monoElt (t.hMem54 i)⟩ ⟨f_mem_generated j, t.hMem54 j⟩
  have := cm.1
  obtain ⟨l, _, l1, ⟨φ⟩⟩ := exists_prime_embedding_padic (K := E)
  suffices H : hBetaLe5 D fun p q => Φ (Z p q) from ⟨l, ‹_›, l1, _, (hBetaLe5.torsionValues_of_algebraMap (K' := ℂ) (Z := fun p q k => ⟨Φ (Z p q) k, by
    rw [hΦ, Finset.sum_apply]; exact sum_mem fun σ _ => (cm.2.2 σ _ ((mZ p q).2 k)).1⟩) H).up φ⟩
  refine ⟨hMatrixRelation.map Φ (P := (· ∈ generatedLieSubmodule D.L P.e P.f)) (fun p q => (mZ p q).1) fun x y a b => ⟨bracket_mem_generated a b, ?_⟩, fun W w id => ?_⟩
  · show B D.L (Φ x) (Φ y) = Φ (B D.L x y)
    rw [hΦ x, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun σ m => one σ m x a y b, hΦ]
  replace w : Φ (P.e i) ∈ W := by subst hDataZ; exact w
  have id' : ∀ w ∈ W, ∀ b, B D.L w b ∈ W := fun w m b => by rw [bracket_antisymm]; exact neg_mem (id b w m)
  have al : ∀ σ ∈ T, ∀ k, P.e k ∈ W.comap (S σ) ∧ P.f k ∈ W.comap (S σ) := fun σ m => by
    refine generators_mem_of_invariant_submodule t P.isActiveSlot.1 hASymm (fun w m b => ?_) (i := i) ((Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_)
    · rw [Submodule.mem_comap, galoisMap_bracket]; exact id' _ m _
    · rw [← t.bracket_h_e_self, Submodule.mem_comap, ← one σ m _ (bracket_mem_generated (e_mem_generated i) (f_mem_generated i)) _ (e_mem_generated i)]; exact id _ _ w
  refine eq_top_iff.2 fun x _ => LT.A.gen P (fun x a y _ => id' x a y) (fun ρ k => ?_) (mem_rationalSpan_iff_forall_functional.2 fun _ => trivial)
  obtain ⟨σ, m, e⟩ := T1 ρ
  obtain h | h := (pl _ _ e).eq_zero_of_zsmul_eq_zero cm
  · rw [(t.hMemSmul k).congr h]; exact (al σ m k).1
  · rw [(t.hMemSmul k).conj h, (t.hMemSmul k).swapLabel cm, t.isFormula_set_eq]; exact Submodule.smul_mem (W.comap (S σ)) _ (al σ m k).2

end PureShimura2.SubdataAndModularForms.M
