/- Reading edition
Develops the subring of pairs congruent modulo the maximal ideal of a valuation ring and
uses it to compare values of invariant homogeneous forms at two points sharing the same
residues.
-/

import P.PureShimura.A.AutomorphicFunctionFrameworkInterfaces
import P.PureShimura.G.GoodReductionDehomogenization
import P.PureShimura.H.HomogeneousPolysAndTaylorExpansions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusNorm.B
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel MvPolynomial PureShimura2.DerivationTools PureShimura2.AsympMonotone.T
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {A : Subgroup T.G} {x x' : T.X} {ι : Type} {H F : T.X → ℂ} {j : ℕ}

theorem spec [Fintype ι] (c : ι → ℂ) (g : ι → T.R) (h : ∀ x, ∑ i, c i * T.ev x (g i) = 0) (Λ : ℂ →ₗ[AlgNumbers] AlgNumbers) :
    ∑ i, Λ (c i) • g i = 0 := by
  let b := Module.Basis.ofVectorSpace AlgNumbers T.R
  have li : LinearIndependent ℂ fun k x => T.ev x (b k) := LinearIndependent.comp (T.ind _ b.linearIndependent.linearIndepOn_id)
    (fun k => ⟨b k, k, rfl⟩) fun _ _ e => b.injective (congrArg Subtype.val e)
  let φ := (Finsupp.mapRange.linearMap (Algebra.linearMap AlgNumbers ℂ)).comp b.repr.toLinearMap
  have e : ((Finsupp.linearCombination ℂ fun k x => T.ev x (b k)).restrictScalars AlgNumbers).comp φ =
      LinearMap.pi fun x => (T.ev x).toLinearMap := b.ext fun k => by ext x; simp [φ]
  have z : ∑ i, c i • φ (g i) = 0 := linearIndependent_iff.1 li _ (by
    rw [map_sum]; ext x
    refine Eq.trans ?_ (h x)
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg (c i * · x) (LinearMap.congr_fun e (g i)))
  refine b.repr.injective (Finsupp.ext fun k => ?_)
  have := congrArg (fun F => Λ (F k)) z
  simp only [Finsupp.finset_sum_apply, map_sum, map_smul, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply, map_zero] at this ⊢
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [mul_comm, mul_comm (c i)]
  exact (Λ.map_smul _ _).symm
theorem projected_combination_invariant [Fintype ι] {c : ι → ℂ} {g : ι → T.R} (e : ∀ x, H x = ∑ i, c i * T.ev x (g i)) (h : ∀ a ∈ A, ∀ x, H (a • x) = H x)
    (Λ : ℂ →ₗ[AlgNumbers] AlgNumbers) : ∑ i, Λ (c i) • g i ∈ T.fixedPoints A := fun a k => by
  have := spec c (fun i => T.ρ a (g i) - g i) (fun x => by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ev_rho, ← e, h _ (inv_mem k), sub_self]) Λ
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, map_sum, map_smul] using this
theorem exists_linear_combination_of_mem_span {S : Set T.R} (h : H ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ S) ∧ ∀ x, H x = ∑ i, c i * T.ev x (f i) := by
  obtain ⟨l, c, g, rfl⟩ := Submodule.mem_span_set'.1 h
  choose f a b using fun i => (g i).2
  exact ⟨l, c, f, a, fun x => by simp only [Finset.sum_apply, ← b, Pi.smul_apply, smul_eq_mul]⟩
def hasTranslationInvariantSize (T : AuxiliaryBounds) : Subalgebra ℂ (T.X → ℂ) := Algebra.adjoin ℂ (Set.range fun f x => T.ev x f)
theorem exists_invariant_linear_expansion (h : H ∈ hasTranslationInvariantSize T) (i : ∀ a ∈ A, ∀ x, H (a • x) = H x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.fixedPoints A) ∧ ∀ x, H x = ∑ i, c i * T.ev x (f i) := by
  obtain ⟨l, c, g, -, e⟩ := exists_linear_combination_of_mem_span (S := Set.univ) (Submodule.span_mono (fun _ q => Set.image_univ.ge ((Submonoid.closure_le (S :=
    MonoidHom.mrange (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))).2 (fun _ => id) q)) ((Algebra.adjoin_eq_span ℂ _).le h))
  refine exists_linear_combination_of_mem_span (Submodule.span_mono ?_ (Set.mem_of_eq_of_mem (by ext x; simp [e]) (smul_sum_mem_span_functionals (k := AlgNumbers) Finset.univ c fun i x => T.ev x (g i))))
  rintro _ ⟨Λ, rfl⟩
  exact ⟨_, projected_combination_invariant e i Λ, by ext x; simp [Algebra.smul_def]⟩
theorem aeval_apply_pointwise {R : Type} [CommRing R] [Algebra R ℂ] (y : ι → T.X → ℂ) (P : MvPolynomial ι R) (x : T.X) :
    aeval y P x = aeval (y · x) P := comp_aeval_apply _ (Pi.evalAlgHom R (fun _ => ℂ) x) P
def IsLocallyRational (y : ι → T.R) (u : T.R) (F : T.X → ℂ) : Prop := ∀ x₀, T.ev x₀ u ≠ 0 → ∃ P Q : MvPolynomial ι ℂ,
  aeval (fun i => T.ev x₀ (y i)) Q ≠ 0 ∧ ∀ x, T.ev x u ≠ 0 → F x * aeval (fun i => T.ev x (y i)) Q = aeval (fun i => T.ev x (y i)) P
theorem exists_pow_eval_lower_bound [Finite ι] {y : ι → T.R} {u : T.R} (h : IsLocallyRational y u F) {c} (k : c ∈ m.χ) :
    ∃ n, (fun x => T.ev x ((m.generatorMonomial c * u) ^ (n + 1)) * F x) ∈ hasTranslationInvariantSize T := by
  let Y : Option (ι ⊕ m.κ) → T.R := fun o => o.elim u (Sum.elim y m.z)
  let ε : MvPolynomial _ ℂ →ₐ[ℂ] (T.X → ℂ) := aeval fun i x => T.ev x (Y i)
  have r : ∀ P, ε P ∈ hasTranslationInvariantSize T := fun P => (Algebra.adjoin_mono (Set.range_comp_subset_range Y _))
    ((Algebra.adjoin_range_eq_range_aeval ℂ _).ge ⟨P, rfl⟩)
  let 𝔞 : Ideal (MvPolynomial (Option (ι ⊕ m.κ)) ℂ) := ⟨⟨⟨{Q | ε Q * F ∈ hasTranslationInvariantSize T}, fun a b => by
    simpa only [Set.mem_setOf_eq, map_add, add_mul] using add_mem a b⟩, by simp⟩, fun P Q a => by
      simpa only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_assoc] using mul_mem (r P) a⟩
  obtain ⟨n, e⟩ : (c.prod fun i j => X (some (.inr i)) ^ j) * X none ∈ 𝔞.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine fun ξ z => by_contra fun n => ?_
    simp only [map_mul, Finsupp.prod, map_prod, map_pow, aeval_X, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at n
    obtain ⟨A, l, fx⟩ := m.level_bound Y
    obtain ⟨x, e⟩ := m.exists_point4 (aeval Y) (aeval ξ) l.op (fun s => (Algebra.adjoin_le (S := IsTrivialOn A) (Set.range_subset_iff.2 fx))
      ((Algebra.adjoin_range_eq_range_aeval AlgNumbers _).ge ⟨s, rfl⟩)) (fun s q => (aeval_map_algebraMap ℂ ξ s).symm.trans (z _ (show _ ∈ hasTranslationInvariantSize T by
        rw [show ε (map (algebraMap AlgNumbers ℂ) s) = 0 from _root_.funext fun x => by
          rw [aeval_apply_pointwise, aeval_map_algebraMap, ← comp_aeval_apply, q, map_zero]; rfl, zero_mul]; exact zero_mem _)))
      (fun i => X (some (.inr i))) (fun i => aeval_X _ _) ⟨c, k, fun i a q => n.1 i a (by
        rw [aeval_X] at q; rw [q, zero_pow (Finsupp.mem_support_iff.1 a)])⟩
    obtain rfl : ξ = fun i => T.ev x (Y i) := _root_.funext fun i => by simpa using e (X i)
    obtain ⟨P, Q, a, b⟩ := h x n.2
    refine mul_ne_zero n.2 a (Eq.trans ?_ (z (X none * rename (some ∘ .inl) Q) (show _ ∈ hasTranslationInvariantSize T from
      Set.mem_of_eq_of_mem (Eq.symm ?_) (r (X none * rename (some ∘ .inl) P)))))
    · rw [map_mul, aeval_X, aeval_rename]; rfl
    · ext x
      simp only [ε, Pi.mul_apply, aeval_apply_pointwise, map_mul, aeval_X, aeval_rename]
      by_cases q : T.ev x u = 0
      · simp [Y, q]
      · exact (congrArg _ ((b x q).symm.trans (mul_comm _ _))).trans (mul_assoc _ _ _).symm
  refine ⟨n, Set.mem_of_eq_of_mem ?_ (show _ ∈ hasTranslationInvariantSize T from 𝔞.pow_mem_of_pow_mem e n.le_succ)⟩
  ext x
  simp [ε, Y, termModel.generatorMonomial, Finsupp.prod]
theorem upper_companion [Fintype ι] (a ξ : ι → V) (u : V.valuation (∑ i, (a i).1 * ξ i) = 1) : ∃ l : ι → AlgNumbers, (∀ i, (l i : ℂ) ∈ V) ∧
    V.valuation (∑ i, (l i).1 * ξ i) = 1 ∧ ∀ η : ι → V, (∀ i, (η i).1 ∈ AlgNumbers) → V.valuation (∑ i, (l i).1 * η i) = 1 →
      V.valuation (∑ i, (a i).1 * η i) = 1 := by
  let r := IsLocalRing.residue V
  have hValOne : ∀ a : V, V.valuation a = 1 ↔ r a ≠ 0 := fun a => ((IsLocalRing.residue_ne_zero_iff_isUnit a).trans (V.valuation_eq_one_iff a)).symm
  have hSumValOne : ∀ a ξ : ι → V, V.valuation (∑ i, (a i).1 * ξ i) = 1 ↔ ∑ i, r (a i) • r (ξ i) ≠ 0 := fun a ξ => by
    simpa using hValOne (∑ i, a i * ξ i)
  let k : Subfield (IsLocalRing.ResidueField V) := ⟨(AlgNumbers.toSubalgebra.toSubring.comap V.subtype).map r, by
    rintro _ ⟨c, q, rfl⟩
    by_cases z : r c = 0
    · exact ⟨c, q, by rw [z, inv_zero]⟩
    have v := (hValOne c).2 z
    exact ⟨⟨c.1⁻¹, inv_mem' V v.not_lt⟩, AlgNumbers.inv_mem q, eq_inv_of_mul_eq_one_left ((map_mul r _ _).symm.trans
      ((congrArg r (Subtype.ext (inv_mul_cancel₀ fun e => by simp [e] at v))).trans (map_one r)))⟩⟩
  obtain ⟨Λ, n⟩ := exists_functional_sum_ne_zero (k := k) ((hSumValOne _ _).1 u)
  choose l q e using fun i => (Λ (r (a i))).2
  refine ⟨fun i => ⟨l i, q i⟩, fun i => (l i).2, (hSumValOne l ξ).2 (by simp only [e]; exact n), fun η s t => (hSumValOne _ _).2 fun z => (hSumValOne l η).1 t ?_⟩
  have := congrArg (fun y => (Λ y).1) z
  simp only [map_sum, map_zero, AddSubmonoidClass.coe_finset_sum] at this
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (r (a i)), e]
  exact (congrArg Subtype.val (Λ.map_smul ⟨r (η i), η i, s i, rfl⟩ _)).symm
theorem eval_eq_sum_homogeneous_coeff [Fintype ι] {a : ι → ℂ} {b : ι → T.R} (h : harm j H) (e : ∀ x, H x = ∑ i, a i * T.ev x (b i)) (x : T.X) :
    H x = ∑ i, a i * T.ev x ((T.indicatorWeight (b i)).coeff j) := by
  have := Polynomial.eq_of_infinite_eval_eq (.monomial j (H x)) (∑ i, .C (a i) * (T.indicatorWeight (b i)).map (T.ev x : T.R →+* ℂ))
    ((Set.finite_singleton 0).infinite_compl.mono fun s (z : s ≠ 0) => by
      have := (h (.mk0 s z) x).symm.trans (e _)
      simp only [← torusCoaction_eval, Units.val_mk0] at this
      simpa [Polynomial.eval_finset_sum, Polynomial.eval_map, mul_comm] using this)
  simpa using congrArg (·.coeff j) this
def congruentPairs (V : ValuationSubring ℂ) : Subring (ℂ × ℂ) where
  carrier := {p | p.1 ∈ V ∧ p.2 ∈ V ∧ V.valuation (p.1 - p.2) < 1}
  one_mem' := ⟨one_mem V, one_mem V, by simp⟩
  zero_mem' := ⟨zero_mem V, zero_mem V, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, by
    rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm]; exact V.valuation.map_add_lt a.2.2 b.2.2⟩
  neg_mem' a := ⟨neg_mem a.1, neg_mem a.2.1, by rw [Prod.fst_neg, Prod.snd_neg, neg_sub_neg, Valuation.map_sub_swap]; exact a.2.2⟩
  mul_mem' := fun {p q} a b => ⟨mul_mem a.1 b.1, mul_mem a.2.1 b.2.1, by
    rw [Prod.fst_mul, Prod.snd_mul, show p.1 * q.1 - p.2 * q.2 = p.1 * (q.1 - q.2) + q.2 * (p.1 - p.2) by ring]
    exact V.valuation.map_add_lt ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 a.1)).trans_lt b.2.2))
      ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 b.2.1)).trans_lt a.2.2))⟩
section
variable {a a' b b' : ℂ}
theorem ne_zero_of_valuation_eq_one4 (u : V.valuation a = 1) : a ≠ 0 := fun z => by simp [z] at u
theorem mem_adjoin_place (u : V.valuation a = 1) : a ∈ V := (V.valuation_le_one_iff _).1 u.le
theorem valuation_eq_one_of_mul3 (h : a ∈ V) (k : b ∈ V) (u : V.valuation (a * b) = 1) : V.valuation a = 1 ∧ V.valuation b = 1 :=
  (IsUnit.mul_iff.1 ((V.valuation_eq_one_iff (⟨a, h⟩ * ⟨b, k⟩)).2 u)).imp (V.valuation_eq_one_iff _).1 (V.valuation_eq_one_iff _).1
theorem diag_mem_congruent (h : a ∈ V) : (a, a) ∈ congruentPairs V := ⟨h, h, by simp⟩
theorem valuation_eq_one_of_congruent (h : (a, a') ∈ congruentPairs V) (u : V.valuation a = 1) : V.valuation a' = 1 :=
  (V.valuation.map_eq_of_sub_lt ((V.valuation.map_sub_swap _ _).trans_lt (h.2.2.trans_eq u.symm))).trans u
theorem inv_mem_congruent (h : (a, a') ∈ congruentPairs V) (u : V.valuation a = 1) : (a⁻¹, a'⁻¹) ∈ congruentPairs V := ⟨inv_mem' V u.not_lt, inv_mem' V (valuation_eq_one_of_congruent h u).not_lt, by
  rw [inv_sub_inv (ne_zero_of_valuation_eq_one4 u) (ne_zero_of_valuation_eq_one4 (valuation_eq_one_of_congruent h u)), map_div₀, map_mul, u, valuation_eq_one_of_congruent h u, one_mul, div_one, Valuation.map_sub_swap]; exact h.2.2⟩
theorem right_mem_congruent_of_mul (h : (a, a') ∈ congruentPairs V) (u : V.valuation a = 1) (k : (a * b, a' * b') ∈ congruentPairs V) : (b, b') ∈ congruentPairs V := by
  simpa [ne_zero_of_valuation_eq_one4 u, ne_zero_of_valuation_eq_one4 (valuation_eq_one_of_congruent h u)] using mul_mem (inv_mem_congruent h u) k
end
theorem ev_smul_of_homogeneous {f} (h : T.extendedDegree j f) (s : ℂˣ) (x : T.X) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem isHomogeneous_prod_X2 (R : Type) [CommRing R] (I : Fin j → ι) : (∏ l, X (I l) : MvPolynomial ι R).IsHomogeneous j := by
  simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun _ _ => isHomogeneous_X R _
def evalPair2 (x x' : T.X) : T.R →+* ℂ × ℂ := (T.ev x : T.R →+* ℂ).prod (T.ev x')
theorem eval_pair_mem_congruent (h : m.sameValueAt V A x x') {f} (k : f ∈ m.B V A) : (T.ev x f, T.ev x' f) ∈ congruentPairs V := ⟨ev_mem h.1.1 k, ev_mem h.2.1.1 k, h.2.2 f k⟩
theorem sameValue_of_homogeneous_congruent (a : m.CoordinateFamily V x) (b : m.CoordinateFamily V x') (h : ∀ j, ∀ f ∈ m.B V A, T.extendedDegree j f → (T.ev x f, T.ev x' f) ∈ congruentPairs V) : m.sameValueAt V A x x' :=
  ⟨a, b, fun f k => (show f ∈ (congruentPairs V).comap (evalPair2 x x') by
    rw [← torusCoaction_eval_one f, Polynomial.eval_eq_sum_range]
    exact sum_mem fun j _ => mul_mem (h j _ (coeff_torusConjugate_mem_B k j) (coeff_torusCoaction_homogeneous f j)) (pow_mem (one_mem _) _)).2.2⟩
theorem sameValue_smul (h : m.sameValueAt V A x x') {t t' : ℂˣ} (c : (t.1, t'.1) ∈ congruentPairs V) (u : V.valuation t.1 = 1) : m.sameValueAt V A (t • x) (t' • x') :=
  sameValue_of_homogeneous_congruent (h.1.eq_one_of_unit u) (h.2.1.eq_one_of_unit (valuation_eq_one_of_congruent c u)) fun j f k d => by
    rw [ev_smul_of_homogeneous d, ev_smul_of_homogeneous d]; exact mul_mem (pow_mem c j) (eval_pair_mem_congruent h k)
theorem sameValue_mono {B : Subgroup T.G} (l : B ≤ A) (h : m.sameValueAt V B x x') : m.sameValueAt V A x x' :=
  ⟨h.1, h.2.1, fun f k => h.2.2 f (m.mem_integral_iff.2 ⟨fun g a => (m.mem_integral_iff.1 k).1 g (l a), (m.mem_integral_iff.1 k).2⟩)⟩
theorem exists_unit_coordinate2 (a : m.CoordinateFamily V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, u⟩ := (membership_iff.1 a).2; (support_nonempty4 k).imp u
theorem ev_smul_of_invariant2 {f} (h : f ∈ T.fixedPoints A) {g} (a : g ∈ A) (x : T.X) : T.ev (g • x) f = T.ev x f := by rw [← T.ev_smul_action g f x, h g a]
theorem homogeneous_sum_smul [Fintype ι] (c : ι → AlgNumbers) {g : ι → T.R} (h : ∀ i, T.extendedDegree j (g i)) : T.extendedDegree j (∑ i, c i • g i) := fun s x => by
  simp only [map_sum, map_smul, fun i => h i s x, Finset.mul_sum, mul_smul_comm]
structure logT (m : T.termModel) (V : ValuationSubring ℂ) (p : ℕ) (A : Subgroup T.G) : Prop where
  hRelation3 : ModPFrobenius.TaggedIndex m V p
  op : A ∈ T.Op
  le : A ≤ m.Γ
  intervalProjection2 : m.EtaleIdentityChart V A
structure hasGraphSizeBound (m : T.termModel) (V : ValuationSubring ℂ) (A : Subgroup T.G) (u : T.R) (F : T.X → ℂ) : Prop where
  mem : u ∈ m.A V ⊤ ∧ ∃ w, T.extendedDegree w u
  lq : ∃ (ι : Type) (_ : Finite ι) (y : ι → T.R), IsLocallyRational y u F
  hm : harm 0 F
  inv : ∀ g ∈ A, ∀ x, T.ev x u ≠ 0 → F (g • x) = F x
  rowSchedule : ∀ x, m.CoordinateFamily V x → V.valuation (T.ev x u) = 1 → F x ∈ V
variable {p : ℕ} {u : T.R} (invariant_integrality_holds : invariantIntegralityAtPrimes) (l : logT m V p A) (h : hasGraphSizeBound m V A u F) (a : m.CoordinateFamily V x) (b : V.valuation (T.ev x u) = 1)
include invariant_integrality_holds l h a b
theorem change_support_weight_bound : ∃ s ∈ m.A V ⊤, V.valuation (T.ev x s) = 1 ∧ ∃ (i j r : ℕ) (c : Fin r → V) (f : Fin r → m.B V A), T.extendedDegree i s ∧
    (∀ i, T.extendedDegree j (f i)) ∧ ∀ x, T.ev x s * F x = ∑ i, (c i).1 * T.ev x (f i) := by
  obtain ⟨c, k, v⟩ := a.2
  obtain ⟨ι, _, y, q⟩ := h.lq
  obtain ⟨n, e⟩ := exists_pow_eval_lower_bound q k
  obtain ⟨w, d⟩ := h.mem.2
  have s := pow_mem (mul_mem (m.monomial_mem2 V c) h.mem.1) (n + 1)
  obtain ⟨r, c', f, fx, e⟩ := exists_invariant_linear_expansion (A := A) e fun g t x => by
    rw [ev_smul_of_invariant2 (m.mem_invariants_of_mem_A s) (l.le t)]
    by_cases z : T.ev x u = 0
    · simp [z]
    · rw [h.inv g t x z]
  obtain ⟨N, r, c', f, e'⟩ := invariant_integrality_holds T m V p l.hRelation3 A l.op l.le l.intervalProjection2 u h.mem.1 ⟨x, a, b⟩ r c' f fx
    (fun x i _ z => e x ▸ mul_mem (m.ev_mem_of_coords_mem i.1 _ s) (h.rowSchedule x i z)) c k
  have d' := degree_mul4 (extended_degree_pow (m.monomial_homogeneous c) N) (extended_degree_pow (degree_mul4 (m.monomial_homogeneous c) d) (n + 1))
  exact ⟨_, mul_mem (pow_mem (m.monomial_mem2 V c) N) s, by simp [v, b], _, _, r, c', fun i => ⟨_, coeff_torusConjugate_mem_B (f i).2 _⟩, d', fun i => coeff_torusCoaction_homogeneous _ _,
    eval_eq_sum_homogeneous_coeff (H := fun x => T.ev x _ * F x) (fun t x => by simp only [ev_smul_of_homogeneous d', h.hm t x, pow_zero, one_mul]; exact mul_assoc _ _ _) fun x => by
      rw [← e', ← e, map_mul, map_pow, mul_assoc]⟩
theorem function_values_congruent (k : m.sameValueAt V A x x') : (F x, F x') ∈ congruentPairs V := by
  obtain ⟨s, q, v, -, -, r, c, f, -, -, e⟩ := change_support_weight_bound invariant_integrality_holds l h a b
  refine right_mem_congruent_of_mul (eval_pair_mem_congruent k (m.A_top_le_B l.le q)) v ?_
  rw [e, e, prod_mk_sum]
  exact sum_mem fun i _ => mul_mem (diag_mem_congruent (c i).2) (eval_pair_mem_congruent k (f i).2)
theorem exists_unit_form_for_function (k : V.valuation (F x) = 1) : ∃ j, ∃ f ∈ m.B V A, T.extendedDegree j f ∧ V.valuation (T.ev x f) = 1 ∧ ∀ x', m.CoordinateFamily V x' →
    m.CoordinatesIn AlgNumbers x' → V.valuation (T.ev x' f) = 1 → V.valuation (T.ev x' u) = 1 ∧ V.valuation (F x') = 1 := by
  obtain ⟨s, q, v, i, j, r, c, f, -, d', e⟩ := change_support_weight_bound invariant_integrality_holds l h a b
  obtain ⟨w, d⟩ := h.mem.2
  obtain ⟨c', hCMem, hCVal, hCSpec⟩ := upper_companion c (fun i => ⟨_, ev_mem a.1 (f i).2⟩) (by rw [← e, map_mul, v, k, one_mul])
  have t : ∑ i, c' i • (f i).1 ∈ m.B V A := sum_mem fun i _ => Algebra.smul_def (c' i) (f i).1 ▸ mul_mem (m.A_top_le_B l.le (m.algebraMap_mem5 (hCMem i))) (f i).2
  have ev : ∀ x, T.ev x (∑ i, c' i • (f i).1) = ∑ i, (c' i).1 * T.ev x (f i) := fun x => by simp [Algebra.smul_def]
  refine ⟨_, _, mul_mem (m.A_top_le_B l.le h.mem.1) t, degree_mul4 d (homogeneous_sum_smul c' d'), by rw [map_mul, map_mul, b, ev, hCVal, one_mul], fun x' a' r' v' => ?_⟩
  obtain ⟨v1, v2⟩ := valuation_eq_one_of_mul3 (m.ev_mem_of_coords_mem a'.1 _ h.mem.1) (ev_mem a'.1 t) ((congrArg _ (map_mul _ _ _)).symm.trans v')
  exact ⟨v1, (valuation_eq_one_of_mul3 (m.ev_mem_of_coords_mem a'.1 _ q) (h.rowSchedule x' a' v1) ((congrArg _ (e x')).trans (hCSpec (fun i => ⟨_, ev_mem a'.1 (f i).2⟩)
    (fun i => mem_algebraicClosure_iff.2 (isAlgebraic_ev r' _)) (ev x' ▸ v2)))).2⟩

end PureShimura2.FrobeniusNorm.B
