/- Reading edition
Defines congruence kernels of an l-adic Galois representation, bounds their indices by
matrix counts over ZMod N, and shows eigenvalue counts on idempotent blocks are stable
under powers and conjugation.
-/

import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.PureShimura.P.PadicCongruenceNeighborhoods

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound.B
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open SubdataAndModularForms (hMem8)
section
variable {X a b : ℝ} {e f : ℕ} (x : 2 ≤ X)
include x
theorem add_le_pow_succ_add (p : a ≤ X ^ e) (q : b ≤ X ^ f) : a + b ≤ X ^ (e + f + 1) := by
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_right e f)
  have := pow_le_pow_right₀ (one_le_two.trans x) (Nat.le_add_left f e)
  rw [pow_succ]; nlinarith [pow_pos (two_pos.trans_le x) (e + f)]
theorem mul_le_pow_add7 (p : a ≤ X ^ e) (q : b ≤ X ^ f) (o : 0 ≤ b := by positivity) : a * b ≤ X ^ (e + f) :=
  pow_add X e f ▸ mul_le_mul p q o (pow_pos (two_pos.trans_le x) e).le
theorem natCast_le_pow_self3 (c : ℕ) : (c : ℝ) ≤ X ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ two_pos.le x c)
omit x in
theorem pow_le_pow_mul5 (p : a ≤ X ^ e) (k : ℕ) (o : 0 ≤ a := by positivity) : a ^ k ≤ X ^ (e * k) := pow_mul X e k ▸ pow_le_pow_left₀ o p k
end
theorem index_le_card_of_fiber_condition {G β : Type} [Group G] [Finite β] (H : Subgroup G) (f : G → β) (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ Nat.card β := by
  have i : Function.Injective fun q : G ⧸ H => f q.out := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 (h _ _ e)
  have := Finite.of_injective _ i
  exact ⟨Subgroup.index_ne_zero_of_finite, Nat.card_le_card_of_injective _ i⟩
theorem card_matrix_zmod (n N : ℕ) : Nat.card (SquareMatrix n (ZMod N)) = N ^ n ^ 2 := (Nat.card_congr of.symm).trans (by simp [Nat.card_fun, ← pow_mul, pow_two])
theorem exists_max_of_bounded {α : Type} {S : Set α} (f : α → ℕ) {n : ℕ} (h : ∀ a, f a ≤ n) (o : S.Nonempty) : ∃ a ∈ S, ∀ b ∈ S, f b ≤ f a :=
  have b : BddAbove (f '' S) := ⟨n, by rintro _ ⟨a, -, rfl⟩; exact h a⟩
  let ⟨a, p, e⟩ := Nat.sSup_mem (o.image f) b; ⟨a, p, fun c q => (le_csSup b ⟨c, q, rfl⟩).trans_eq e.symm⟩
theorem sameValueAt_iff_padic {n N : ℕ} (o : 0 < N) {A B : SquareMatrix n ℤ} :
    sameValueAt N A B ↔ ∀ (l : ℕ) [Fact l.Prime], EntriesBounded2 ‖(N : ℚ_[l])‖ (toPadicSquareMatrix (l := l) (queryKey A) - toPadicSquareMatrix (queryKey B)) := by
  have e : ∀ (l : ℕ) [Fact l.Prime], toPadicSquareMatrix (l := l) (queryKey A) - toPadicSquareMatrix (queryKey B) = (queryKey (A - B)).map (Rat.castHom _) := fun l _ =>
    Matrix.ext fun i j => by simp [toPadicSquareMatrix, queryKey]
  have := padic_bounds_iff_int_scaled (A := queryKey (A - B)) N (by positivity) (r := fun l => ‖(N : ℚ_[l])‖) fun l => by simp
  refine ⟨fun h l p => ?_, fun h i j => ?_⟩
  · choose c h using h
    rw [e]; exact this.2 ⟨of c, Matrix.ext fun i j => by simp [queryKey, h]⟩ ⟨l, p.out⟩
  · obtain ⟨c, h⟩ := this.1 fun l => by rw [← e]; exact h l
    exact ⟨c i j, by exact_mod_cast (show (N : ℚ) * (c i j : ℚ) = ((A - B) i j : ℤ) from congrFun₂ h i j).symm⟩
theorem mem_fixing_subgroup_iff2 {k : ComplexSubfield} {σ : IsIntegralAutomorph} : σ ∈ hgLe2 k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
theorem fixing_antitone {k k' : ComplexSubfield} (h : k ≤ k') : hgLe2 k' ≤ hgLe2 k := fixingSubgroup_antitone _ _ h
theorem binaryEquiv (k : ComplexSubfield) [FiniteDimensional ℚ k] : NumberField k := ⟨⟩
section
variable {k : ComplexSubfield} {A B : Subgroup (hgLe2 k)} {r r' : ℕ}
def PolynomialAction (A : Subgroup (hgLe2 k)) : Prop := ∃ k' : ComplexSubfield, FiniteDimensional ℚ k' ∧ ∀ σ : hgLe2 k, σ.1 ∈ hgLe2 k' → σ ∈ A
def ContainsInertiaAwayFrom (r : ℕ) (A : Subgroup (hgLe2 k)) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : hgLe2 k), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → Siegel2.uniformHeightOrSubspace.IsInertiaOnAlgebraic O σ.1 → σ ∈ A
theorem PolynomialAction.polynomialAction_inf (a : PolynomialAction A) (b : PolynomialAction B) : PolynomialAction (A ⊓ B) := by
  obtain ⟨⟨k₁, _, a⟩, k₂, _, b⟩ := And.intro a b
  exact ⟨k₁ ⊔ k₂, inferInstance, fun σ h => ⟨a σ (fixing_antitone le_sup_left h), b σ (fixing_antitone le_sup_right h)⟩⟩
theorem PolynomialAction.mono (a : PolynomialAction A) (h : A ≤ B) : PolynomialAction B := a.imp fun _ a => ⟨a.1, fun σ b => h (a.2 σ b)⟩
theorem ContainsInertiaAwayFrom.mono (a : ContainsInertiaAwayFrom r A) (h : A ≤ B) (d : r ∣ r') : ContainsInertiaAwayFrom r' B := fun q O σ p n v i => h (a q O σ p (mt (·.trans d) n) v i)
theorem inertiaFixed_mono_dvd {N : Subgroup IsIntegralAutomorph} (a : IsFixedByInertia r N) (d : r ∣ r') : IsFixedByInertia r' N := fun q O σ p n => a q O σ p (mt (·.trans d) n)
theorem exists_inertia_bound_of_finiteDimensional (hIndex2 : NumberFieldGaloisIndex) (k : ComplexSubfield) [FiniteDimensional ℚ k] : ∃ r, 0 < r ∧ IsFixedByInertia r (hgLe2 k) :=
  have := binaryEquiv k; ⟨_, Int.natAbs_pos.2 (discr_ne_zero k), (hIndex2 k).2⟩
theorem PolynomialAction.stepIndex (hIndex2 : NumberFieldGaloisIndex) (a : PolynomialAction A) : A.index ≠ 0 := by
  obtain ⟨k', _, a⟩ := a
  have := binaryEquiv k'
  have : (hgLe2 k').FiniteIndex := ⟨(hIndex2 k').1 ▸ finrank_pos.ne'⟩
  exact (Subgroup.finiteIndex_of_le (H := (hgLe2 k').subgroupOf (hgLe2 k)) a).index_ne_zero
theorem exists_small_prime_frobenius_in_coset (vanishing_of_lattice_translates : EffectiveBoundStatement) (hIndex2 : NumberFieldGaloisIndex) : ∃ c : ℕ, ∀ (k : ComplexSubfield) [FiniteDimensional ℚ k] (A : Subgroup (hgLe2 k)) (τ : hgLe2 k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → PolynomialAction A → IsFixedByInertia r (hgLe2 k) → ContainsInertiaAwayFrom r A → ∃ (p : ℕ) (v : RulePiece p), ∃ g ∈ A, PadicFrobeniusLift.tailComplementSum v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := vanishing_of_lattice_translates.imp fun c h k _ A τ r n hN ⟨k', _, o⟩ u u' => by
  have := binaryEquiv k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (hgLe2 k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, fixing_antitone le_sup_left m⟩, o _ (fixing_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) hN
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (hIndex2 k).1] using f⟩
end
section
variable {D : Datum2} {C : D.ThetaFamilyData} {k : ComplexSubfield} {y : Vec2 D.n ℝ} (R : CompatibleLAdicSystem C k y) {M N : ℕ} {σ τ s : hgLe2 k}
theorem haAux7 (l : ℕ) [Fact l.Prime] (σ : hgLe2 k) : hHeightAux4 D.L (R.ϱ l σ) := (R.ex σ).elim fun u h => (R.lim σ u h l).1
variable {R}
theorem congr_mul_left_right (h : R.natSmulCancels N σ τ) (a b : hgLe2 k) : R.natSmulCancels N (a * σ * b) (a * τ * b) := fun l _ => by
  have := (RationalPeriodMap.mul (v := padicVal l) (haAux7 R l a).2.1 (h l) one_pos.le (norm_nonneg _)).mul (haAux7 R l b).2.1 (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at this
theorem congr_symm2 (h : R.natSmulCancels N σ τ) : R.natSmulCancels N τ σ := fun l _ => neg_sub (R.ϱ l σ) _ ▸ entry_bound_neg (v := padicVal l) (h l)
theorem congr_trans2 (h : R.natSmulCancels N σ τ) (h' : R.natSmulCancels N τ s) : R.natSmulCancels N σ s := fun l _ =>
  sub_add_sub_cancel (R.ϱ l σ) (R.ϱ l τ) _ ▸ RationalPeriodMap.add (v := padicVal l) (h l) (h' l)
variable (R) in
def K (N : ℕ) : Subgroup (hgLe2 k) where
  carrier := {σ | R.natSmulCancels N σ 1}
  one_mem' l _ i j := by simp
  mul_mem' {a b} p q := congr_trans2 (by simpa using congr_mul_left_right p 1 b) q
  inv_mem' {a} p := congr_symm2 (by simpa using congr_mul_left_right p a⁻¹ 1)
instance : (K R N).Normal := ⟨fun a p g => show R.natSmulCancels _ _ 1 by simpa using congr_mul_left_right p g g⁻¹⟩
theorem congr_iff_mem_kernel : R.natSmulCancels N σ τ ↔ τ⁻¹ * σ ∈ K R N :=
  ⟨fun h => show R.natSmulCancels _ _ 1 by simpa using congr_mul_left_right h τ⁻¹ 1, fun h => by simpa using congr_mul_left_right h τ 1⟩
theorem congruenceSubgroup_le_of_dvd (h : M ∣ N) : K R N ≤ K R M := fun _ a l _ i j => (a l i j).trans (padic_norm_natCast_anti_dvd h)
theorem coeffValLe_of_mem_kernel_prime_pow {l j : ℕ} [Fact l.Prime] (h : σ ∈ K R (l ^ j)) : EntriesBounded2 (‖(l : ℚ_[l])‖ ^ j) (R.ϱ l σ - 1) := by simpa using h l
theorem controlled_approx_of_same_point {n l : ℕ} [Fact l.Prime] {r : ℝ} {X Y A B : SquareMatrix n ℚ_[l]} (p : EntriesBounded2 r (X - A)) (q : EntriesBounded2 r (Y - B)) : EntriesBounded2 r (X - Y) ↔ EntriesBounded2 r (A - B) :=
  ⟨fun h => (by abel : -(X - A) + (X - Y) + (Y - B) = A - B) ▸ (RationalPeriodMap.add (v := padicVal l) (entry_bound_neg p) h).add q, fun h =>
    (by abel : X - A + (A - B) + -(Y - B) = X - Y) ▸ (RationalPeriodMap.add (v := padicVal l) p h).add (entry_bound_neg q)⟩
theorem mem_kernel_iff_sameValueAt (o : 0 < N) {u} (h : C.GaloisCompatibleData σ.1 y y u) : σ ∈ K R N ↔ sameValueAt N (u N) 1 := (forall₂_congr fun (l : ℕ) (_ : Fact l.Prime) => by
  exact controlled_approx_of_same_point ((R.lim σ u h l).2 N o) fun i j => by simp [toPadicSquareMatrix, queryKey, one_apply]).trans (sameValueAt_iff_padic o).symm
variable (R)
theorem kernel_index_le (o : 0 < N) : (K R N).index ≠ 0 ∧ (K R N).index ≤ N ^ D.n ^ 2 := by
  choose u h using R.ex
  have : NeZero N := ⟨o.ne'⟩
  exact card_matrix_zmod D.n N ▸ index_le_card_of_fiber_condition _ (fun σ => (u σ N).map Int.cast) fun a b e => congr_iff_mem_kernel.1 fun l _ =>
    (controlled_approx_of_same_point ((R.lim b _ (h b) l).2 N o) ((R.lim a _ (h a) l).2 N o)).2 ((sameValueAt_iff_padic o).1 (fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)) l)
theorem kernel_open (o : 0 < N) : PolynomialAction (K R N) := (R.exists_finite_valuation_conditions N o).imp fun _ a => ⟨a.1, fun σ m => (a.2 σ m).elim fun _ b => (mem_kernel_iff_sameValueAt o b.1).2 b.2⟩
end
section
variable {n : ℕ} {F : Type} [Field F]
theorem idempotent_combination_mul {A : Type} [Ring A] {ε a b c d : A} (e : ε * ε = ε) (p : Commute ε a) (q : Commute ε c) :
    (ε * a + (1 - ε) * c) * (ε * b + (1 - ε) * d) = ε * (a * b) + (1 - ε) * (c * d) := by
  have r : ∀ x, ε * (ε * x) = ε * x := fun x => by rw [← mul_assoc, e]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_assoc, ← p.left_comm, ← q.left_comm, r]; abel
theorem idempotent_block_mul_one {A : Type} [Ring A] {ε a : A} (e : ε * ε = ε) (p : Commute ε a) (b : A) :
    (ε * a + (1 - ε)) * (ε * b + (1 - ε)) = ε * (a * b) + (1 - ε) := by
  simpa only [mul_one] using idempotent_combination_mul (b := b) (d := 1) e p (Commute.one_right ε)
theorem aeval_map_ringHom3 {F' : Type} [Field F'] (i : F →+* F') (A : SquareMatrix n F) (P : Polynomial F) :
    (Polynomial.aeval A P).map i = Polynomial.aeval (A.map i) (P.map i) :=
  Polynomial.map_aeval_eq_aeval_map (ψ := i.mapMatrix) (RingHom.ext fun x => Matrix.ext fun a b => by
    simp [algebraMap_matrix_apply, apply_ite i]) P A
theorem map_mem_adjoin {F' : Type} [Field F'] (i : F →+* F') {A x : SquareMatrix n F} (h : x ∈ Algebra.adjoin F {A}) : x.map i ∈ Algebra.adjoin F' {A.map i} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨P, rfl⟩ := h
  exact ⟨_, (aeval_map_ringHom3 i A P).symm⟩
theorem padic_cast_map_eq_complex {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (A : SquareMatrix n ℚ) : (toPadicSquareMatrix A).map i = hMem8 A := Matrix.ext fun _ _ => map_ratCast i _
variable {ε g : SquareMatrix n ℂ}
theorem spectrum_card_le_dimension (g : SquareMatrix n ℂ) : spectrumCard g ≤ n := by
  classical
  rw [spectrumCard, show spectrum ℂ g = ↑g.charpoly.roots.toFinset from Set.ext fun x => by
    simp [mem_spectrum_iff_isRoot_charpoly, g.charpoly_monic.ne_zero], Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by simp))
theorem spectrumCard_pow_eq (e : ε * ε = ε) (c : Commute ε g) (u : IsUnit g) (t : IsNeat g) {m : ℕ} (o : 0 < m) :
    spectrumCard (ε * g ^ m + (1 - ε)) = spectrumCard (ε * g + (1 - ε)) := by
  have p : ∀ m : ℕ, ε * g ^ m + (1 - ε) = (ε * g + (1 - ε)) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m h => rw [pow_succ', pow_succ', ← h, idempotent_block_mul_one e c]
  have s : ∀ μ ∈ spectrum ℂ (ε * g + (1 - ε)), ∃ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, z.1 = μ := fun μ a => by
    obtain rfl | d := eq_or_ne μ 1
    · exact ⟨1, one_mem _, rfl⟩
    have : μ ∈ spectrum ℂ g := fun b => a <| by
      have k := (Algebra.commutes μ ε).symm
      have := idempotent_combination_mul (b := algebraMap ℂ _ μ - 1) (d := algebraMap ℂ _ μ - g) e (Commute.sub_right k c) (Commute.sub_right k (.one_right ε))
      rw [show ε * (algebraMap ℂ _ μ - g) + (1 - ε) * (algebraMap ℂ _ μ - 1) = algebraMap ℂ _ μ - (ε * g + (1 - ε)) by noncomm_ring,
        show algebraMap ℂ (SquareMatrix n ℂ) μ - 1 = algebraMap ℂ _ (μ - 1) by simp, Algebra.commutes (μ - 1), ← add_mul, add_sub_cancel, one_mul] at this
      have w := (isUnit_iff_isUnit_det _).1 (this ▸ IsUnit.mul b ((sub_ne_zero.2 d).isUnit.map _))
      rw [det_mul] at w
      exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left w)
    exact ⟨.mk0 μ (spectrum.ne_zero_of_mem_of_unit (a := u.unit) this), Subgroup.subset_closure this, rfl⟩
  rw [p, spectrumCard, spectrum.map_pow_of_pos _ o]
  refine Set.InjOn.ncard_image fun μ a ν b h => ?_
  obtain ⟨⟨z, a', rfl⟩, w, b', rfl⟩ := And.intro (s μ a) (s ν b)
  exact congrArg Units.val (div_eq_one.1 (t _ (div_mem a' b') (isOfFinOrder_iff_pow_eq_one.2 ⟨m, o, by
    rw [div_pow, div_eq_one]; exact Units.ext h⟩)))
theorem spectrumCard_conj_eq {W A B : SquareMatrix n ℂ} (u : IsUnit W) (c : Commute ε W) (h : W * A = B * W) : spectrumCard (ε * B + (1 - ε)) = spectrumCard (ε * A + (1 - ε)) := by
  obtain ⟨W, rfl⟩ := u
  rw [spectrumCard, spectrumCard, ← spectrum.units_conjugate (u := W) (a := ε * A + _), (W.mul_inv_eq_iff_eq_mul (c := ε * B + (1 - ε))).2]
  rw [mul_add, add_mul, mul_assoc, ← h, c.left_comm, mul_sub, sub_mul, c.eq, mul_one, one_mul]
open MvPolynomial in
theorem exists_poly_preserving_spectrum_lower (h : SpectrumCardAlgebraic) (ε : SquareMatrix n ℂ) : ∃ d, ∀ g : SquareMatrix n ℂ, ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, Q.totalDegree ≤ d ∧
    eval (fun a => g a.1 a.2) Q ≠ 0 ∧ ∀ g' : SquareMatrix n ℂ, eval (fun a => g' a.1 a.2) Q ≠ 0 → spectrumCard (ε * g + (1 - ε)) ≤ spectrumCard (ε * g' + (1 - ε)) := by
  choose 𝒬 q using h n
  choose s s1 s2 using fun m => (Submodule.fg_span_iff_fg_span_finset_subset (𝒬 m)).1 (IsNoetherian.noetherian (Ideal.span (𝒬 m)))
  let f : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n × Fin n) ℂ :=
    aeval fun a => ∑ j, C (ε a.1 j) * X (j, a.2) + C ((1 - ε) a.1 a.2)
  have e : ∀ (g : SquareMatrix n ℂ) Q, eval (fun a => g a.1 a.2) (f Q) = aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q := fun g Q =>
    (comp_aeval_apply _ ((aeval fun a : _ × _ => g a.1 a.2).restrictScalars ℤ) Q).trans (by simp [mul_apply])
  refine ⟨(Finset.range n).sup fun m => (s m).sup fun Q => (f Q).totalDegree, fun g => ?_⟩
  obtain o | ⟨m, o⟩ := (spectrumCard (ε * g + (1 - ε))).eq_zero_or_eq_succ_pred.imp_right fun a => Exists.intro (p := fun m => _ = Nat.succ m) _ a
  · exact ⟨1, by simp, by simp, fun _ _ => o ▸ Nat.zero_le _⟩
  obtain ⟨Q, a, b⟩ : ∃ Q ∈ s m, aeval (fun a => (ε * g + (1 - ε)) a.1 a.2) Q ≠ 0 := by
    by_contra! c
    exact absurd ((q m ℂ _).2 fun Q a => (Submodule.span_le (p := RingHom.ker (aeval _))).2 c ((s2 m).le (Submodule.subset_span a)))
      (not_le.2 (m.lt_succ_self.trans_eq o.symm))
  exact ⟨f Q, Finset.le_sup_of_le (Finset.mem_range.2 (o.ge.trans (spectrum_card_le_dimension _))) (Finset.le_sup (f := fun Q => (f Q).totalDegree) a), e g Q ▸ b,
    fun g' c => o.le.trans (not_le.1 fun d => c ((e g' Q).trans ((q m ℂ _).1 d Q (s1 m a))))⟩
end
section
variable {D : Datum2} {C : D.ThetaFamilyData} {k : ComplexSubfield} {y : Vec2 D.n ℝ} {R : CompatibleLAdicSystem C k y} {σ : hgLe2 k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) {ε : SquareMatrix D.n ℂ}
theorem rep_mem_adjoin_of_log (log : LogarithmExistence) (h : σ ∈ K R (l ^ 2)) {a} (p : BoxInputIndex D.L (R.ϱ l σ) a) : R.ϱ l σ ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a} :=
  ((log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l σ)).2 a p).2.2 fun a b => (coeffValLe_of_mem_kernel_prime_pow h a b).trans_lt (by
    rw [← Padic.norm_p]; exact pow_lt_self_of_lt_one₀ (norm_natCast_pos (Fact.out : l.Prime).pos) Padic.norm_p_lt_one one_lt_two)
theorem idempotent_commute_rep (log : LogarithmExistence) (h : σ ∈ K R (l ^ 2)) (e : HasExactLevel D ε) : Commute ε ((R.ϱ l σ).map i) :=
  (log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l σ)).1.elim fun _ p =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (map_mem_adjoin i (rep_mem_adjoin_of_log log h p)) (by rw [ad_map_ringHom]; exact e.2.1 _)
theorem spectrumCount_pow_eq (unipotentCriterion_holds : UnipotentCriterion) (log : LogarithmExistence) (h : σ ∈ K R (l ^ 2)) (e : HasExactLevel D ε) {m : ℕ} (o : 0 < m) :
    binaryEncode i ε (R.ϱ l (σ ^ m)) = binaryEncode i ε (R.ϱ l σ) := by
  rw [binaryEncode, map_pow, Matrix.map_pow]
  exact spectrumCard_pow_eq e.1 (idempotent_commute_rep i log h e) ((haAux7 R l σ).1.1.map i.mapMatrix) ((unipotentCriterion_holds _).1 l i _ (coeffValLe_of_mem_kernel_prime_pow h)) o
theorem commute_generators_of_uniformization {W : SquareMatrix D.n ℚ_[l]} (h : CommutesWithGenerators D W) : ∀ ω ∈ PureShimura2.W.boundedIntegralGeneratorData D, Commute (hMem8 ω) (W.map i) := fun ω a => by
  rw [← padic_cast_map_eq_complex i]; exact Commute.map (h ω a).symm i.mapMatrix
theorem idempotent_commute_of_uniformization (hScalarAction : CentralIdempotentDecomposition) {W : SquareMatrix D.n ℚ_[l]} (h : CommutesWithGenerators D W) (e : HasExactLevel D ε) : Commute ε (W.map i) := by
  obtain ⟨s, a, -, b, -⟩ := (hScalarAction D).2
  exact Commute.span_left (by rintro _ ⟨ω, c, rfl⟩; exact commute_generators_of_uniformization i h ω c) ε (b.le (Submodule.subset_span ((a ε).2 e)))
theorem spectrumCount_pow_eq_conj (hScalarAction : CentralIdempotentDecomposition) {W : SquareMatrix D.n ℚ_[l]} {δ : SquareMatrix D.n ℚ} {c e : ℕ} (u : hHeightAux4 D.L W) (h : CommutesWithGenerators D W) (p : W * toPadicSquareMatrix δ ^ e = R.ϱ l σ ^ c * W)
    (q : HasExactLevel D ε) (j : ℕ) : binaryEncode i ε (R.ϱ l (σ ^ (c * j))) = spectrumCard (ε * hMem8 δ ^ (e * j) + (1 - ε)) :=
  spectrumCard_conj_eq (u.1.1.map i.mapMatrix) (idempotent_commute_of_uniformization i hScalarAction h q) (by
    rw [← padic_cast_map_eq_complex i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact ((SemiconjBy.pow_right p j).map i.mapMatrix).eq)
end
theorem exists_bounded_index_normal_subgroup_coset_max (coordWeight : BoundedIndexNonvanishingSubgroup) (ne : SpectrumCardAlgebraic) (unipotentCriterion_holds : UnipotentCriterion) (log : LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) (D : Datum2) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ,
    ∀ {C : D.ThetaFamilyData} {k y} (R : CompatibleLAdicSystem C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (hgLe2 k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, HasExactLevel D ε → ∀ τ ∈ K R (l ^ 2), binaryEncode i ε (R.ϱ l τ) ≤ binaryEncode i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (hScalarAction D).2
  choose d Q cartanForm_map_one complement_mul_add theta_structure_properties using exists_poly_preserving_spectrum_lower (n := D.n) ne
  refine (coordWeight (Fin D.n) l (s.sup d) s.card).imp fun c h C k y R i G G₂ g₀ m p p' nm hPair => ?_
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), binaryEncode i ε (R.ϱ l τ) ≤ binaryEncode i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := exists_max_of_bounded (S := K R (l ^ 2)) (fun τ => binaryEncode i ε (R.ϱ l τ)) (fun _ => spectrum_card_le_dimension _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hPair τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (spectrumCount_pow_eq i unipotentCriterion_holds log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨hPair⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, hExponent, e0, hExponentBound, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => coeffValLe_of_mem_kernel_prime_pow (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨(cartanForm_map_one _ _).trans (Finset.le_sup (s.equivFin.symm j).2), g (s.equivFin.symm j), complement_mul_add _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, hExponentBound _ b.1 fun u v => (coeffValLe_of_mem_kernel_prime_pow b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ hExponent
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (theta_structure_properties ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end PureShimura2.EffectiveLieBound.B
