/- Reading edition
Proves basic lemmas on transcendence bases, maximal valuations and heights, shows the
height-conductor bound is closed under sums, products and powers, and packages it into
submodules with finite generation facts.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set
variable {k K Ω σ τ ι : Type} [Field k] [Field K] [Field Ω] [Algebra k K]
theorem charZero_of_algebra (k K : Type) [Field k] [Field K] [Algebra k K] [CharZero k] : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
section
variable [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K]
theorem FinitelyGeneratedExtension.trans (a : FinitelyGeneratedExtension k Ω) (b : FinitelyGeneratedExtension Ω K) : FinitelyGeneratedExtension k K :=
  have := fg_top_iff.1 a
  have := fg_top_iff.1 b
  fg_top_iff.2 (.comp k Ω K)
variable (Ω) in
theorem FinitelyGeneratedExtension.top (a : FinitelyGeneratedExtension k K) : FinitelyGeneratedExtension Ω K :=
  have := fg_top_iff.1 a
  fg_top_iff.2 (.of_comp k Ω K)
theorem isTranscendenceBasis_sum_elim {t : τ → Ω} {y : σ → K} (a : IsTranscendenceBasis k t) (b : IsTranscendenceBasis Ω y) :
    IsTranscendenceBasis k (Sum.elim (algebraMap Ω K ∘ t) y) := by
  have := (a.sumElim_comp b).comp_equiv (Equiv.sumComm τ σ)
  convert this using 1
  ext (i | i) <;> rfl
theorem IsDiscreteValuationRingOver.dropUnit {O : ValuationSubring K} (h : IsDiscreteValuationRingOver Ω O) : IsDiscreteValuationRingOver k O := ⟨h.1, fun c => IsScalarTower.algebraMap_apply k Ω K c ▸ h.2 _⟩
end
theorem FinitelyGeneratedExtension.fin (f : FinitelyGeneratedExtension k K) [Algebra.IsAlgebraic k K] : FiniteDimensional k K :=
  have := fg_top_iff.1 f
  Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem valuation_le_maxValuation [Fintype ι] (O : ValuationSubring K) (b : ι → K) (i : ι) : O.valuation (b i) ≤ maxValuation2 O b :=
  Finset.le_sup (f := fun i => O.valuation (b i)) (Finset.mem_univ i)
section
variable [Fintype ι] (b : ι → K) (O : ValuationSubring K)
theorem one_le_height7 : 1 ≤ ht b O := le_max_left _ _
theorem height_pos : 0 < ht b O := zero_lt_one.trans_le (one_le_height7 b O)
theorem valuation_le_inv_height (i : ι) : O.valuation (b i) ≤ ht b O := (valuation_le_maxValuation O b i).trans (le_max_right _ _)
variable {b O}
theorem ht_le_of_forall_valuation_le {γ : O.ValueGroup} (h : 1 ≤ γ) (h' : ∀ i, O.valuation (b i) ≤ γ) : ht b O ≤ γ := max_le h (Finset.sup_le fun i _ => h' i)
theorem ht_mono_of_range_subset [Fintype τ] {b' : τ → K} (h : range b ⊆ range b') : ht b O ≤ ht b' O := ht_le_of_forall_valuation_le (one_le_height7 _ _) fun i => by
  obtain ⟨j, e⟩ := h ⟨i, rfl⟩
  exact e ▸ valuation_le_inv_height b' O j
variable (b O) in
theorem exists_mem_valuation_eq_height : ∃ β ∈ insert 1 (range b), β ≠ 0 ∧ O.valuation β = ht b O := by
  obtain ⟨β, m, h⟩ := exists_max_image (insert 1 (range b)) O.valuation ((finite_range b).insert 1) ⟨1, .inl rfl⟩
  have e : O.valuation β = ht b O := le_antisymm (by
    rcases m with rfl | ⟨i, rfl⟩
    exacts [(map_one _).trans_le (one_le_height7 _ _), valuation_le_inv_height b O i]) (ht_le_of_forall_valuation_le ((map_one _).ge.trans (h 1 (.inl rfl))) fun i => h _ (.inr ⟨i, rfl⟩))
  exact ⟨β, m, O.valuation.pos_iff.1 (e ▸ height_pos b O), e⟩
end
variable [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {O : ValuationSubring K} {m m' : ℕ} {g g' : K} {γ γ' : O.ValueGroup}
theorem TranscendenceBasisWithDualDerivations.fin (h : TranscendenceBasisWithDualDerivations z D) : FiniteDimensional (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  (FinitelyGeneratedExtension.top _ h.fg).fin
theorem TranscendenceBasisWithDualDerivations.sector_and_auxiliary_inputs [CharZero k] (h : TranscendenceBasisWithDualDerivations z D) : Algebra.IsSeparable (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  have := charZero_of_algebra k (adjoin k (range z))
  inferInstance
theorem HasLogJacobianValuationBound.eq_zero_of_zsmul_eq_zero (a : HasLogJacobianValuationBound D O m g γ) (b : HasLogJacobianValuationBound D O m' g' γ') : ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (map_log_jacobian_det D u) ^ m ∧
    O.valuation g' ≤ γ' * O.valuation (map_log_jacobian_det D u) ^ m' := by
  obtain ⟨u, p, q⟩ := a
  obtain ⟨u', p', q'⟩ := b
  rcases le_total (O.valuation (map_log_jacobian_det D u)) (O.valuation (map_log_jacobian_det D u')) with l | l
  exacts [⟨u', p', q.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _)), q'⟩, ⟨u, p, q, q'.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _))⟩]
theorem HasLogJacobianValuationBound.add (a : HasLogJacobianValuationBound D O m g γ) (b : HasLogJacobianValuationBound D O m g' γ) : HasLogJacobianValuationBound D O m (g + g') γ :=
  (a.eq_zero_of_zsmul_eq_zero b).imp fun _ h => ⟨h.1, O.valuation.map_add_le h.2.1 h.2.2⟩
theorem HasLogJacobianValuationBound.mul (a : HasLogJacobianValuationBound D O m g γ) (b : HasLogJacobianValuationBound D O m' g' γ') : HasLogJacobianValuationBound D O (m + m') (g * g') (γ * γ') :=
  (a.eq_zero_of_zsmul_eq_zero b).imp fun _ h => ⟨h.1, by rw [map_mul, pow_add, mul_mul_mul_comm]; exact mul_le_mul' h.2.1 h.2.2⟩
theorem HasLogJacobianValuationBound.mono (a : HasLogJacobianValuationBound D O m g γ) (l : γ ≤ γ') : HasLogJacobianValuationBound D O m g γ' := a.imp fun _ h => ⟨h.1, h.2.trans (mul_le_mul' l le_rfl)⟩
theorem heightConductorBound_zero_iff : HasLogJacobianValuationBound D O 0 g γ ↔ O.valuation g ≤ γ := ⟨fun ⟨_, _, h⟩ => by simpa using h, fun h => ⟨0, fun _ => O.zero_mem, by simpa using h⟩⟩
theorem HasLogJacobianValuationBound.smul (a : HasLogJacobianValuationBound D O m g γ) (l : O.valuation g' * γ ≤ γ') : HasLogJacobianValuationBound D O m (g' * g) γ' := by
  simpa using ((heightConductorBound_zero_iff.2 le_rfl).mul a).mono l
theorem HasLogJacobianValuationBound.pow (a : HasLogJacobianValuationBound D O m g γ) (n : ℕ) : HasLogJacobianValuationBound D O (n * m) (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simpa using heightConductorBound_zero_iff.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using h.mul a
theorem heightConductorBound_prod (s : Finset ι) {m : ι → ℕ} {g : ι → K} {γ : ι → O.ValueGroup} (h : ∀ i ∈ s, HasLogJacobianValuationBound D O (m i) (g i) (γ i)) :
    HasLogJacobianValuationBound D O (∑ i ∈ s, m i) (∏ i ∈ s, g i) (∏ i ∈ s, γ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using heightConductorBound_zero_iff.2 (map_one _).le
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons]
    exact (h i (Finset.mem_cons_self _ _)).mul (ih fun j l => h j (Finset.mem_cons_of_mem l))
variable (D m γ) in
def boundedSubmodule2 (F : Type) [Field F] [Algebra F K] (o : Over F O) : Submodule F K where
  carrier := {g | HasLogJacobianValuationBound D O m g γ}
  add_mem' := HasLogJacobianValuationBound.add
  zero_mem' := ⟨0, fun _ => O.zero_mem, by simp⟩
  smul_mem' c g h := (Algebra.smul_def c g).symm ▸ HasLogJacobianValuationBound.smul h (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c)))
section
variable {F : Type} [Field F] [Algebra F K] {o : Over F O} {U U' : Submodule F K}
theorem mul_le_boundedSubmodule (a : U ≤ boundedSubmodule2 D m γ F o) (b : U' ≤ boundedSubmodule2 D m' γ' F o) : U * U' ≤ boundedSubmodule2 D (m + m') (γ * γ') F o := mul_le.2 fun _ p _ q => HasLogJacobianValuationBound.mul (a p) (b q)
theorem pow_le_boundedSubmodule (a : U ≤ boundedSubmodule2 D m γ F o) (n : ℕ) : U ^ n ≤ boundedSubmodule2 D (n * m) (γ ^ n) F o := by
  induction n with
  | zero => simpa using show (1 : K) ∈ boundedSubmodule2 D 0 1 F o from heightConductorBound_zero_iff.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using mul_le_boundedSubmodule h a
end
variable (D m) in
def weightedDerivationSpace (w : ∀ O : ValuationSubring K, O.ValueGroup) : Submodule k K := ⨅ (O) (h : IsDiscreteValuationRingOver k O), boundedSubmodule2 D m (w O) k h.2
theorem mem_weightedDerivationSpace_iff {w : ∀ O : ValuationSubring K, O.ValueGroup} : g ∈ weightedDerivationSpace D m w ↔ TaggedIndex D m w g := by
  simp only [weightedDerivationSpace, Submodule.mem_iInf]; rfl
section
variable {R L κ I : Type} [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Algebra k L] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Fintype I] [DecidableEq I]
  {t : τ → Ω} {y : κ → R} {j : I → R →ₐ[Ω] L} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω} {f : L}
variable (k t y j m c b) in
def growthSpace : Submodule k L := ⨅ (D) (_ : TranscendenceBasisWithDualDerivations (k := k) (Z t y j) D), weightedDerivationSpace D m fun O => ht (algebraMap Ω L ∘ b) O ^ c
theorem mem_growthSpace_iff : f ∈ growthSpace k m t y j c b ↔ Good k t y j m c b f := by
  simp only [growthSpace, Submodule.mem_iInf, mem_weightedDerivationSpace_iff]; rfl
theorem Good.mono (h : Good k t y j m c b f) (p : c ≤ c') (q : range b ⊆ range b') : Good k t y j m c' b' f := fun D a O o =>
  (h D a O o).mono ((pow_le_pow_left' (ht_mono_of_range_subset (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (one_le_height7 _ _) p))
end
theorem TranscendenceBasisWithDualDerivations.base_proof [CharZero k] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Fintype τ] [DecidableEq τ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : σ → K}
    {D' : τ ⊕ σ → Derivation k K K} (a : TranscendenceBasisWithDualDerivations t D₀) (b : TranscendenceBasisWithDualDerivations (Sum.elim (algebraMap Ω K ∘ t) y) D') (c : Ω) :
    (∀ i, D' (.inl i) (algebraMap Ω K c) = algebraMap Ω K (D₀ i c)) ∧ ∀ i, D' (.inr i) (algebraMap Ω K c) = 0 := by
  have := a.sector_and_auxiliary_inputs
  have h := fun i => chain_of_normal a.dual (IsScalarTower.toAlgHom k Ω K) (D' i) c
  have e : ∀ i j, D' i (algebraMap Ω K (t j)) = if i = .inl j then 1 else 0 := fun i j => b.dual i (.inl j)
  exact ⟨fun i => (h _).trans (by simp [e]), fun i => (h _).trans (by simp [e])⟩
theorem span_range_fg [Finite ι] (x : ι → K) : (toFamily2 k x).FG := fg_span (finite_range x)
theorem subFamily_fg [Finite ι] (d : σ → K → K) (x : ι → K) (θ : K) (a w : ℕ) : (SubFamily k d x θ a w).FG :=
  ((fg_span_singleton _).mul ((span_range_fg _).pow _)).mul ((span_range_fg _).pow _)
end UniformBounds2
