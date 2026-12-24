/- Reading edition
Produces nontrivial linear relations twisted by an equivariant automorphism among
invariant homogeneous functions when the index is small. It also compares valuations
across cosets and rescales small functions by constants.
-/

import P.PureShimura.F.FrobeniusTwistValuationFramework

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe
open PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open SquareMatrix3 (IsoData)
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p j N : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ β : T.G}
  {s s' : ℂˣ} {Φ Φ' : IsIntegralAutomorph T} {x : T.X} {I : LayeredIndex m} {τ : ExponentVector T} {𝓗 : Set T.G}

theorem exists_nontrivial_twisted_relation (G : TaggedIndex m V p) {ι : Type} [Fintype ι] (y : ι → T.R) (a : ∀ i, y i ∈ T.fixedPoints (m.Γ ⊓ powAct g m.Γ) ∧ T.extendedDegree j (y i))
    (n : finiteIndex m m g⁻¹ < Fintype.card ι) : ∃ (k : ℕ) (c : ι → m.A V ⊤), (∀ i, T.extendedDegree k (c i).1) ∧ (∃ i, c i ∉ m.toFamily2 V ⊤) ∧
      ∀ s Φ, encodedChartWitness s g Φ → ∑ i, Φ (c i).1 * y i = 0 := by
  obtain ⟨k, c, d, u, e⟩ := rel G (inf_conj_mem_open g⁻¹) (fun i => T.ρ g (y i)) (fun i => ⟨fun γ l => by
    rw [← rho_mul_apply, show γ * g = g * (g⁻¹ * γ * g⁻¹⁻¹) by group, rho_mul_apply,
      (a i).1 (g⁻¹ * γ * g⁻¹⁻¹) ⟨l.2, show g * (g⁻¹ * γ * g⁻¹⁻¹) * g⁻¹ ∈ m.Γ by simpa [mul_assoc] using l.1⟩], homogeneous_rho (a i).2⟩)
    (by rwa [Subgroup.inf_relIndex_left])
  refine ⟨k, c, d, u, fun s Φ b => eq_zero_of_ev fun x => ?_⟩
  have := congrArg (fun f => s.1 ^ k * T.ev (g • x) f) e
  simp only [map_sum, map_mul, T.ev_smul_action, map_zero, mul_zero, Finset.mul_sum, b _ _] at this ⊢
  exact (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; exact congrArg (· * _) (d i s _)).trans this
theorem IsResidueIndependent.le (G : TaggedIndex m V p) (b : encodedChartWitness s g Φ) (h : IsResidueIndependent m V p Φ w) : p ^ T.n ≤ finiteIndex m m g⁻¹ := le_of_not_gt fun n => by
  obtain ⟨-, -, d, μ, a, h⟩ := h
  obtain ⟨k, c, e, ⟨i, u⟩, r⟩ := exists_nontrivial_twisted_relation G μ (fun i => ⟨mem_invariants_of_le2 inf_le_left (m.mem_invariants_of_mem_A (a i).1), (a i).2⟩) (by simpa using n)
  exact u (h k c e (by simp [r s Φ b]) i)
theorem mul_sum_eq_neg_of_tagged (G : TaggedIndex m V p) (n : finiteIndex m m g⁻¹ < 2 * p ^ T.n) {d d' e e' : ℕ} {μ μ' : (Fin T.n → Fin p) → T.R} {u u' : T.R}
    (a : ∀ i, μ i ∈ m.A V ⊤ ∧ T.extendedDegree d (μ i)) (a' : ∀ i, μ' i ∈ m.A V ⊤ ∧ T.extendedDegree d' (μ' i)) (b : u ∈ T.fixedPoints (m.Γ ⊓ powAct g m.Γ))
    (b' : u' ∈ T.fixedPoints (m.Γ ⊓ powAct g m.Γ)) (l : T.extendedDegree e u) (l' : T.extendedDegree e' u') (q : d' + e' = d + e) : ∃ (k : ℕ) (c c' : _ → m.A V ⊤),
      (∀ i, T.extendedDegree k (c i).1) ∧ (∀ i, T.extendedDegree k (c' i).1) ∧ ((∀ i, c i ∈ m.toFamily2 V ⊤) → ¬ ∀ i, c' i ∈ m.toFamily2 V ⊤) ∧ ∀ s Φ, encodedChartWitness s g Φ →
        T.ι u * T.ι (∑ i, Φ (c i).1 * μ i) = -(T.ι u' * T.ι (∑ i, Φ (c' i).1 * μ' i)) := by
  obtain ⟨k, c, h, ⟨i, v⟩, r⟩ := exists_nontrivial_twisted_relation G (j := d + e) (Sum.elim (μ · * u) (μ' · * u')) (by
    rintro (i | i)
    exacts [⟨(IsTrivialOn _).mul_mem (mem_invariants_of_le2 inf_le_left (m.mem_invariants_of_mem_A (a i).1)) b, degree_mul4 (a i).2 l⟩,
      ⟨(IsTrivialOn _).mul_mem (mem_invariants_of_le2 inf_le_left (m.mem_invariants_of_mem_A (a' i).1)) b', q ▸ degree_mul4 (a' i).2 l'⟩]) (by simpa [two_mul] using n)
  refine ⟨k, c ∘ .inl, c ∘ .inr, fun _ => h _, fun _ => h _, fun y z => v (i.rec y z), fun s Φ b => eq_neg_of_add_eq_zero_left ?_⟩
  rw [← map_mul, ← map_mul, ← map_add, ← map_zero T.ι, ← r s Φ b, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp, Sum.elim_inl, Sum.elim_inr]; ring
theorem sum_mem_and_valuation_lt_one (u : m.IsAdaptedValuation2 V w) (v : m.IsAdaptedValuation2 V (scaledBoxBudget Φ w)) {ι : Type} [Fintype ι] {μ : ι → T.R} (a : ∀ i, μ i ∈ m.A V ⊤) (c : ι → m.A V ⊤) :
    T.ι (∑ i, Φ (c i).1 * μ i) ∈ w ∧ ((∀ i, c i ∈ m.toFamily2 V ⊤) → w.valuation (T.ι (∑ i, Φ (c i).1 * μ i)) < 1) := by
  simp only [map_sum, map_mul T.ι]
  exact ⟨sum_mem fun i _ => mul_mem (mem_scaledBoxBudget_iff.1 (v _).1) (u ⟨_, a i⟩).1, fun h => w.valuation.map_sum_lt one_ne_zero fun i _ =>
    small (valuation_scaled_lt_one_iff.1 ((v _).2.2 (h i))) (u ⟨_, a i⟩).1⟩
theorem eq_zero_of_zsmul_eq_zero (G : TaggedIndex m V p) (n : finiteIndex m m g⁻¹ < 2 * p ^ T.n) (b : encodedChartWitness s g Φ) (b' : encodedChartWitness s' g Φ') (h : IsResidueIndependent m V p Φ w) (h' : IsResidueIndependent m V p Φ' w')
    (a : f ∈ T.fixedPoints (m.Γ ⊓ powAct g m.Γ)) (l : T.extendedDegree j f) (o : T.ι f ∈ w) (k : w'.valuation (T.ι f) < 1) : w.valuation (T.ι f) < 1 := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨u', v', d', μ', r', h'⟩ := h'
  obtain ⟨i, z⟩ := exists_coordinate_valuation_eq_one G u
  have z' : w'.valuation (T.ι (m.z i)) = 1 := u'.eq_one_of_unit (a := intCastMatrixHom m V i) fun y => ((u _).2.2 y).ne z
  have t := fun k => (IsTrivialOn _).pow_mem (mem_invariants_of_le2 (H := m.Γ) (A := m.Γ ⊓ powAct g m.Γ) inf_le_left (m.z_mem_invariants i)) k
  obtain ⟨e, c, c', d1, d2, q, y⟩ := mul_sum_eq_neg_of_tagged G n r r' ((IsTrivialOn _).mul_mem a (t d')) (t (d + j)) (degree_mul4 l (isHomogeneous_coord_pow i d')) (isHomogeneous_coord_pow i (d + j)) (by ring)
  have s1 := h' e c' d2 (by
    have := small (small k (pow_mem (coord_mem_of_gaussian u' i) d')) (sum_mem_and_valuation_lt_one u' v' (fun i => (r i).1) c).1
    rw [← map_pow, ← map_mul T.ι, y s' Φ' b'] at this
    simpa only [Valuation.map_neg, map_mul, map_pow, z', one_pow, one_mul] using this)
  refine valuation_lt_one_of_ne_one o fun o => q (h e c d1 ?_) s1
  have := valuation_mul_lt_one_right (pow_mem (coord_mem_of_gaussian u i) (d + j)) ((sum_mem_and_valuation_lt_one u v (fun i => (r' i).1) c').2 s1)
  rw [← map_pow, ← Valuation.map_neg, ← y s Φ b] at this
  simpa only [map_mul, map_pow, z, o, one_pow, one_mul] using this
theorem finiteIndex_inv_lt_and_mem (h : IsoData m.Γ 𝓗 N) (a : g ∈ 𝓗) : finiteIndex m m g⁻¹ < N ∧ ∀ β ∈ 𝓗, N ≤ finiteIndex m m g⁻¹ + finiteIndex m m β⁻¹ → ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ := by
  obtain ⟨h, S, n, k⟩ := h
  choose! t t1 t2 using k
  have e : ∀ a ∈ 𝓗, ∀ b ∈ 𝓗, t a = t b → a⁻¹ * b ∈ m.Γ := fun a x b y z => by
    simpa [mul_assoc, z] using mul_mem (inv_mem (t2 a x)) (t2 b y)
  let φ : ∀ β ∈ 𝓗, densityProperty m.Γ (powAct β⁻¹ m.Γ) → S := fun β b q => ⟨t (q.out * β), t1 _ (h β b _ q.out.2).1⟩
  have i : ∀ β b, Function.Injective (φ β b) := fun β b q q' z => by
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientGroup.eq.2 (show β⁻¹ * (q.out⁻¹ * q'.out : m.Γ) * β⁻¹⁻¹ ∈ m.Γ by
      simpa [mul_assoc] using e _ (h β b _ q.out.2).1 _ (h β b _ q'.out.2).1 (congrArg Subtype.val z))
  refine ⟨(Nat.card_le_card_of_injective _ (i g a)).trans_lt (by simpa using n), fun β b l => by_contra fun z => l.not_gt ?_⟩
  have := Finite.of_injective _ (i g a)
  have := Finite.of_injective _ (i β b)
  refine Nat.card_sum.symm.trans_lt ((Nat.card_le_card_of_injective _ ((i g a).sumElim (i β b) fun q q' y => z ⟨_,
    e _ (h β b _ q'.out.2).1 _ (h g a _ q.out.2).1 (congrArg Subtype.val y.symm), ?_⟩)).trans_lt (by simpa using n))
  simpa [mul_assoc] using mul_mem (inv_mem q'.out.2) q.out.2
theorem IsResidueIndependent.modularAction (h : IsResidueIndependent m V p Φ w) (a : γ ∈ m.Γ) (e : ∀ f ∈ m.A V ⊤, T.ρ γ (Φ' f) = Φ f) : IsResidueIndependent m V p Φ' (scaledBoxBudget (T.ρ γ) w) := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  refine ⟨adapted_rho_transport u a, fun b => ?_, d, μ, r, fun k c l y => h k c l ?_⟩
  · simpa only [mem_scaledBoxBudget_iff, valuation_scaled_lt_one_iff, e _ b.2] using v b
  · simpa only [map_sum (T.ρ γ), map_mul (T.ρ γ), e _ (c _).2, m.mem_invariants_of_mem_A (r _).1 γ a] using valuation_scaled_lt_one_iff.1 y
theorem model_hom_ext_of_projection (G : TaggedIndex m V p) (B : IsoData m.Γ 𝓗 (2 * p ^ T.n)) (a : g ∈ 𝓗) (a' : β ∈ 𝓗) (b : encodedChartWitness s g Φ) (b' : encodedChartWitness s' β Φ') (h : IsResidueIndependent m V p Φ w)
    (h' : IsResidueIndependent m V p Φ' w') : ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ ∧ ∀ j, ∀ f ∈ T.fixedPoints (m.Γ ⊓ powAct g m.Γ), T.extendedDegree j f → T.ι f ∈ w →
      w'.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1 := by
  obtain ⟨γ, k, l⟩ := (finiteIndex_inv_lt_and_mem B a).2 β a' (two_mul (p ^ T.n) ▸ add_le_add (h.le G b) (h'.le G b'))
  refine ⟨γ, k, l, fun j f c d o y => eq_zero_of_zsmul_eq_zero G (finiteIndex_inv_lt_and_mem B a).1 b (encoded_witness_trans_rho b' g) h (h'.modularAction k fun f r => ?_) c d o (valuation_scaled_lt_one_iff.2 y)⟩
  rw [AlgEquiv.trans_apply, ← rho_mul_apply, ← map_conj_rho b', show β * (γ * (g⁻¹ * β)) * β⁻¹ = β * γ * g⁻¹ by group, m.mem_invariants_of_mem_A r _ l]
theorem exists_small_scalar_rescale (G : TaggedIndex m V p) (u : m.IsAdaptedValuation2 V w) (h : w.valuation (T.ι f) < 1) : ∃ c : AlgNumbers, V.valuation (c : ℂ) < 1 ∧
    T.ι (algebraMap AlgNumbers T.R c⁻¹ * f) ∈ w ∧ f = algebraMap AlgNumbers T.R c * (algebraMap AlgNumbers T.R c⁻¹ * f) := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, e⟩ := G.val u (T.ι f)
  refine ⟨c, (u.valuation_const_lt_one_iff c).1 (e ▸ h), ?_, ?_⟩
  · rw [map_mul, show T.ι _ = _ from map_inv₀ (T.ι.comp (algebraMap AlgNumbers T.R)) c, inv_mul_eq_div]; exact coordWeight e.le
  · by_cases z : c = 0
    · simpa [z] using e
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ z, map_one, one_mul]
theorem IsFrobeniusLiftAt.exists_scaled_trace_projection (G : TaggedIndex m V p) (n : finiteIndex m m g⁻¹ < 2 * p ^ T.n) (b : encodedChartWitness s g Φ) (F : IsFrobeniusLiftAt m V p Φ w) (h : IsResidueIndependent m V p Φ w) :
    isAdmissible m V w (m.Γ ⊓ powAct g m.Γ) := by
  intro γ a k
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨i, z⟩ := exists_coordinate_valuation_eq_one G u
  have z' := F.num2 z
  let E := T.ext (T.ρ γ).toRingEquiv
  have eι : ∀ f, E (T.ι f) = T.ι (T.ρ γ f) := ext_iota _
  have hGradedImage : ∀ j, ∀ f ∈ T.fixedPoints (m.Γ ⊓ powAct g m.Γ), T.extendedDegree j f → T.ι f ∈ w →
      E (T.ι f) ∈ w ∧ (w.valuation (T.ι f) = 1 → w.valuation (E (T.ι f)) = 1) := fun j f c l o => by
    obtain ⟨t, e, e1, e2, hENe, hESpec⟩ := exists_homogeneous_unit_multiplier G inf_le_left u c o l
    have hExcludedValue := modular_uniform_below_budget (mem_of_integral3 u (rho_mem_B_bot a e1)) fun y => (k t e e1 e2 y).ne hENe
    have hMappedEMem := mem_of_integral3 u (rho_mem_B_bot a hESpec)
    have hMappedESpec := k _ _ hESpec (degree_mul4 e2 l)
    simp only [map_mul (T.ρ γ), map_mul T.ι, valuation_mul_of_valuation_eq_one hExcludedValue, valuation_mul_of_valuation_eq_one hENe] at hMappedEMem hMappedESpec
    exact (eι f).symm ▸ ⟨mem_of_mul_mem_of_valuation_eq_one3 hExcludedValue hMappedEMem, fun y => modular_uniform_below_budget (mem_of_mul_mem_of_valuation_eq_one3 hExcludedValue hMappedEMem) fun q => (hMappedESpec q).ne y⟩
  have hForEachIndex := fun l => hGradedImage 1 _ (map_mem_invariants_inf_conj b (m.z_mem_invariants l)) ((isHomogeneous_map_iff b).2 (m.hOneLeZ2 l)) (F.mem l)
  let ξ := fun l => T.ι (Φ (m.z l)) * (T.ι (Φ (m.z i)))⁻¹
  haveI : Nonempty m.κ := ⟨i⟩
  obtain ⟨l, hValuationMax⟩ := Finite.exists_max fun l => w.valuation (E (ξ l) - ξ l)
  set M := w.valuation (E (ξ l) - ξ l) with hM
  have hValuationMulLe : ∀ x y, x ∈ w → w.valuation y ≤ M → w.valuation (x * y) ≤ M := fun x y q t =>
    (map_mul _ x y).trans_le ((mul_le_mul' (valuation_aeval_le_one q) t).trans_eq (one_mul M))
  let S : Subring T.Ω :=
    { carrier := {y | y ∈ w ∧ E y ∈ w ∧ w.valuation (E y - y) ≤ M}
      mul_mem' := fun {x y} q t => ⟨mul_mem q.1 t.1, map_mul E x y ▸ mul_mem q.2.1 t.2.1, by
        rw [map_mul E, show E x * E y - x * y = E x * (E y - y) + y * (E x - x) by ring]
        exact w.valuation.map_add_le (hValuationMulLe _ _ q.2.1 t.2.2) (hValuationMulLe _ _ t.1 q.2.2)⟩
      one_mem' := ⟨one_mem _, by simp, by simp⟩
      add_mem' := fun {x y} q t => ⟨add_mem q.1 t.1, map_add E x y ▸ add_mem q.2.1 t.2.1, by
        rw [map_add E, add_sub_add_comm]; exact w.valuation.map_add_le q.2.2 t.2.2⟩
      zero_mem' := ⟨zero_mem _, by simp, by simp⟩
      neg_mem' := fun {x} q => ⟨neg_mem q.1, map_neg E x ▸ neg_mem q.2.1, by
        rw [map_neg E, ← neg_sub', Valuation.map_neg]; exact q.2.2⟩ }
  have can : ∀ D ∈ S, w.valuation D = 1 → ∀ y, E y ∈ w → y * D ∈ S → y ∈ S := fun D q t y o e => ⟨mem_of_mul_mem_of_valuation_eq_one3 t (mul_comm y D ▸ e.1), o, by
    rw [← valuation_mul_of_valuation_eq_one t, show D * (E y - y) = (E (y * D) - y * D) - E y * (E D - D) by rw [map_mul]; ring]
    exact w.valuation.map_sub_le e.2.2 (hValuationMulLe _ _ o q.2.2)⟩
  have hIotaMemS : ∀ f ∈ m.A V ⊤, T.ι f ∈ S := fun f q => by
    have : E (T.ι f) = T.ι f := (eι f).trans (congrArg _ (m.mem_invariants_of_mem_A q γ a))
    exact ⟨(u ⟨f, q⟩).1, this.symm ▸ (u ⟨f, q⟩).1, by simp [this]⟩
  have hInvMem := (valuation_eq_one_iff6.1 z').2.2
  have hMappedInvMem : E (T.ι (Φ (m.z i)))⁻¹ ∈ w := map_inv₀ E _ ▸ (valuation_eq_one_iff6.1 ((hForEachIndex i).2 z')).2.2
  have hMemComap2 : ∀ f ∈ m.A V ⊤, slotDegree (T.ι.comp (Φ : T.R →+* T.R)) (T.ι (Φ (m.z i)))⁻¹ f ∈ S := m.aLeM (S := S.comap _)
    (fun c q => by rw [Subring.mem_comap, slotEval_of_homogeneous _ _ (homogeneous_algebraMap c)]; simpa using hIotaMemS _ (m.algebraMap_mem5 q)) fun l => by
      rw [Subring.mem_comap, slotEval_of_homogeneous _ _ (m.hOneLeZ2 l), pow_one]
      exact ⟨mul_mem (F.mem l) hInvMem, map_mul E _ _ ▸ mul_mem (hForEachIndex l).1 hMappedInvMem, hValuationMax l⟩
  have key : ∀ j, ∀ f ∈ T.fixedPoints (m.Γ ⊓ powAct g m.Γ), T.extendedDegree j f → T.ι f ∈ w → T.ι f ∈ S := fun j f c t o => by
    obtain ⟨e, c, c', d1, d2, q, y⟩ := mul_sum_eq_neg_of_tagged G n r r c ((IsTrivialOn _).pow_mem (mem_invariants_of_le2 inf_le_left (m.z_mem_invariants i)) j) t (isHomogeneous_coord_pow i j) rfl
    replace y := y s Φ b
    have hNormalizedSumMem : ∀ c : _ → m.A V ⊤, (∀ a, T.extendedDegree e (c a).1) → T.ι (∑ a, Φ (c a).1 * μ a) * (T.ι (Φ (m.z i)))⁻¹ ^ e ∈ S := fun c d => by
      rw [map_sum, Finset.sum_mul]
      refine sum_mem fun a _ => ?_
      convert mul_mem (hMemComap2 _ (c a).2) (hIotaMemS _ (r a).1) using 1
      rw [slotEval_of_homogeneous _ _ (d a), map_mul]; exact mul_right_comm _ _ _
    refine can _ (hNormalizedSumMem c d1) ?_ _ (hGradedImage j f ‹_› t o).1 ?_
    · rw [map_mul, modular_uniform_below_budget (sum_mem_and_valuation_lt_one u v (fun i => (r i).1) c).1 fun x => q (h e c d1 x) (h e c' d2 ?_)]
      · simp [z']
      · simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, z, one_pow, one_mul] using valuation_mul_lt_one_right o x
    · rw [← mul_assoc, y, neg_mul, mul_assoc]; exact neg_mem (mul_mem (hIotaMemS _ (pow_mem (m.z_mem2 V i) j)) (hNormalizedSumMem c' d2))
  obtain ⟨c, c1, c2, hCSpec⟩ := exists_small_scalar_rescale G u (F.fr l i)
  have y := (mul_mem (key _ _ ((IsTrivialOn _).mul_mem ((IsTrivialOn _).algebraMap_mem _) (frob_difference_degree_and_invariant b l i).2) (degree_algebraMap_mul _ (frob_difference_degree_and_invariant b l i).1) c2)
    (can _ (key 1 _ (map_mem_invariants_inf_conj b (m.z_mem_invariants i)) ((isHomogeneous_map_iff b).2 (m.hOneLeZ2 i)) (F.mem i)) z' _ hMappedInvMem (by
      rw [inv_mul_cancel₀ (valuation_eq_one_iff6.1 z').1]; exact one_mem _))).2.2
  set Y := T.ι (algebraMap AlgNumbers T.R c⁻¹ * frobeniusCrossTerm p Φ l i) * (T.ι (Φ (m.z i)))⁻¹ with hY
  have e : T.ι (m.z i ^ p) * ξ l = T.ι (algebraMap AlgNumbers T.R c) * Y + T.ι (m.z l ^ p) := by
    have := (valuation_eq_one_iff6.1 z').1
    rw [hY, ← mul_assoc (T.ι _) (T.ι _), ← mul_assoc (T.ι _) (T.ι _), ← map_mul T.ι (algebraMap _ _ c), ← hCSpec]
    simp only [map_sub, map_mul]; field_simp; ring
  have e' := congrArg E e
  simp only [map_mul E, map_add E, eι, AlgEquiv.commutes, m.mem_invariants_of_mem_A (pow_mem (m.z_mem2 (K := ⊤) V _) p) γ a] at e'
  have M0 : M = 0 := by_contra fun q => lt_irrefl M (by
    conv_lhs => rw [hM, ← valuation_mul_of_valuation_eq_one (x := T.ι (m.z i ^ p)) (by simp [z]), mul_sub, e', e, add_sub_add_right_eq_sub, ← mul_sub, map_mul]
    exact (mul_le_mul' le_rfl y).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 q) ((u.valuation_const_lt_one_iff c).2 c1)))
  obtain ⟨hp, _, _, _, -, G⟩ := G
  obtain ⟨x, -⟩ := G.ratIndicator
  refine m.mem_of_ev_invariant (x := x) (inf_conj_mem_open g) inf_le_left a fun f q => .trans (congrArg _ (.symm ?_)) (T.ev_smul_action γ f x)
  obtain ⟨e, t⟩ := G.exists_p_pow_mul_mem_B hp q
  refine mul_left_cancel₀ (pow_ne_zero e (Nat.cast_ne_zero.2 hp.ne_zero)) (.trans (by simp) (?_ : T.ρ γ (p ^ e * f) = _))
  rw [eq_sum_coefficients ((p : T.R) ^ e * f), map_sum]
  refine Finset.sum_congr rfl fun k _ => iota_injective ((eι _).symm.trans (sub_eq_zero.1 (w.valuation.zero_iff.1 (le_zero_iff.1 ?_))))
  exact M0 ▸ (key k _ (m.mem_integral_iff.1 (termModel.coeff_torusConjugate_mem_B t k)).1 (coeff_torusCoaction_homogeneous _ k) (mem_of_integral3 u (termModel.coeff_torusConjugate_mem_B t k))).2.2

end PureShimura2.hwLe
