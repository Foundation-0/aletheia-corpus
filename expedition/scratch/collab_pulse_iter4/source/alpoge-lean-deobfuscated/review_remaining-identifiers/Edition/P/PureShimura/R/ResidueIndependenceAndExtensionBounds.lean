/- Reading edition
Bounds residually independent families across two inequivalent valuations by the extension
degree, shows powers of an inseparable residue element are independent, and places
algebraic constants and conjugated generators in suitable fields.
-/

import P.PureShimura.G.GradedPolynomialLiftOfResidueMaps

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P
open PureShimura2.MatrixGroup IsLocalRing Finset
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w w' : ValuationSubring Ω} {N f f' p : ℕ} {x y : Ω}
theorem card_add_le_of_distinct_valuations (d : HasSpanningSetOfCard K L N) (e : ∀ a ∈ K, a ∈ w ↔ a ∈ w') (n : ¬ ∀ y ∈ L, y ∈ w ↔ y ∈ w') {x : Fin f → Ω} {x' : Fin f' → Ω}
    (h : IsNondegenerate2 K L w x) (h' : IsNondegenerate2 K L w' x') : f + f' ≤ N := by
  simpa using bounds_pull Ω K L N d 2 ![w, w'] ![f, f'] (Fin.cons x (Fin.cons x' finZeroElim))
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ _ => id, fun a b => (e a b).1⟩,
      Fin.forall_fin_two.2 ⟨fun a b => (e a b).2, fun _ _ => id⟩⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun a => absurd a n⟩,
      Fin.forall_fin_two.2 ⟨fun a => absurd (fun y b => (a y b).symm) n, fun _ => rfl⟩⟩) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem powers_indep_of_inseparable_residue (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ L) (hw : x ∈ w) (a : ∃ a ∈ K, w.valuation (x ^ p - a) < 1)
    (b : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) : IsNondegenerate2 K L w fun i : Fin p => x ^ i.1 := by
  obtain ⟨a, a1, a2⟩ := a
  refine ⟨fun i => ⟨pow_mem hx _, pow_mem hw _⟩, fun c c1 c2 i => ?_⟩
  simpa using valuation_coeff_lt_one_of_scaleChain hp h hw a1 a2 b (c := fun i => if h : i < p then c ⟨i, h⟩ else 0)
    (fun i => by by_cases e : i < p <;> simp [e, c1]) (by simpa [scaleChain, sum_range] using c2) i i.2
theorem residueIndependent_one_pair (hy : y ∈ L) (hw : y ∈ w) (b : ∀ a ∈ K, 1 ≤ w.valuation (y - a)) : IsNondegenerate2 K L w ![1, y] := by
  refine ⟨Fin.forall_fin_two.2 ⟨⟨one_mem _, one_mem _⟩, hy, hw⟩, fun c c1 c2 => ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at c2
  have k := valuation_lt_one_of_ne_one (c1 1).2 fun u => (b _ (div_mem (neg_mem (c1 0).1) (c1 1).1)).not_gt (lt_of_eq_of_lt (congrArg _ (by
    have := (valuation_eq_one_iff6.1 u).1
    field_simp
    ring)) (small c2 (valuation_eq_one_iff6.1 u).2.2))
  exact Fin.forall_fin_two.2 ⟨by simpa using w.valuation.map_sub_lt c2 (small k hw), k⟩
end

variable {T : AuxiliaryBounds} {m m' : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {w w' : ValuationSubring T.Ω} {κ : Type} [Field κ]
  {r : m.A V ⊤ →+* κ}
theorem kerFixedField (R : LevelFunction r) {L : Type} [Field L] (χ : m.A V ⊤ →+* L) (h : ∀ a, χ a = 0 ↔ a ∈ m.toFamily2 V ⊤) :
    ∃ e : κ →+* L, ∀ a, e (r a) = χ a := by
  choose a a' z q using rescaleUnit R
  have n : ∀ {a}, r a ≠ 0 → χ a ≠ 0 := fun z e => z ((R.1 _).2 ((h _).1 e))
  have k : ∀ y b b', r b' ≠ 0 → y * r b' = r b → χ (a y) / χ (a' y) = χ b / χ b' := fun y b b' z' e => by
    rw [div_eq_div_iff (n (z y)) (n z'), ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, h, ← R.1, map_sub, map_mul, map_mul, ← q, ← e]
    ring
  have hCharDiv : ∀ b, χ (a (r b)) / χ (a' (r b)) = χ b := fun b => (k _ b 1 (by simp) (by simp)).trans (by simp)
  refine ⟨⟨⟨⟨fun y => χ (a y) / χ (a' y), by simpa only [map_one] using hCharDiv 1⟩, fun x y => ?_⟩, by simpa only [map_zero] using hCharDiv 0,
    fun x y => ?_⟩, hCharDiv⟩
  · exact (k _ (a x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_mul, ← q]; ring)).trans (by
      simp only [map_mul, div_mul_div_comm])
  · exact (k _ (a x * a' y + a' x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_add, map_mul, ← q]; ring)).trans (by
      simp only [map_add, map_mul, div_add_div _ _ (n (z x)) (n (z y))])
theorem mem_of_ratio (u' : m.IsAdaptedValuation2 V w') {y : T.Ω} (h : ∃ a b : m.A V ⊤, b ∉ m.toFamily2 V ⊤ ∧ y * T.ι b.1 = T.ι a.1) : y ∈ w' :=
  h.elim fun a ⟨_, q⟩ => mem_of_mul_mem_of_valuation_eq_one2 (u'.eq_one_of_unit q.1) (by rw [mul_comm, q.2]; exact (u' a).1)
theorem algebraicNumber_mem_boxField (t : AlgNumbers) : EventuallyForUniformizers V fun K _ => ∀ u, algToOmega T t ∈ HasCompatibleGaloisLift T K u := ⟨.adjoin ℚ {t.1}, IntermediateField.adjoin.finiteDimensional
  (mem_algebraicClosure_iff.1 t.2).isIntegral, fun _ l _ _ _ _ _ _ _ => Subfield.subset_closure
    ⟨_, .inl ⟨t, ⟨trivial, l (IntermediateField.mem_adjoin_simple_self _ _)⟩, rfl⟩, rfl⟩⟩
theorem conj_mem_closure_of_generators (Φ : T.R ≃ₐ[AlgNumbers] T.R) {u : Set T.R} (h : ∀ i, Φ (m.z i) ∈ u) (a : m.A V ⊤) : T.ι (Φ a.1) ∈ HasCompatibleGaloisLift T ⊤ u :=
  m.aLeM (S := (HasCompatibleGaloisLift T ⊤ u).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R))) (fun c _ => Subfield.subset_closure
    ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, (Φ.commutes c).symm⟩, rfl⟩) (fun i => iota_mem_closure (h i)) a.2

theorem exists_integral_relation (G : TaggedIndex m V p) {y : T.R} (h : T.extendedDegree 1 y) : ∃ (N : ℕ) (c : ℕ → m.A V ⊤), (∀ i, T.extendedDegree (N - i) (c i).1) ∧
    (∃ i ≤ N, c i ∉ m.toFamily2 V ⊤) ∧ ∑ i ∈ range (N + 1), (c i).1 * y ^ i = 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨P, a, b, c⟩ := m.exists_polynomial_simple_root y
  choose d t t1 t2 using fun i => g.exists_smul_eq2 (coeff_torusCoaction_mem_invariants (c i).1 (P.natDegree - i))
  obtain ⟨j, hjCond, hFirstCond⟩ := exists_div_mem_valuationSubring V (fun i : Fin (P.natDegree + 1) => (d i).1) ⟨.last _, fun z => by
    simpa [show d P.natDegree = 0 from Subtype.ext z, a.coeff_natDegree] using t2 P.natDegree⟩
  have e : ∀ i, algebraMap AlgNumbers T.R (d i / d j) * (t i).1 = algebraMap AlgNumbers T.R (d j)⁻¹ * (T.indicatorWeight (P.coeff i)).coeff (P.natDegree - i) :=
    fun i => by rw [t2, Algebra.smul_def, div_eq_inv_mul, map_mul, mul_assoc]
  refine ⟨P.natDegree, fun i => if h : i < P.natDegree + 1 then ⟨_, m.algebraMap_mem5 (c := d i / d j) (hFirstCond ⟨i, h⟩)⟩ * t i else 0, fun i => ?_,
    ⟨j, j.is_le, by
      have := t1 j
      rw [← one_mul (t j)] at this
      simp only [j.2, dif_pos, div_self (show d j ≠ 0 from fun z => hjCond (congrArg _ z)), map_one]
      exact this⟩, ?_⟩
  · simp only
    split_ifs
    · simpa [← e] using degree_mul4 (homogeneous_algebraMap (d j)⁻¹) (coeff_torusCoaction_homogeneous (P.coeff i) (P.natDegree - i))
    · exact fun s x => by simp
  have := congrArg (fun f => algebraMap AlgNumbers T.R (d j)⁻¹ * (T.indicatorWeight f).coeff P.natDegree) b
  simp only [Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, torusCoaction_homogeneous h, Polynomial.monomial_pow, Polynomial.finsetSum_coeff,
    mul_sum, one_mul, map_zero, Polynomial.coeff_zero, mul_zero] at this
  refine (sum_congr rfl fun i k => ?_).trans this
  simp only [dif_pos (mem_range.1 k)]
  rw [Subring.coe_mul, e, mul_assoc, ← Polynomial.coeff_mul_monomial,
    Nat.sub_add_cancel (mem_range_succ_iff.1 k)]

theorem valuation_extension_compat (le : uniformGeneralTypeBound) (ins : correspondence_integrality_and_places) {s g Φ s' Φ' x'} (c : CoordStepRel m m' V p s g Φ) (c' : CoordStepRel m' m V p s' g⁻¹ Φ')
    (h' : BoxRow m' m V s' g⁻¹ x') (u' : m'.IsAdaptedValuation2 V (scaledBoxBudget Φ w)) (z : ∃ i, w.valuation (T.ι (m.z i)) = 1) :
    (EventuallyForUniformizers V fun K π => ∀ y ∈ HasCompatibleGaloisLift T K (.range m.z ∪ traceOrthogonalCenter m' Φ), y ∈ w → ∃ a ∈ HasCompatibleGaloisLift T K (.range m.z), w.valuation (y - a) ≤ w.valuation (algToOmega T π)) ∧
    (EventuallyForUniformizers V fun K π => HasSpanningSetOfCard (HasCompatibleGaloisLift T K (traceOrthogonalCenter m' Φ)) (HasCompatibleGaloisLift T K (traceOrthogonalCenter m' Φ ∪ .range m.z)) (p + 1) ∧ ∀ w, m'.IsAdaptedValuation2 V (scaledBoxBudget Φ w) →
      isUniformizerFor (HasCompatibleGaloisLift T K (traceOrthogonalCenter m' Φ)) w (algToOmega T π) ∧ ∀ y ∈ HasCompatibleGaloisLift T K (traceOrthogonalCenter m' Φ), y ∈ w → ∃ a b : m'.A V ⊤, b ∉ m'.toFamily2 V ⊤ ∧ y * T.ι (Φ b.1) = T.ι (Φ a.1)) ∧
    ∀ w', m'.IsAdaptedValuation2 V (scaledBoxBudget Φ w') → (∃ i, w'.valuation (T.ι (m.z i)) = 1) → ∀ y ∈ HasCompatibleGaloisLift T ⊤ (.range m.z ∪ traceOrthogonalCenter m' Φ), y ∈ w → y ∈ w' := by
  obtain ⟨-, G, G', -⟩ := c.hRelation3
  have p1 := G.1.one_lt
  obtain ⟨u, hZero5⟩ := (ins T m m' V p s g Φ c).2.1 w u' z
  refine ⟨?_, (and_iff_left_of_imp fun H w' v' z' y a => ?_).2 (boxInput_mono (le.2 T m' V p G' _ (conj_comap_mem_open (m' := m) g⁻¹) (traceOrthogonalCenter m Φ.symm) (by
    rintro _ ⟨i, rfl⟩ γ q; exact fixed_of_mem_invariant (chartWitness_symm c.pb.1) q (m.z_mem_invariants i)) (Set.finite_range _)) fun K π ⟨d, q⟩ => ⟨?_, fun w u => ⟨?_, fun y a b => ?_⟩⟩)⟩
  · obtain ⟨w₂, v, z₂⟩ := (ins T m' m V p s' g⁻¹ Φ' c').2.2 x' h'
    let t : AlgNumbers := ⟨_, inv_mem (mul_mem c'.pb.2.1 c.pb.2.1)⟩
    have e : ∀ j, T.ι (Φ'.symm (m'.z j)) = algToOmega T t * T.ι (Φ (m'.z j)) := fun j => (congrArg _ (eq_of_agree_on_eigenvectors fun x => by
      rw [map_mul, chartWitness_symm c'.pb.1, c.pb.1, inv_inv, ev_smul_coord2, ev_smul_coord2, AlgHom.commutes, show algebraMap AlgNumbers ℂ t = (s'.1 * s.1)⁻¹ from rfl,
        Units.val_inv_eq_inv_val]
      field_simp)).trans (map_mul _ _ _)
    have t1 : w.valuation (algToOmega T t) < 1 := (u.valuation_const_lt_one_iff t).2 (by
      have a := c.pb.2.2
      have b := c'.pb.2.2
      rw [map_mul, map_pow] at a b
      rw [show t.1 = (s'.1 * s.1)⁻¹ from rfl, map_inv₀, map_mul, mul_inv, inv_eq_of_mul_eq_one_right a, inv_eq_of_mul_eq_one_right b,
        ← pow_add]
      exact pow_lt_one₀ zero_le (valuation_prime_lt_one2 G) (by have := T.kpos; omega))
    refine boxInput_mono (boxInput_and (boxInput_and (boxInput_and (algebraicNumber_mem_boxField (T := T) t) hZero5) ((ins T m' m V p s' g⁻¹ Φ' c').2.1 w₂ v z₂).2) (le.2 T m V p G _ (conj_comap_mem_open (m' := m') g)
      (traceOrthogonalCenter m' Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact fixed_of_mem_invariant c.pb.1 q (m'.z_mem_invariants i)) (Set.finite_range _)))
      fun K π ⟨⟨⟨hBaseCond, r1⟩, r2⟩, d, q⟩ y a b => by_contra fun n => ?_
    rw [← pullback_symm_pullback (Φ := Φ') (w := w₂)] at r2
    obtain ⟨-, hImage17, j, hJSpec15⟩ := badPrimesBound_transport (ex Φ'.symm) r2
    simp only [map_adjoin_image, Set.image_union, ← Set.range_comp, Function.comp_def, ext_iota2, Φ'.symm_apply_apply] at hImage17 hJSpec15
    have hIntegral := v.int ((ins T m' m V p s' g⁻¹ Φ' c').1 j)
    have hLiftMem : T.ι (Φ'.symm (m'.z j)) ∈ HasCompatibleGaloisLift T K (.range m.z ∪ traceOrthogonalCenter m' Φ) := e j ▸ mul_mem (hBaseCond _) (iota_mem_closure (.inr ⟨j, rfl⟩))
    obtain ⟨x0, -, x1⟩ := valuation_eq_one_iff6.1 ((valuation_aeval_le_one hIntegral).antisymm (sub_zero (T.ι _) ▸ hJSpec15 0 (zero_mem _)))
    have l := c'.le
    rw [inv_inv, finiteIndex] at l
    have := card_add_le_of_distinct_valuations d (fun a b => ⟨fun k => mem_of_ratio v ((q w u).2 a b k), fun k => mem_of_ratio u ((q _ v).2 a b k)⟩)
      (fun k => (valuation_lt_one_iff5.1 (e j ▸ small t1 (mem_pullback_iff.1 (u' (intCastMatrixHom m' V j)).1))).elim x0 fun n => n ((k _ (inv_mem hLiftMem)).2 x1))
      (residueIndependent_one_pair a b fun a' k => not_lt.1 fun l => n ⟨a', k, r1.1 _ (Set.union_comm _ _ ▸ sub_mem a (d.1 k)) l⟩)
      (powers_indep_of_inseparable_residue G.1 (product_theta_system G v) hLiftMem hIntegral (hImage17 _ (iota_mem_closure (.inr ⟨j, rfl⟩)) hIntegral) hJSpec15)
    omega
  · obtain ⟨v, ra'⟩ := (ins T m m' V p s g Φ c).2.1 w' v' z'
    obtain ⟨K, π, ⟨⟨d, q⟩, ⟨-, r1, i, r2⟩, -, hImage17, j, hJSpec15⟩, hPiSpec11⟩ := le.1 T V p _ G.1 (valuation_prime_lt_one2 G) (boxInput_and H (boxInput_and hZero5 ra')) 1 _ _
      fun _ => Set.union_comm _ _ ▸ a
    have hMemTransfer : ∀ {w w'}, m'.IsAdaptedValuation2 V (scaledBoxBudget Φ w) → m'.IsAdaptedValuation2 V (scaledBoxBudget Φ w') → ∀ a ∈ HasCompatibleGaloisLift T K (traceOrthogonalCenter m' Φ), a ∈ w → a ∈ w' := fun u v a b k =>
      ((q _ u).2 a b k).elim fun a₁ ⟨b₁, e⟩ => mem_of_mul_mem_of_valuation_eq_one2 ((valuation_aeval_le_one (mem_pullback_iff.1 (v b₁).1)).eq_of_not_lt (mt (pullback_val_lt_one_iff.symm.trans (v b₁).2).1 e.1))
        (by rw [mul_comm, e.2]; exact mem_pullback_iff.1 (v a₁).1)
    have hAdjoinMem7 := fun i => iota_mem_closure (K := K) (u := traceOrthogonalCenter m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    refine (not_not.1 (fun n => ?_ : ¬ ¬ ∀ y ∈ HasCompatibleGaloisLift T K _, y ∈ w ↔ y ∈ w') y (hPiSpec11 0)).1
    have := card_add_le_of_distinct_valuations d (fun a b => ⟨hMemTransfer u' v' a b, hMemTransfer v' u' a b⟩) n (powers_indep_of_inseparable_residue G.1 (product_theta_system G u) (hAdjoinMem7 i) (u (intCastMatrixHom m V i)).1 (r1 _ (hAdjoinMem7 i) (u (intCastMatrixHom m V i)).1) r2)
      (powers_indep_of_inseparable_residue G.1 (product_theta_system G v) (hAdjoinMem7 j) (v (intCastMatrixHom m V j)).1 (hImage17 _ (hAdjoinMem7 j) (v (intCastMatrixHom m V j)).1) hJSpec15)
    omega
  · simpa only [map_adjoin_image, Set.image_union, ← Set.range_comp, Function.comp_def, Φ.apply_symm_apply] using
      hasSpan_map (ex Φ) (hasSpan_mono d c.le)
  · simpa only [map_adjoin_image, ext_algebraicNumber, ← Set.range_comp, Function.comp_def] using isUniformizer_transport (ex Φ) (q _ u).1
  · rw [traceOrthogonalCenter, ← Function.comp_def, Set.range_comp, ← map_adjoin_image] at a
    obtain ⟨y, a, rfl⟩ := a
    exact ((q _ u).2 y a b).imp fun a₁ => .imp fun b₁ => .imp_right fun e => by rw [← ext_iota2, ← ext_iota2, ← e, map_mul]; rfl

theorem orbitPoint (binaryEncode : totalVGram) (le : uniformGeneralTypeBound) (ins : correspondence_integrality_and_places) (hFlatRep : GramDeterminantAndGenerationBounds) : ValuationLowerBound2 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' s g Φ s' Φ' x x' c c' h h'
  obtain ⟨int, hInsertAux, hExistsWitness⟩ := ins T m m' V p s g Φ c
  obtain ⟨w, u', z⟩ := hExistsWitness x h
  obtain ⟨u, hZero5⟩ := hInsertAux w u' z
  obtain ⟨f1, f2, hComparison⟩ := valuation_extension_compat le ins c c' h' u' z
  let ρ : m.A V ⊤ →+* w := (T.ι.comp (m.A V ⊤).subtype).codRestrict w fun a => (u a).1
  let ρ' : m'.A V ⊤ →+* w := ((T.ι.comp (Φ : T.R →+* T.R)).comp (m'.A V ⊤).subtype).codRestrict w fun a => mem_pullback_iff.1 (u' a).1
  obtain ⟨e, he⟩ := kerFixedField R ((residue w).comp ρ) fun a => (residue_eq_zero_iff8 _).trans (u a).2
  obtain ⟨e', hResidueComp⟩ := kerFixedField R' ((residue w).comp ρ') fun a => (residue_eq_zero_iff8 _).trans (pullback_val_lt_one_iff.symm.trans (u' a).2)
  have cg : ∀ {y : w} {a : T.Ω} (l : w.valuation (y - a) < 1), ∃ a' : w, a'.1 = a ∧ residue w a' = residue w y := fun {y a} l =>
    ⟨y - ⟨_, mem_of_valuation_lt_one l⟩, by simp, by rw [map_sub, (residue_eq_zero_iff8 ⟨_, mem_of_valuation_lt_one l⟩).2 l, sub_zero]⟩
  have hResidueTransfer : ∀ {m : T.termModel} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {ρ : m.A V ⊤ →+* w} {e : κ →+* ResidueField w}, LevelFunction r →
      (∀ a, e (r a) = residue w (ρ a)) → (∀ y : w, (∃ a b, b ∉ m.toFamily2 V ⊤ ∧ y.1 * ρ b = ρ a) → ∃ b, e b = residue w y) ∧
      ∀ L : Subfield T.Ω, (∀ a, (ρ a).1 ∈ L) → ∀ b, ∃ y : w, y.1 ∈ L ∧ residue w y = e b := fun {m κ _ r ρ e} R he =>
    ⟨fun y ⟨a, b, n, q⟩ => ⟨r a / r b, by
      rw [map_div₀, div_eq_iff ((map_ne_zero e).2 (mt (R.1 b).1 n)), he, he, ← map_mul]; exact congrArg _ (Subtype.ext q.symm)⟩,
    fun L l b => by
      obtain ⟨a, a', n, q⟩ := rescaleUnit R b
      have n' := (map_ne_zero e).2 n
      obtain ⟨u0, -, u⟩ := valuation_eq_one_iff6.1 ((valuation_aeval_le_one (ρ a').2).eq_of_not_lt (mt (residue_eq_zero_iff8 _).2 (he a' ▸ n')))
      refine ⟨ρ a * ⟨_, u⟩, mul_mem (l a) (inv_mem (l a')), mul_right_cancel₀ n' ?_⟩
      rw [← map_mul, q, he, he, ← map_mul]
      exact congrArg _ (Subtype.ext (inv_mul_cancel_right₀ u0 _))⟩
  have hCenterInclusion := conj_mem_closure_of_generators Φ (m := m') (V := V) (u := .range m.z ∪ traceOrthogonalCenter m' Φ) fun i => .inr ⟨i, rfl⟩
  have hSpanMemSymm := conj_mem_closure_of_generators .refl (V := V) (u := traceOrthogonalCenter m' Φ ∪ .range m.z) fun i => .inr ⟨i, rfl⟩
  choose φ₀ h₀ using fun b => show ∃ b₀, e b₀ = e' b by
    obtain ⟨y, a, q⟩ := (hResidueTransfer R' hResidueComp).2 _ hCenterInclusion b
    obtain ⟨K, π, ⟨k, -, l⟩, hPiSpec11⟩ := le.1 T V p _ G.1 (valuation_prime_lt_one2 G) (boxInput_and f1 (le.2 T m V p G _ m.op.1 ∅ (by simp) (by simp))) 1 _ _ fun _ => a
    obtain ⟨_, a1, a2⟩ := k y (hPiSpec11 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (a2.trans_lt (l w u).1.2.2.1)
    exact q ▸ a3 ▸ (hResidueTransfer R he).1 a ((l w u).2 a a1 a.2)
  let φ : κ' →+* κ := ⟨⟨⟨φ₀, e.injective (by simp [h₀])⟩, fun a b => e.injective (by simp [h₀])⟩, e.injective (by simp [h₀]),
    fun a b => e.injective (by simp [h₀])⟩
  replace h₀ : ∀ b, e (φ b) = e' b := h₀
  clear_value φ
  have hResidueEqIff : ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1 := fun a' a b => by
    rw [← e.injective.eq_iff, map_mul, h₀, he, he, hResidueComp, ← sub_eq_zero, map_sub, map_mul]
    have := residue_eq_zero_iff8 (ρ' a' * ρ b - ρ a)
    rwa [map_sub, map_mul] at this
  have lv := fun (y : T.Ω) a => le.1 T V p _ G.1 (valuation_prime_lt_one2 G) (boxInput_and f2 hZero5) 1 (fun _ => traceOrthogonalCenter m' Φ ∪ .range m.z) (fun _ => y) fun _ => a
  obtain ⟨i, hi⟩ : ∃ i, ∀ b, φ b ≠ r (intCastMatrixHom m V i) := by
    by_contra! H
    choose b hb using H
    choose y hYSpec26 y2 using fun i => (hResidueTransfer R' hResidueComp).2 _ (conj_mem_closure_of_generators Φ (u := traceOrthogonalCenter m' Φ) fun i => ⟨i, rfl⟩) (b i)
    obtain ⟨K, π, ⟨-, -, i, k⟩, hPiSpec11⟩ := le.1 T V p _ G.1 (valuation_prime_lt_one2 G) hZero5 _ _ _ fun i => hYSpec26 ((Fintype.equivFin _).symm i)
    refine (k (y i) (by simpa using hPiSpec11 (Fintype.equivFin _ i))).not_gt ((residue_eq_zero_iff8 (ρ (intCastMatrixHom m V i) - y i)).1 ?_)
    rw [map_sub, y2, ← h₀, hb, he]
    exact sub_self _
  have cs : ∀ (c : AlgNumbers) k, φ (r' ⟨_, m'.algebraMap_mem5 (c := c) k⟩) = r ⟨_, m.algebraMap_mem5 k⟩ := fun c k =>
    (mul_one _).symm.trans (map_one r ▸ (hResidueEqIff _ _ 1).2 (by simp))
  refine ⟨φ, c.pb.1, ⟨w, u, u', hResidueEqIff⟩, ⟨fun j => ?_, ⟨le_top, fun k => r (intCastMatrixHom m V i) ^ k.1, fun b _ => ?_⟩, Set.Subset.antisymm ?_ ?_⟩,
    ⟨fun b => ?_, fun n => (n _).elim hi⟩, int, fun γ a γ' a' Ξ x I τ ξ ⟨k, ⟨c₀, hc, k₀⟩, t⟩ k' b' => ?_⟩
  · obtain ⟨N, d, d1, ⟨i, d2⟩, d3⟩ := exists_integral_relation G (y := Φ (m'.z j)) fun t x => by
      simp only [c.pb.1 _, T.stabilizer_proj_eq_of_cond_indep, smul_comm s t]; exact m'.hOneLeZ2 j t _
    refine weightedRatio_one_of_graded_relation R G d d1 ⟨i, d2.1, mt (R.1 _).1 d2.2⟩ (e.injective ?_)
    simp only [map_sum, map_mul, map_pow, h₀, he, hResidueComp, RingHom.comp_apply, map_zero]
    simp only [← map_pow, ← map_mul, ← map_sum]
    exact (congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (.trans (sum_congr rfl fun _ _ => by
      simp only [map_mul, map_pow]; rfl) ((map_sum T.ι _ _).symm.trans ((congrArg T.ι d3).trans (map_zero _))))))).trans (map_zero _)
  · obtain ⟨y, a, q⟩ := (hResidueTransfer R he).2 _ hSpanMemSymm b
    obtain ⟨K, π, ⟨⟨d, l⟩, -, k, -⟩, hPiSpec11⟩ := lv y a
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero G.1.ne_zero
    have hAdjoinMem7 := iota_mem_closure (K := K) (u := traceOrthogonalCenter m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    obtain ⟨a, a1, a2⟩ := k _ hAdjoinMem7 (ρ (intCastMatrixHom m V i)).2
    obtain ⟨d, d1, d2⟩ := ((uniformizer_and_pth_power_residues G.1 d (l w u').1 (product_theta_system G u) ⟨hAdjoinMem7, (ρ (intCastMatrixHom m V i)).2⟩ a1 a2 fun a a1 => not_lt.1 fun n => by
      obtain ⟨a, rfl, a3⟩ := cg (y := ρ (intCastMatrixHom m V i)) n
      obtain ⟨b, q⟩ := (hResidueTransfer R' hResidueComp).1 a ((l w u').2 a a1 a.2)
      exact hi b (e.injective (by rw [h₀, q, a3, he]; rfl))).2 y (hPiSpec11 0) y.2).2
    choose t ht using fun k => (hResidueTransfer R' hResidueComp).1 ⟨_, (d1 k).2⟩ ((l w u').2 _ (d1 k).1 (d1 k).2)
    obtain ⟨a, a3, hSpanRelation⟩ := cg d2
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => ⟨φ (t k), _, rfl⟩, e.injective ?_⟩
    simp only [Subfield.smul_def, smul_eq_mul, map_sum, map_mul, map_pow, h₀, ht, he, ← q, ← hSpanRelation, RingHom.comp_apply]
    simp only [← map_pow (residue w), ← map_mul, ← map_sum]
    exact congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (by rw [a3, scaleChain, sum_range]; rfl)))
  · rintro _ ⟨_, ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, k, rfl⟩, (cs c k.1).symm⟩
  · rintro _ ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨c, k, rfl⟩, rfl⟩, cs c k.1⟩
  · obtain ⟨y, a, q⟩ := (hResidueTransfer R he).2 _ hSpanMemSymm b
    obtain ⟨K, π, ⟨⟨-, l⟩, -, k, -⟩, hPiSpec11⟩ := lv y a
    obtain ⟨_, a1, a2⟩ := k _ (hPiSpec11 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (y := y ^ p) a2
    exact ((hResidueTransfer R' hResidueComp).1 a ((l w u').2 a a1 a.2)).imp fun b' q' => e.injective (by rw [h₀, q', a3, map_pow, map_pow, q])
  have fx : ∀ f : m.A V ⊤, T.ρ γ⁻¹ f = f := fun f => m.mem_invariants_of_mem_A f.2 _ (inv_mem a)
  have ev : ∀ f, T.ev (γ • x) f = T.ev x (T.ρ γ⁻¹ f) := fun f => by rw [ev_rho, inv_inv]
  have e1 : Ξ b' = T.ρ γ⁻¹ (Φ b') := eq_of_agree_on_eigenvectors fun x => by
    rw [ξ, ev_rho, c.pb.1, inv_inv, ← T.ev_smul_action γ' _ (s • g • γ • x), m'.mem_invariants_of_mem_A b'.2 _ a', T.stabilizer_proj_eq_of_cond_indep, mul_smul, mul_smul]
  have key : ∀ f, T.ι f ∈ HasCompatibleGaloisLift T ⊤ (.range m.z ∪ traceOrthogonalCenter m' Φ) → T.ι f ∈ w → rescaleRange V (τ (T.ρ γ⁻¹ f)) := fun f b₁ b₂ =>
    hFlatRep T m m' V p s g Φ c int f b₁ (fun w' v' z' => ⟨(hInsertAux w' v' z').1, hComparison w' v' z' _ b₁ b₂, (valuation_extension_compat le ins c c' h' v' z').1⟩) (γ • x) I
      (τ.comp (T.ρ γ⁻¹)) ⟨k.smul a, ⟨c₀, hc, by rwa [ev, fx ⟨_, monomial_mem3 G c₀ I⟩]⟩, fun f => (t.1 _).trans (ev f).symm, fun b =>
        (congrArg τ (fx (intCastMatrixHom m V _))).trans ((t.2 b).trans (by rw [ev, show T.ρ γ⁻¹ (m.z (I b)) = m.z (I b) from fx (intCastMatrixHom m V _)]))⟩
      (by simpa [T.stabilizer_proj_eq_of_cond_indep, mul_smul] using k'.smul (inv_mem a'))
  refine ⟨e1 ▸ key _ (hCenterInclusion b') (ρ' b').2, fun a b q => ?_⟩
  rw [e1, ← fx a, ← fx b, ← map_mul, ← map_sub]
  have L1 : T.ι (Φ b' * b - a) ∈ HasCompatibleGaloisLift T ⊤ (.range m.z ∪ traceOrthogonalCenter m' Φ) := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem (hCenterInclusion b') (Set.union_comm _ _ ▸ hSpanMemSymm b)) (Set.union_comm _ _ ▸ hSpanMemSymm a)
  rw [hResidueEqIff] at q
  generalize Φ b' * b - a = F at q L1
  obtain ⟨t, ht⟩ := (binaryEncode T m V p G).2.2 w u (T.ι F)
  obtain rfl | t0 := eq_or_ne t 0
  · obtain rfl : F = 0 := by simpa [map_zero11] using ht
    exact fun μ => by simp
  have e2 : T.ι (algebraMap AlgNumbers T.R t⁻¹ * F) = T.ι F / algToOmega T t := by rw [map_mul, ← RingHom.comp_apply, map_inv₀, div_eq_inv_mul]; rfl
  have := key _ (by
    rw [map_mul]; exact mul_mem (Subfield.subset_closure ⟨_, .inl ⟨_, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) L1) (e2 ▸ coordWeight ht.le)
  rw [← Algebra.smul_def, map_smul, map_smul] at this
  intro μ
  simpa [Algebra.smul_def, algebraMap_eq_C7, t0] using small ((u.valuation_const_lt_one_iff t).1 (ht ▸ q)) (this μ)

end PureShimura2.ModPFrobenius.P
