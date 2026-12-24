/- Reading edition
Proves that images of invariant functions under algebra automorphisms lie in a
Galois-compatible lift, and that every element of such a lift is a quotient of transformed
invariant functions.
-/

import P.PureShimura.M.ModPFrobeniusLiftReductionSteps
import P.PureShimura.V.ValuationIntegralityCriterion

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModPFrobenius.IsBetweenAt
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.AsympMonotone.T

theorem translateWitt {G B : Type} [Group G] [Fintype G] [CommRing B] [MulSemiringAction G B] (Q : Ideal B) [hQ : Q.IsPrime]
    (n : (Nat.card G : B) ∉ Q) (t : B) (h : ∀ g : G, (∀ b, g • b ∈ Q ↔ b ∈ Q) → g • t - t ∈ Q) :
    ∃ a c : B, (∀ g : G, g • a = a) ∧ (∀ g : G, g • c = c) ∧ c ∉ Q ∧ c * t - a ∈ Q := by
  classical
  let D : Subgroup G :=
    { carrier := {g | ∀ b, g • b ∈ Q ↔ b ∈ Q}
      mul_mem' := fun {g g'} a a' b => by rw [mul_smul, a, a']
      one_mem' := fun b => by rw [one_smul]
      inv_mem' := fun {g} a b => by rw [← a, smul_inv_smul] }
  have ex : ∀ g : G, ∃ u, u ∉ Q ∧ (g ∉ D → g • u ∈ Q) := fun g => by
    by_cases k : g ∈ D
    · exact ⟨1, (Ideal.ne_top_iff_one Q).1 hQ.ne_top, fun k' => (k' k).elim⟩
    by_contra z
    have hOneLeZ2 : ∀ b, g • b ∈ Q → b ∈ Q := fun b a => by_contra fun a' => z ⟨b, a', fun _ => a⟩
    have hPowSmulMem : ∀ (j : ℕ) b, g ^ j • b ∈ Q → b ∈ Q := fun j => by
      induction j with
      | zero => intro b a; rwa [pow_zero, one_smul] at a
      | succ j ih => intro b a; rw [pow_succ', mul_smul] at a; exact ih b (hOneLeZ2 _ a)
    refine k fun b => ⟨hOneLeZ2 b, fun a => hPowSmulMem (orderOf g - 1) _ ?_⟩
    rwa [← mul_smul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one, one_smul]
  choose u u1 hLeMul3 using ex
  have hProdNotMem : ∀ {ι : Type} [Fintype ι] (f : ι → B), (∀ i, f i ∉ Q) → ∏ i, f i ∉ Q := fun f k a =>
    let ⟨i, _, b⟩ := Ideal.IsPrime.prod_mem_iff.1 a; k i b
  let v : B := ∏ δ : D, δ.1 • ∏ g, u g
  have v0 : v ∉ Q := hProdNotMem _ fun δ k => hProdNotMem u u1 ((δ.2 _).1 k)
  have v1 : ∀ g ∈ D, g • v = v := fun g k => by
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g, k⟩ : D)) _ _ fun δ => (mul_smul _ _ _).symm
  have v2 : ∀ g, g ∉ D → g • v ∈ Q := fun g k => by
    rw [Finset.smul_prod']
    refine Ideal.IsPrime.prod_mem_iff.2 ⟨1, Finset.mem_univ _, ?_⟩
    rw [OneMemClass.coe_one, one_smul, Finset.smul_prod']
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨g, Finset.mem_univ _, hLeMul3 g k⟩
  have hOrbitSumInv : ∀ (b : B) (g : G), g • ∑ g' : G, g' • b = ∑ g' : G, g' • b := fun b g => by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun δ => (mul_smul _ _ _).symm
  refine ⟨∑ g : G, g • (v * t), ∑ g : G, g • v, hOrbitSumInv _, hOrbitSumInv _, fun k => ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D),
      Q.add_mem_iff_left (sum_mem fun g a => v2 g (Finset.mem_filter.1 a).2),
      Finset.sum_congr rfl fun g a => v1 g (Finset.mem_filter.1 a).2, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card] at k
    obtain ⟨j, e⟩ := D.card_subgroup_dvd_card
    exact n (by rw [e, Nat.cast_mul]; exact Q.mul_mem_right _ ((hQ.mem_or_mem k).resolve_right v0))
  · rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    rw [smul_mul', ← mul_sub]
    by_cases k : g ∈ D
    · exact Q.mul_mem_left _ (by rw [← neg_sub]; exact neg_mem (h g k))
    · exact Q.mul_mem_right _ (v2 g k)

variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {A : Subgroup T.G}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ}

theorem base_proof (h : m.Good V K π s p) (hp : p.Prime) (u : m.IsAdaptedValuation2 V w) (l : m.logT A) (n : ¬ p ∣ A.relIndex m.Γ) (t : m.B V A)
    {f f' : T.R} (a : f ∈ T.fixedPoints m.Γ) (a' : f' ∈ T.fixedPoints m.Γ) (hAtZero3 : f' ≠ 0) (k : w.valuation (T.ι t.1 ^ p - T.ι f / T.ι f') < 1) :
    ∃ b ∈ T.fixedPoints m.Γ, ∃ c ∈ T.fixedPoints m.Γ, w.valuation (T.ι t.1 - T.ι b / T.ι c) < 1 := by
  obtain ⟨G, _, _, _, q, qs, -, cd, ac⟩ := l.embedInterval V
  obtain ⟨Q, hQ, mQ⟩ := u.lieCenter A
  have hIotaMem : ∀ b : m.B V A, T.ι b.1 ∈ w := fun b => u.int (m.mem_integral_iff.1 b.2).2
  have hpMem : (p : m.B V A) ∈ Q := (mQ _).2 (by simpa using (u.valuation_const_lt_one_iff (p : AlgNumbers)).2 (by simpa using h.exists_poly_derivation_extends.1))
  have hCardNotMem : (Nat.card G : m.B V A) ∉ Q := fun z => by
    obtain ⟨x, y, e⟩ := Nat.Coprime.cast (R := m.B V A) ((hp.coprime_iff_not_dvd (n := Nat.card G)).2 (cd ▸ n))
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (e ▸ add_mem (Q.mul_mem_left _ hpMem) (Q.mul_mem_left _ z)))
  obtain ⟨c, hc, r, hr, c1, e⟩ := h.compare_of_coordinate_dependence le_rfl u a a' hAtZero3 (by
    have := sub_mem (pow_mem (hIotaMem t) p) ((w.valuation_le_one_iff _).1 k.le)
    rwa [sub_sub_cancel] at this)
  have up : ∀ y ∈ m.B V m.Γ, ∃ y' : m.B V A, y'.1 = y ∧ ∀ g : G, g • y' = y' := fun y z =>
    ⟨⟨y, m.mem_integral_iff.2 ⟨fun g x => (m.mem_integral_iff.1 z).1 g (l.le x), (m.mem_integral_iff.1 z).2⟩⟩, rfl, fun g => by
      obtain ⟨g, rfl⟩ := qs g
      rw [ac]; exact Subtype.ext ((m.mem_integral_iff.1 z).1 g g.2)⟩
  obtain ⟨c, rfl, c2⟩ := up c hc
  obtain ⟨r, rfl, r2⟩ := up r hr
  have i0 : T.ι f' ≠ 0 := (map_ne_zero_iff _ iota_injective).2 hAtZero3
  have hSubMem : c * t ^ p - r ∈ Q := (mQ _).2 (by
    have e' := congrArg T.ι e
    rw [map_mul, map_mul] at e'
    have : T.ι (c * t ^ p - r).1 = T.ι c.1 * (T.ι t.1 ^ p - T.ι f / T.ι f') := by
      rw [mul_sub, ← mul_div_assoc, e', mul_div_cancel_right₀ _ i0]; simp
    rwa [this, map_mul, c1, one_mul])
  obtain ⟨b, d, hbMem, d2, d0, k2⟩ := translateWitt Q hCardNotMem t fun g z => by
    have k2 := (z _).2 hSubMem
    rw [smul_sub, smul_mul', smul_pow', c2, r2] at k2
    have hDiffMem := sub_mem k2 hSubMem
    rw [sub_sub_sub_cancel_right, ← mul_sub] at hDiffMem
    have hResolve := (hQ.mem_or_mem hDiffMem).resolve_left fun y => ((mQ _).1 y).ne c1
    have hDvdPow : (p : m.B V A) ∣ (g • t - t + t) ^ p - (g • t - t) ^ p - t ^ p := by
      obtain ⟨y, e⟩ := exists_add_pow_prime_eq hp (g • t - t) t
      rw [e, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
      simp only [mul_assoc, dvd_mul_right]
    rw [sub_add_cancel] at hDvdPow
    have hSubMem2 := sub_mem hResolve (Q.mem_of_dvd hDvdPow hpMem)
    exact hQ.mem_of_pow_mem p (by convert hSubMem2 using 1; ring)
  have hFixedMem : ∀ y : m.B V A, (∀ g : G, g • y = y) → y.1 ∈ T.fixedPoints m.Γ := fun y z g x =>
    congrArg Subtype.val ((ac ⟨g, x⟩ y).symm.trans (z _))
  have d1 : w.valuation (T.ι d.1) = 1 := (valuation_eq_one_iff6 w (hIotaMem d)).2 (mt (mQ d).2 d0)
  have d3 : T.ι d.1 ≠ 0 := fun z => by simp [z] at d1
  refine ⟨_, hFixedMem b hbMem, _, hFixedMem d d2, ?_⟩
  have : T.ι t.1 - T.ι b.1 / T.ι d.1 = T.ι (d * t - b).1 / T.ι d.1 := by
    rw [eq_div_iff d3, sub_mul, div_mul_cancel₀ _ d3, mul_comm]; simp
  rw [this, map_div₀, d1, div_one]
  exact (mQ _).1 k2

theorem image_mem_galois_lift (Φ : T.R ≃ₐ[AlgNumbers] T.R) {f : T.R} (a : f ∈ T.fixedPoints m.Γ) : T.ι (Φ f) ∈ HasCompatibleGaloisLift T ⊤ (traceOrthogonalCenter m Φ) :=
  m.aLeM (V := ⊤) (K := ⊤) (S := (HasCompatibleGaloisLift T ⊤ (traceOrthogonalCenter m Φ)).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨k, trivial⟩, rfl⟩, congrArg T.ι (Φ.commutes c).symm⟩)
    (fun i => Subfield.subset_closure ⟨_, .inr ⟨i, rfl⟩, rfl⟩) (m.mem_top_of_mem a)
theorem mem_galois_lift_eq_quotient (Φ : T.R ≃ₐ[AlgNumbers] T.R) {y : T.Ω} (a : y ∈ HasCompatibleGaloisLift T K (traceOrthogonalCenter m Φ)) :
    ∃ f ∈ T.fixedPoints m.Γ, ∃ f' ∈ T.fixedPoints m.Γ, f' ≠ 0 ∧ y = T.ι (Φ f) / T.ι (Φ f') := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Subfield.mem_closure_iff.1 a
  have le : Subring.closure (T.ι '' ((T.constantLift ⊤ K : Set T.R) ∪ traceOrthogonalCenter m Φ)) ≤ (IsTrivialOn m.Γ).toSubring.map (T.ι.comp (Φ : T.R →+* T.R)) :=
    Subring.closure_le.2 (by
      rintro _ ⟨_, (⟨c, -, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      exacts [⟨_, (IsTrivialOn m.Γ).algebraMap_mem c, congrArg T.ι (Φ.commutes c)⟩, ⟨_, m.z_mem_invariants i, rfl⟩])
  obtain ⟨f, k, rfl⟩ := le hb
  obtain ⟨f', k', rfl⟩ := le hc
  by_cases z : f' = 0
  · exact ⟨0, (IsTrivialOn m.Γ).zero_mem, 1, (IsTrivialOn m.Γ).one_mem, one_ne_zero, by simp [z]⟩
  · exact ⟨f, k, f', k', z, rfl⟩

theorem isBetweenAt_of_affine (ins : correspondence_integrality_and_places) (level2 : uniformGeneralTypeBound) : valuationTransfer := by
  intro T m m' V p s g Φ x cr sl N o hNormSq hHyp
  by_contra n
  obtain ⟨hOneLeITwo, hAlphaAddThree, hOneLeSecond⟩ := ins T m m' V p s g Φ cr
  obtain ⟨w, u', hOneLeZ2⟩ := hOneLeSecond x sl
  obtain ⟨u, huSpec⟩ := hAlphaAddThree w u' hOneLeZ2
  obtain ⟨hp, K, π, s', -, h⟩ := cr.hRelation3.2.2.1
  have l : m'.logT (N ⊓ m'.Γ) := ⟨(T.up N o).2.1 _ m'.op.1, inf_le_right, by rwa [Subgroup.inf_subgroupOf_right]⟩
  have pb : ∀ y f, T.ev y (Φ.symm f) = T.ev (g⁻¹ • s⁻¹ • y) f := fun y f => by
    have := cr.pb.1 (g⁻¹ • s⁻¹ • y) (Φ.symm f)
    rw [Φ.apply_symm_apply, smul_inv_smul, smul_inv_smul] at this
    exact this.symm
  have fx : ∀ i, Φ.symm (m.z i) ∈ T.fixedPoints (N ⊓ m'.Γ) := fun i γ a => eq_of_agree_on_eigenvectors fun y => by
    rw [ev_rho, pb, pb]
    conv_rhs => rw [← m.z_mem_invariants i _ (hHyp γ a.1 a.2), ev_rho]
    rw [← T.stabilizer_proj_eq_of_cond_indep]
    simp only [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
  have ex : ∀ f, (T.ext Φ.toRingEquiv).toRingHom (T.ι f) = T.ι (Φ f) := fun f => ext_iota _ f
  obtain ⟨K₁, π₁, r₁, -⟩ := level2.1 T V p _ hp h.exists_poly_derivation_extends.1 huSpec 0 Fin.elim0 Fin.elim0 fun i => i.elim0
  have H : ∀ i, ∃ y ∈ HasCompatibleGaloisLift T ⊤ (traceOrthogonalCenter m' Φ), w.valuation (T.ι (m.z i) - y) < 1 := fun i => by
    obtain ⟨a, ha, k⟩ := r₁.2.1 (T.ι (m.z i)) (Subfield.subset_closure ⟨_, .inr (.inr ⟨i, rfl⟩), rfl⟩) (u (intCastMatrixHom m V i)).1
    obtain ⟨f, hf, f', hf', hAtZero3, rfl⟩ := mem_galois_lift_eq_quotient Φ ha
    obtain ⟨b, hb, c, hc, k'⟩ := base_proof h hp u' l (by rwa [Subgroup.inf_relIndex_right]) ⟨_, m'.mem_integral_iff.2 ⟨fx i, hOneLeITwo i⟩⟩ hf hf' hAtZero3
      (by rwa [scaledBoxBudget, valuation_comap_lt_one_iff2, map_sub, map_pow, map_div₀, ex, ex, ex, Φ.apply_symm_apply])
    rw [scaledBoxBudget, valuation_comap_lt_one_iff2, map_sub, map_div₀, ex, ex, ex, Φ.apply_symm_apply] at k'
    exact ⟨_, div_mem (image_mem_galois_lift Φ hb) (image_mem_galois_lift Φ hc), k'⟩
  choose y hySpec10 y2 using H
  obtain ⟨K₂, π₂, r₂, hSpec⟩ := level2.1 T V p _ hp h.exists_poly_derivation_extends.1 huSpec _ (fun _ => traceOrthogonalCenter m' Φ) (fun j => y ((Fintype.equivFin m.κ).symm j))
    fun j => hySpec10 _
  obtain ⟨b, hb⟩ := r₂.2.2
  exact (y2 b).not_ge (hb _ (by simpa using hSpec (Fintype.equivFin m.κ b)))

end PureShimura2.ModPFrobenius.IsBetweenAt
