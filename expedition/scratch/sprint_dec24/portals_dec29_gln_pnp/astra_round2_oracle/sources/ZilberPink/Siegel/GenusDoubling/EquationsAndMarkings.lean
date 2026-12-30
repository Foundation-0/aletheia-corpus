import ZilberPink.Siegel.HeightBound.EquationStatements
import ZilberPink.Siegel.GaloisConjugation.Basic
import ZilberPink.Siegel.GenusDoubling.QuarticRelation
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelGenusDoubling
open Matrix Complex Filter Topology SiegelZilberPink.SiegelHeightBound SiegelZilberPink.ThetaGaloisAction SiegelZilberPink.P1
open MvPolynomial (eval C X aeval monomial)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem eval_smul {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem fixed (a2 : F.ComplexAutOfAlgIndependent) {K : Subfield ℂ} (hK : Countable K) {c : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K hK
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, u, rfl⟩; exact h σ u))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s1, -, ⟨L, _, l1, l2⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s1 i), h _ (s1 j)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨y, e⟩ := IntermediateField.mem_bot.1 (l2 0 1)
  exact (e.trans (div_one c)).subst (motive := (· ∈ K)) y.2

theorem dq_of_complexAutOfAlgIndependent (a2 : F.ComplexAutOfAlgIndependent) : ArtinDescentOfEquations := by
  classical
  intro A κ _ Y θ K hK H k P
  induction hn : P.support.card using Nat.strong_induction_on generalizing P with | _ n ih =>
  intro h z
  subst hn
  have lt : ∀ {Q R : MvPolynomial κ ℂ} {m}, Q.support ⊆ P.support → R.support ⊆ P.support → m ∈ P.support →
      Q.coeff m = R.coeff m → (Q - R).support ⊂ P.support := fun a b c d => (Finset.ssubset_iff_of_subset
    ((MvPolynomial.support_sub _ _ _).trans (Finset.union_subset a b))).2 ⟨_, c, by simp [d]⟩
  have hs : ∀ {Q : MvPolynomial κ ℂ} (c : ℂ), Q.IsHomogeneous k → (c • Q).IsHomogeneous k := fun c =>
    (MvPolynomial.homogeneousSubmodule κ ℂ k).smul_mem c
  obtain rfl | ne := eq_or_ne P 0
  · exact zero_mem _
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 ne
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ : ∃ Q : MvPolynomial κ ℂ, P.coeff m • Q = P ∧ Q.coeff m = 1 ∧ Q.support ⊆ P.support ∧
      Q.IsHomogeneous k ∧ ∀ τ ∈ Y, eval (θ τ) Q = 0 := ⟨(P.coeff m)⁻¹ • P, smul_inv_smul₀ hm P, by simp [hm],
    MvPolynomial.support_smul, hs _ h, fun τ a => by simp [z τ a]⟩
  by_cases! c : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → MvPolynomial.map σ.toRingHom Q - Q = 0
  · exact q1 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨q4, fun m => fixed a2 hK fun σ a =>
      (MvPolynomial.coeff_map σ.toRingHom Q m).symm.trans (congrArg (·.coeff m) (sub_eq_zero.1 (c σ a))), q5⟩)
  obtain ⟨σ, a, c⟩ := c
  have r1 := lt ((MvPolynomial.support_map_subset σ.toRingHom Q).trans q3) q3 (MvPolynomial.mem_support_iff.2 hm)
    (by simp [MvPolynomial.coeff_map, q2])
  have r2 := (q4.map σ.toRingHom).sub q4
  have r3 : ∀ τ ∈ Y, eval (θ τ) (MvPolynomial.map σ.toRingHom Q - Q) = 0 := fun τ b => by
    obtain ⟨p, -, u, s, v, w⟩ := H σ.symm (fun y x => σ.symm_apply_eq.2 (a y x).symm) τ b
    have := q5 p u
    rw [w, eval_smul q4, mul_eq_zero, or_iff_right (pow_ne_zero k v)] at this
    rw [map_sub, q5 τ b, sub_zero, ← map_zero σ.toRingHom, ← this, MvPolynomial.map_eval]
    congr 2; funext i; simp
  generalize MvPolynomial.map σ.toRingHom Q - Q = R at *
  obtain ⟨j, hj⟩ := MvPolynomial.ne_zero_iff.1 c
  rw [← sub_add_cancel P ((P.coeff j / R.coeff j) • R)]
  exact add_mem (ih _ (Finset.card_lt_card (lt subset_rfl (MvPolynomial.support_smul.trans r1.1)
    (r1.1 (MvPolynomial.mem_support_iff.2 hj)) (by simp [hj]))) _ rfl (h.sub (hs _ r2)) fun τ b => by simp [z τ b, r3 τ b])
    (Submodule.smul_mem _ _ (ih _ (Finset.card_lt_card r1) R rfl r2 r3))

theorem ex_pow (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← ex_zpow, Int.cast_natCast]
theorem zt_eq_ex_pow_four {M : ℕ} : zt M = ex (1 / (8 * M ^ 2)) ^ 4 := by
  rw [zt, ex_pow]; congr 1; push_cast; ring

theorem ThetaEquationsOfInputs (dq : ArtinDescentOfEquations) (t0 : T0) : ThetaRelationsFinitelyGenerated := by
  rintro g M ⟨-, ⟨𝒯, ⟨M0, -, -, c, -, -, -, -, -, -, B⟩, hT⟩, g1, -⟩ c₀
  have hz := zt_eq_ex_pow_four (M := M)
  generalize ex (1 / (8 * M ^ 2)) = ζ at *
  let φ : MvPolynomial (Option (LevelCharacteristic g M)) ℤ →+* MvPolynomial (LevelCharacteristic g M) ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option (LevelCharacteristic g M) => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option (LevelCharacteristic g M) => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ siegel g | thetaNull₂ M τ c₀ ≠ 0}, RingHom.ker ((eval (ratio M c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ siegel g, thetaNull₂ M τ c₀ ≠ 0 → eval (ratio M c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun τ a b f c => (hE f).1 (Ideal.subset_span c) τ a b, fun x hx ⟨T, t1, t2⟩ => ?_⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ siegel g, thetaNull₂ M τ c₀ ≠ 0 → eval (ratio M c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have xX : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (xX c₀) (one_mem _)) fun τ _ b => by simp [ratio, b]
  obtain ⟨τ, a, s, -, rfl⟩ := B.image x ⟨T, (hT T).2 t1, Finset.prod_ne_zero_iff.2 t2⟩ fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (siegel g) (thetaNull₂ M) (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          ((t0 g M M0 g1).1 σ (by rw [hz, map_pow, u ζ (Subfield.subset_closure rfl)]) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨q1, q2, q3⟩
    have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, hv, w⟩ := Subfield.mem_closure_iff.1 (q2 m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v hv, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (xX i) _)
    obtain ⟨b, b0, -, b1⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, b0, b1, b2⟩ =>
        ⟨a * b, mul_ne_zero a0 b0, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
          exact ⟨mul_mem b1 a1, add_mem (mul_mem b1 a2) (mul_mem a1 b2)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at b1
    have := hx _ b1 fun τ a _ => by
      rw [map_mul, show ratio M c₀ τ = (thetaNull₂ M τ c₀)⁻¹ • thetaNull₂ M τ from funext fun _ => div_eq_inv_mul _ _, eval_smul q1,
        q3 τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left b0
  replace one : s * thetaNull₂ M τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [ratio, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

theorem cong_one {N : ℕ} {A : Mat g ℤ} (h : Cong N A 1) (a : SymplecticIntVec g) : ∃ n, A *ᵥ a = a + (N : ℤ) • n := by
  choose B hB using h
  exact ⟨of B *ᵥ a, by rw [← smul_mulVec, ← show A - 1 = (N : ℤ) • of B from Matrix.ext hB, sub_mulVec, one_mulVec]; abel⟩
theorem th_add_even_period (τ : Pt g) (a n : SymplecticIntVec g) {N : ℕ} (h : 0 < N) : (th τ fun i => ((a + ((2 * N : ℕ) : ℤ) • n) i : ℚ) / N) =
    ex (sp n a / N) * th τ fun i => (a i : ℚ) / N := by
  have := th_per τ a ((2 : ℤ) • n) (Int.natCast_ne_zero.2 h.ne')
  rw [smul_smul, Int.cast_natCast, mul_comm (N : ℤ)] at this
  refine this.trans (congrArg (· * _) (ex_congr (2 * sg n) ?_))
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  simp only [sg, sp, smul_dotProduct, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 : ℤ) _ 2, ← Finset.mul_sum]
  push_cast; field_simp; ring
def cI {M : ℕ} (c : LevelCharacteristic g M) : SymplecticIntVec g := fun i => ((c i : ℕ) : ℤ)
theorem nul_eq_th {M : ℕ} (τ : Pt g) (c : LevelCharacteristic g M) : thetaNull₂ M τ c = th τ fun i => (cI c i : ℚ) / M := by simp [thetaNull₂, cI]
theorem uC_eq_th (l : ℕ) (τ : Pt g) (a : SymplecticIntVec g) : uC (2 * l) τ a = th τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  rw [uC]; congr 1; funext i; push_cast; ring

theorem smk_of_markingComposition (l2 : L2) (g4 : GaloisMarkingComposition) : MarkingOfThetaConjugate := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, g1, -⟩ σ c₀ τ hτ τ' hτ' h0 hz hr
  have ⟨M0, M4, _, c, _, _, _, _, _, _, B⟩ := lv
  have Mc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u, mk, k, k1, k2⟩ := g1 σ τ hτ
  obtain ⟨r, k3⟩ := ex_eq (k2.symm.trans (show σ (zt M) = zt M by rw [zt_eq_ex_pow_four, map_pow, hz]))
  have k4 : k - 1 = (2 * M ^ 2 : ℕ) * r := by
    apply Int.cast_injective (α := ℂ); push_cast; field_simp at k3; linear_combination k3
  have cu : Cong (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [k1]; rintro (i | i) (j | j) <;> simp only [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq] <;> (try split_ifs) <;> simp_all
  obtain ⟨κ, κ0, hκ⟩ := mk.val
  have n1 : ∀ c, σ (thetaNull₂ M τ c) = κ * thetaNull₂ M τ₁ c := fun c => by
    obtain ⟨n, hn⟩ := cong_one cu (cI c)
    rw [nul_eq_th, hκ M _ p2 dvd_rfl, hn, show ((2 * M ^ 2 : ℕ) : ℤ) = (2 * M : ℕ) * M by push_cast; ring, mul_smul,
      th_add_even_period _ _ _ M0, ← nul_eq_th, sp, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ Mc,
      ex_int, one_mul]
  have z1 : thetaNull₂ M τ₁ c₀ ≠ 0 := right_ne_zero_of_mul (n1 c₀ ▸ (map_ne_zero σ).2 h0)
  have z2 : thetaNull₂ M τ' c₀ ≠ 0 := fun z => by simpa [ratio, h0, z] using hr c₀
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ₁ mk.tgt τ' hτ' ⟨_, div_ne_zero z2 z1, funext fun c => by
    have := hr c
    rw [ratio, ratio, map_div₀, n1, n1, mul_div_mul_left _ _ κ0] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ z2]⟩
  obtain ⟨ε, e1, e2⟩ := pos_rep l2 γ (B.cong γ hγ)
  rw [← e2 _ mk.tgt] at z2 ⊢
  have m2 := mark_post g4 mk ε (.inl (cong_dvd (M4.mul_left 2) e1))
  have d : 2 * M ∣ 2 * M ^ 2 := mul_dvd_mul_left 2 (dvd_pow_self M two_ne_zero)
  have c2 : Cong (2 * M) (ε.1 * u (2 * M ^ 2)) 1 := mul_one (1 : Mat g ℤ) ▸ cong_mul e1 (cong_dvd d cu)
  refine ⟨_, m2, cong_trans (m2.coh _ _ p2 d) c2, ?_⟩
  obtain ⟨κ, κ0, hκ⟩ := m2.val
  obtain ⟨n, hn⟩ := cong_one c2 (cI c₀)
  obtain ⟨k, s, hk⟩ : ∃ (k : ℕ) (s : ℤ), k + sp n (cI c₀) = M * s := ⟨(-sp n (cI c₀) % M).toNat, -(-sp n (cI c₀) / M), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  refine ⟨8 * M * k, fun l N N0 hN a => ?_⟩
  rw [un, un, map_div₀, uC_eq_th, uC_eq_th, hκ _ N N0 (by convert hN using 1; ring), nul_eq_th τ, hκ M _ p2 dvd_rfl, hn,
    th_add_even_period _ _ _ M0, ← nul_eq_th, mul_div_mul_left _ _ κ0, div_mul_eq_div_div_swap, div_eq_iff (ex_ne _), mul_right_comm,
    ex_pow, ← ex_add, ex_congr (b := 0) s, ex_zero, one_mul]
  have := congrArg (Int.cast : ℤ → ℂ) hk
  push_cast at this ⊢
  field_simp
  linear_combination this

theorem tha_of_M0c (m : AxSchanuelOnArc.M0c) : ThetaRationalCharAnalytic := fun g y => (m g y).1.1

end SiegelZilberPink.SiegelGenusDoubling
