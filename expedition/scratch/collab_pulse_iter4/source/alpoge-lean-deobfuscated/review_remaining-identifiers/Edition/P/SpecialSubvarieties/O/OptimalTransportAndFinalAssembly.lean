/- Reading edition
Transports special and optimal sets along coordinate sections, proves monotonicity of
complexity and Zariski closure membership, and combines descent, embedding, and finiteness
inputs into the final theorem.
-/

import P.SpecialSubvarieties.F.FinitenessStatementInterfaces
import P.SpecialSubvarieties.H.HermitianDomainOrbitClosedness
import P.SpecialSubvarieties.A.AckermannIterateBounds
import P.SpecialSubvarieties.S.SizeMonotonicityAndRefinement

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Q
open Matrix PureShimura2 MixedShimura3 MixedShimura3.MixedDatum Set MvPolynomial ShimuraComponentBounds.FinitenessStatement
open MixedShimura2.ProjectiveTransfer (closed_subset_ambient mem_closed_of_proportional proportional_refl closed_of_separating_functions exists_separator_of_closed)
open PureShimuraBounds2.B.OptimalityTransfer (restrictedPreimage first_joint_of_inputs)
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound coeffBound2)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm)
open GrowthBounds (E)
theorem le_ack_iterate2 (k R : ℕ) : R ≤ A k R := ackIterate_mono (m := 0) k.zero_le R
attribute [local irreducible] GrowthBounds.E PureShimuraBounds2.A
section
variable {n R R' : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {Γ : Subgroup (IntGL n)} {P κ : Type} [Fintype κ] {X Z : Set P} {Θ : P → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {SpecialSet2 : Set P → Prop} {σ : Vec2 n ℂ → P}
theorem optimal_transport_pullback (fx : GrowthBounds.IsTrivialOn) (hOrderAux : formClosureAndSeparation) (p : μ₀ ∈ MixedShimura3.periodPoints2 D) (a : MixedShimura3.IsArithmeticSubgroup D μ₀ Γ) (hFinMod : Siegel2.F.ImportedModel X Θ 𝒯) (s0 : Siegel2.F.hasSpecialClosure X (coordForm Θ) SpecialSet2)
    (mp : SymplecticGrowth D μ₀ Γ X Θ SpecialSet2 σ) {c} (down2 : Lower2 D μ₀ Γ X Θ σ c) (up : Upper D μ₀ Γ X Θ σ c) :
    ∀ V, Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ) V → Siegel2.F.Closed2 X (coordForm Θ) (hom_isSaturated X Θ σ V) ∧
      restrictedPreimage (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) σ (hom_isSaturated X Θ σ V) = V ∧ ∀ W, OptimalWithin2 D.trivialValue2 μ₀ Γ V W →
        ∃ W', Siegel2.F.Optimal2 X (coordForm Θ) SpecialSet2 (hom_isSaturated X Θ σ V) W' ∧ restrictedPreimage (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) σ W' = W := by
  have no := (fx.hFieldInput _ _ _ _ _ hFinMod).1
  have hl := fun W h => (((hOrderAux _ D.trivialValue2 μ₀ p Γ a).1 W).1 h).2
  have key : ∀ W ⊆ MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀, MixedShimura2.hull2 (Eqv D.trivialValue2 Γ) W ⊆ W → restrictedPreimage (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) σ (hom_isSaturated X Θ σ W) = W := fun W s h =>
    Subset.antisymm (fun x ⟨u, _, y, v, q⟩ => h ⟨y, v, eqv_bot_iff.2 ((mp.sep y (s v) x u).1 q)⟩)
      fun x u => ⟨s u, mp.mem (s u), x, u, proportional_refl _⟩
  have hKey := fun W h => key W (closed_subset_ambient h) (hl W h).le
  have hEmpty : CutOutInWeight2 D.trivialValue2 μ₀ Γ 0 (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) := ⟨∅, empty_subset _, by simp⟩
  have sp : ∀ S, MixedShimura3.IsSpecialSet D.trivialValue2 μ₀ Γ S → S ⊆ MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀ ∧ restrictedPreimage (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) σ (hom_isSaturated X Θ σ S) = S := by
    rintro _ ⟨U, -, -, -, rfl⟩
    have s : MixedShimura2.hull2 (Eqv D.trivialValue2 Γ) (MixedShimura3.domain2 D.trivialValue2 μ₀ U) ⊆ MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀ := fun x ⟨y, v, q⟩ => (hl _ (closed_of_index hEmpty)).le ⟨y, v.1, q⟩
    refine ⟨s, key _ s fun x ⟨y, ⟨z, v, q⟩, q'⟩ => ⟨z, v, ?_⟩⟩
    obtain ⟨γ, u, rfl⟩ := eqv_bot_iff.1 q
    obtain ⟨γ', u', rfl⟩ := eqv_bot_iff.1 q'
    exact eqv_bot_iff.2 ⟨γ' * γ, mul_mem u' u, (MixedShimura3.HasLocalProductExpansion.act_mul2 _ _ _).symm⟩
  have sc : ∀ Y, Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ) Y → Siegel2.F.Closed2 X (coordForm Θ) (hom_isSaturated X Θ σ Y) := fun Y y =>
    closed_of_separating_functions (fun _ h => h.1) fun q u n => by
      by_cases s : q ∈ hom_isSaturated X Θ σ (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀)
      · obtain ⟨-, x, v, w⟩ := s
        obtain ⟨F, f, f1, f2⟩ := exists_separator_of_closed y v fun h => n ⟨u, x, h, w⟩
        obtain ⟨δ, f'⟩ := exists_delta_mem f
        have k : CutOutInWeight2 D.trivialValue2 μ₀ Γ δ _ := ⟨{F}, singleton_subset_iff.2 f', rfl⟩
        have c := closed_of_cutOut (down2 _ _ k)
        have o : Y ⊆ {p ∈ MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀ | ∀ f ∈ ({F} : Set _), f p = 0} := fun z i => ⟨closed_subset_ambient y i, by rintro _ rfl; exact f1 z i⟩
        exact (exists_separator_of_closed c u fun h => f2 (((hKey _ (closed_of_index k)).le ⟨v, (mem_closed_of_proportional c (mp.mem v) u w).1 h⟩).2 F rfl)).imp fun G g =>
          ⟨g.1, fun t h => g.2.1 t (hom_isSaturated_mono o h), g.2.2⟩
      · exact (exists_separator_of_closed (closed_of_cutOut (down2 _ _ hEmpty)) u s).imp fun G g => ⟨g.1, fun t h => g.2.1 t (hom_isSaturated_mono (closed_subset_ambient y) h), g.2.2⟩
  have hDelta : ∀ Z, Siegel2.F.Closed2 X (coordForm Θ) Z → ∃ δ, CutOutInWeight2 D.trivialValue2 μ₀ Γ δ (restrictedPreimage (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) σ Z) := fun Z z =>
    (exists_cutOut_of_closed no z).elim fun _ k => ⟨_, up _ _ k⟩
  intro V v
  have i := first_joint_of_inputs (X := MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) (τ := σ) (approxClosure := Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ))
    (SubFamily := MixedShimura3.IsSpecialSet D.trivialValue2 μ₀ Γ) (closedPred := Siegel2.F.Closed2 X (coordForm Θ)) (specialSet := SpecialSet2) (S := hom_isSaturated X Θ σ (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀))
    (fun Z z => (hDelta Z z).elim fun _ => closed_of_index) (fun Y y => ⟨_, sc Y y, hom_isSaturated_mono (closed_subset_ambient y), hKey Y y⟩)
    (fun Z Z' z z' s h q u => let ⟨t, x, v, w⟩ := s u
      (mem_closed_of_proportional z' (mp.mem v) t w).2 (h ⟨v, (mem_closed_of_proportional z (mp.mem v) t w).1 u⟩).2) no.empty no.union
    (fun Y => ⟨fun y => ⟨_, mp.auxInput4.1 Y y, hom_isSaturated_mono (sp Y y).1, (sp Y y).2.symm⟩, fun ⟨T, t1, t2, e⟩ => by
      obtain ⟨S, s, rfl⟩ := mp.auxInput4.2 T t2 t1
      rwa [e, (sp S s).2]⟩)
    (mp.auxInput4.1 _ ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, htPos2.ge (mem_connectedComponentIn p)⟩, by rw [htPos2, hl _ (closed_of_index hEmpty)]⟩)
    (fun T t => (s0.1 T t).1) s0.2 (fx.hNSucc _ _ _ no).2.2.2.1 (sc V v) (hom_isSaturated_mono (closed_subset_ambient v))
  rw [hKey V v] at i
  exact ⟨sc V v, hKey V v, fun W w => i w⟩
theorem complexity_mono {S : (κ → ℂ) → Prop} (h : coeffBound2 R S) (l : R ≤ R') : coeffBound2 R' S := fun w x w' x' e => h w x w' x' fun P Q u v =>
  e P Q ⟨u.1.trans l, fun m => flagWeightsSatisfy_mono (u.2 m) l⟩ ⟨v.1.trans l, fun m => flagWeightsSatisfy_mono (v.2 m) l⟩
omit [Fintype κ] in
theorem SizeAtMost2.up {f : MvPolynomial κ ℤ} (h : SizeAtMost2 R f) (l : R ≤ R') : SizeAtMost2 R' f := ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem HasBoundedAnnihilatingPolynomial.up {η : ℂ} (h : HasBoundedAnnihilatingPolynomial R η) (l : R ≤ R') : HasBoundedAnnihilatingPolynomial R' η := h.imp fun _ u => ⟨u.1, u.2.1.up l, u.2.2⟩
omit [Fintype κ] in
theorem proportional_trans {x y z : κ → ℂ} (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional y z) : NonzeroScalarProportional x z := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero t0 s0, smul_smul _ _ _⟩
omit [Fintype κ] in
theorem mem_of_zariski_closure_image (z : Siegel2.F.Closed2 X (coordForm Θ) Z) {p x} (m : p ∈ X) (e : NonzeroScalarProportional (Θ p) x)
    (h : ∀ f : MvPolynomial κ ℂ, (∀ y, (∃ q ∈ Z, NonzeroScalarProportional (Θ q) y) → eval y f = 0) → eval x f = 0) : p ∈ Z := by_contra fun u => by
  obtain ⟨_, ⟨k, f, hk, -, rfl⟩, f1, f2⟩ := exists_separator_of_closed z m u
  exact f2 ((ZilberPink3.P.homogeneous_zero_iff_proportional hk e).1 (h f fun y ⟨q, v, w⟩ => (ZilberPink3.P.homogeneous_zero_iff_proportional hk w).2 (f1 q v)))
theorem outputMatrix (matrixCentralizer : ConeClosureDefinability) (b : ScaleAtLeast65536 R) (k : Fintype.card κ ≤ R) (m : MapsTo σ (MixedShimura3.hermitianDomain2 D μ₀) X) (z : Siegel2.F.Closed2 X (coordForm Θ) Z) (d : complementDigitSum Θ R Z)
    (l : A 20 R ≤ R') : CutOutOverIntegers2 D μ₀ (fun μ => Θ (σ μ)) R' (restrictedPreimage (MixedShimura3.hermitianDomain2 D μ₀) σ Z) := by
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (matrixCentralizer κ R b k).2 _ d
  refine ⟨η, a.up l, 𝓔, fun f u => (e1 f u).up l, Set.ext fun μ => and_congr_right fun u => ⟨?_, fun h => ?_⟩⟩
  · rintro h f v x ⟨_, rfl, w⟩
    exact (e2 x).2 (fun f t => t x ⟨_, h, w⟩) f v
  · exact mem_of_zariski_closure_image z (m u) (proportional_refl _) ((e2 _).1 fun f v => h f v _ ⟨μ, rfl, proportional_refl _⟩)
theorem complementDigitSum_hom_isSaturated (matrixCentralizer : ConeClosureDefinability) (b : ScaleAtLeast65536 R) (k : Fintype.card κ ≤ R) (d : complementDigitSum Θ R (hom_isSaturated X Θ σ (MixedShimura3.hermitianDomain2 D μ₀))) {V}
    (v : CutOutOverIntegers2 D μ₀ (fun μ => Θ (σ μ)) R' V) (l : R' ≤ R) : complementDigitSum Θ (A 9 R) (hom_isSaturated X Θ σ V) := by
  obtain ⟨η, a, 𝓔, e1, rfl⟩ := v
  rintro w x w' x' e ⟨p, ⟨m, μ, u, q⟩, t⟩
  obtain ⟨p', ⟨m', ν, u', q'⟩, t'⟩ := complexity_mono d (le_ack_iterate2 9 R) w x w' x' e ⟨p, ⟨m, μ, u.1, q⟩, t⟩
  have := (matrixCentralizer κ R b k).1 η 𝓔 (a.up l) (fun f u => (e1 f u).up l) w x w' x' e fun f i s s0 =>
    u.2 f i _ ⟨μ, rfl, proportional_trans (proportional_trans q t) ⟨s, s0, rfl⟩⟩
  refine ⟨p', ⟨m', ν, ⟨u', ?_⟩, q'⟩, t'⟩
  rintro f i _ ⟨_, rfl, s, s0, rfl⟩
  obtain ⟨s', s1, rfl⟩ := proportional_trans q' t'
  have := this f i (s * s'⁻¹) (mul_ne_zero s0 (inv_ne_zero s1))
  rwa [mul_smul, inv_smul_smul₀ s1] at this
theorem exists_polynomial_simple_root (matrixCentralizer : ConeClosureDefinability) (b : ScaleAtLeast65536 R) (k : Fintype.card κ + 1 ≤ R) (m : MapsTo σ (MixedShimura3.hermitianDomain2 D μ₀) X) (hFinMod : Siegel2.F.ImportedModel X Θ 𝒯)
    (z : Siegel2.F.Closed2 X (coordForm Θ) (hom_isSaturated X Θ σ (MixedShimura3.hermitianDomain2 D μ₀))) (d : complementDigitSum Θ R (hom_isSaturated X Θ σ (MixedShimura3.hermitianDomain2 D μ₀))) (l : A 20 R ≤ R') :
    ∃ ζ, HasBoundedAnnihilatingPolynomial R' ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost2 R' P) ∧ cone2 (fun μ => Θ (σ μ)) (MixedShimura3.hermitianDomain2 D μ₀) =
      {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0} := by
  classical
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (matrixCentralizer κ R b (by omega)).2 _ d
  have ev : ∀ (x : κ → ℂ) i (T : Finset κ), aeval (fun o : Option κ => o.elim η x)
      (MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j) : MvPolynomial (Option κ) ℤ) = x i * ∏ j ∈ T, x j := fun x i T => by simp
  refine ⟨η, a.up l, 𝓔, {f | ∃ i, ∃ T ∈ 𝒯, f = MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j)}, ?_, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro f (u | ⟨i, T, -, rfl⟩)
    · exact (e1 f u).up l
    refine SizeAtMost2.up (R := Fintype.card κ + 1) ⟨(totalDegree_mul _ _).trans ?_, fun m => ?_⟩ (k.trans ((le_ack_iterate2 20 R).trans l))
    · have := totalDegree_finset_prod (R := ℤ) T fun j => MvPolynomial.X (some j)
      simp only [totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one] at this ⊢
      have := T.card_le_univ
      omega
    · simp only [MvPolynomial.X]
      rw [← monomial_sum_one, monomial_mul, coeff_monomial]
      split_ifs <;> simp <;> positivity
  · rintro ⟨μ, u, s, s0, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hFinMod.ne _ (m u))
    obtain ⟨T, t1, t2⟩ := hFinMod.ratIndicator _ (m u)
    refine ⟨(e2 _).2 fun f t => t _ ⟨_, ⟨m u, μ, u, proportional_refl _⟩, s, s0, rfl⟩, _, ⟨i, T, t1, rfl⟩, ?_⟩
    rw [ev]
    exact mul_ne_zero (mul_ne_zero s0 hi) (Finset.prod_ne_zero_iff.2 fun j v => mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 j v))
  · rintro ⟨h, _, ⟨i, T, t, rfl⟩, u⟩
    rw [ev, mul_ne_zero_iff] at u
    obtain ⟨p, v, w⟩ := hFinMod.image x (Function.ne_iff.2 ⟨i, u.1⟩) ⟨T, t, u.2⟩ fun k f hk o =>
      (e2 x).1 h f fun y ⟨q, v, w⟩ => (ZilberPink3.P.homogeneous_zero_iff_proportional hk w).2 (o q v.1)
    obtain ⟨-, μ, m', q⟩ := mem_of_zariski_closure_image z v w ((e2 x).1 h)
    exact ⟨μ, m', proportional_trans q w⟩
end
theorem iterate_add_le_of_ground_relation {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (hF : ∀ R, ScaleAtLeast65536 R → F R ≤ ack 23 R) {s Q : ℕ} (h : Q ≤ F^[12] (s + 65536)) (δ : ℕ) :
    F^[9] (δ + Q) ≤ ackermannBound2 (δ + s) := by
  have t : δ + s + 65536 + (9 + 13) ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (LevelChoiceProof.ack_add_le 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  refine le_trans ?_ (((LevelChoiceProof.fin g hF (Nat.le_add_left _ (δ + s)) (9 + 13)).trans (ack_le_ack (by norm_num) t)).trans (ack_succ_succ 25 _).ge)
  rw [Function.iterate_add_apply]
  exact g.mono.iterate 9 (LevelChoiceProof.L.ad g (x := δ + s + 65536) (i := 0) (j := 12) (show δ ≤ δ + s + 65536 by omega)
    (h.trans (g.mono.iterate 12 (by omega))))

def CongruenceEmbeddingExists (F : ℕ → ℕ) : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ R N, ScaleAtLeast65536 R → Small2 D R → 0 < N → N ≤ R → ∃ (g r : ℕ) (B : MixedDatum g) (𝔲 : MixedShimura2.Sub r)
  (e : CoordinateRankEmbedding D μ₀ r B 𝔲), separatedImageBound e (F R) ∧ ∀ M Λ, ZilberPink3.logT 9 g M → (F R).factorial ∣ M → e.IsLevelCompatible M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
theorem final_assembly6 (fx : GrowthBounds.IsTrivialOn) (hOrderAux : formClosureAndSeparation) (l1 : SpecialSubvarietyAxioms) (hAlgebra3 : embeddingDomainCorrespondence) (matrixCentralizer : ConeClosureDefinability) (opt : OptimalSubgroupDescent) (lm : RationalPeriodMapAtLevel) (closedness_statement : GrowthDataFromUniform) {F : ℕ → ℕ} {S : Scheme2} (inducedMap : MonotoneWithAckermannLowerBound F)
    (hF : ∀ R, ScaleAtLeast65536 R → F R ≤ ack 23 R) (nm : PureShimuraBounds2.ExplicitInequalities2 F S) (emb : CongruenceEmbeddingExists F) (grp : CompatibleLevelSubgroup F) (heights_statement_holds : EmbeddingUniformBounds F S) (hx : HasEqualityFactorization F S) (rat : RationalImageAndCanonicalHeightBound F S)
    (size_bound_sup_closure_holds : sizeBoundSupClosure F) : EffectiveMixedShimuraModelForm := fun n D μ₀ N s h₀ h₁ hNPos hAux => by
  have lt := lt_growth_self inducedMap
  obtain ⟨g, r, B, 𝔲, e, s1, hSpec⟩ := emb n D μ₀ h₀ (s + 65536) N (Nat.le_add_left _ _) (LevelChoiceProof.small_mono28 h₁ (Nat.le_add_right _ _)) hNPos (by omega)
  have hLt := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 hLt hSpec
  obtain ⟨M, hM⟩ : ∃ M, M = N * (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have m0 : 0 < M := (Nat.mul_pos hNPos (Nat.factorial_pos _)).trans_eq hM.symm
  have lv : ∀ k ≤ 9, ZilberPink3.logT k g M := fun k l => ⟨m0,
    ((Nat.factorial_dvd_factorial ((GrowthBounds.E_mono_index l _).trans (Nat.le_add_right _ _))).mul_left N).trans hM.symm.dvd⟩
  have hLevelNine := lv 9 le_rfl
  have hThreeDvd : 3 ∣ M := hLevelNine.dvd_of_le (by norm_num) (GrowthBounds.le_E_of_le 9 (by omega))
  have hDvd : N * (F R).factorial ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hM.symm.dvd
  obtain ⟨Λ, gp, hGroupSpec⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0 ((dvd_mul_left _ N).trans hDvd)
  have hTower := GrowthBounds.le_E 95 M
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Fintype.card (MixedShimura2.PreservesUpper g r M × Fin ((S.C B.D).r M)) + 1 + (E 95 M + R) := ⟨_, rfl⟩
  have hQLe : Q ≤ F^[12] (s + 65536) := by
    have hS1 := s1.2.1
    have c0 : ∀ {y}, y ≤ s + 65536 → LevelChoiceProof.L F (s + 65536) 0 y := id
    have c1 : ∀ {y}, y ≤ R → LevelChoiceProof.L F (s + 65536) 1 y := fun h => h.trans hR.ge
    have hLevelSix : LevelChoiceProof.L F (s + 65536) 6 M := hM ▸ (c0 (by omega)).segmentProfile inducedMap (LevelChoiceProof.L.analytic_inputs inducedMap (LevelChoiceProof.L.ad inducedMap (i := 3)
      (iterate_bound_step inducedMap (Nat.le_add_left _ g) ((c1 (show g ≤ R by omega)).ad inducedMap (c0 (Nat.le_add_left _ _)))) ((c1 le_rfl).up inducedMap)))
    have a2 : LevelChoiceProof.L F (s + 65536) 8 (E 95 M + R) := LevelChoiceProof.L.ad inducedMap (i := 7) (iterate_bound_step inducedMap hLevelNine.large_level hLevelSix) (c1 le_rfl)
    have ar := c1 (show r ≤ R by omega)
    have hC1 := c1 (show g ≤ R by omega)
    have o := c0 (show 1 ≤ s + 65536 by omega)
    refine le_trans ?_ ((((((ar.segmentProfile inducedMap ar).ad inducedMap o).segmentProfile inducedMap (hLevelSix.level_pow inducedMap (hC1.ad inducedMap hC1))).segmentProfile inducedMap (a2.up inducedMap)).ad inducedMap o).ad inducedMap a2)
    rw [hQ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.succ_le_succ (Nat.mul_le_mul (LevelChoiceProof.card_coords_le _ _ _)
      (nm.nm _ M _ (isBoundedDatum_mono5 s1.2.2.1.1 (Nat.le_add_left _ _)) ⟨m0, hThreeDvd, by omega⟩).r)) _
  have hChain := fun δ {i} (l : i ≤ 9) => (iterate_mono_count inducedMap l (δ + Q)).trans (iterate_add_le_of_ground_relation inducedMap hF hQLe δ)
  have sq := fun y (l : Q ≤ y) => LevelChoiceProof.isFormula_set_eq s1 (show R ≤ y by omega)
  replace hx := fun y (l : Q ≤ y) => hx g r M y B hLevelNine ⟨by omega, (sq y l).2.1⟩ (sq y l).2.2.1
  have hSq := fun y (l : Q ≤ y) => show ScaleAtLeast65536 y from (sq y l).2.2.1.1.1
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 hThreeDvd).1
  obtain ⟨mapWitness, mp, du⟩ := closedness_statement n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨down2, up⟩ := du _ (heights_statement_holds n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) hLevelNine (by omega) gp)
  replace rat := rat n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) hLevelNine (by omega) gp
  obtain ⟨𝒯, hFinMod⟩ := L.mod
  have sep := L.sep
  have alg := L.alg
  dsimp only at hx
  generalize stateAt (MixedShimura2.co M) ((S.C B.D).θ M) = Θ at *
  have op := optimal_transport_pullback fx hOrderAux h₀ gp.1 hFinMod mapWitness mp down2 up
  have no := (fx.hFieldInput _ _ _ _ _ hFinMod).1
  have le : ∀ y i, y ≤ F^[i] y := fun y i => iterate_mono_count (m := 0) (n := i) inducedMap (Nat.zero_le _) y
  have a3 : ∀ y i, A 20 (F^[i] y) ≤ F^[3 + i] y := fun y i =>
    ((ackIterate_mono (by norm_num) _).trans (ackIterate_le_iterate inducedMap 3 _)).trans (Function.iterate_add_apply F 3 i y).ge
  have hU : ∀ y ≥ Q, ∀ U : RationalSubspace n, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost2 y x} →
      Siegel2.F.Closed2 (B.X r) (coordForm Θ) (hom_isSaturated (B.X r) Θ e.σ (domain2 D μ₀ U)) ∧ complementDigitSum Θ (F^[2] y) (hom_isSaturated (B.X r) Θ e.σ (domain2 D μ₀ U)) := fun y l U u v => by
    rcases (domain2 D μ₀ U).eq_empty_or_nonempty with z | ⟨μ, m⟩
    · rw [show hom_isSaturated (B.X r) Θ e.σ (domain2 D μ₀ U) = ∅ from eq_empty_of_forall_notMem fun _ ⟨_, _, t, _⟩ => z.le t]
      exact ⟨no.empty, fun _ _ _ _ _ ⟨_, t, _⟩ => t.elim⟩
    obtain ⟨ad, -, hAd⟩ := (hAlgebra3 n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u μ m
    have c := (alg _ _ (((l1 g r B).2 _ _).1 ad).1).1.1
    rw [show hom_isSaturated (B.X r) Θ e.σ (domain2 D μ₀ U) = levelOrbit M (pairedLocus (e.hLabelCoord U) (e.σ μ)) from Subset.antisymm
      (fun p ⟨a, ν, b, q⟩ => orbit_hull_mono (singleton_subset_iff.2 (hAd.ge ⟨ν, b, rfl⟩)) ((sep _ (mp.mem b.1) _ a).1 q)) fun p a => by
        have hA := closed_subset_ambient c a
        obtain ⟨γ, c1, δ, c2, p₀, finiteness_branch_of_auxiliary_results, hBound⟩ := a
        obtain ⟨ν, b, rfl⟩ := hAd.le finiteness_branch_of_auxiliary_results
        exact ⟨hA, ν, b, (sep _ (mp.mem b.1) _ hA).2 ⟨γ, c1, δ, c2, _, rfl, hBound⟩⟩]
    exact ⟨c, (hx (F y) (l.trans (lt y).le)).1 _ _ ad (size_bound_sup_closure_holds n D μ₀ h₀ g r B 𝔲 e y U (sq y l) u v ⟨μ, m⟩)⟩
  have hT := fun y (l : Q ≤ y) => hU y l ⊤ (fun _ _ _ _ => trivial) fun x _ => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, fun j => ?_⟩)
    rw [Pi.single_apply]
    split_ifs <;> simp <;> omega
  simp only [htPos2] at hT
  have hLevelZero := fun {i} (l : i ≤ 9) => hChain 0 l
  simp only [zero_add] at hLevelZero
  have f1 : F Q ≤ ackermannBound2 s := hLevelZero (i := 1) (by norm_num)
  refine ⟨Λ, _, inferInstance, fun μ => Θ (e.σ μ), LevelChoiceProof.index_mono hGroupSpec ((inducedMap.mono (by omega)).trans f1),
    hSpec M Λ hLevelNine ((Nat.factorial_dvd_factorial (lt R).le).trans ((dvd_mul_left _ N).trans hDvd)) gp,
    ⟨le_trans (by omega) ((lt Q).le.trans f1), fun μ₁ m => ?_, ?_, fun μ m μ' m' h => ?_, fun V v => ?_,
      exists_polynomial_simple_root matrixCentralizer (hSq _ (le Q 2)) (le_trans (by omega) (le Q 2)) mp.mem hFinMod (hT Q le_rfl).1 (hT Q le_rfl).2 ((a3 Q 2).trans (hLevelZero (by norm_num)))⟩,
    fun ω U u v => ?_, fun Γ l a V b v c => ?_⟩
  · obtain ⟨k, hKSpec, χ, f, hKAddTwo, hLower⟩ := rat μ₁ m
    exact ⟨k, hKSpec.trans f1, χ, f, fun i => ⟨LevelChoiceProof.ht (hKAddTwo i).1 f1, (hKAddTwo i).2⟩, hLower⟩
  · rintro ⟨μ, m, t, t0, z⟩
    exact hFinMod.ne _ (mp.mem m) ((smul_eq_zero_iff_right t0).1 z.symm)
  · obtain ⟨_, rfl, q⟩ := h.ge ⟨μ', rfl, proportional_refl _⟩
    exact (mp.sep _ m _ m').1 q
  · obtain ⟨c1, c2, -⟩ := op V (opt n D μ₀ h₀ Λ Λ V le_rfl gp.1 gp.1 v).1
    refine ⟨{f | ∀ y, (∃ q ∈ hom_isSaturated (B.X r) Θ e.σ V, NonzeroScalarProportional (Θ q) y) → eval y f = 0}, c2.symm.trans (Set.ext fun μ => and_congr_right fun u =>
      ⟨?_, fun h => mem_of_zariski_closure_image c1 (mp.mem u) (proportional_refl _) fun f t => h f t _ ⟨μ, rfl, proportional_refl _⟩⟩)⟩
    rintro h f t x ⟨_, rfl, w⟩
    exact t x ⟨_, h, w⟩
  · have q := (Nat.le_add_left Q ω).trans (le _ 2)
    obtain ⟨c1, c2⟩ := hU (ω + Q) (Nat.le_add_left _ _) U u (v.trans (Submodule.span_mono fun _ t => ⟨t.1, LevelChoiceProof.ht t.2 (Nat.le_add_right _ _)⟩))
    convert outputMatrix matrixCentralizer (hSq _ q) (by omega) mp.mem c1 c2 ((a3 _ 2).trans (hChain ω (by norm_num))) using 1
    refine Set.ext fun μ => ⟨?_, fun ⟨m, _, ν, t, w⟩ => let ⟨γ, i, z⟩ := (mp.sep _ t.1 _ m).1 w; ⟨γ, i, ν, t, z⟩⟩
    rintro ⟨γ, i, ν, t, rfl⟩
    have m := MixedShimura3.HasLocalProductExpansion.IsIntegralAutomorph.mem_hom_iff_intertwines (γ := γ) (gp.1.1 γ i) t.1
    exact ⟨m, mp.mem m, ν, t, (mp.sep _ t.1 _ m).2 ⟨γ, i, rfl⟩⟩
  · obtain ⟨v', o⟩ := opt n D μ₀ h₀ Λ Γ V l gp.1 a v
    obtain ⟨c1, -, finiteness_branch_of_auxiliary_results⟩ := op V v'
    have q := fun i => (Nat.le_add_left Q b).trans (le _ i)
    have hQTwo := q 2
    have hQFour := q 4
    obtain ⟨d1, d2, d3⟩ := (hx _ (q 3)).2 _ c1 (complexity_mono (complementDigitSum_hom_isSaturated matrixCentralizer (hSq _ hQTwo) (by omega) (hT _ (Nat.le_add_left Q b)).2 c
      ((Nat.le_add_right b Q).trans (le _ 2))) ((inducedMap.le _).trans (apply_le_iterate_succ5 inducedMap le_rfl)))
    have u4 : F (F^[3] (b + Q)) ≤ F^[4] (b + Q) := apply_le_iterate_succ5 inducedMap le_rfl
    have i : {W | OptimalWithin2 D μ₀ Γ V W} ⊆ (fun 𝒮 => restrictedPreimage (MixedShimura3.hermitianDomain2 D μ₀) e.σ (Set.sUnion 𝒮)) ''
        𝒫 {W | Siegel2.F.Optimal2 (B.X r) (coordForm Θ) (SpecialSet2 M ⊥) (hom_isSaturated (B.X r) Θ e.σ V) W} := fun W w => by
      obtain ⟨𝒲, hWMem, rfl⟩ := o W w
      refine ⟨{W' | Siegel2.F.Optimal2 (B.X r) (coordForm Θ) (SpecialSet2 M ⊥) (hom_isSaturated (B.X r) Θ e.σ V) W' ∧ restrictedPreimage (MixedShimura3.hermitianDomain2 D μ₀) e.σ W' ∈ 𝒲}, fun _ t => t.1,
        Subset.antisymm (fun μ ⟨m, W', t, z⟩ => ⟨_, t.2, m, z⟩) fun μ ⟨W₀, t, z⟩ => ?_⟩
      obtain ⟨W', t1, rfl⟩ := finiteness_branch_of_auxiliary_results W₀ (hWMem W₀ t)
      exact ⟨z.1, W', ⟨t1, t⟩, z.2⟩
    refine ⟨(d1.powerset.image _).subset i, (ncard_le_ncard i (d1.powerset.image _)).trans ((ncard_image_le d1.powerset).trans ?_), fun W w => ?_⟩
    · rw [ncard_powerset _ d1]
      exact le_trans (LevelChoiceProof.L.level_pow inducedMap (x := b + Q) (i := 0) (j := 4) (show 2 ≤ b + Q by omega) (d2.trans u4)) (hChain b (by norm_num))
    obtain ⟨𝒮, t, rfl⟩ := i w
    refine outputMatrix matrixCentralizer (hSq _ hQFour) (by omega) mp.mem ?_ (fun w x w' x' z ⟨p, ⟨W', t1, t2⟩, hPair⟩ =>
      let ⟨p', zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both⟩ := complexity_mono (d3 W' (t t1)) u4 w x w' x' z ⟨p, t2, hPair⟩; ⟨p', ⟨W', t1, zilber_pink_of_orthogonal_to_both⟩, all_statements_of_orthogonal_to_both⟩) ((a3 _ 4).trans (hChain b (by norm_num)))
    have f := d1.subset t
    clear w
    induction 𝒮, f using Set.Finite.induction_on with
    | empty => rw [sUnion_empty]; exact no.empty
    | insert _ _ ih => rw [sUnion_insert]; exact no.union _ _ (t (mem_insert _ _)).1.1 (ih fun _ u => t (mem_insert_of_mem _ u))
end ShimuraComponentBounds.Q
