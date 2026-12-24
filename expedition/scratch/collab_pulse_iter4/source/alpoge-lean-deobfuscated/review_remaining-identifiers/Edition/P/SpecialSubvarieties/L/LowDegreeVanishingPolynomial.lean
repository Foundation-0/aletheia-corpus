/- Reading edition
Shows that if fibers of special sets have bounded countable cardinality, then a nonzero
low-degree algebraic polynomial vanishes on chosen theta coordinates of the whole set.
-/

import P.AdditionalResults.O.OptimalSubvarietyCountingBounds

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.S
open Siegel2.F GrowthBounds GrowthBounds.FinitelyGeneratedOfDegree2 GrowthBounds.hasModularRealizations GrowthBounds.negStep MvPolynomial IntermediateField
open Siegel2 (NonzeroScalarProportional)

theorem exists_low_degree_vanishing_poly (f : IsTrivialOn) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {SpecialSet2 : Set A → Prop}
    {sp : A → Set A} {KernelTestBounds : Set A → ℕ → Prop} {ζ : ℂ} (hM : ImportedModel X θ 𝒯) (hS : Spec X θ SpecialSet2 sp KernelTestBounds ζ) (hζ : ζ ∈ AlgNumbers)
    {S : Set A} (h : SpecialSet2 S) {w n : ℕ} (hw : dim X (coordForm θ) S = w)
    (hn : ∀ (c₀ : κ) (j : Fin w → κ) (s : Fin w → ℂ),
      (embed2 θ c₀ '' {τ ∈ S | θ τ c₀ ≠ 0 ∧ embed2 θ c₀ τ ∘ j = s}).Countable → ∀ Q : Finset A,
      (∀ p ∈ Q, p ∈ S ∧ θ p c₀ ≠ 0 ∧ embed2 θ c₀ p ∘ j = s) → (∀ p ∈ Q, ∀ q ∈ Q, NonzeroScalarProportional (θ p) (θ q) → p = q) → Q.card ≤ n)
    (c : Fin (w + 2) → κ) : ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ CoordDual AlgNumbers ((w + 1) * n + 1) P ∧
      ∀ τ ∈ S, eval (θ τ ∘ c) P = 0 := by
  classical
  have hac : IsAlgClosed AlgNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hK : Countable AlgNumbers := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hN := f.hNSucc A X (coordForm θ) (f.hFieldInput A κ X θ 𝒯 hM).1
  obtain ⟨hSMem, hDefect⟩ := hS.sub S h
  have cl := ((f.hBinaryInput A κ X θ).1 S hSMem.1).2.1 _ hDefect
  have sub : S ⊆ X := by obtain ⟨T, -, e⟩ := cl; rw [e]; exact Set.sep_subset _ _
  have hClosedS : ∀ τ ∈ S, pointClosureOver X θ AlgNumbers τ ⊆ S := fun τ hτ y hy => by
    obtain ⟨T, hT, e⟩ := cl
    rw [e] at hτ ⊢
    exact ⟨hy.1, fun u hu => hy.2 u (hT hu) (hτ.2 u hu)⟩
  have p2 := fun τ hτ => ((f.binaryTag A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 AlgNumbers hac τ (sub hτ)).2
  obtain ⟨p, hp, hl⟩ := (f.binaryTag A κ X θ 𝒯 hM).1 S AlgNumbers hSMem (Set.countable_coe_iff.1 hK)
  have alg : ∀ c₀ (j : Fin w → κ) s, AlgebraicIndependent AlgNumbers s → ∀ τ ∈ S, θ τ c₀ ≠ 0 → embed2 θ c₀ τ ∘ j = s → ∀ a,
      embed2 θ c₀ τ a ∈ algebraicClosure (adjoinPointAndCoordinates AlgNumbers 1 s) ℂ := fun c₀ j s hs τ hτ hc e a => by
    refine mem_algebraic_closure_of_dependent_cons (K := AlgNumbers) s
      (fun k hk => isAlgebraic_algebraMap (⟨k, le_adjoined_field s hk⟩ : adjoinPointAndCoordinates AlgNumbers 1 s)) (coord_mem_adjoined_field _) hs _ fun hi => ?_
    have h1 := ((p2 τ hτ c₀ hc).2 _).2 ⟨Fin.cons a j, by rw [Fin.comp_cons, e]; exact hi⟩
    have h2 := hN.2.2.2.1 _ _ (hClosedS τ hτ)
    omega
  have deg : ∀ c₀ (j : Fin w → κ), θ p c₀ ≠ 0 → AlgebraicIndependent AlgNumbers (embed2 θ c₀ p ∘ j) →
      BoundedAlgebraicDegree (adjoinPointAndCoordinates AlgNumbers 1 (embed2 θ c₀ p ∘ j)) n (θ p) := fun c₀ j hc hs => by
    have hE := countable_adjoined_field (K := AlgNumbers) (ζ := 1) (embed2 θ c₀ p ∘ j)
    obtain ⟨d, σ, s1, -, ⟨L, a1, a2, a3⟩, s2⟩ := (f.hFieldTower _ hE).2.2 κ (θ p) (hM.ne p (sub hp)) fun c₁ a => by
      rw [← PrimeFiltrationFamily.projective_ratio_eq hc]
      exact mem_algebraicClosure_iff.1 (div_mem (alg c₀ j _ hs p hp hc rfl a) (alg c₀ j _ hs p hp hc rfl c₁))
    have z := fun i => s1 i ζ (le_adjoined_field _ hζ)
    choose q hq _ using fun i => hS.is_galois_of_algebraic_alg_closed (σ i) (z i) p (sub hp)
    have inj : ∀ i i', NonzeroScalarProportional (θ (q i)) (θ (q i')) → i = i' := fun i i' e =>
      s2 i i' (orthogonal_of_common_representatives (hq i).2.2 (hq i').2.2 e)
    refine ⟨L, a1, a2.trans ?_, a3⟩
    have := hn c₀ j (embed2 θ c₀ p ∘ j) ((Set.countable_pi (s := fun _ : κ =>
        ((algebraicClosure (adjoinPointAndCoordinates AlgNumbers 1 (embed2 θ c₀ p ∘ j)) ℂ).toSubfield : Set ℂ))
        fun _ => Set.countable_coe_iff.1 (countable_algebraic_closure_subfield _)).mono (by
          rintro _ ⟨τ, b, rfl⟩ a
          exact alg c₀ j _ hs τ b.1 b.2.1 b.2.2 a)) (Finset.univ.image q)
      (Finset.forall_mem_image.2 fun i _ => by
        obtain ⟨a, a0, e⟩ := (hq i).2.2
        have e' : ∀ c, θ (q i) c = a * σ i (θ p c) := fun c => by simpa using congrFun e c
        refine ⟨(((((f.hDyadicTheta A κ X θ 𝒯 SpecialSet2 sp KernelTestBounds ζ hM hS).2.2 (σ i) (z i)).2 p (q i) (hq i)).2 _
          fun y hy => s1 i y (le_adjoined_field _ hy)).2 S cl).1.1 hp, ?_, funext fun k => ?_⟩
        · rw [e']; exact mul_ne_zero a0 ((map_ne_zero _).2 hc)
        · have := s1 i _ (coord_mem_adjoined_field (K := AlgNumbers) (ζ := 1) (embed2 θ c₀ p ∘ j) k)
          simp only [Function.comp, embed2, map_div₀] at this ⊢
          rw [e', e', mul_div_mul_left _ _ a0, this])
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ e => congrArg q (inj i i' e))
    rwa [Finset.card_image_of_injective _ fun i i' e => inj i i' ⟨1, one_ne_zero, by rw [e, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin] at this
  have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) AlgNumbers), P ≠ 0 ∧ k ≤ (w + 1) * n + 1 ∧
      P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap AlgNumbers ℂ) (rename c P)) = 0 := by
    by_cases hc : θ p (c 0) = 0
    · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
    obtain ⟨R, r1, r2, hRSpec⟩ := exists_nonzero_relation_of_bounded_degree (A := AlgNumbers) (n := 1 * n) (embed2 θ (c 0) p)
      (((p2 p hp _ hc).2 w).1 (hw.ge.trans (hN.2.2.2.1 _ _ hl))) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := deg _ j hc hj
        exact field_degree_bound_trans (adjoin_root_unity_degree_bound one_pos (one_pow 1) _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap AlgNumbers _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
      (c ∘ Fin.succ)
    obtain ⟨P, p1, hStep16, hCoeffBound35⟩ := exists_homogenization R r1
    refine ⟨_, P, p1, (r2.trans (by rw [one_mul])).trans (Nat.le_succ _), hStep16, ?_⟩
    rw [← PrimeFiltrationFamily.eval_projective_eq_zero_iff (hStep16.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← hRSpec, ← hCoeffBound35]
    congr 2
    funext i
    exact Fin.cases (div_self hc) (fun _ => rfl) i
  obtain ⟨k, P, p1, hStep16, hCoeffBound35, hPSpec⟩ := this
  refine ⟨map (algebraMap AlgNumbers ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap AlgNumbers ℂ).injective)).2 p1,
    ⟨⟨k, hStep16, hCoeffBound35.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
  rw [← eval_rename, ← map_rename]
  exact (hl hτ).2 _ ⟨k, _, hCoeffBound35.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact Subtype.prop _, rfl⟩ hPSpec

end ZilberPink3.S
