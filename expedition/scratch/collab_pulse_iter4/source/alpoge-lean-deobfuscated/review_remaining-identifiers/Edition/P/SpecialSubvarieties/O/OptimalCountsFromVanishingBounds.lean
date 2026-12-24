/- Reading edition
Derives iterated bounds on the number and coordinate relation degrees of optimal
subvarieties from bounded polynomials vanishing on subvarieties of smaller defect.
-/

import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.MixedShimura.C.CoordinateDependenceAndPolynomialCounts

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.OptimalSubvarietyBounds
open Siegel2 MvPolynomial Finset ZilberPink3 GrowthBounds GrowthBounds.U.IterationCountBound
open MixedShimura2.periodMatrix3 (readIdx)
variable {P κ : Type} [Fintype κ] {Y : Set P} {θ : P → κ → ℂ} {𝒯 : Finset (Finset κ)} {SpecialSet2 : Set P → Prop} {V : Set P}

def OptimalBoundsFromVanishing : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 SpecialSet2 b f, F.ImportedModel X θ 𝒯 → F.Subvariety2 X (F.coordForm θ) X → PureShimuraBounds2.ScaleAtLeast65536 b →
  Fintype.card κ ≤ b → CoordinateRelationDegreeBound θ (F.dim X (F.coordForm θ) X) b X → Monotone f → (∀ x, PureShimuraBounds2.A 1 x ≤ f x) → auxiliaryPolynomialExists2 X θ SpecialSet2 f →
    optimalBoundsOfDegree X θ SpecialSet2 fun δ => f^[3 * b + 9] (δ + b)
omit [Fintype κ] in
theorem optimal_count_bound_mono {ω ω' : ℕ} (h : OptimalCountBound2 Y θ SpecialSet2 ω V) (l : ω ≤ ω') : OptimalCountBound2 Y θ SpecialSet2 ω' V :=
  ⟨h.1, h.2.1.trans l, fun W o => A.CoordinateRelationDegreeBound.mono (h.2.2 W o) l⟩
theorem optimal_bound_of_exp_iterates (fx : IsTrivialOn) (hM : F.ImportedModel Y θ 𝒯) (hTwist2 : F.Subvariety2 Y (F.coordForm θ) Y) {b : ℕ} {f : ℕ → ℕ} (hb : ScaleAtLeast65536 b) (hn : Fintype.card κ ≤ b)
    (hd : CoordinateRelationDegreeBound θ (F.dim Y (F.coordForm θ) Y) b Y) (f1 : Monotone f) (hAtZero3 : ∀ x, x ≤ f x) (selectByKeyOrder : auxiliaryPolynomialExists2 Y θ SpecialSet2 f) :
    optimalBoundsOfDegree Y θ SpecialSet2 fun δ => (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) := by
  rintro δ V ⟨𝒢, g1, hV⟩
  beta_reduce
  have hE := A.effective_bound_of_degree fx hM hTwist2 (Nat.add_le_add_right hn 2) (A.CoordinateRelationDegreeBound.mono hd (Nat.le_add_right b 2))
  have hPowAddOneLeE : (b + 2) ^ A.levelStepCount (Fintype.card κ) + 1 ≤ E 1 b := le_E_one_of_Le hb (Le.add (Le.pow (Le.add (.pairSub le_rfl) .discriminant_estimates_le_bound)
    (Le.mul (Le.pow .discriminant_estimates_le_bound (Le.mul (Le.add (.pairSub hn) .discriminant_estimates_le_bound) (Le.add (.pairSub hn) .discriminant_estimates_le_bound))) (Le.pow (Le.add (.pairSub hn) .discriminant_estimates_le_bound) .discriminant_estimates_le_bound))) .discriminant_estimates_le_bound)
  generalize (b + 2) ^ A.levelStepCount (Fintype.card κ) = b₀ at hE hPowAddOneLeE
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn
  have hCompMonotone : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (E_mono 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (le_E 1 x).trans (hAtZero3 _)
  have hBLeE := le_E 1 b
  have u := discriminant_estimates_le_bound hb hn hCompMonotone f2 (hBLeE.trans (Nat.le_add_left _ δ))
  have exists_injective_family_of_distinct_fibers : 65536 ≤ b := hb
  have sY : ∀ W, F.Optimal2 Y (F.coordForm θ) SpecialSet2 V W → W ⊆ Y := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q cartanForm_map_one complement_mul_add theta_structure_properties using fun W (h : F.Optimal2 Y (F.coordForm θ) SpecialSet2 V W) => cone2 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, F.Optimal2 Y (F.coordForm θ) SpecialSet2 V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, EffectiveModularRelations.On2 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | F.Optimal2 Y (F.coordForm θ) SpecialSet2 V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 hMulLeftLe =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, hMulLeftLe W h l⟩⟩
  obtain ⟨t1, t2, hIterationSpec⟩ := EffectiveModularRelations.primeFamilyBound_of_decomposition (EffectiveModularRelations.boundedPrimeDecomposition_of_lifts EffectiveModularRelations.kernel_generators EffectiveModularRelations.effective_relation_via_algebraic_closure) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | F.Optimal2 Y (F.coordForm θ) SpecialSet2 V W}) (by omega) (by omega) hCompMonotone f2 (Set.forall_mem_image.2 cartanForm_map_one) fun d p hd hp hR => by
      by_cases ex : ∃ W, F.Optimal2 Y (F.coordForm θ) SpecialSet2 V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, hWProperty, hWBound⟩ := ex
      obtain ⟨τ, hτ⟩ := hWProperty.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := branchSpace fx hM hE (hPowAddOneLeE.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ hWProperty hτ) hWBound.le
        (theta_structure_properties _ hWProperty)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (complement_mul_add W h) (theta_structure_properties W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, k1_2, k2⟩, -⟩, ⟨σ, s1, s2⟩, hThetaSpec⟩ := selectByKeyOrder _ V' v1 (A.CoordinateRelationDegreeBound.mono (readIdx v3) (le_E 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k k2).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (k2.totalDegree_le.trans k1_2)) (by omega) fun W h l => (theta_structure_properties W h Θ k k2).2 ?_
        have c1 : W ⊆ V' := subset_of_ideal_le v1.1 h.1.1 fun Q k a b => (theta_structure_properties W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine hThetaSpec W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (le_of_bounds (complement_mul_add W h) (theta_structure_properties W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, k2⟩, -⟩ := g1 P a
        exact (v2 P k k2).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, k1_2, k2⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (k2.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (theta_structure_properties W h P k k2).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, F.Subvariety2 Y (F.coordForm θ) W → F.Subvariety2 Y (F.coordForm θ) W' → Has2 θ e r W → Has2 θ e r W' → W = W' := fun a b c d =>
    (subset_of_ideal_le b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (subset_of_ideal_le a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | F.Optimal2 Y (F.coordForm θ) SpecialSet2 V W} := fun W h W' h' z => eq h.1 h'.1 (theta_structure_properties W h) (z ▸ theta_structure_properties W' h')
  have hLeIterate : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (le_E 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u hLeIterate ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := branchSpace fx hM hE (hPowAddOneLeE.trans ((Nat.le_add_left _ _).trans hLeIterate)) e (cartanForm_map_one W h) (EffectiveModularRelations.R.hasBoundedThetaRelations_mono
    ((Nat.le_self_pow (by positivity) _).trans u) (hIterationSpec _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (theta_structure_properties W h)
  · exact absurd (a3 _ W (sY W h) (complement_mul_add W h) (theta_structure_properties W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (theta_structure_properties W h) v2
    exact readIdx v3

theorem derive_level_vanishing_bound (fx : IsTrivialOn) : OptimalBoundsFromVanishing := fun P κ _ Y θ 𝒯 SpecialSet2 b f hM hTwist2 hb hn hd f1 f2 selectByKeyOrder δ V c => by
  have hAtZero3 : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (f2 x)
  have exists_injective_family_of_distinct_fibers : 65536 ≤ b := hb
  have e : ∀ x, b ≤ x → E 1 x ≤ f x := fun x l => (explicit_le_ack_six (by omega) (by omega)).trans (f2 x)
  have it : ∀ k x, x ≤ f^[k] x := Function.id_le_iterate_of_id_le hAtZero3
  have u : ∀ k x y, x ≤ y → b ≤ y → (fun e => E 1 (f (E 1 e)))^[k] x ≤ f^[3 * k] y := fun k => by
    induction k with
    | zero => exact fun _ _ l _ => l
    | succ k ih =>
      intro x y l l'
      rw [Nat.mul_succ, Function.iterate_add_apply f, Function.iterate_succ_apply]
      exact ih _ _ ((E_mono 1 (f1 ((E_mono 1 l).trans (e y l')))).trans (e _ (l'.trans (it 2 y)))) (l'.trans (it 3 y))
  refine optimal_count_bound_mono (optimal_bound_of_exp_iterates fx hM hTwist2 hb hn hd f1 hAtZero3 selectByKeyOrder δ V c) ((u _ _ (f^[3] (δ + b)) ?_ (le_add_self.trans (it 3 _))).trans_eq
    (Function.iterate_add_apply f _ 3 _).symm)
  have l : b ≤ f (δ + b) := le_add_self.trans (hAtZero3 _)
  have h : Le 99 (f (δ + b)) (δ + E 1 b) := Le.add (.pairSub (le_self_add.trans (hAtZero3 _))) (.pairSub ((e b le_rfl).trans (f1 le_add_self)))
  exact (le_E_one_of_Le (le_trans exists_injective_family_of_distinct_fibers l) h).trans ((e _ l).trans (hAtZero3 _))
theorem exists_coordinate_relation_bound (fx : IsTrivialOn) (hM : F.ImportedModel Y θ 𝒯) (h : F.Subvariety2 Y (F.coordForm θ) V) : ∃ ω, CoordinateRelationDegreeBound θ (F.dim Y (F.coordForm θ) V) ω V := by
  classical
  suffices ∀ c : Fin (F.dim Y (F.coordForm θ) V + 2) → κ, ∃ k, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous k ∧ ∀ p ∈ V, eval (θ p ∘ c) Q = 0 by
    choose k Q a b c using this
    exact ⟨univ.sup k, fun i => ⟨Q i, a i, ⟨⟨k i, le_sup (mem_univ i), b i⟩, fun _ => trivial⟩, c i⟩⟩
  intro c
  by_cases z : ∃ p ∈ V, θ p (c 0) ≠ 0
  swap
  · exact ⟨1, X 0, X_ne_zero 0, isHomogeneous_X ℂ 0, fun p m => (eval_X _).trans (by_contra fun n => z ⟨p, m, n⟩)⟩
  obtain ⟨Q, i⟩ := not_forall.1 fun i : F.indepModIdeal (F.hSegment θ (c 0) V) (c ∘ Fin.succ) => Nat.not_succ_le_self _
    ((((fx.hAdjointPairs κ _ (((fx.hAnticommutators _ _ Y θ 𝒯 hM).2 (c 0)).1 V h z).1).1 _).2 ⟨_, i⟩).trans ((fx.hFieldInput _ _ Y θ 𝒯 hM).2 V _ h z).ge)
  obtain ⟨i, n⟩ := Classical.not_imp.1 i
  refine ⟨_, smooth_hypersurfaces_result 0 (rename Fin.succ Q), fun e => n (MvPolynomial.funext fun x => ?_), homogenize_isHomogeneous9 _ _, homogenize_vanishes_on (θ := fun p => θ p ∘ c)
    (mem_vanishingIdeal_iff.2 (Set.forall_mem_image.2 fun p m => ?_))⟩
  · have := (aeval_homogenize_eq_zero_iff (c₀ := 0) (rename Fin.succ Q) (y := Fin.cons 1 x) one_ne_zero).1 (by rw [e, map_zero])
    rw [aeval_rename] at this
    exact ((congrArg (eval · Q) (_root_.funext fun i => (div_one (x i)).symm)).trans this).trans (map_zero _).symm
  · have := mem_vanishingIdeal_iff.1 i _ ⟨p, m, rfl⟩
    rw [aeval_rename] at this ⊢
    exact this
theorem optimal_bound_of_finite (fx : IsTrivialOn) (hM : F.ImportedModel Y θ 𝒯) (h : {W | F.Optimal2 Y (F.coordForm θ) SpecialSet2 V W}.Finite) : ∃ ω, OptimalCountBound2 Y θ SpecialSet2 ω V := by
  choose! ω d using fun W (o : F.Optimal2 Y (F.coordForm θ) SpecialSet2 V W) => exists_coordinate_relation_bound fx hM o.1
  obtain ⟨b, l⟩ := (h.image ω).bddAbove
  exact ⟨_ + b, h, le_self_add, fun W o => A.CoordinateRelationDegreeBound.mono (d W o) ((l ⟨W, o, rfl⟩).trans le_add_self)⟩
theorem finite_optimal_of_closed (fx : IsTrivialOn) (hM : F.ImportedModel Y θ 𝒯) (z : F.OptFinite2 Y (F.coordForm θ) SpecialSet2) (h : F.Closed2 Y (F.coordForm θ) V) :
    {W | F.Optimal2 Y (F.coordForm θ) SpecialSet2 V W}.Finite := by
  obtain ⟨-, hFamilyProperty, hFamilyBound, -⟩ := fx.hNSucc _ _ _ (fx.hFieldInput _ _ Y θ 𝒯 hM).1
  obtain ⟨f, e⟩ := hFamilyProperty V h
  refine (f.biUnion fun Z m => z Z m.1.1).subset fun W o => ?_
  obtain ⟨Z, m, s⟩ := (hFamilyBound _ f fun Z m => m.1.1.1).2 W o.1 (o.2.1.trans e.le)
  exact Set.mem_biUnion m ⟨o.1, s, fun W' a b c => o.2.2 W' a b (c.trans m.1.2)⟩
end ShimuraComponentBounds.OptimalSubvarietyBounds
