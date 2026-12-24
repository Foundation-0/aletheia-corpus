/- Reading edition
Defines mass-normalized levels and box sums of level values on coordinate forms, proving
these sums depend only on the spanned submodule, via unit row operations over the local
ring ZMod pʲ⁺¹.
-/

module

public import P.PrimeCoordinates.S.SignedCoordinateSumPolarConePart2

import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
import P.PrimeCoordinates.I.IndependentFlatConeBoxSums

@[expose] public section

open Filter

open scoped NNReal BigOperators Matrix

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.ShearSymmetry

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : LinearGroup p j} {d : ℕ}
    {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem sum_term_eq_triple_form {q : ℕ} (a : ℕ →₀ ZMod q) (ω : SampleDomain) :
    tripleForm q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => coord2 q (ι l) ω) a := rfl

theorem linearIndependent_group_columns {R : Type} [CommRing R] (g : finitaryLinearGroup R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have hb : LinearIndependent R fun l : ℕ => (Finsupp.single l 1 : ℕ →₀ R) := by
    simpa using (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)).linearIndependent
  exact (hb.comp Subtype.val Subtype.val_injective).map' (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)).toLinearMap
    (LinearEquiv.ker _)

theorem exists_matrix_coordinate_vectors {R : Type} [CommRing R] [Nontrivial R] {g g' : finitaryLinearGroup R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s')
          (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  let G : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g
  let G' : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g'
  let v : s → ℕ →₀ R := fun β => G (Finsupp.single β 1)
  let v' : s' → ℕ →₀ R := fun α => G' (Finsupp.single α 1)
  have hWitness : LinearIndependent R v := linearIndependent_group_columns g s
  have hv' : LinearIndependent R v' := linearIndependent_group_columns g' s'
  have hr : Set.range v = (fun l : ℕ => G (Finsupp.single l 1)) '' ↑s := by ext y; simp [v]
  have hr' : Set.range v' = (fun l : ℕ => G' (Finsupp.single l 1)) '' ↑s' := by ext y; simp [v']
  have heq : Submodule.span R (Set.range v') = Submodule.span R (Set.range v) := by
    rw [hr, hr', e]
  let b := Module.Basis.span hWitness
  let b'' := (Module.Basis.span hv').map (LinearEquiv.ofEq _ _ heq)
  let i : s ≃ s' := b.indexEquiv b''
  let b' := b''.reindex i.symm
  have hb' : ∀ α, ((b' α : _) : ℕ →₀ R) = v' (i α) := by
    intro α; simp [b', b'', Module.Basis.span_apply]
  refine ⟨i, (b.toMatrix b').transpose, ?_, fun α => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    have := b.invertibleToMatrix b'
    exact isUnit_of_invertible _
  · have key := congrArg Subtype.val (b.sum_repr (b' α))
    rw [hb'] at key
    change v' (i α) = _; rw [← key]
    simp [Module.Basis.toMatrix_apply, Matrix.transpose_apply, b, Module.Basis.span_apply, v]
    rfl

theorem span_columns_eq_of_supported (hg : finitaryLinearGroup.Support2 g d) : Submodule.span (ZMod (p ^ (j + 1))) (survives g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (survives (1 : LinearGroup p j) '' Finset.range d) := by
  have himage : ∀ g' : LinearGroup p j, survives g' '' ↑(Finset.range d) =
      (g' : LevelVector p j ≃ₗ[ZMod (p ^ (j + 1))] LevelVector p j).toLinearMap ''
        ((fun l => (Finsupp.single l 1 : LevelVector p j)) '' ↑(Finset.range d)) := by
    intro g'; rw [Set.image_image]; rfl
  rw [himage, himage, Submodule.span_image, Submodule.span_image, ←
      Finsupp.supported_eq_span_single]
  set S := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (↑(Finset.range d) : Set ℕ)
  set G := (g : LevelVector p j ≃ₗ[ZMod (p ^ (j + 1))] LevelVector p j).toLinearMap
  have le : S.map G ≤ S := by
    refine Submodule.map_le_iff_le_comap.2
        ((Finsupp.supported_eq_span_single (α := ℕ) (ZMod (p ^ (j + 1)))
        (↑(Finset.range d) : Set ℕ)).trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨l, hl, rfl⟩
    exact (Finsupp.mem_supported (ZMod (p ^ (j + 1))) _).2 (hg.2 l (Finset.mem_range.1 hl))
  have : Finite S := Finite.of_injective (fun v : S => fun i : Finset.range d => (v : LevelVector p j) i)
      fun v w e => by
    ext i
    by_cases hi : i ∈ Finset.range d
    · exact congrFun e ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.1 fun h => hi (v.2 h), Finsupp.notMem_support_iff.1 fun
        h => hi (w.2 h)]
  let f : S →ₗ[ZMod (p ^ (j + 1))] S := G.restrict fun v hWitness => le ⟨v, hWitness, rfl⟩
  have hf : Function.Surjective f := Finite.injective_iff_surjective.1 fun v w e =>
    Subtype.ext ((g : LevelVector p j ≃ₗ[ZMod (p ^ (j + 1))] LevelVector p j).injective (congrArg Subtype.val e))
  have one : S.map ((1 : LinearGroup p j) : LevelVector p j ≃ₗ[ZMod (p ^ (j + 1))] LevelVector p j).toLinearMap = S := by
    convert Submodule.map_id S using 2
    exact LinearMap.ext fun _ => rfl
  rw [one]
  refine le_antisymm le fun v hWitness => ?_
  obtain ⟨w, hw⟩ := hf ⟨v, hWitness⟩
  exact ⟨w, w.2, congrArg Subtype.val hw⟩

omit [Fact p.Prime] in
theorem determinedBy_coord_forms_of_mem_span {a : LevelVector p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (survives g '' s)) :
    determinedBy (tripleForm _ ι a) fun ω (l : s) => coordForm ι g l ω := by
  intro ω ω' e
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨l, hl, rfl⟩ := h
    exact congrFun e ⟨l, hl⟩
  | zero => simp [sum_term_eq_triple_form]
  | add a b _ _ ha hb => simp only [sum_term_eq_triple_form, map_add] at ha hb ⊢; rw [ha, hb]
  | smul c a _ ha => simp only [sum_term_eq_triple_form, map_smul] at ha ⊢; rw [ha]

theorem nondegenerate_unit_matrix_transform {R : Type} [CommRing R] [Fintype R] {E : σ → SampleDomain → R} (hE : Uniform2 fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : Uniform2 fun ω α => ratio_scalar_descends (M α) E ω := by
  have := hM.invertible
  have hMatrixEquivEq : (fun ω α => ratio_scalar_descends (M α) E ω) = fun ω => (Matrix.toLinearEquiv' M this).toEquiv fun
      β => E β ω := by
    funext ω α
    change _ = (M *ᵥ fun β => E β ω) α
    simp [ratio_scalar_descends, Matrix.mulVec, dotProduct]
  rw [hMatrixEquivEq]
  exact AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hE _

theorem nondegenerate_fin_two_iff_pair {R : Type} [AddCommGroup R] [Fintype R] {E : σ → SampleDomain → R}
    (hE : Uniform2 fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : Uniform2 (pair2 (E a) (E b)) :=
  hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ => R) a).prod
      (Pi.evalAddMonoidHom (fun _ => R) b))
    fun v => ⟨Function.update (fun _ => v.2) a v.1, by simp [hab.symm]⟩)

structure MassNormalizedLevel (x : LevelFunction W (j + 1)) (m : ℝ) : Prop where
  symmetric2 : EquivariantPolarFamily x
  flat : Le x x
  le_partition : Le x (partitionValue W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, Uniform2 E → x (fun ω => β * E ω) = x E
  mass : ∀ E, Uniform2 E → pairing2 (partitionValue W E) (x E) = m

def V (ι : ℕ ↪ ℕ) (x : LevelFunction W (j + 1)) (g : LinearGroup p j)
    (s : Finset ℕ) : W.M.F := coneSum s fun l => x (coordForm ι g l)

variable {x y : LevelFunction W (j + 1)} {m : ℝ}

theorem rho_smul_columnBox (hx : Eqv x) (g' : LinearGroup p j) : rho2 _ ι g' • V ι x g s = V ι x (g' * g) s := by
  unfold ShearSymmetry.V
  rw [AuxiliaryTheory.PrimeCoordinates.smul_finset_box_sum]
  refine finsetBoxSum_congr fun l _ => ?_
  rw [hx _ _ (AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.nondegenerate_coord_form ι g l), AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.rename_coord_form_mul]

theorem supportedOn_columnBox (hx : Eqv x) (hg : finitaryLinearGroup.Support2 g d) : SupportedOn (initialCoordSet (p ^ (j + 1)) ι d)
    (V ι x g (Finset.range d)) := by
  intro σ I hσ hdisj
  unfold ShearSymmetry.V
  rw [AuxiliaryTheory.PrimeCoordinates.smul_finset_box_sum]
  refine finsetBoxSum_congr fun l hl => ?_
  rw [hx _ _ (AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.nondegenerate_coord_form ι g l)]
  congr 1
  exact AuxiliaryTheory.PrimeCoordinates.Renaming.rename_eq_of_disjoint hσ hdisj.symm
    (AuxiliaryTheory.PrimeCoordinates.linear_form_dependsOn_initial ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]

theorem growth_up_massNormalized {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G) :
    MassNormalizedLevel (G.up (j + 1)) (j * dyadicScale η) :=
  let ⟨symmetric2, flat, symmetricData, unit, mass, _⟩ := AuxiliaryTheory.PrimeCoordinates.Good.up_properties h hG (Nat.le_succ j)
  ⟨symmetric2, flat, symmetricData, unit, mass⟩

theorem exists_flat_coordinate_representation (hx : EquivariantPolarFamily x) {E : σ → SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InFixedPolar y :=
  exists_flatSubcone_of_indep (nondegenerate_family_iff.1 hE).2 (x := fun α => x (E α)) fun α =>
    ⟨hx.outputNode _ ((nondegenerate_family_iff.1 hE).1 α), Eqv.perm_apply_eq_of_fixes_torsion hx.eqv ((nondegenerate_family_iff.1 hE).1 α)⟩

private theorem nondegenerate_update_of_injective_slice {Γ : Type} [Fintype Γ] {E : σ → SampleDomain → Γ}
    (hE : Uniform2 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    Uniform2 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (uniform_fibers_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)))
      using 3 with ω α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem tripleForm_linear_combination {q : ℕ} (ι : ℕ ↪ ℕ) {τ : Type} [Fintype τ] (c : τ → ZMod q)
    (a : τ → ℕ →₀ ZMod q) :
    tripleForm q ι (∑ β, c β • a β) = ratio_scalar_descends c fun β => tripleForm q ι (a β) := by
  funext ω
  simp only [sum_term_eq_triple_form, map_sum, map_smul, ratio_scalar_descends, smul_eq_mul]

private theorem ratio_scalar_updateRow {R : Type} [CommRing R] (M : Matrix σ σ R) (E : σ → SampleDomain → R)
    (a : σ) (r : σ → R) :
    (fun α => ratio_scalar_descends (M.updateRow a r α) E) = Function.update (fun α => ratio_scalar_descends (M α) E) a (ratio_scalar_descends r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem isLocalRing_zmod_prime_pow2 (p j : ℕ) [hp : Fact p.Prime] : IsLocalRing
    (ZMod (p ^ (j + 1))) := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) hp.out.one_lt⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : IsUnit a
  · exact Or.inl ha
  refine Or.inr (IsNilpotent.isUnit_one_sub ⟨j + 1, ?_⟩)
  have hNotCoprime : ¬ (a.val).Coprime (p ^ (j + 1)) := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ : p ∣ a.val := by
    by_contra hdvd
    exact hNotCoprime (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdvd).symm)
  rw [← ZMod.natCast_zmod_val a, hm, Nat.cast_mul, mul_pow, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul]

private theorem box_add_unit_smul_eq {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}
    {j : ℕ} {x : LevelFunction W (j + 1)} {m : ℝ} (hx : ShearSymmetry.MassNormalizedLevel x m) {A B : SampleDomain → ZMod (p ^ (j + 1))}
    (hAB : Uniform2 (pair2 A B)) (u : (ZMod (p ^ (j + 1)))ˣ) :
    MetricCone.box (x fun ω => A ω + u * B ω) (x B) = MetricCone.box (x A) (x B) := by
  have hB : Uniform2 B := (AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff.1 hAB).2.1
  have hScaledPairNondeg : Uniform2 (pair2 A fun ω => (u : ZMod (p ^ (j + 1))) * B ω) :=
    hAB.comp (uniform_fibers_equiv ((Equiv.refl _).prodCongr (Units.mulLeft u)))
  have key := hx.flat A (fun ω => (u : ZMod (p ^ (j + 1))) * B ω) hScaledPairNondeg
  rwa [hx.unit u B hB] at key

private theorem box_add_smul_eq {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}
    {j : ℕ} {x : LevelFunction W (j + 1)} {m : ℝ} (hx : ShearSymmetry.MassNormalizedLevel x m) {A B : SampleDomain → ZMod (p ^ (j + 1))}
    (hAB : Uniform2 (pair2 A B)) (c : ZMod (p ^ (j + 1))) :
    MetricCone.box (x fun ω => A ω + c * B ω) (x B) = MetricCone.box (x A) (x B) := by
  have := isLocalRing_zmod_prime_pow2 p j
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with ⟨u, rfl⟩ | ⟨u, hu⟩
  · exact box_add_unit_smul_eq hx hAB u
  · have hAB' : Uniform2 (pair2 (fun ω => A ω + B ω) B) := AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.nondegenerate_update_unimodular hAB
    have hc : (fun ω => A ω + c * B ω) = fun ω => (A ω + B ω) + ↑(-u) * B ω := by
      funext ω
      rw [Units.val_neg, hu]
      ring
    have hBase4 : (fun ω => A ω + B ω) = fun ω => A ω + ↑(1 : (ZMod (p ^ (j + 1)))ˣ) * B ω := by
      funext ω
      simp
    rw [hc, box_add_unit_smul_eq hx hAB' (-u), hBase4, box_add_unit_smul_eq hx hAB 1]

theorem finset_box_sum_linear_combination (hx : MassNormalizedLevel x m) {E : σ → SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (coneSum Finset.univ fun α => x (ratio_scalar_descends (M α) E)) = coneSum Finset.univ fun α => x (E α) := by
  have hNondegDistinct : ∀ F : σ → SampleDomain → ZMod (p ^ (j + 1)), (Uniform2 fun ω α => F α ω) → ∀ a b : σ, a ≠ b →
      (coneSum Finset.univ fun α => x (F α)) =
        (x (F a) ⊞₂ x (F b)) ⊞₂ coneSum ((Finset.univ.erase a).erase b) fun α => x (F α) :=
    fun F hF a b hab => let ⟨K, hK, hmem, _⟩ := exists_flat_coordinate_representation hx.symmetric2 hF
      MixedLift.HasCommonFlatCone.eq_box_pair_erase ⟨K, hK, fun i _ => hmem i⟩ (Finset.mem_univ a)
          (Finset.mem_univ b) hab
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun N =>
    (Uniform2 fun ω α => ratio_scalar_descends (N α) E ω) ∧
      (coneSum Finset.univ fun α => x (ratio_scalar_descends (N α) E)) = coneSum Finset.univ fun α => x (E α)
  have hPUnitStep : (∀ N (l : σ) (β : (ZMod (p ^ (j + 1)))ˣ), P N → P
      (N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l))) ∧
      ∀ N (l l' : σ) (c : ZMod (p ^ (j + 1))), l ≠ l' → P N → P
          (N.updateRow l (N l + c • N l')) := by
    refine ⟨fun N l β hN => ?_, fun N l l' c hll hN => ?_⟩
    · have hRowEq2 : ∀ α, ratio_scalar_descends ((N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l)) α) E =
          Function.update (fun α => ratio_scalar_descends (N α) E) l (fun ω => β * ratio_scalar_descends (N l) E ω) α := by
        intro α; rw [congrFun (ratio_scalar_updateRow N E l _) α]; congr 1
        funext ω; simp [ratio_scalar_descends, Finset.mul_sum, mul_assoc]
      simp only [P, hRowEq2]
      refine ⟨nondegenerate_update_of_injective_slice hN.1 l (fun v => β * v l)
        fun v w hvw he => by simpa using he, ?_⟩
      refine Eq.trans (finsetBoxSum_congr fun α _ => ?_) hN.2
      rcases eq_or_ne α l with rfl | hα
      · simp only [Function.update_self]; exact hx.unit β _ ((nondegenerate_family_iff.1 hN.1).1 α)
      · simp only [Function.update_of_ne hα]
    · set F := fun α => ratio_scalar_descends (N α) E
      have hRowEq2 : ∀ α, ratio_scalar_descends ((N.updateRow l (N l + c • N l')) α) E =
          Function.update F l (fun ω => F l ω + c * F l' ω) α := by
        intro α; rw [congrFun (ratio_scalar_updateRow N E l _) α]; congr 1
        funext ω; simp [F, ratio_scalar_descends, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hU : Uniform2 fun ω α => Function.update F l (fun ω => F l ω + c * F l' ω) α ω :=
        nondegenerate_update_of_injective_slice hN.1 l (fun v => v l + c * v l')
          fun v w hvw he => by
            rw [hvw l' hll.symm] at he
            exact add_right_cancel he
      simp only [P, hRowEq2]
      refine ⟨hU, Eq.trans ?_ hN.2⟩
      rw [hNondegDistinct _ hU l l' hll,
        hNondegDistinct _ hN.1 l l' hll,
        Function.update_self, Function.update_of_ne hll.symm,
        box_add_smul_eq hx (nondegenerate_fin_two_iff_pair hN.1 hll) c]
      congr 1
      refine finsetBoxSum_congr fun α hα => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]
  have hBase4 : ∀ α, ratio_scalar_descends ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α =>
    funext fun ω => by simp [ratio_scalar_descends, Matrix.one_apply]
  have hP1 : P 1 := ⟨by simpa only [hBase4] using hE, by simp only [hBase4]⟩
  exact (matrix_induction_of_block_zero_mod_p (n := j) ∅ P hP1 hPUnitStep.1
      (fun N l l' h _ hN => by simpa using hPUnitStep.2 N l l' 1 h hN)
    (fun N l l' h hN => hPUnitStep.2 N l l' _ h hN) M hM (by simp)).2

theorem exists_flat_cone_coord_values (hx : EquivariantPolarFamily x) (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ l ∈ s, x (coordForm ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InFixedPolar y := by
  have hU := AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.nondegenerate_coord_forms_finset ι g s
  obtain ⟨K, hK, hmem, hN⟩ := AuxiliaryTheory.PrimeCoordinates.exists_flatSubcone_of_indep (AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff.1 hU).2
    (x := fun l : s => x (ShearSymmetry.coordForm ι g l)) fun l =>
      ⟨hx.outputNode _ (AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.nondegenerate_coord_form ι g l),
        AuxiliaryTheory.PrimeCoordinates.Eqv.perm_apply_eq_of_fixes_torsion hx.eqv (AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.nondegenerate_coord_form ι g l)⟩
  exact ⟨K, hK, fun l hl => hmem ⟨l, hl⟩, hN⟩

theorem columnBox_eq_of_span_eq (hx : MassNormalizedLevel x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (survives g '' s) = Submodule.span (ZMod (p ^ (j + 1)))
        (survives g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) (Fact.out : p.Prime).one_lt⟩
  obtain ⟨i, M, hM, hRowEq2⟩ := exists_matrix_coordinate_vectors e
  have coe : ∀ (K : Set W.M.F), FlatSubcone K → ∀ (g : LinearGroup p j) (t : Finset ℕ),
      (∀ l ∈ t, x (coordForm ι g l) ∈ K) →
      (coneSum t fun l => x (coordForm ι g l)) = coneSum Finset.univ fun l : t => x (coordForm ι g l) := by
    intro K hK g t hm
    have ht : (Finset.univ : Finset t).map (Function.Embedding.subtype _) = t :=
        Finset.attach_map_val
    conv_lhs => rw [← ht]
    exact hK.cone_sum_map _ fun l _ => hm l l.2
  obtain ⟨K, hK, hmem, -⟩ := exists_flat_cone_coord_values hx.symmetric2 ι g s
  obtain ⟨K', hK', hMem, -⟩ := exists_flat_cone_coord_values hx.symmetric2 ι g' s'
  unfold V
  rw [coe K hK g s hmem, coe K' hK' g' s' hMem]
  have hMapUniv : (Finset.univ : Finset s).map i.toEmbedding = Finset.univ := Finset.map_univ_equiv i
  rw [← hMapUniv, hK'.cone_sum_map i.toEmbedding (u := fun l : s' => x (coordForm ι g' l)) fun l _ =>
      hMem _ (i l).2]
  have hE : ∀ α : s, coordForm ι g' ↑(i α) = ratio_scalar_descends (M α) fun β : s => coordForm ι g ↑β := by
    intro α
    show tripleForm _ ι ((g' : LevelVector p j ≃ₗ[ZMod (p ^ (j + 1))] LevelVector p j) (Finsupp.single (↑(i α)) 1)) = _
    rw [hRowEq2 α, tripleForm_linear_combination]
  simp only [Equiv.coe_toEmbedding, hE]
  exact (finset_box_sum_linear_combination hx (nondegenerate_coord_forms_finset ι g s) hM).symm

theorem columnBox_one_eq (hx : MassNormalizedLevel x m) (hg : finitaryLinearGroup.Support2 g d) : V ι x 1 (Finset.range d) = V ι x g
    (Finset.range d) := by
  exact AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.columnBox_eq_of_span_eq hx (AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.span_columns_eq_of_supported hg).symm

theorem columnBox_inFixedPolar (hx : EquivariantPolarFamily x) : InFixedPolar (V ι x g s) :=
  let ⟨_, hK, hmem, hN⟩ := AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.exists_flat_cone_coord_values hx ι g s
  hN _ (AuxiliaryTheory.PrimeCoordinates.IsBoxCone.coneSum ⟨hK.zero, hK.smul, hK.box⟩ hmem)

theorem columnBox_mem_polar (hx : Eqv x) : V ι x g s ∈ IsFiberStable W ι g := by
  exact IsBoxCone.coneSum fixedPolar_isCone fun l _ => mem_polar_of_fixedByStabilizer (Eqv.perm_apply_eq_of_fixes_torsion hx (nondegenerate_coord_form ι g l))

theorem gram_columnBox_of_fixed (hx : EquivariantPolarFamily x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : Invariant2 (coordForm ι g i) u) :
    pairing2 (V ι x g s) u = pairing2 (x (coordForm ι g i)) u := by
  classical
  obtain ⟨K, hK, hmem, hN⟩ := exists_flat_cone_coord_values hx ι g s
  set f : ℕ → W.M.F := fun l => x (coordForm ι g l)
  set Z := fun ω (l : s.erase i) => coordForm ι g l ω
  have hfix : ∀ l, Invariant2 (coordForm ι g l) (f l) := fun l => Eqv.perm_apply_eq_of_fixes_torsion hx.eqv (nondegenerate_coord_form ι g l)
  have hSingleton : determinedBy (coordForm ι g i) fun ω (l : ({i} : Finset ℕ)) => coordForm ι g l ω :=
    fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have hEraseBoxSum : InFixedPolar (coneSum (s.erase i) f) :=
    hN _ (IsBoxCone.coneSum ⟨hK.zero, hK.smul, hK.box⟩ fun l hl => hmem l (Finset.mem_of_mem_erase hl))
  have key := (indep_product_formulas (Z := Z) (indep_coord_forms_of_disjoint ι g
      (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s)))
    hEraseBoxSum (fun _ _ => (gram_zero_left4 _).le) (by rwa [MetricCone.box_zero])
    (IsBoxCone.coneSum (stabilizer_fixed_closed_subcone Z).1 fun l hl => Invariant2.mono (hfix l) fun _ _ e => congrFun e ⟨l, hl⟩)
    (stabilizer_fixed_closed_subcone Z).1.zero (Invariant2.mono (hfix i) hSingleton) (Invariant2.mono hu hSingleton)).2.1
  have hV : V ι x g s = f i ⊞₂ coneSum (s.erase i) f := by
    change coneSum s f = _
    conv_lhs => rw [← Finset.insert_erase hi]
    exact finset_box_sum_insert_of_flat hK (Finset.notMem_erase i s) fun l hl => hmem l (Finset.insert_erase hi ▸ hl)
  rw [hV, MetricCone.box_comm]
  simpa [MetricCone.zero_box, MetricCone.inner_zero_right2] using key

theorem gram_columnBox_signedSum (hx : MassNormalizedLevel x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    pairing2 (V ι x g s) (weightedBoxSum W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.represents_signedCoordinateSum ι g β).inner_eq_integral_mul _ (columnBox_mem_polar hx.symmetric2.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  have hu := AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.nondegenerate_coord_form ι g l
  rw [AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion.Is.top (AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.coord_expansion_is_form ι g l),
    AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.gram_columnBox_of_fixed hx.symmetric2 (hβ hl) (AuxiliaryTheory.PrimeCoordinates.partitionElement_fixedByStabilizer hu.1),
        MetricCone.inner_comm, hx.mass _ hu]

theorem signedCoordinateSum_eq_columnBox_partition : weightedBoxSum W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (partitionValue W) g s := by
  have hs : (∑ l ∈ s, Finsupp.single l (1 : ℝ)).support = s := by
    ext l; by_cases hl : l ∈ s <;> simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  unfold weightedBoxSum V; rw [hs]
  refine finsetBoxSum_congr fun l hl => ?_
  have h1 : (∑ l' ∈ s, Finsupp.single l' (1 : ℝ)) l = 1 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  have h2 := signedCoordinateSum_single_nonneg (W := W) (ι := ι) (g := g) l 1
  rw [NNReal.coe_one, one_smul, signedCoordinateSum_single] at h2
  rw [h1, h2]

theorem box_add_finset_box_sum (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) {A B : ℕ → SampleDomain → ZMod (p ^ (j + 1))}
    (h : Uniform2 (pair2 (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (coneSum s fun l => x (A l)) ⊞₂ (coneSum s fun l => y (B l)) = coneSum s fun l => x (A l)
        ⊞₂ y (B l) := by
  let Z : s ⊕ s → SampleDomain → ZMod (p ^ (j + 1)) := Sum.elim (fun l => A l) fun l => B l
  have hZNondeg : Uniform2 fun ω i => Z i ω := by
    have := h.comp (uniform_fibers_equiv (Equiv.sumArrowEquivProdArrow s s (ZMod (p ^ (j + 1)))).symm)
    convert this using 1; funext ω i; cases i <;> rfl
  obtain ⟨hNondegPart, hIndep⟩ := nondegenerate_family_iff.1 hZNondeg
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hIndep (x := Sum.elim (fun l : s => x (A l)) fun l : s => y
      (B l)) fun i => by
    cases i with
    | inl l => exact ⟨hx.outputNode _ (hNondegPart (.inl l)), Eqv.perm_apply_eq_of_fixes_torsion hx.eqv (hNondegPart (.inl l))⟩
    | inr l => exact ⟨hy.outputNode _ (hNondegPart (.inr l)), Eqv.perm_apply_eq_of_fixes_torsion hy.eqv (hNondegPart (.inr l))⟩
  exact (hK.finsetBoxSum_box (fun l hl => hmem (.inl ⟨l, hl⟩)) fun l hl => hmem (.inr ⟨l, hl⟩)).symm

theorem shear_smul_columnBox_box (hx : MassNormalizedLevel x m) {τ : RenamingGroup} (hτ : IsPairShear (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V evenEmbedding x 1 (Finset.range d) ⊞₂ partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) =
      V oddEmbedding x 1 (Finset.range d) ⊞₂ partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have one : finitaryLinearGroup.Support2 (1 : LinearGroup p j) d := ⟨fun _ _ => rfl, fun l hl i hi => by
    have := Finsupp.support_single_subset hi
    simp_all⟩
  have hAtOne : ∀ (ι : ℕ ↪ ℕ) l, coordForm ι (1 : LinearGroup p j) l = coord2 (p ^ (j + 1)) (ι l) := fun ι l =>
      linear_form_single_one ι l
  have hF : partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) = V evenEmbedding (partitionValue W : LevelFunction W (j + 1)) (1 : LinearGroup p j)
      (Finset.range d) := by
    rw [← signedCoordinateSum_eq_columnBox_partition, (signedCoordinateSum_range_of_supported one).1]
  have hRangeImage := nondegenerate_pair_swap (nondegenerate_even_odd_coords (twice_last_radius_le_twice_total p j) (Finset.range d))
  have hAux := nondegenerate_update_unimodular hRangeImage
  rw [hF]
  unfold V
  rw [smul_finset_box_sum, finsetBoxSum_congr fun l hl => by
    rw [hx.symmetric2.eqv τ _ (nondegenerate_coord_form evenEmbedding 1 l), hAtOne, (hτ.2 l hl).1,
      show (fun ω => coord2 (p ^ (j + 1)) (evenEmbedding l) ω + coord2 (p ^ (j + 1)) (oddEmbedding l) ω) =
        fun ω => coord2 (p ^ (j + 1)) (oddEmbedding l) ω + coord2 (p ^ (j + 1)) (evenEmbedding l) ω from funext fun ω =>
            add_comm _ _]]
  simp only [hAtOne]
  rw [box_add_finset_box_sum hx.symmetric2 partition_equivariant_polar (A := fun l ω => coord2 (p ^ (j + 1)) (oddEmbedding l) ω + coord2
      (p ^ (j + 1)) (evenEmbedding l) ω)
      (B := fun l => coord2 (p ^ (j + 1)) (evenEmbedding l)) hAux,
    box_add_finset_box_sum hx.symmetric2 partition_equivariant_polar (A := fun l => coord2 (p ^ (j + 1)) (oddEmbedding l))
        (B := fun l => coord2 (p ^ (j + 1)) (evenEmbedding l)) hRangeImage]
  refine finsetBoxSum_congr fun l hl => hx.le_partition _ _ ?_
  exact hRangeImage.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom _ ⟨l, hl⟩).prodMap
      (Pi.evalAddMonoidHom _ ⟨l, hl⟩))
    fun v => ⟨(fun _ => v.1, fun _ => v.2), rfl⟩)

end AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
