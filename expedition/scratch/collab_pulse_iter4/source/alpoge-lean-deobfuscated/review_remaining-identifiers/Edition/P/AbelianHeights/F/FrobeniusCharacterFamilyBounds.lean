/- Reading edition
Bounds the size of a family of characters with dual witnesses by a finite spanning set and
derives a uniform bound using a power of the characteristic.
-/

import P.AbelianHeights.F.FunctionFieldGaloisCharacters

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Semiabelian2

open Function

namespace uniform_character_bound_of_span

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
theorem ambient_field_char_p : CharP (algClosureRatFunc k) p :=
  charP_of_injective_algebraMap (algebraMap k (algClosureRatFunc k)).injective p

theorem algebraic_mem_integral_closure (u : algClosureRatFunc k) {x : algClosureRatFunc k} (hx : IsAlgebraic k x) :
    x ∈ integralClosureOver u :=
  hx.isIntegral.tower_top

theorem fixing_subgroup_fixes_algebraic {s : Set (algClosureRatFunc k)} (σ : fixingGroupOverT s) {x : algClosureRatFunc k}
    (hx : IsAlgebraic k x) : σ.1 x = x := by
  have h : σ.1 ∈ fixingSubgroup (algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k)
      (insert (rationalVariable k) s ∪ {x | IsAlgebraic k x}) := σ.2
  have := (mem_fixingSubgroup_iff _).mp h x (Or.inr hx)
  rwa [AlgEquiv.smul_def] at this

theorem card_le_of_unramified_characters (hIntegralConst3 : IntegralAtZeroAndInftyConstant) (hArtinSchreier : ArtinSchreierIntegralSolution) {s : Set (algClosureRatFunc k)}
    (v : Finset (algClosureRatFunc k))
    (hWitness : ∀ y ∈ integralClosureOver (rationalVariable k), ∀ y' ∈ integralClosureOver (rationalVariable k)⁻¹,
      (∀ σ ∈ fixingGroupOverT s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ integralClosureOver (rationalVariable k),
        ∃ a' ∈ integralClosureOver (rationalVariable k)⁻¹, (∀ σ ∈ fixingGroupOverT s, σ a = a) ∧
          (y - y') ^ p ^ i - a - a' ∈
            Submodule.span (algebraicClosure k (algClosureRatFunc k)) (v : Set (algClosureRatFunc k)))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (χ : ι → (fixingGroupOverT s →* Multiplicative (ZMod p)))
    (hχ : ∀ j, IsUnramifiedCharacter (χ j)) (τ : ι → fixingGroupOverT s)
    (hτ : ∀ i j, (χ j (τ i)).toAdd = if i = j then 1 else 0) :
    Fintype.card ι ≤ v.card := by
  have := ambient_field_char_p (k := k) (p := p)
  choose y hy hyAction using fun j => hArtinSchreier k p s (χ j) (rationalVariable k) (Or.inl rfl) (hχ j)
  choose y' hy' hWitnessSpec6 using fun j => hArtinSchreier k p s (χ j) (rationalVariable k)⁻¹ (Or.inr rfl) (hχ j)
  have hfix : ∀ j, ∀ σ ∈ fixingGroupOverT s, σ (y j - y' j) = y j - y' j := by
    intro j σ hσ
    have h1 := hyAction j ⟨σ, hσ⟩
    have h2 := hWitnessSpec6 j ⟨σ, hσ⟩
    dsimp only at h1 h2
    rw [map_sub]
    linear_combination h1 - h2
  choose i a ha a' ha' haFixed hw using fun j => hWitness (y j) (hy j) (y' j) (hy' j) (hfix j)
  by_contra hAuxBound15
  have hlt := not_le.mp hAuxBound15
  have hnot : ¬ LinearIndependent (algebraicClosure k (algClosureRatFunc k))
      (fun j => (⟨_, hw j⟩ : Submodule.span (algebraicClosure k (algClosureRatFunc k))
        (v : Set (algClosureRatFunc k)))) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 := finrank_span_finset_le_card (R := algebraicClosure k (algClosureRatFunc k)) v
    exact absurd (h1.trans h2) (not_le.mpr hlt)
  obtain ⟨g, hg, hSumZero, hj0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hg' : ∑ j, (g j : algClosureRatFunc k) * ((y j - y' j) ^ p ^ i j - a j - a' j) = 0 := by
    have := congrArg Subtype.val hg
    simpa [Submodule.coe_sum, Algebra.smul_def] using this
  set c := ∑ j, (g j : algClosureRatFunc k) * (y j ^ p ^ i j - a j) with hc
  have hc' : c = ∑ j, (g j : algClosureRatFunc k) * (y' j ^ p ^ i j + a' j) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_pow_char_pow]
    ring
  have hgAlg : ∀ j, IsAlgebraic k (g j : algClosureRatFunc k) := fun j => mem_algebraicClosure_iff.mp (g j).2
  have hcMem : c ∈ integralClosureOver (rationalVariable k) :=
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (algebraic_mem_integral_closure _ (hgAlg j))
      (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (hy j) _) (ha j))
  have hcMemInv : c ∈ integralClosureOver (rationalVariable k)⁻¹ := by
    rw [hc']
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (algebraic_mem_integral_closure _ (hgAlg j))
      (Subalgebra.add_mem _ (Subalgebra.pow_mem _ (hy' j) _) (ha' j))
  have hTauApp := fixing_subgroup_fixes_algebraic (τ hSumZero) (hIntegralConst3 k c hcMem hcMemInv)
  have hTauY : ∀ j, (τ hSumZero).1 (y j) = y j + if hSumZero = j then 1 else 0 := by
    intro j
    have h := hyAction j (τ hSumZero)
    rw [hτ] at h
    split_ifs at h ⊢ with hj
    · simp only [ZMod.val_one, Nat.cast_one] at h
      linear_combination h
    · simp only [ZMod.val_zero, Nat.cast_zero] at h
      linear_combination h
  have e : ∀ j, (τ hSumZero).1 ((g j : algClosureRatFunc k) * (y j ^ p ^ i j - a j)) =
      (g j : algClosureRatFunc k) * (y j ^ p ^ i j - a j) + if hSumZero = j then (g j : algClosureRatFunc k) else 0 := by
    intro j
    rw [map_mul, map_sub, map_pow, hTauY, fixing_subgroup_fixes_algebraic (τ hSumZero) (hgAlg j), haFixed j _ (τ hSumZero).2,
      add_pow_char_pow]
    split_ifs <;> simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    ring
  have hTauC : (τ hSumZero).1 c = c + (g hSumZero : algClosureRatFunc k) := by
    rw [hc, map_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib,
      Finset.sum_ite_eq]
    simp
  have h0 : (g hSumZero : algClosureRatFunc k) = 0 := by
    have := hTauC.symm.trans hTauApp
    simpa using this
  exact hj0 (by simpa using h0)

end uniform_character_bound_of_span

open uniform_character_bound_of_span in
theorem uniform_character_bound_of_span : CharacterBoundReduction := by
  intro hIntegralConst3 hCutAveraging hReduce k _ p _ _ s hs
  obtain ⟨v, hWitness⟩ := hReduce k p s hs
  refine ⟨p ^ v.card, fun M _ χ hp hχ => ?_⟩
  classical
  let H := χ.range
  have hpSmulZero : ∀ x : Additive H, p • x = 0 := by
    intro x
    obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (Additive.toMul x).2
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [toMul_nsmul, toMul_zero, SubgroupClass.coe_pow, OneMemClass.coe_one, ← hσ, hp σ]
  let _ : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule hpSmulZero
  have hind : ∀ t : Finset (Additive H),
      (LinearIndependent (ZMod p) fun i : t => (i : Additive H)) → t.card ≤ v.card := by
    intro t ht
    have ht' : LinearIndepOn (ZMod p) id (t : Set (Additive H)) := ht
    have hsub := ht'.subset_extend (Set.subset_univ _)
    let e : t → ↥(ht'.extend (Set.subset_univ _)) := fun x => ⟨x.1, hsub x.2⟩
    let ψ : t → (fixingGroupOverT s →* Multiplicative (ZMod p)) := fun x =>
      (AddMonoidHom.toMultiplicativeRight
        ((Module.Basis.extend ht').coord (e x)).toAddMonoidHom).comp χ.rangeRestrict
    choose τ hτ using fun x : t => χ.rangeRestrict_surjective (Additive.toMul x.1)
    have key := card_le_of_unramified_characters hIntegralConst3 hCutAveraging v hWitness ψ ?_ τ ?_
    · simpa using key
    · intro x
      obtain ⟨⟨s', hs', h1⟩, h2⟩ := hχ
      refine ⟨⟨s', hs', fun σ hσ => ?_⟩, fun σ O hO hc => ?_⟩
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h1 σ hσ)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h2 σ O hO hc)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
    · intro x y
      simp only [ψ, MonoidHom.comp_apply, AddMonoidHom.toMultiplicativeRight_apply_apply,
        toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, hτ x]
      have hb := Module.Basis.extend_apply_self ht' (e x)
      rw [show Additive.ofMul (Additive.toMul x.1) = ((e x : _) : Additive H) from rfl, ← hb,
        Module.Basis.coord_apply, Module.Basis.repr_self_apply]
      by_cases hxy : x = y
      · subst hxy
        simp
      · have hexNe : e x ≠ e y := by
          intro h
          have h2 := congrArg Subtype.val h
          exact hxy (Subtype.ext h2)
        simp [hxy, hexNe]
  have hrank := rank_le hind
  have hlt : Module.rank (ZMod p) (Additive H) < Cardinal.aleph0 :=
    lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0)
  have hmf : Module.Finite (ZMod p) (Additive H) :=
    (@Module.rank_lt_aleph0_iff (ZMod p) (Additive H) _ _ _ (Module.Free.of_divisionRing _ _)
      _).mp hlt
  have hfr := Module.finrank_le_of_rank_le hrank
  have hcard := @Module.natCard_eq_pow_finrank (ZMod p) (Additive H) _ _ _ hmf
  have : Finite (Additive H) := @Module.finite_of_finite (ZMod p) (Additive H) _ _ _ _ hmf
  have : Finite H := (inferInstance : Finite (Additive H))
  have hfin : (Set.range χ).Finite := by
    rw [← MonoidHom.coe_range]
    exact Set.toFinite _
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq, ← MonoidHom.coe_range]
  have hH : Nat.card (↥(χ.range : Set M)) = Nat.card (Additive H) := rfl
  rw [hH, hcard, Nat.card_zmod]
  exact_mod_cast Nat.pow_le_pow_right (Fact.out : p.Prime).pos hfr

end ArithmeticCore.AbelianHeights2.Semiabelian2
