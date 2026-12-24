/- Reading edition
Studies complex spans of rational subspaces, showing membership, dimension and bracket
compatibility transfer, and builds Lie subalgebras from weighted column blocks with a
dimension identity.
-/

import P.PureShimura.T.TermModelAndLocalLiftHypotheses
import P.PureShimura.S.SplitGadgetBlockCutouts
import P.PureShimura.S.SubLieAlgebraPeriodDomainReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.LT.A Module Submodule
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {L : LieLattice2 n} {Z Z' Z'' : RationalSubspace n} {W : Submodule ℂ (Vec2 n ℂ)}
theorem complexSpan_le (h : ∀ a ∈ Z, permutationTags (countable_algebraicClosure_rat a) ∈ W) : degreeBlock Z ≤ W := span_le.2 (by
  rintro _ ⟨a, m, rfl⟩
  exact (congrArg (· ∈ W) (funext fun i => Complex.ofReal_ratCast (a i))).mp (h a m))
theorem mem_complexSpan_iff {a : Vec2 n ℚ} : permutationTags (countable_algebraicClosure_rat a) ∈ degreeBlock Z ↔ a ∈ Z := ofReal_mem_rationalSpan_iff.trans cast_mem_realSpan_iff
theorem cast_bracket (a b : Vec2 n ℚ) : permutationTags (countable_algebraicClosure_rat (ad L ℚ a *ᵥ b)) = B L (permutationTags (countable_algebraicClosure_rat a)) (permutationTags (countable_algebraicClosure_rat b)) := by rw [← ad_cast_mulVec_cast, ofReal_ad_mulVec]
theorem chart_assembly_holds (h : ∀ a ∈ Z, ∀ b ∈ Z', ad L ℚ a *ᵥ b ∈ Z'') : ∀ a ∈ degreeBlock Z, ∀ b ∈ degreeBlock Z', B L a b ∈ degreeBlock Z'' := fun _ m =>
  mem_transporter_iff.1 (complexSpan_le (W := translateWitt L (degreeBlock Z') (degreeBlock Z'')) (fun a u => mem_transporter_iff.2 fun _ v => complexSpan_le (W := (degreeBlock Z'').comap (B L _))
    (fun b w => show B L _ _ ∈ _ from cast_bracket (L := L) a b ▸ mem_complexSpan_iff.2 (h a u b w)) v) m)
theorem finrank_complexSpan : finrank ℂ (degreeBlock Z) = finrank ℚ Z := by
  have b := finBasis ℚ Z
  have i : LinearIndependent ℂ fun k => algebraMap ℚ ℂ ∘ (b k).1 :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' Z.subtype Z.ker_subtype)
  rw [show degreeBlock Z = span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1) from le_antisymm (span_le.2 ?_)
    (span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, (b k).2, rfl⟩)), finrank_span_eq_card i, Fintype.card_fin]
  rintro _ ⟨a, m, rfl⟩
  exact (b.span_eq.ge.trans ((span_le (p := ((span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1)).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℂ).compLeft _ ∘ₗ Z.subtype))).2 (by rintro _ ⟨k, rfl⟩; exact subset_span ⟨k, rfl⟩))) (mem_top (x := ⟨a, m⟩))
section
variable {H : WeightedLieData n l} {s op m ν h} (r : CommutingSl2Family H s op m ν h)
variable (s op h) in
def weightedColumnBlocks : s ⊕ s ⊕ s → Vec2 n ℂ := Sum.elim (h ·) (Sum.elim (basisVec3 ·) (basisVec3 <| op ·))
theorem span_le3 (k : ∀ i, weightedColumnBlocks s op h i ∈ W) : span ℂ (Set.range (weightedColumnBlocks s op h)) ≤ W := span_le.2 (Set.range_subset_iff.2 k)
theorem mem_of_eq_mem {x y} (e : x = y) (m : y ∈ W) : x ∈ W := e ▸ m
theorem galois_fixes_basis_vector (σ : IsIntegralAutomorph) (a : Fin n) : S σ (basisVec3 a) = basisVec3 a :=
  funext fun i => (Pi.apply_single (fun _ => σ) (fun _ => map_zero σ) _ _ _).trans (by rw [map_one])
theorem diagonal_entry_zero_of_weight_ne {a o} (e : H.wt a ≠ 0) : diagEntryForm H o (basisVec3 a) = 0 := by
  rw [coord_eq_ad_diag, coeff_operator_eigen_eq]
  exact Int.cast_eq_zero.2 (by_contra fun z => e (add_eq_right.1 (H.inducedMap _ _ _ z).symm))
include r
theorem CommutingSl2Family.indicator2 : LinearIndependent ℂ (weightedColumnBlocks s op h) := by
  have c := fun o : s => r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o o.2)
  have d : ∀ o o' : s, op o ≠ o' := fun o o' e => by
    have := e ▸ (c o).hSum8
    by_cases f : o'.1 = o
    · rw [f, (c o).two] at this; omega
    · rw [r.weight_dot_eq_of_entry_ne_zero o'.2 o.2 f] at this; omega
  refine .of_pairwise_dual_eq_zero_one _ (Sum.elim ((2 : ℂ)⁻¹ • diagEntryForm H ·) (Sum.elim (fun o => .proj o.1) fun o => .proj (op o))) ?_ ?_
  · rintro (o | o | o) (o' | o' | o') e
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (((r.co _).2 _).trans (Int.cast_eq_zero.2 (r.weight_dot_eq_of_entry_ne_zero o.2 o'.2 fun f => e (by rw [Subtype.ext f]))))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (diagonal_entry_zero_of_weight_ne (r.mem_roots_map_of_eval_eq_zero _ o'.2))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (diagonal_entry_zero_of_weight_ne (c o').wt_ne_zero_right)
    · exact (r.co _).1 _ (r.mem_roots_map_of_eval_eq_zero _ o.2)
    · exact Pi.single_eq_of_ne (fun f => e (by rw [Subtype.ext f])) _
    · exact Pi.single_eq_of_ne (d o' o).symm _
    · exact (r.co _).1 _ (c o).wt_ne_zero_right
    · exact Pi.single_eq_of_ne (d o o') _
    · exact Pi.single_eq_of_ne (fun f => e (by
        rw [Subtype.ext (H.one _ _ (add_right_cancel ((f ▸ (c o).of_equiv2).trans (c o').of_equiv2.symm)) (r.mem_roots_map_of_eval_eq_zero _ o.2))])) _
  · rintro (o | o | o)
    · exact (congrArg ((2 : ℂ)⁻¹ * ·) ((r.co _).2 _)).trans (by rw [(c o).two]; norm_num)
    all_goals exact Pi.single_eq_same _ _
theorem CommutingSl2Family.left_combined_of_linear_input {x} (u : x ∈ zeroWeightSpace H) : ∀ y ∈ span ℂ (Set.range (weightedColumnBlocks s op h)), B H.L x y ∈ span ℂ (Set.range (weightedColumnBlocks s op h)) :=
  fun _ v => mem_comap.1 (span_le3 (by
    rintro (o | o | o)
    · exact mem_comap.2 (mem_of_eq_mem (cartan_bracket_eq_zero r.σ u (r.co _).1) (zero_mem _))
    · exact mem_comap.2 (mem_of_eq_mem (bracket_cartan_basis u _) (smul_mem _ _ (subset_span ⟨.inr (.inl o), rfl⟩)))
    · exact mem_comap.2 (mem_of_eq_mem (bracket_cartan_basis u _) (smul_mem _ _ (subset_span ⟨.inr (.inr o), rfl⟩)))) v)
theorem CommutingSl2Family.sub2 : Lie.Sub H.L (span ℂ (Set.range (weightedColumnBlocks s op h))) := fun _ u => mem_transporter_iff.1 (span_le3 (by
  have k : ∀ (o : s) (a : Fin n), a = o ∨ a = op o → basisVec3 a ∈ span ℂ (Set.range (weightedColumnBlocks s op h)) →
      basisVec3 a ∈ translateWitt H.L (span ℂ (Set.range (weightedColumnBlocks s op h))) (span ℂ (Set.range (weightedColumnBlocks s op h))) := fun o a e v =>
    mem_transporter_iff.2 fun _ w => mem_comap.1 (span_le3 (by
      have g := smul_mem _ ((m o : ℂ) / 2) (subset_span (R := ℂ) (s := Set.range (weightedColumnBlocks s op h)) ⟨.inl o, rfl⟩)
      have z : ∀ {y}, y = 0 → y ∈ span ℂ (Set.range (weightedColumnBlocks s op h)) := fun y => y ▸ zero_mem _
      rintro (o' | o' | o')
      · exact (congrArg (· ∈ _) (bracket_antisymm _ _)).mpr (neg_mem (r.left_combined_of_linear_input (r.co _).1 _ v))
      all_goals
        by_cases f : o.1 = o'
        swap
        · first | exact z (r.hLower8 o.2 o'.2 f e).2.1 | exact z (r.hLower8 o.2 o'.2 f e).2.2
        obtain rfl := Subtype.ext f
        rcases e with rfl | rfl <;> first
          | exact z (bracket_self _)
          | exact (congrArg (· ∈ _) (r.hEq6 o.2)).mpr g
          | exact (congrArg (· ∈ _) ((bracket_antisymm _ _).trans (congrArg (-·) (r.hEq6 o.2)))).mpr (neg_mem g)) w)
  rintro (o | o | o)
  exacts [mem_transporter_iff.2 (r.left_combined_of_linear_input (r.co _).1), k o _ (.inl rfl) (subset_span ⟨.inr (.inl o), rfl⟩),
    k o _ (.inr rfl) (subset_span ⟨.inr (.inr o), rfl⟩)]) u)
theorem CommutingSl2Family.growthRate : finrank ℂ (span ℂ (Set.range (weightedColumnBlocks s op h))) = 3 * finrank ℂ ↥(span ℂ (Set.range (weightedColumnBlocks s op h)) ⊓ zeroWeightSpace H) := by
  obtain ⟨π, p1, p0⟩ : ∃ π : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ, (∀ x ∈ zeroWeightSpace H, π x = x) ∧ ∀ a, H.wt a ≠ 0 → π (basisVec3 a) = 0 :=
    ⟨(diagonal fun i => if H.wt i = 0 then (1 : ℂ) else 0).mulVecLin, fun x u => funext fun i => by
      rw [mulVecLin_apply, mulVec_diagonal]
      split_ifs with e
      exacts [one_mul _, (zero_mul _).trans (u i e).symm], fun a e => by
      rw [mulVecLin_apply, diagonal_mulVec_single, if_neg e, zero_mul, Pi.single_zero]⟩
  rw [show span ℂ (Set.range (weightedColumnBlocks s op h)) ⊓ zeroWeightSpace H = span ℂ (Set.range (weightedColumnBlocks s op h ∘ .inl)) from le_antisymm
    (fun x u => (congrArg (· ∈ _) (p1 x (mem_inf.1 u).2)).mp (mem_comap.1 (span_le3 ?_ (mem_inf.1 u).1))) (span_le.2 (by
      rintro _ ⟨o, rfl⟩; exact ⟨subset_span ⟨_, rfl⟩, (r.co _).1⟩)), finrank_span_eq_card r.indicator2,
    finrank_span_eq_card (r.indicator2.comp _ Sum.inl_injective), Fintype.card_sum, Fintype.card_sum]
  · omega
  rintro (o | o | o)
  · exact mem_comap.2 (mem_of_eq_mem (p1 _ (r.co _).1) (subset_span ⟨o, rfl⟩))
  · exact mem_comap.2 (mem_of_eq_mem (p0 _ (r.mem_roots_map_of_eval_eq_zero _ o.2)) (zero_mem _))
  · exact mem_comap.2 (mem_of_eq_mem (p0 _ (r.coordStepRel_spec _ (r.mem_roots_map_of_eval_eq_zero _ o.2)).wt_ne_zero_right) (zero_mem _))
end
theorem rank_statement_holds (a2 : Siegel2.F.GaloisTransitivity) : Sl2SpanTorusExists := fun D 𝔱 l H P s op m ν h hAux M r w hWSpec hWAux => by
  have u := (isUnit_iff_isUnit_det _).1 M.un
  have pi : ∀ x, P *ᵥ P⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have inj : Function.Injective P.mulVecLin := mulVec_injective_iff_isUnit.2 M.un
  have hBracketMap : ∀ x y, B D.L (P *ᵥ x) (P *ᵥ y) = P *ᵥ B H.L x y := fun x y => by rw [bracket_apply, bracket_apply, mulVec_mulVec, mulVec_mulVec, M.hm]
  have sg : ∀ (σ : IsIntegralAutomorph) a, (P⁻¹ * P.map σ) a hAux ≠ 0 → S σ (P *ᵥ basisVec3 hAux) = (P⁻¹ * P.map σ) a hAux • P *ᵥ basisVec3 a := fun σ a e => by
    rw [← mulVec_smul, ← (M.sj σ).mapVector e ((M.sj σ).weight_ne_zero_of_entry e w), ← mulVec_mulVec, pi, galoisMap_mulVec, galois_fixes_basis_vector]
  obtain ⟨V, hV⟩ : ∃ V, V = (span ℂ (Set.range (weightedColumnBlocks s op h))).map P.mulVecLin := ⟨_, rfl⟩
  have sub : Lie.Sub D.L V := by
    rw [hV]
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, r.sub2 x a y b, (hBracketMap x y).symm⟩
  have left_combined_of_linear_input : ∀ x ∈ degreeBlock 𝔱, ∀ y ∈ V, B D.L x y ∈ V := fun x a => by
    rw [hV, ← pi x]
    rintro _ ⟨y, b, rfl⟩
    exact ⟨_, r.left_combined_of_linear_input ((M.isActiveSlot _).1 ((pi x).symm ▸ a)) y b, (hBracketMap _ y).symm⟩
  have v0 : P *ᵥ basisVec3 hAux ≠ 0 := fun z => hWSpec (by rw [z, map_zero])
  have mem : ∀ σ, S σ (P *ᵥ basisVec3 hAux) ∈ V := fun σ => by
    obtain ⟨a, e⟩ : ∃ a, (P⁻¹ * P.map σ) a hAux ≠ 0 := by
      by_contra! z
      refine galoisMap_ne_zero (σ := σ) v0 ?_
      rw [galoisMap_mulVec, galois_fixes_basis_vector, ← pi (_ *ᵥ _), mulVec_mulVec _ P⁻¹, mulVec_single_one, show (P⁻¹ * P.map σ).col hAux = 0 from funext z, mulVec_zero]
    rw [sg σ a e, hV]
    obtain ⟨o, k, rfl | rfl⟩ := (hWAux a).2 ⟨σ, e⟩
    exacts [smul_mem _ _ ⟨_, subset_span ⟨.inr (.inl ⟨_, k⟩), rfl⟩, rfl⟩, smul_mem _ _ ⟨_, subset_span ⟨.inr (.inr ⟨_, k⟩), rfl⟩, rfl⟩]
  have min : ∀ W, Lie.Sub D.L W → (∀ σ, S σ (P *ᵥ basisVec3 hAux) ∈ W) → V ≤ W := fun W a b => by
    have k : ∀ o ∈ s, ∀ c, c = o ∨ c = op o → P *ᵥ basisVec3 c ∈ W := fun o i c e =>
      let ⟨σ, f⟩ := (hWAux c).1 ⟨o, i, e⟩; (W.smul_mem_iff f).1 (sg σ c f ▸ b σ)
    rw [hV, map_le_iff_le_comap, span_le]
    rintro _ ⟨o | o | o, rfl⟩
    · refine (W.smul_mem_iff (r.inverse_matching_holds o.2)).1 ((congrArg (· ∈ W) ?_).mp (a _ (k _ o.2 _ (.inl rfl)) _ (k _ o.2 _ (.inr rfl))))
      exact (hBracketMap _ _).trans (by rw [r.hEq6 o.2, mulVec_smul]; rfl)
    exacts [k _ o.2 _ (.inl rfl), k _ o.2 _ (.inr rfl)]
  obtain ⟨T, hT⟩ := evalRight a2 fun σ => min (V.comap (S σ)) (comap_galoisMap_subalgebra sub σ) fun ρ => mem (ρ.trans σ)
  have hYZeroMem : permutationTags D.y₀ ∈ degreeBlock 𝔱 := ofReal_mem_rationalSpan_iff.2 M.hundred_le_lam.1.2.2
  have le : ∀ Z, D.Sub Z → P *ᵥ basisVec3 hAux ∈ degreeBlock Z → T ≤ Z := fun Z a b x c =>
    mem_complexSpan_iff.1 (min _ (chart_assembly_holds a) (fun σ => galois_mem_rationalSpan σ _ b) (hT ▸ mem_complexSpan_iff.2 c))
  have im : ∀ Z (W : Submodule ℂ _), P *ᵥ basisVec3 hAux ∈ degreeBlock Z → (∀ x ∈ Z, permutationTags (ad D.L ℝ D.y₀ *ᵥ countable_algebraicClosure_rat x) ∈ W) → P *ᵥ basisVec3 hAux ∈ W := fun Z W a b => by
    have c : B D.L (permutationTags D.y₀) (P *ᵥ basisVec3 hAux) ∈ W := complexSpan_le (W := W.comap (B D.L _)) (fun x i => show B D.L _ _ ∈ W from ofReal_ad_mulVec (L := D.L) _ _ ▸ b x i) a
    rw [← pi (permutationTags D.y₀), hBracketMap, bracket_cartan_basis ((M.isActiveSlot _).1 ((pi _).symm ▸ hYZeroMem)), mulVec_smul] at c hWSpec
    exact (W.smul_mem_iff (left_ne_zero_of_smul hWSpec)).1 c
  have n1 : ∀ x ∈ T, ad D.L ℝ D.y₀ *ᵥ countable_algebraicClosure_rat x ∈ project2 T := fun x a => ofReal_mem_rationalSpan_iff.1 (by rw [ofReal_ad_mulVec, hT]; exact left_combined_of_linear_input _ hYZeroMem _ (hT ▸ mem_complexSpan_iff.2 a))
  refine ⟨T, ⟨⟨⟨M.hundred_le_lam.1.1, fun x a y b => mem_complexSpan_iff.1 (by rw [cast_bracket, hT]; exact sub _ (hT ▸ mem_complexSpan_iff.2 a) _ (hT ▸ mem_complexSpan_iff.2 b)), n1⟩,
    fun Z a b => le Z a (im T _ (hT ▸ mem (.refl ℂ)) fun x i => ofReal_mem_rationalSpan_iff.2 (b ⟨n1 x i, _, rfl⟩))⟩,
    fun x a y b => mem_complexSpan_iff.1 (by rw [cast_bracket, hT]; exact left_combined_of_linear_input _ (mem_complexSpan_iff.2 a) _ (hT ▸ mem_complexSpan_iff.2 b)), ?_, ?_⟩, ?_⟩
  · rw [← finrank_complexSpan, ← finrank_complexSpan, complexSpan_inf, hT, show degreeBlock 𝔱 = (zeroWeightSpace H).map P.mulVecLin from Submodule.ext fun x =>
      ⟨fun a => ⟨_, (M.isActiveSlot _).1 ((pi x).symm ▸ a), pi x⟩, fun ⟨y, a, b⟩ => b ▸ (M.isActiveSlot y).2 a⟩, hV, ← Submodule.map_inf _ inj,
      ← (equivMapOfInjective _ inj _).finrank_eq, ← (equivMapOfInjective _ inj _).finrank_eq, r.growthRate]
  · obtain ⟨Z, z, y, a, b⟩ : ∃ Z, normProduct.isAdaptedTripleBlock D.y₀ 𝔱 Z ∧ ∃ y ∈ project2 Z, (P⁻¹ *ᵥ permutationTags y) hAux ≠ 0 := by
      by_contra! z
      have := im ⊤ (LinearMap.ker (LinearMap.proj hAux ∘ₗ P⁻¹.mulVecLin)) (mem_rationalSpan_iff_forall_functional.2 fun _ => trivial) fun x _ =>
        M.hundred_le_lam.2.2.trans (iSup₂_le (a := ((LinearMap.ker (LinearMap.proj hAux ∘ₗ P⁻¹.mulVecLin)).restrictScalars ℝ).comap
          ((Algebra.linearMap ℝ ℂ).compLeft _)) z) ⟨_, rfl⟩
      replace this : (P⁻¹ *ᵥ P *ᵥ basisVec3 hAux) hAux = 0 := this
      rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
      simp at this
    exact fun x c => z.2.2.2 x (le Z z.1.1.2.1 (basis_mem_of_invariant_submodule M.σ (W := (degreeBlock Z).comap P.mulVecLin) (fun g i v j =>
      show P *ᵥ _ ∈ degreeBlock Z from hBracketMap g v ▸ chart_assembly_holds z.2.1 _ ((M.isActiveSlot g).2 i) _ j) (show P *ᵥ _ ∈ degreeBlock Z from (pi _).symm ▸ ofReal_mem_rationalSpan_iff.2 a) b w) c)
  rw [hT, hV, map_span]
  refine congrArg _ (Set.ext fun v => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨o | o | o, rfl⟩, rfl⟩
    exacts [⟨_, o.2, .inl rfl⟩, ⟨_, o.2, .inr (.inl rfl)⟩, ⟨_, o.2, .inr (.inr rfl)⟩]
  · rintro ⟨o, k, rfl | rfl | rfl⟩
    exacts [⟨_, ⟨.inl ⟨o, k⟩, rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inl ⟨o, k⟩), rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inr ⟨o, k⟩), rfl⟩, rfl⟩]

end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
