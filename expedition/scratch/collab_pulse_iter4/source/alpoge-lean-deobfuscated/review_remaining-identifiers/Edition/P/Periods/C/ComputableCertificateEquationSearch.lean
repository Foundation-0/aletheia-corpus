/- Reading edition
Constructs a computable search for lists of equations from bounded certificates and
combines coverage, soundness and completeness hypotheses to establish the required
enumeration property.
-/

import P.Periods.C.ComputableCertificateEnumeration
import P.Periods.C.ComputableListSelectionAndEncodings

namespace PeriodLatticeRealization

open ComputableFormRepresentationBound AbelianVarietyGalois NumberField IntermediateField AbelianVarietyArithmetic.ArithmeticAuxiliaries

theorem Isomorphic2.dim_eq_num_coordinates {K : ComplexSubfield} {A B : AbelianVariety3 K} (h : Isomorphic2 A B) : dim A = dim B := by
  obtain ⟨f, -⟩ := h
  exact congrArg (fun x => (WithBot.unbotD 0 x).toNat) (IsHomeomorph.topologicalKrullDim_eq _
    (AlgebraicGeometry.Scheme.homeoOfIso ((CategoryTheory.Over.forget _).mapIso f)).isHomeomorph)

noncomputable def equations (g : ℕ) (x : EquationEncoding) : VarietyEncoding :=
  (x.2.2.2.1, x.2.2.2.2.map (decodePolynomialTerms (relationDegree2 g (16 * x.1.1)) x.1.2))

def certificateSearchLevel (g q d : ℕ) : ℕ := 9 * (q * q * (densityDegreeBound g q d).factorial)

variable [Primcodable AlgNumbers]

private theorem exists_computable_search_procedure (field : fieldOpsComputable) {D H : ℕ → ℕ → ℕ} {q : ℕ → ℕ}
    (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) :
    ∃ R : ((AlgNumbers × AlgNumbers) × ℕ) × ℕ → List VarietyEncoding, Computable R ∧ ∀ α δ n g, ∃ (ζ : AlgNumbers) (k : ℕ) (L : List EquationEncoding),
      k = certificateSearchLevel g (q n) (D n (q n)) ∧ IsPrimitiveRoot ζ (2 * certificateDenominator g k ^ 2) ∧
      R (((α, δ), n), g) = (dedupByRelation (fun x y => open Classical in decide ((decodeCertificate g x).HasCorrespondence
        (decodeCertificate g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L).map (equations g) ∧
      (∀ x ∈ L, IsValidSearchCandidate α δ ζ n g k (q n) (densityDegreeBound g (q n) (D n (q n))) x) ∧
      ∀ m (c : ThetaCertificate g k m), c.IsValidCertificate2 ℚ⟮α⟯ n → c.GoodReductionAwayFrom ℚ⟮α⟯ (2 * δ) → c.ThreeTorsionConditions ℚ⟮α⟯ (3 * δ) →
        c.TableCompatibility2 ζ (q n) (densityDegreeBound g (q n) (D n (q n))) → c.Small2 (H n k) →
          ∃ y, ((k, m), y) ∈ L ∧ decodeCertificate g ((k, m), y) = c := by
  classical
  have : Computable2.tailComplementSum.ComputableArith := ⟨field.1, field.2⟩
  obtain ⟨L, hL, l⟩ := exists_computable_certificate_list field (computable_certificate_predicates field)
  obtain ⟨Z, hComputable, z⟩ := exists_computable_primitive_roots field
  have n : Computable fun x : ((AlgNumbers × AlgNumbers) × ℕ) × ℕ => x.1.2 := Computable2.tailComplementSum.snd .fst
  have q' := hq.comp n
  have d := hD.comp n q'
  have r : Computable fun x : ((AlgNumbers × AlgNumbers) × ℕ) × ℕ => densityDegreeBound x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    Computable2.tailComplementSum.add (Computable2.tailComplementSum.add (Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul (computable_relation_degree .snd q') d) (Computable2.tailComplementSum.mul (.const 8) d))
      (Computable2.tailComplementSum.mul d d)) (.const 1)
  have k : Computable fun x : ((AlgNumbers × AlgNumbers) × ℕ) × ℕ => certificateSearchLevel x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    Computable2.tailComplementSum.mul (.const 9) (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.mul q' q') (Computable2.tailComplementSum.factorial2 r))
  have ζ := hComputable.comp (Computable2.tailComplementSum.mul (.const 2) (Computable2.tailComplementSum.pow (computable_certificate_denominator .snd k) (.const 2)))
  have c := hL.comp ((Computable.fst.pair (Computable.snd.pair (hH.comp n k))).pair (k.pair (ζ.pair (q'.pair r))))
  have T := (Computable2.tailComplementSum.pred_comp computable_recovered_pair_predicate (g := fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ) × EquationEncoding × EquationEncoding =>
    (((x.1.1.1.1, q x.1.1.2, D x.1.1.2 (q x.1.1.2)), x.1.2), x.2)) ((((Computable2.tailComplementSum.toPaired (Computable2.tailComplementSum.toPaired (Computable2.tailComplementSum.toPaired .fst))).pair
      ((q'.comp .fst).pair (d.comp .fst))).pair (Computable2.tailComplementSum.snd .fst)).pair .snd)).decide
  have x : Computable fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ) × EquationEncoding => x.2.2.2.2 := Computable2.tailComplementSum.snd (Computable2.tailComplementSum.snd (Computable2.tailComplementSum.snd .snd))
  have e : Computable fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ) × EquationEncoding => equations x.1.2 x.2 := (Computable2.tailComplementSum.toPaired x).pair
    (computable_encode_forms (computable_relation_degree (Computable2.tailComplementSum.snd .fst) (Computable2.tailComplementSum.toPaired (Computable2.tailComplementSum.toPaired .snd))) (Computable2.tailComplementSum.snd (Computable2.tailComplementSum.toPaired .snd))
      (Computable2.tailComplementSum.snd x))
  refine ⟨_, computable_list_map4 (computable_greedy_selection (T := fun (a : ((AlgNumbers × AlgNumbers) × ℕ) × ℕ) x y => decide ((decodeCertificate a.2 x).HasCorrespondence
    (decodeCertificate a.2 ((x.1.1, y.1.2), y.2)) ℚ⟮a.1.1.1⟯ (q a.1.2) (D a.1.2 (q a.1.2)))) T c) e, fun α δ n g =>
      ⟨_, _, _, rfl, z _ ?_, rfl, l _ _ _ _ _ _ _ _ _⟩⟩
  have := q₀ n
  unfold certificateDenominator relationDegree2 certificateSearchLevel
  positivity

theorem exists_computable_equation_search (field : fieldOpsComputable) {β : ℕ → ℕ} {D H : ℕ → ℕ → ℕ}
    {q : ℕ → ℕ} (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) (covers : UniformTorsionCoverBound β)
    (sound : CorrespondenceImpliesIsomorphic) (complete : IsomorphicImpliesCorrespondence β D) (hCertificate2 : StandardCertificateExistence β q H) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → IsIrredundantPeriodEnumeration R b := by
  classical
  obtain ⟨R, hR, hRSpec⟩ := exists_computable_search_procedure field hD hH hq q₀
  obtain ⟨N, hN, level⟩ := exists_computable_prime_bound field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g), Computable2.tailComplementSum.list_flat_map
    (Computable2.tailComplementSum.computable_list_range4 (Computable2.tailComplementSum.add .snd (.const 1))) (h := fun (x : (AlgNumbers × AlgNumbers) × ℕ) g => R ((x.1, N x), g))
    (hR.comp (((Computable2.tailComplementSum.toPaired .fst).pair (hN.comp .fst)).pair .snd)), fun b hb => ?_⟩
  have key (α δ : AlgNumbers) [NumberField ℚ⟮α⟯] (deg : Module.finrank ℚ ℚ⟮α⟯ ≤ b) (m : δ ∈ ℚ⟮α⟯) (o : δ ≠ 0)
      (i : IsIntegral ℤ δ) (g : ℕ) (hg : g ≤ b) :
      (∀ x ∈ R (((α, δ), N ((α, δ), b)), g), ∃ A : AbelianVariety3 ℚ⟮α⟯, dim A = g ∧ GoodReductionAwayFrom b δ A ∧ QuotientRepresentation x A) ∧
      (∀ A : AbelianVariety3 ℚ⟮α⟯, dim A = g → GoodReductionAwayFrom b δ A → ∃ x ∈ R (((α, δ), N ((α, δ), b)), g), QuotientRepresentation x A) ∧
      (R (((α, δ), N ((α, δ), b)), g)).Pairwise fun x y =>
        ∀ A B : AbelianVariety3 ℚ⟮α⟯, QuotientRepresentation x A → QuotientRepresentation y B → ¬ Isomorphic2 A B := by
    obtain ⟨h₂, h₃, hLevel2, hLevel⟩ := level α δ b
    replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
    obtain ⟨ζ, k, L, hk, root, e, pass, permIndex⟩ := hRSpec α δ (N ((α, δ), b)) g
    generalize N ((α, δ), b) = n at *
    obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : AlgNumbers) = δ :=
      ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
    have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgNumbers) = 2 * ((x : ℚ⟮α⟯) : AlgNumbers) := rfl
    have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgNumbers) = 3 * ((x : ℚ⟮α⟯) : AlgNumbers) := rfl
    have nine : 9 ∣ k := hk ▸ dvd_mul_right _ _
    have above {A : AbelianVariety3 ℚ⟮α⟯} (good : GoodReductionAwayFrom b ((x : ℚ⟮α⟯) : AlgNumbers) A) : HasGoodReductionAbove (β n) n A :=
      ⟨good.1.trans (hb _ h₃), fun w E l => ((goodReduction_unit_iff_two_three x).1 good.2).1 w E
        (le_antisymm (hStepLe3 (E.e.comp (algebraMap ℚ⟮α⟯ AlgNumbers)) (2 * x)) (two ▸ hLevel _ E.e o l))⟩
    have hExistsA (y) (hy : y ∈ L) : ∃ A : AbelianVariety3 ℚ⟮α⟯, dim A = g ∧ GoodReductionAwayFrom b ((x : ℚ⟮α⟯) : AlgNumbers) A ∧
        (decodeCertificate g y).PresentsVariety A ∧ QuotientRepresentation (equations g y) A := by
      have p := pass y hy
      obtain ⟨A, dim, hValid13, -⟩ := p.valid.exists_realization
      exact ⟨A, dim, ⟨dim.trans_le hg, (goodReduction_unit_iff_two_three x).2 ⟨(p.valid.good_reduction_away_iff_enumeration hValid13 x).1 (two ▸ p.two),
        (p.valid.certificate_iff_good_reduction_at_units (p.exponent ▸ nine) (p.valid.has_compatible_period_representations covers h₂ deg hLevel2 (hg.trans (hb _ h₃)))
          hValid13 x).1 (three ▸ p.three)⟩⟩, hValid13, certificate_valid p.length p.valid A hValid13⟩
    obtain ⟨sub, pair, cover⟩ := greedy_selection_spec (fun x y => open Classical in decide ((decodeCertificate g x).HasCorrespondence
      (decodeCertificate g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L
    rw [e]
    refine ⟨List.forall_mem_map.2 fun y hy => (hExistsA y (sub.subset hy)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩,
      ?_, List.pairwise_map.2 (pair.imp_of_mem ?_)⟩
    · rintro A rfl good
      obtain ⟨p, p'⟩ := (goodReduction_unit_iff_two_three x).1 good.2
      obtain ⟨m, c, valid, small, hValid13, f⟩ := hCertificate2 _ n A k _ ζ h₂ deg hLevel2 (above good)
        (by have := q₀ n; rw [hk, certificateSearchLevel]; positivity) (Dvd.intro_left 9 hk.symm) root
      obtain ⟨y, hy, rfl⟩ := permIndex m c valid (two ▸ (valid.good_reduction_away_iff_enumeration hValid13 x).2 p) (three ▸
        (valid.certificate_iff_good_reduction_at_units nine (valid.has_compatible_period_representations covers h₂ deg hLevel2 (hg.trans (hb _ h₃))) hValid13 x).2 p') f small
      obtain h | ⟨⟨⟨k', m'⟩, z⟩, hz, h⟩ := cover _ hy
      · exact ⟨_, List.mem_map_of_mem h, certificate_valid (pass _ hy).length valid A hValid13⟩
      · obtain ⟨B, -, -, d, p⟩ := hExistsA _ (sub.subset hz)
        have u := pass _ (sub.subset hz)
        obtain rfl : k' = k := u.exponent
        exact ⟨_, List.mem_map_of_mem hz, p.of_isomorphic
          (sound _ n n _ _ _ _ _ _ ζ _ _ A B valid u.valid f u.hCertificate2 hValid13 d (by simpa using h))⟩
    · rintro ⟨⟨k₁, m₁⟩, y⟩ ⟨⟨k₂, m₂⟩, z⟩ hy hz h A B p p' j
      obtain ⟨A', -, good, d, r⟩ := hExistsA _ (sub.subset hy)
      obtain ⟨B', -, -, d', r'⟩ := hExistsA _ (sub.subset hz)
      have u := pass _ (sub.subset hy)
      have v := pass _ (sub.subset hz)
      obtain rfl : k₁ = k := u.exponent
      obtain rfl : k₂ = k₁ := v.exponent
      exact (show ¬ _ by simpa using h) (complete _ n n n _ _ _ _ _ _ ζ _ _ A' B' deg hLevel2 (hg.trans (hb _ h₃)) (above good)
        u.valid v.valid u.hCertificate2 v.hCertificate2 d d' (((p'.of_isomorphic j).of_isomorphic (r.isomorphic_of_equivariant_period_equiv p)).isomorphic_of_equivariant_period_equiv r'))
  refine ⟨fun α δ _ deg m o i => ⟨fun x hx => ?_, fun A good => ?_⟩, fun α δ _ deg m o i =>
    List.pairwise_flatMap.2 ⟨fun g hg => (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).2.2,
      List.pairwise_lt_range.imp_of_mem fun {g g'} hg hg' l x hx y hy A B p p' j => l.ne ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    exact ((key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx).imp fun _ h => h.2
  · obtain ⟨x, hx, p⟩ := (key α δ deg m o i _ good.1).2.1 A rfl good
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, p⟩
  · obtain ⟨A', rfl, -, r⟩ := (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx
    obtain ⟨B', rfl, -, r'⟩ := (key α δ deg m o i g' (Nat.lt_succ_iff.1 (List.mem_range.1 hg'))).1 y hy
    exact (r.isomorphic_of_equivariant_period_equiv p).dim_eq_num_coordinates.trans (j.dim_eq_num_coordinates.trans (p'.isomorphic_of_equivariant_period_equiv r').dim_eq_num_coordinates)

end PeriodLatticeRealization
