/- Reading edition
Bounds the number of n-torsion classes by (nk)^(2g) and shows that fixed fields of
finite-index normal subgroups of complex automorphisms are Galois number fields. Concludes
with degree bounds for torsion fields.
-/

import P.Periods.T.TraceDescentAndThetaJetData
import P.Periods.T.ThetaJetSeriesConvergence
import P.AdditionalResults.R.RationalLatticeResiduesAndCharacters
import P.AdditionalResults.C.ComplexEmbeddingsAndFixedElements

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Module

variable {g k N q q' r : ℕ} {ι : Type} {X : ArithmeticThetaSystem g k ⊤} {ψ : ι → V (Fin g) → ℂ} {E : V (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem ArithmeticThetaSystem.torsion_encard_le {Γ : Subgroup (RingAut ℂ)} (X : ArithmeticThetaSystem g k Γ) {n : ℕ} (n₀ : n ≠ 0) :
    {y : RatCharSpace (Fin g) ⧸ X.lattice | n • y = 0}.encard ≤ ((n * k) ^ (2 * g) : ℕ) := by
  have m₀ : n * k ≠ 0 := mul_ne_zero n₀ X.ne_zero
  refine (Set.encard_le_encard (t := (fun b : LayeredIndex (Fin g) (n * k) => ((k • hpq2 b : RatCharSpace (Fin g)) : _ ⧸ X.lattice)) ''
    Set.univ) fun y hy => ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have e : k • (k : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 X.ne_zero)]
    obtain ⟨b, hb⟩ := LatticeResidues.exists_residue_mod_lattice (c := (k : ℚ)⁻¹ • a) m₀ (by
      rw [mul_smul, e]
      exact X.le ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy))
    refine ⟨b, trivial, (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm⟩
    simpa only [smul_sub, e] using X.exponent _ hb
  · simp [two_mul, pow_add]

private theorem galois_of_rational_fixed_points {L Q : Type} [Field L] [CharZero L] [Group Q] [Finite Q] [MulSemiringAction Q L]
    (h : ∀ x : L, (∀ s : Q, s • x = x) → ∃ y : ℚ, y = x) :
    Module.Finite ℚ L ∧ IsGalois ℚ L ∧ finrank ℚ L ≤ Nat.card Q := by
  have := Fintype.ofFinite Q
  let e : ℚ ≃+* FixedPoints.subfield Q L := .ofBijective (algebraMap _ _) ⟨RingHom.injective _, fun x => by
    obtain ⟨y, hy⟩ := h x x.2
    exact ⟨y, Subtype.ext (by simpa using hy)⟩⟩
  have c : (algebraMap ℚ L).comp e.symm = (RingEquiv.refl L : L →+* L).comp (algebraMap _ L) :=
    RingHom.ext fun x => by
      obtain ⟨y, rfl⟩ := e.surjective x
      simp
  refine ⟨Module.Finite.of_equiv_equiv e.symm (.refl L) c, IsGalois.of_equiv_equiv (f := e.symm) (g := .refl L) c, ?_⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv e.symm (.refl L) c, Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_le_card Q L

theorem exists_galois_field_of_normal_subgroup (H : Subgroup (RingAut ℂ)) [H.Normal] (h : H.index ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (i : L →+* ℂ), finrank ℚ L ≤ H.index ∧
      (∀ z, (∀ σ ∈ H, σ z = z) → z ∈ i.range) ∧ ∀ s : L ≃ₐ[ℚ] L, ∃ σ : RingAut ℂ, ∀ x, σ (i x) = i (s x) := by
  have : Finite (RingAut ℂ ⧸ H) := Nat.finite_of_card_ne_zero h
  let : MulSemiringAction (RingAut ℂ ⧸ H) (FixedPoints.subfield H ℂ) :=
    inferInstanceAs (MulSemiringAction (RingAut ℂ ⧸ H) (FixedPoints.subring ℂ H))
  obtain ⟨f, G, d⟩ := galois_of_rational_fixed_points (L := FixedPoints.subfield H ℂ) (Q := RingAut ℂ ⧸ H) fun x hx => by
    obtain ⟨n, hn⟩ := mem_base_of_galois_fixed 1 (algebraMap ℚ ℂ).fieldRange (x := x) fun σ _ =>
      congrArg Subtype.val (hx (σ : RingAut ℂ))
    rw [one_pow, pow_one] at hn
    exact hn.imp fun y hy => Subtype.ext (by simpa using hy)
  have : Countable (FixedPoints.subfield H ℂ) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  refine ⟨FixedPoints.subfield H ℂ, inferInstance, {}, G, Subfield.subtype _, d,
    fun z hz => ⟨⟨z, fun σ => hz σ σ.2⟩, rfl⟩, fun s => ?_⟩
  exact exists_complex_aut_of_embeddings _ ((Subfield.subtype _).comp s.toRingEquiv.toRingHom)

private theorem ArithmeticThetaSystem.exists_normal_subgroup_fixing_torsion (X : ArithmeticThetaSystem g k ⊤) {n : ℕ} (n₀ : n ≠ 0) :
    ∃ (H : Subgroup (RingAut ℂ)) (_ : H.Normal), H.index ≠ 0 ∧ H.index ≤ ((n * k) ^ (2 * g)).factorial ∧
      ∀ σ ∈ H, ∀ y, n • y = 0 → X.action ⟨σ, trivial⟩ y = y := by
  let T := {y : RatCharSpace (Fin g) ⧸ X.lattice | n • y = 0}
  have : Finite T := Set.finite_of_encard_le_coe (X.torsion_encard_le n₀)
  have card : Nat.card T ≤ (n * k) ^ (2 * g) := by
    have := X.torsion_encard_le n₀
    rw [← Set.Finite.cast_ncard_eq ‹Finite T›] at this
    exact_mod_cast this
  let : MulAction (RingAut ℂ) T :=
    { smul σ y := ⟨X.action ⟨σ, trivial⟩ y.1, (map_nsmul _ _ _).symm.trans (by rw [y.2, map_zero])⟩
      one_smul y := Subtype.ext congr($(map_one X.action) y.1)
      mul_smul σ τ y := Subtype.ext congr($(map_mul X.action ⟨σ, trivial⟩ ⟨τ, trivial⟩) y.1) }
  refine ⟨(MulAction.toPermHom (RingAut ℂ) T).ker, inferInstance, ?_, ?_, fun σ h y hy => congr(($h ⟨y, hy⟩).1)⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le card))

private theorem ArithmeticThetaSystem.exists_scalar_conjugation {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {σ : Γ} {a : RatCharSpace (Fin g)}
    (q : ℕ) (ha : X.action σ a = a) : ∃ c : ℂ, c ≠ 0 ∧ ∀ F F', IsLatticeSection X.Ω X.lattice q F' →
      ConjugateOnRationalClasses σ.1 (X.action σ) F F' → σ.1 (F (withTensor a)) = c * F' (withTensor a) := by
  obtain ⟨n, n₀, hn⟩ : ∃ n ≠ 0, n • a ∈ intLattice (Fin g) := by
    have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : ∃ z : ℤ, m • x = z := by
      obtain ⟨c, rfl⟩ := h
      exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
    refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, LatticeResidues.mem_hom_iff_intertwines.2 ⟨fun i => key _ _ ?_, fun i => key _ _ ?_⟩⟩
    · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
    · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _
  have m₀ : k * n ≠ 0 := mul_ne_zero X.ne_zero n₀
  have m₁ : 2 * (k * n) ≠ 0 := mul_ne_zero two_ne_zero m₀
  obtain ⟨a', h⟩ := exists_labelSymmetry (X := X) σ m₁ a
  have h₁ := HasLabelSymmetry.of_dvd3 m₁ (one_dvd _) h
  rw [HasLabelSymmetry, Nat.cast_one, inv_one, one_smul, one_smul, ha] at h₁
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ X.lattice, a' = a + l := ⟨_, QuotientAddGroup.eq.1 h₁, (add_neg_cancel_left _ _).symm⟩
  refine ⟨(ex ((q : ℝ) * sym (withTensor l) (withTensor a)))⁻¹, inv_ne_zero (PiIExponential.ex_ne_zero _), fun F F' h' c => ?_⟩
  have e : withTensor (a + l) = withTensor a + withTensor l := by ext <;> simp [withTensor]
  rw [conj_eval_of_section h' c m₀ (mul_smul k n a ▸ X.exponent _ hn) h, e, ← congrFun (h'.2 l hl) (withTensor a), translateWitt,
    inv_mul_cancel_left₀ (PiIExponential.ex_ne_zero _)]

theorem ArithmeticThetaSystem.exists_galois_field_sections (X : ArithmeticThetaSystem g k ⊤) (N₀ : N ≠ 0) (hN : Even N) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (i : L →+* ℂ),
      finrank ℚ L ≤ fixedClassDegreeFactorial g k N ∧ Nonempty (X.GaloisSectionData N i) := by
  obtain ⟨H, _, H₀, H₁, fix⟩ := X.exists_normal_subgroup_fixing_torsion (n := 2 * (N ^ 2 * k ^ 2) ^ 2) (by have := X.ne_zero; positivity)
  obtain ⟨L, _, _, G, i, d, mem, ext⟩ := exists_galois_field_of_normal_subgroup H H₀
  obtain ⟨ρ, hρ, -⟩ := X.exists_galois_action N₀ hN
  obtain ⟨σ, σ₁, hσ⟩ : ∃ σ : (L ≃ₐ[ℚ] L) → (⊤ : Subgroup (RingAut ℂ)), σ 1 = 1 ∧ ∀ s x, (σ s).1 (i x) = i (s x) := by
    classical
    choose σ hσ using ext
    refine ⟨fun s => if s = 1 then 1 else ⟨σ s, trivial⟩, by simp, fun s x => ?_⟩
    beta_reduce
    split_ifs with h
    exacts [h ▸ rfl, hσ s x]
  have dual (b : LayeredIndex (Fin g) N) : IsScaledDualVector X.lattice N (hpq2 b) := fun l hl => by
    obtain ⟨z, hz⟩ := LatticeResidues.symplectic_pairing_integral (LatticeResidues.nsmul_torsion_rep_mem N₀ b) (X.le hl)
    exact ⟨z, by
      rw [← hz, hyPolar, hyPolar, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_dotProduct, ← smul_sub, nsmul_eq_mul]⟩
  let x (b : LayeredIndex (Fin g) N) : latticeSectionSpace X.Ω X.lattice (N ^ 2) := ⟨_, scaled_theta_is_lattice_section hN (dual b)⟩
  refine ⟨L, _, _, G, i, d.trans H₁, ⟨⟨fun s b => (ρ (σ s) (x b)).1, fun s b => (ρ (σ s) (x b)).2, fun b a => ?_,
    fun a ha => ?_⟩⟩⟩
  · have e : withTensor (hpq2 b) = point2 b := by ext <;> simp [withTensor, hpq2, point2]
    rw [σ₁, map_one]
    simp [x, scaledTranslatedTheta, translateWitt, trivialAbelianVariety, jetMatrix,    jets_none_eq_theta X.siegelProof.1, e]
  have scale : ∀ τ ∈ H, ∃ c : ℂ, ∀ b, τ ((x b).1 (withTensor a)) = c * (x b).1 (withTensor a) := fun τ hτ => by
    obtain ⟨e, -, he⟩ := exists_eigenvalue_of_fixing_torsion N₀ hN (fix τ hτ)
    obtain ⟨c, -, hc⟩ := exists_scalar_conjugation (N ^ 2) (ha ⟨τ, trivial⟩)
    refine ⟨c * e, fun b => ?_⟩
    exact (hc _ _ (Submodule.smul_mem _ e (x b).2) (he _ (dual b))).trans (mul_assoc _ _ _).symm
  obtain ⟨κ, hKappaNe, hκ⟩ : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b, ∀ τ ∈ H, τ ((x b).1 (withTensor a) / κ) = (x b).1 (withTensor a) / κ := by
    by_cases z : ∀ b, (x b).1 (withTensor a) = 0
    · exact ⟨1, one_ne_zero, fun b τ _ => by rw [z, zero_div, map_zero]⟩
    obtain ⟨b₀, h₀⟩ := not_forall.1 z
    refine ⟨_, h₀, fun b τ hτ => ?_⟩
    obtain ⟨c, hc⟩ := scale τ hτ
    rw [map_div₀, hc, hc, mul_div_mul_left _ _ (left_ne_zero_of_mul (hc b₀ ▸ (map_ne_zero τ).2 h₀))]
  choose p hp using fun b => mem _ (hκ b)
  refine ⟨p, fun s => ?_⟩
  obtain ⟨c, c₀, hc⟩ := exists_scalar_conjugation (N ^ 2) (ha (σ s))
  refine ⟨(σ s).1 κ / c, div_ne_zero ((map_ne_zero _).2 hKappaNe) c₀, funext fun b => ?_⟩
  have k₀ := (map_ne_zero (σ s).1).2 hKappaNe
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
  rw [← hσ, hp, map_div₀, hc _ _ (ρ (σ s) (x b)).2 (hρ _ _)]
  field_simp

end PeriodLatticeRealization
