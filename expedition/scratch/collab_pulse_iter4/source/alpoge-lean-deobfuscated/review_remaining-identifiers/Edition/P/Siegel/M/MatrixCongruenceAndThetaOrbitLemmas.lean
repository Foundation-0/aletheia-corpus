/- Reading edition
Establishes matrix congruence rules, arithmetic action identities, compatibility of
conjugacy with level changes, and a finite closed cover criterion for irreducible sets.
-/

import P.Siegel.L.LieDomainGaloisTransportCriteria

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace CongruenceAndGaloisLifting

def gatherAt (N : ℕ) : MatrixFamily g ℤ →+* MatrixFamily g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem matrix_congr_iff_exists_smul {N : ℕ} {A B : MatrixFamily g ℤ} : CongruentMod N A B ↔ gatherAt N A = gatherAt N B := by
  constructor
  · intro h; ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).2 this).symm
  · intro h i j
    rw [Matrix.sub_apply]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).1 (congrFun (congrFun h i) j).symm

theorem matrix_congr_refl (N : ℕ) (A : MatrixFamily g ℤ) : CongruentMod N A A := matrix_congr_iff_exists_smul.2 rfl
theorem matrix_congr_symm {N : ℕ} {A B : MatrixFamily g ℤ} (h : CongruentMod N A B) : CongruentMod N B A := matrix_congr_iff_exists_smul.2 (matrix_congr_iff_exists_smul.1 h).symm
theorem matrix_congr_trans {N : ℕ} {A B C : MatrixFamily g ℤ} (h : CongruentMod N A B) (h' : CongruentMod N B C) : CongruentMod N A C :=
  matrix_congr_iff_exists_smul.2 ((matrix_congr_iff_exists_smul.1 h).trans (matrix_congr_iff_exists_smul.1 h'))
theorem matrix_congr_of_dvd {N N' : ℕ} {A B : MatrixFamily g ℤ} (d : N ∣ N') (h : CongruentMod N' A B) : CongruentMod N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem congrMod_mul {N : ℕ} {A B C D : MatrixFamily g ℤ} (h : CongruentMod N A B) (h' : CongruentMod N C D) : CongruentMod N (A * C) (B * D) := by
  rw [matrix_congr_iff_exists_smul] at *; rw [map_mul, map_mul, h, h']

theorem rat_matrix_mul (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem rat_matrix_one : intToRat (1 : MatrixFamily g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem rat_matrix_neg (A : MatrixFamily g ℤ) : intToRat (-A) = -intToRat A := by ext i j; simp [intToRat]
theorem symplectic_val_mul_inv (γ : SubFamily g) : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
theorem symplectic_inv_mul_val (γ : SubFamily g) : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
theorem rat_matrix_inv (γ : SubFamily g) : (intToRat γ.1)⁻¹ = intToRat (γ⁻¹).1 :=
  Matrix.inv_eq_right_inv (by rw [← rat_matrix_mul, symplectic_val_mul_inv, rat_matrix_one])

section
variable (h2 : GramDeterminantBounds)
include h2
theorem arithmetic_action_of_mem (γ : MatrixFamily g ℤ) : act2 γ = rationalSymplecticAction (intToRat γ) := funext fun τ => (h2 g).1 γ τ
theorem arithmeticAction_mem_of_terms (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 γ.1 τ ∈ siegelProof g := by
  rw [arithmetic_action_of_mem h2]; exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1
theorem arithmeticAction_mul_apply (δ γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 (δ * γ).1 τ = act2 δ.1 (act2 γ.1 τ) := by
  simp only [arithmetic_action_of_mem h2]
  have : intToRat (δ * γ).1 = intToRat δ.1 * intToRat γ.1 := rat_matrix_mul _ _
  rw [this]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.2 _ ((h2 g).2.1 δ).1
theorem arithmeticAction_one_apply (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  rw [arithmetic_action_of_mem h2]
  have : intToRat (1 : SubFamily g).1 = 1 := rat_matrix_one
  rw [this]; exact ((h2 g).2.2.1 τ).1
theorem action_inv_action3 (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 (γ⁻¹).1 (act2 γ.1 τ) = τ := by
  rw [← arithmeticAction_mul_apply h2 _ _ h, inv_mul_cancel, arithmeticAction_one_apply h2]
theorem arithmetic_action_inv_apply2 (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 γ.1 (act2 (γ⁻¹).1 τ) = τ := by
  rw [← arithmeticAction_mul_apply h2 _ _ h, mul_inv_cancel, arithmeticAction_one_apply h2]
theorem exists_congr_one_same_action {K : ℕ} (ε : SubFamily g) (h : CongruentMod K ε.1 1 ∨ CongruentMod K ε.1 (-1)) :
    ∃ ε' : SubFamily g, CongruentMod K ε'.1 1 ∧ ∀ τ ∈ siegelProof g, act2 ε'.1 τ = act2 ε.1 τ := by
  rcases h with h | h
  · exact ⟨ε, h, fun _ _ => rfl⟩
  · let m : SubFamily g := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
    refine ⟨m * ε, ?_, fun τ hτ => ?_⟩
    · have := congrMod_mul (matrix_congr_refl K (-1 : MatrixFamily g ℤ)) h
      rw [neg_mul_neg, one_mul] at this
      exact this
    · rw [arithmeticAction_mul_apply h2 _ _ hτ, arithmetic_action_of_mem h2 m.1]
      have : intToRat m.1 = -1 := by rw [← rat_matrix_one, ← rat_matrix_neg]
      rw [this]; exact ((h2 g).2.2.1 _).2
theorem image_action_mul (δ γ : SubFamily g) {X : Set (CoordinateFamily g)} (h : X ⊆ siegelProof g) :
    act2 (δ * γ).1 '' X = act2 δ.1 '' (act2 γ.1 '' X) := by
  rw [Set.image_image]; exact Set.image_congr fun τ hτ => arithmeticAction_mul_apply h2 _ _ (h hτ)
theorem image_action_one (X : Set (CoordinateFamily g)) : act2 (1 : SubFamily g).1 '' X = X := by
  rw [Set.image_congr fun τ _ => arithmeticAction_one_apply h2 τ, Set.image_id']
theorem image_subset_invariant (γ : SubFamily g) {X : Set (CoordinateFamily g)} (h : X ⊆ siegelProof g) : act2 γ.1 '' X ⊆ siegelProof g := by
  rintro _ ⟨τ, hτ, rfl⟩; exact arithmeticAction_mem_of_terms h2 γ (h hτ)
theorem image_eq_of_inv_image {γ : SubFamily g} {X Y : Set (CoordinateFamily g)} (h : X ⊆ siegelProof g) (e : act2 γ.1 '' X = Y) :
    act2 (γ⁻¹).1 '' Y = X := by
  rw [← e, ← image_action_mul h2 _ _ h, inv_mul_cancel, image_action_one h2]
theorem subset_arithmetic_saturation (Γ : Subgroup (SubFamily g)) (X : Set (CoordinateFamily g)) : X ⊆ orbitSet Γ X :=
  fun τ h => ⟨1, Γ.one_mem, τ, h, (arithmeticAction_one_apply h2 τ).symm⟩
theorem orbit_image_eq {Γ : Subgroup (SubFamily g)} {γ : SubFamily g} (hγ : γ ∈ Γ) {X : Set (CoordinateFamily g)} (h : X ⊆ siegelProof g) :
    orbitSet Γ (act2 γ.1 '' X) = orbitSet Γ X := by
  ext τ; constructor
  · rintro ⟨δ, hδ, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨δ * γ, Γ.mul_mem hδ hγ, y, hy, (arithmeticAction_mul_apply h2 _ _ (h hy)).symm⟩
  · rintro ⟨δ, hδ, y, hy, rfl⟩
    refine ⟨δ * γ⁻¹, Γ.mul_mem hδ (Γ.inv_mem hγ), _, ⟨y, hy, rfl⟩, ?_⟩
    rw [← arithmeticAction_mul_apply h2 _ _ (h hy), inv_mul_cancel_right]
theorem finite_translate_orbits (Γ : Subgroup (SubFamily g)) (hΓ : Γ.FiniteIndex) {X : Set (CoordinateFamily g)} (h : X ⊆ siegelProof g) :
    {Z | ∃ γ : SubFamily g, Z = orbitSet Γ (act2 γ.1 '' X)}.Finite := by
  refine (Set.finite_range fun q : SubFamily g ⧸ Γ => orbitSet Γ (act2 (q.out⁻¹).1 '' X)).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Γ γ⁻¹
  refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
  simp only [hδ, _root_.mul_inv_rev, inv_inv]
  rw [image_action_mul h2 _ _ h, orbit_image_eq h2 (Γ.inv_mem δ.2) (image_subset_invariant h2 γ h)]
theorem move (h12 : LieDomainTransportByIsomorphism) (γ : SubFamily g) (𝔩 : Lie g) : ∃ liePrime : Lie g, HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime ∧
    Module.finrank ℚ liePrime = Module.finrank ℚ 𝔩 ∧ ∀ τ ∈ siegelProof g, (TorsionMatrixCompatibility 𝔩 τ → TorsionMatrixCompatibility liePrime (act2 γ.1 τ)) ∧
      (IsMinimalLie 𝔩 τ → IsMinimalLie liePrime (act2 γ.1 τ)) ∧ act2 γ.1 '' lieLocus 𝔩 τ = lieLocus liePrime (act2 γ.1 τ) ∧
      hFinMod liePrime (act2 γ.1 τ) = hFinMod 𝔩 τ := by
  obtain ⟨a, -, c⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨liePrime, h⟩ := a 𝔩
  obtain ⟨c1, -, hC2⟩ := c 𝔩 liePrime h
  refine ⟨liePrime, h, c1, fun τ hτ => ?_⟩
  rw [arithmetic_action_of_mem h2]
  exact ⟨(hC2 τ hτ).1, (hC2 τ hτ).2.1, (hC2 τ hτ).2.2.2⟩
end

theorem orbit_hull_mono (Γ : Subgroup (SubFamily g)) {X Y : Set (CoordinateFamily g)} (h : X ⊆ Y) : orbitSet Γ X ⊆ orbitSet Γ Y := by
  rintro _ ⟨γ, hγ, y, hy, rfl⟩; exact ⟨γ, hγ, y, h hy, rfl⟩
theorem lie_domain_subset_siegel (𝔩 : Lie g) (τ : CoordinateFamily g) : lieLocus 𝔩 τ ⊆ siegelProof g := fun _ h => h.1

theorem galois_transport_postcompose (h4 : GaloisCompositionAndLevelFourAction) {ρ : ℂ ≃+* ℂ} {a b : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (m : GaloisCompatibleData ρ a b u) (δ : SubFamily g)
    (h : CongruentMod 4 δ.1 1 ∨ CongruentMod 4 δ.1 (-1)) : GaloisCompatibleData ρ a (act2 δ.1 b) fun N => δ.1 * u N :=
  (h4 g).1 ρ (RingEquiv.refl ℂ) a b _ u _ m ((h4 g).2 δ b m.tgt h)
theorem galois_transport_precompose (h4 : GaloisCompositionAndLevelFourAction) {ρ : ℂ ≃+* ℂ} {a b : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (ha : a ∈ siegelProof g) (δ : SubFamily g)
    (h : CongruentMod 4 δ.1 1 ∨ CongruentMod 4 δ.1 (-1)) (m : GaloisCompatibleData ρ (act2 δ.1 a) b u) : GaloisCompatibleData ρ a b fun N => u N * δ.1 :=
  (h4 g).1 (RingEquiv.refl ℂ) ρ a _ b _ u ((h4 g).2 δ a ha h) m
theorem conj_level_of_dvd {ρ : ℂ ≃+* ℂ} {a b x y : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (m : GaloisCompatibleData ρ a b u) {N N' : ℕ} (h0 : 0 < N')
    (d : N ∣ N') (h : IsConjugateAtLevel ρ u N' x y) : IsConjugateAtLevel ρ u N x y := by
  obtain ⟨v, mv, c⟩ := h
  exact ⟨v, mv, matrix_congr_trans (mv.action_entry_compatible N N' h0 d) (matrix_congr_trans (matrix_congr_of_dvd d c) (matrix_congr_symm (m.action_entry_compatible N N' h0 d)))⟩
theorem conjugate_at_level_of_transport {ρ : ℂ ≃+* ℂ} {a b : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (m : GaloisCompatibleData ρ a b u) (N : ℕ) : IsConjugateAtLevel ρ u N a b :=
  ⟨u, m, matrix_congr_refl _ _⟩

theorem theta_group_congr_sign_two_mul_level {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (l : GradingRep g M 𝒯) {γ : SubFamily g} (h : γ ∈ diagonal_equalizer_stable g M) :
    CongruentMod (2 * M) γ.1 1 ∨ CongruentMod (2 * M) γ.1 (-1) := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, b⟩ := l
  exact b.hLiftCongr γ h
theorem theta_group_congr_sign_four {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (l : GradingRep g M 𝒯) {γ : SubFamily g} (h : γ ∈ diagonal_equalizer_stable g M) :
    CongruentMod 4 γ.1 1 ∨ CongruentMod 4 γ.1 (-1) :=
  (theta_group_congr_sign_two_mul_level l h).imp (matrix_congr_of_dvd (l.2.1.mul_left 2)) (matrix_congr_of_dvd (l.2.1.mul_left 2))

theorem exists_uniform_witness_of_dvd_mono {α : Type} {𝒳 : Set α} (f : 𝒳.Finite) (P : α → ℕ → Prop)
    (hP : ∀ Y n n', 0 < n' → n ∣ n' → P Y n' → P Y n) (h : ∀ n, 0 < n → ∃ Y ∈ 𝒳, P Y n) :
    ∃ Y ∈ 𝒳, ∀ n, 0 < n → P Y n := by
  by_contra hc
  have : ∀ Y, ∃ n, 0 < n ∧ (Y ∈ 𝒳 → ¬ P Y n) := fun Y => by
    by_contra h'
    push Not at h'
    exact hc ⟨Y, (h' 1 one_pos).1, fun n hn => (h' n hn).2⟩
  choose n hn using this
  have hp : 0 < ∏ Y ∈ f.toFinset, n Y := Finset.prod_pos fun Y _ => (hn Y).1
  obtain ⟨Y, hY, hYDvd⟩ := h _ hp
  exact (hn Y).2 hY (hP Y _ _ hp (Finset.dvd_prod_of_mem n (f.mem_toFinset.2 hY)) hYDvd)

theorem const_one_mem_thetaForms (M : ℕ) : (fun _ => 1 : CoordinateFamily g → ℂ) ∈ thetaForms M :=
  ⟨0, 1, isHomogeneous_one _ _, fun _ => trivial, by simp⟩
theorem theta_forms_mul_mem {M : ℕ} {f f' : CoordinateFamily g → ℂ} (h : f ∈ thetaForms M) (h' : f' ∈ thetaForms M) :
    (fun τ => f τ * f' τ) ∈ thetaForms M := by
  obtain ⟨k, P, hP, -, rfl⟩ := h
  obtain ⟨k', P', hP', -, rfl⟩ := h'
  exact ⟨k + k', P * P', hP.mul hP', fun _ => trivial, by simp⟩
theorem closed_zero_locus_of_mem {𝓕 : Set (CoordinateFamily g → ℂ)} {f : CoordinateFamily g → ℂ} (h : f ∈ 𝓕) : Closed2 𝓕 {τ ∈ siegelProof g | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem subset_of_closed7 {𝓕 : Set (CoordinateFamily g → ℂ)} {W : Set (CoordinateFamily g)} (h : Closed2 𝓕 W) : W ⊆ siegelProof g := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1

theorem subset_member_of_finite_closed_cover {M : ℕ} {B : Set (CoordinateFamily g)} (hB : B ⊆ siegelProof g) (ne : B.Nonempty)
    (exists_torsion_mul_eval_ne_zero : ∀ f ∈ thetaForms M, ∀ f' ∈ thetaForms M, (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) {𝒞 : Set (Set (CoordinateFamily g))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, Closed2 (thetaForms M) Y) (cast_val_of_dvd : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra hc
  have hc' : ∀ Y ∈ 𝒞, ¬ B ⊆ Y := fun Y hY h => hc ⟨Y, hY, h⟩
  have key : ∃ f ∈ thetaForms M, (∀ Y ∈ 𝒞, ∀ τ ∈ Y, f τ = 0) ∧ ¬ ∀ τ ∈ B, f τ = 0 := by
    clear cast_val_of_dvd hc
    induction 𝒞, fin using Set.Finite.induction_on with
    | empty => exact ⟨_, const_one_mem_thetaForms M, by simp, fun h => one_ne_zero (h _ ne.some_mem)⟩
    | @insert Y s _ _ ih =>
      obtain ⟨f, hf, hAtZero3, f1⟩ := ih (fun Z hDataZ => cl Z (Set.mem_insert_of_mem _ hDataZ))
        (fun Z hDataZ => hc' Z (Set.mem_insert_of_mem _ hDataZ))
      obtain ⟨T, hT, e⟩ := cl Y (Set.mem_insert _ _)
      have : ∃ f' ∈ T, ¬ ∀ τ ∈ B, f' τ = 0 := by
        by_contra h
        push Not at h
        exact hc' Y (Set.mem_insert _ _) fun τ hτ => e ▸ ⟨hB hτ, fun f' hf' => h f' hf' τ hτ⟩
      obtain ⟨f', hf', f2⟩ := this
      refine ⟨_, theta_forms_mul_mem hf (hT hf'), ?_, fun h => (exists_torsion_mul_eval_ne_zero f hf f' (hT hf') h).elim f1 f2⟩
      rintro Z (rfl | hDataZ) τ hτ
      · rw [e] at hτ; simp [hτ.2 f' hf']
      · simp [hAtZero3 Z hDataZ τ hτ]
  obtain ⟨f, -, hAtZero3, f1⟩ := key
  exact f1 fun τ hτ => let ⟨Y, hY, h⟩ := cast_val_of_dvd hτ; hAtZero3 Y hY τ h

end CongruenceAndGaloisLifting
end Siegel2
