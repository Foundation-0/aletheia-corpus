import ZilberPink.Siegel.AlgebraicityStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace P1

def rd (N : ℕ) : Mat g ℤ →+* Mat g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem cong_iff {N : ℕ} {A B : Mat g ℤ} : Cong N A B ↔ rd N A = rd N B := by
  constructor
  · intro h; ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).2 this).symm
  · intro h i j
    rw [Matrix.sub_apply]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).1 (congrFun (congrFun h i) j).symm

theorem cong_refl (N : ℕ) (A : Mat g ℤ) : Cong N A A := cong_iff.2 rfl
theorem cong_symm {N : ℕ} {A B : Mat g ℤ} (h : Cong N A B) : Cong N B A := cong_iff.2 (cong_iff.1 h).symm
theorem cong_trans {N : ℕ} {A B C : Mat g ℤ} (h : Cong N A B) (h' : Cong N B C) : Cong N A C :=
  cong_iff.2 ((cong_iff.1 h).trans (cong_iff.1 h'))
theorem cong_dvd {N N' : ℕ} {A B : Mat g ℤ} (d : N ∣ N') (h : Cong N' A B) : Cong N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem cong_mul {N : ℕ} {A B C D : Mat g ℤ} (h : Cong N A B) (h' : Cong N C D) : Cong N (A * C) (B * D) := by
  rw [cong_iff] at *; rw [map_mul, map_mul, h, h']

theorem toQ_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem toQ_one : toQ (1 : Mat g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem toQ_neg (A : Mat g ℤ) : toQ (-A) = -toQ A := by ext i j; simp [toQ]
theorem symplectic_val_mul_inv₂ (γ : Sp g) : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
theorem symplectic_inv_mul_val (γ : Sp g) : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
theorem toQ_inv (γ : Sp g) : (toQ γ.1)⁻¹ = toQ (γ⁻¹).1 :=
  Matrix.inv_eq_right_inv (by rw [← toQ_mul, symplectic_val_mul_inv₂, toQ_one])

section
variable (h2 : L2)
include h2
theorem act_eq (γ : Mat g ℤ) : act γ = rationalSiegelAction (toQ γ) := funext fun τ => (h2 g).1 γ τ
theorem act_mem (γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) : act γ.1 τ ∈ siegel g := by
  rw [act_eq h2]; exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1
theorem act_mul (δ γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) : act (δ * γ).1 τ = act δ.1 (act γ.1 τ) := by
  simp only [act_eq h2]
  have : toQ (δ * γ).1 = toQ δ.1 * toQ γ.1 := toQ_mul _ _
  rw [this]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.2 _ ((h2 g).2.1 δ).1
theorem act_one (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  rw [act_eq h2]
  have : toQ (1 : Sp g).1 = 1 := toQ_one
  rw [this]; exact ((h2 g).2.2.1 τ).1
theorem inv_act (γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) : act (γ⁻¹).1 (act γ.1 τ) = τ := by
  rw [← act_mul h2 _ _ h, inv_mul_cancel, act_one h2]
theorem act_inv (γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) : act γ.1 (act (γ⁻¹).1 τ) = τ := by
  rw [← act_mul h2 _ _ h, mul_inv_cancel, act_one h2]
theorem pos_rep {K : ℕ} (ε : Sp g) (h : Cong K ε.1 1 ∨ Cong K ε.1 (-1)) :
    ∃ ε' : Sp g, Cong K ε'.1 1 ∧ ∀ τ ∈ siegel g, act ε'.1 τ = act ε.1 τ := by
  rcases h with h | h
  · exact ⟨ε, h, fun _ _ => rfl⟩
  · let m : Sp g := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
    refine ⟨m * ε, ?_, fun τ hτ => ?_⟩
    · have := cong_mul (cong_refl K (-1 : Mat g ℤ)) h
      rw [neg_mul_neg, one_mul] at this
      exact this
    · rw [act_mul h2 _ _ hτ, act_eq h2 m.1]
      have : toQ m.1 = -1 := by rw [← toQ_one, ← toQ_neg]
      rw [this]; exact ((h2 g).2.2.1 _).2
theorem img_mul (δ γ : Sp g) {X : Set (Pt g)} (h : X ⊆ siegel g) :
    act (δ * γ).1 '' X = act δ.1 '' (act γ.1 '' X) := by
  rw [Set.image_image]; exact Set.image_congr fun τ hτ => act_mul h2 _ _ (h hτ)
theorem img_one (X : Set (Pt g)) : act (1 : Sp g).1 '' X = X := by
  rw [Set.image_congr fun τ _ => act_one h2 τ, Set.image_id']
theorem img_sub (γ : Sp g) {X : Set (Pt g)} (h : X ⊆ siegel g) : act γ.1 '' X ⊆ siegel g := by
  rintro _ ⟨τ, hτ, rfl⟩; exact act_mem h2 γ (h hτ)
theorem img_inv {γ : Sp g} {X Y : Set (Pt g)} (h : X ⊆ siegel g) (e : act γ.1 '' X = Y) :
    act (γ⁻¹).1 '' Y = X := by
  rw [← e, ← img_mul h2 _ _ h, inv_mul_cancel, img_one h2]
theorem sub_orb (Γ : Subgroup (Sp g)) (X : Set (Pt g)) : X ⊆ orb Γ X :=
  fun τ h => ⟨1, Γ.one_mem, τ, h, (act_one h2 τ).symm⟩
theorem orb_img {Γ : Subgroup (Sp g)} {γ : Sp g} (hγ : γ ∈ Γ) {X : Set (Pt g)} (h : X ⊆ siegel g) :
    orb Γ (act γ.1 '' X) = orb Γ X := by
  ext τ; constructor
  · rintro ⟨δ, hδ, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨δ * γ, Γ.mul_mem hδ hγ, y, hy, (act_mul h2 _ _ (h hy)).symm⟩
  · rintro ⟨δ, hδ, y, hy, rfl⟩
    refine ⟨δ * γ⁻¹, Γ.mul_mem hδ (Γ.inv_mem hγ), _, ⟨y, hy, rfl⟩, ?_⟩
    rw [← act_mul h2 _ _ (h hy), inv_mul_cancel_right]
theorem fin_orb (Γ : Subgroup (Sp g)) (hΓ : Γ.FiniteIndex) {X : Set (Pt g)} (h : X ⊆ siegel g) :
    {Z | ∃ γ : Sp g, Z = orb Γ (act γ.1 '' X)}.Finite := by
  refine (Set.finite_range fun q : Sp g ⧸ Γ => orb Γ (act (q.out⁻¹).1 '' X)).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Γ γ⁻¹
  refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
  simp only [hδ, _root_.mul_inv_rev, inv_inv]
  rw [img_mul h2 _ _ h, orb_img h2 (Γ.inv_mem δ.2) (img_sub h2 γ h)]
theorem move (h12 : LieTransportOfStructure) (γ : Sp g) (𝔩 : Lie g) : ∃ 𝔩' : Lie g, IsConjugateLieAlgebra (toQ γ.1) 𝔩 𝔩' ∧
    Module.finrank ℚ 𝔩' = Module.finrank ℚ 𝔩 ∧ ∀ τ ∈ siegel g, (Nor 𝔩 τ → Nor 𝔩' (act γ.1 τ)) ∧
      (Tight 𝔩 τ → Tight 𝔩' (act γ.1 τ)) ∧ act γ.1 '' ws 𝔩 τ = ws 𝔩' (act γ.1 τ) ∧
      md 𝔩' (act γ.1 τ) = md 𝔩 τ := by
  obtain ⟨a, -, c⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩', h⟩ := a 𝔩
  obtain ⟨c1, -, c3⟩ := c 𝔩 𝔩' h
  refine ⟨𝔩', h, c1, fun τ hτ => ?_⟩
  rw [act_eq h2]
  exact ⟨(c3 τ hτ).1, (c3 τ hτ).2.1, (c3 τ hτ).2.2.2⟩
end

theorem orb_mono (Γ : Subgroup (Sp g)) {X Y : Set (Pt g)} (h : X ⊆ Y) : orb Γ X ⊆ orb Γ Y := by
  rintro _ ⟨γ, hγ, y, hy, rfl⟩; exact ⟨γ, hγ, y, h hy, rfl⟩
theorem weaklySpecial_subset_siegel (𝔩 : Lie g) (τ : Pt g) : ws 𝔩 τ ⊆ siegel g := fun _ h => h.1

theorem mark_post (h4 : GaloisMarkingComposition) {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → Mat g ℤ} (m : Mark ρ a b u) (δ : Sp g)
    (h : Cong 4 δ.1 1 ∨ Cong 4 δ.1 (-1)) : Mark ρ a (act δ.1 b) fun N => δ.1 * u N :=
  (h4 g).1 ρ (RingEquiv.refl ℂ) a b _ u _ m ((h4 g).2 δ b m.tgt h)
theorem mark_pre (h4 : GaloisMarkingComposition) {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → Mat g ℤ} (ha : a ∈ siegel g) (δ : Sp g)
    (h : Cong 4 δ.1 1 ∨ Cong 4 δ.1 (-1)) (m : Mark ρ (act δ.1 a) b u) : Mark ρ a b fun N => u N * δ.1 :=
  (h4 g).1 (RingEquiv.refl ℂ) ρ a _ b _ u ((h4 g).2 δ a ha h) m
theorem markedCongruent_of_dvd {ρ : ℂ ≃+* ℂ} {a b x y : Pt g} {u : ℕ → Mat g ℤ} (m : Mark ρ a b u) {N N' : ℕ} (h0 : 0 < N')
    (d : N ∣ N') (h : MarkedCongruent ρ u N' x y) : MarkedCongruent ρ u N x y := by
  obtain ⟨v, mv, c⟩ := h
  exact ⟨v, mv, cong_trans (mv.coh N N' h0 d) (cong_trans (cong_dvd d c) (cong_symm (m.coh N N' h0 d)))⟩
theorem markedCongruent_of_mark {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → Mat g ℤ} (m : Mark ρ a b u) (N : ℕ) : MarkedCongruent ρ u N a b :=
  ⟨u, m, cong_refl _ _⟩

theorem lvl_cong {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (l : Lvl g M 𝒯) {γ : Sp g} (h : γ ∈ stab g M) :
    Cong (2 * M) γ.1 1 ∨ Cong (2 * M) γ.1 (-1) := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, b⟩ := l
  exact b.cong γ h
theorem lvl_four {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (l : Lvl g M 𝒯) {γ : Sp g} (h : γ ∈ stab g M) :
    Cong 4 γ.1 1 ∨ Cong 4 γ.1 (-1) :=
  (lvl_cong l h).imp (cong_dvd (l.2.1.mul_left 2)) (cong_dvd (l.2.1.mul_left 2))

theorem pigeon {α : Type} {𝒳 : Set α} (f : 𝒳.Finite) (P : α → ℕ → Prop)
    (hP : ∀ Y n n', 0 < n' → n ∣ n' → P Y n' → P Y n) (h : ∀ n, 0 < n → ∃ Y ∈ 𝒳, P Y n) :
    ∃ Y ∈ 𝒳, ∀ n, 0 < n → P Y n := by
  by_contra hc
  have : ∀ Y, ∃ n, 0 < n ∧ (Y ∈ 𝒳 → ¬ P Y n) := fun Y => by
    by_contra h'
    push Not at h'
    exact hc ⟨Y, (h' 1 one_pos).1, fun n hn => (h' n hn).2⟩
  choose n hn using this
  have hp : 0 < ∏ Y ∈ f.toFinset, n Y := Finset.prod_pos fun Y _ => (hn Y).1
  obtain ⟨Y, hY, hPY⟩ := h _ hp
  exact (hn Y).2 hY (hP Y _ _ hp (Finset.dvd_prod_of_mem n (f.mem_toFinset.2 hY)) hPY)

theorem one_form (M : ℕ) : (fun _ => 1 : Pt g → ℂ) ∈ thForms M :=
  ⟨0, 1, isHomogeneous_one _ _, fun _ => trivial, by simp⟩
theorem mul_form {M : ℕ} {f f' : Pt g → ℂ} (h : f ∈ thForms M) (h' : f' ∈ thForms M) :
    (fun τ => f τ * f' τ) ∈ thForms M := by
  obtain ⟨k, P, hP, -, rfl⟩ := h
  obtain ⟨k', P', hP', -, rfl⟩ := h'
  exact ⟨k + k', P * P', hP.mul hP', fun _ => trivial, by simp⟩
theorem closed_zero {𝓕 : Set (Pt g → ℂ)} {f : Pt g → ℂ} (h : f ∈ 𝓕) : Closed 𝓕 {τ ∈ siegel g | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem closed_sub {𝓕 : Set (Pt g → ℂ)} {W : Set (Pt g)} (h : Closed 𝓕 W) : W ⊆ siegel g := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1

theorem irr_cover {M : ℕ} {B : Set (Pt g)} (hB : B ⊆ siegel g) (ne : B.Nonempty)
    (irr : ∀ f ∈ thForms M, ∀ f' ∈ thForms M, (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) {𝒞 : Set (Set (Pt g))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, Closed (thForms M) Y) (cov : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra hc
  have hc' : ∀ Y ∈ 𝒞, ¬ B ⊆ Y := fun Y hY h => hc ⟨Y, hY, h⟩
  have key : ∃ f ∈ thForms M, (∀ Y ∈ 𝒞, ∀ τ ∈ Y, f τ = 0) ∧ ¬ ∀ τ ∈ B, f τ = 0 := by
    clear cov hc
    induction 𝒞, fin using Set.Finite.induction_on with
    | empty => exact ⟨_, one_form M, by simp, fun h => one_ne_zero (h _ ne.some_mem)⟩
    | @insert Y s _ _ ih =>
      obtain ⟨f, hf, f0, f1⟩ := ih (fun Z hZ => cl Z (Set.mem_insert_of_mem _ hZ))
        (fun Z hZ => hc' Z (Set.mem_insert_of_mem _ hZ))
      obtain ⟨T, hT, e⟩ := cl Y (Set.mem_insert _ _)
      have : ∃ f' ∈ T, ¬ ∀ τ ∈ B, f' τ = 0 := by
        by_contra h
        push Not at h
        exact hc' Y (Set.mem_insert _ _) fun τ hτ => e ▸ ⟨hB hτ, fun f' hf' => h f' hf' τ hτ⟩
      obtain ⟨f', hf', f2⟩ := this
      refine ⟨_, mul_form hf (hT hf'), ?_, fun h => (irr f hf f' (hT hf') h).elim f1 f2⟩
      rintro Z (rfl | hZ) τ hτ
      · rw [e] at hτ; simp [hτ.2 f' hf']
      · simp [f0 Z hZ τ hτ]
  obtain ⟨f, -, f0, f1⟩ := key
  exact f1 fun τ hτ => let ⟨Y, hY, h⟩ := cov hτ; f0 Y hY τ h

end P1
end SiegelZilberPink
