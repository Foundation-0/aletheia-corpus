/- Reading edition
Characterizes closed sets by separating functions and uses projective preimages and
saturated images to transfer optimality and finiteness conclusions under additional
hypotheses.
-/

import P.MixedShimura.H.HypothesisBundlesAndAssembly
import P.Siegel.T.ThetaPeriodicityAndCongruenceTransfer

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
theorem eq_zero_iff_of_proportional {f : A → ℂ} (hf : f ∈ F.coordForm θ) {a b : A} (h : NonzeroScalarProportional (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  have : eval (θ b) P = s ^ k * eval (θ a) P := by rw [e]; exact CongruenceAndGaloisLifting.evalTwo_smul_of_isHomogeneous hP (RingHom.id ℂ) s (θ a)
  simp [this, hs]
omit [Fintype κ] in
theorem closed_subset_ambient {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1
theorem mem_closed_of_proportional {W : Set A} (h : F.Closed2 X (F.coordForm θ) W) {a b : A} (ha : a ∈ X) (hb : b ∈ X) (p : NonzeroScalarProportional (θ a) (θ b)) :
    b ∈ W ↔ a ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  simp only [Set.mem_ofPred_eq, ha, hb, true_and]
  exact forall₂_congr fun f hf => eq_zero_iff_of_proportional (hT hf) p
omit [Fintype κ] in
theorem proportional_refl (x : κ → ℂ) : NonzeroScalarProportional x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
omit [Fintype κ] in
theorem closed_of_separating_functions {𝓕 : Set (A → ℂ)} {W : Set A} (s : W ⊆ X)
    (h : ∀ p ∈ X, p ∉ W → ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0) : F.Closed2 X 𝓕 W :=
  ⟨{f ∈ 𝓕 | ∀ q ∈ W, f q = 0}, fun _ h => h.1, Set.ext fun p => ⟨fun m => ⟨s m, fun _ hf => hf.2 p m⟩, fun m =>
    by_contra fun n => let ⟨f, a, b, c⟩ := h p m.1 n; c (m.2 f ⟨a, b⟩)⟩⟩
omit [Fintype κ] in
theorem exists_separator_of_closed {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.Closed2 X 𝓕 W) {p : A} (hp : p ∈ X) (n : p ∉ W) :
    ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := h
  by_contra c
  exact n ⟨hp, fun f hf => by_contra fun z => c ⟨f, hT hf, fun q hq => hq.2 f hf, z⟩⟩
theorem inter_linear_conditions (ne : ∀ p ∈ X, θ p ≠ 0) {p : A} (hp : p ∈ X) : F.Closed2 X (F.coordForm θ) {q ∈ X | NonzeroScalarProportional (θ p) (θ q)} := by
  refine closed_of_separating_functions (fun _ h => h.1) fun q hq n => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne p hp)
  have : ∃ j, θ p i * θ q j - θ p j * θ q i ≠ 0 := by
    by_contra c
    push Not at c
    have e : θ q = (θ q i / θ p i) • θ p := funext fun j => by
      have h0 : θ p i ≠ 0 := hi
      rw [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination c j
    exact n ⟨hq, _, fun z => ne q hq (by rw [e, z, zero_smul]), e⟩
  obtain ⟨j, hj⟩ := this
  refine ⟨_, ⟨1, C (θ p i) * MvPolynomial.X j - C (θ p j) * MvPolynomial.X i,
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun _ => trivial, rfl⟩, ?_, by simpa using hj⟩
  rintro t ⟨-, s, -, e⟩
  simp [e]; ring
theorem closed_preimage_scaled_reindex {a : A → A} (m : ∀ p ∈ X, a p ∈ X) (ζ : κ → ℂ) (π : κ → κ)
    (h : ∀ p ∈ X, NonzeroScalarProportional (fun k => ζ k * θ p (π k)) (θ (a p))) {W : Set A} (c : F.Closed2 X (F.coordForm θ) W) :
    F.Closed2 X (F.coordForm θ) {p ∈ X | a p ∈ W} := by
  refine closed_of_separating_functions (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := exists_separator_of_closed c (m p hp) fun h => n ⟨hp, h⟩
  have e : ∀ q ∈ X, eval (θ (a q)) P = 0 ↔ eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = 0 := by
    intro q hq
    obtain ⟨s, hs, e⟩ := h q hq
    have e1 : eval (θ (a q)) P = s ^ k * eval (fun k => ζ k * θ q (π k)) P := by
      rw [e]; exact CongruenceAndGaloisLifting.evalTwo_smul_of_isHomogeneous hP (RingHom.id ℂ) s _
    have e2 : eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = eval (fun k => ζ k * θ q (π k)) P := by
      rw [eval₂_comp_left, eval, coe_eval₂Hom]
      congr 1
      · ext r; simp
      · funext c; simp
    simp [e1, e2, hs]
  exact ⟨_, ⟨1 * k, _, hP.eval₂ _ _ (fun r => isHomogeneous_C _ _) fun c => isHomogeneous_C_mul_X _ _,
    fun _ => trivial, rfl⟩, fun q hq => (e q hq.1).1 (z _ hq.2), fun h => nz ((e p hp).2 h)⟩
end

section
variable {A A' κ : Type} [Fintype κ] {X : Set A} (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A')
def up (W : Set A) : Set A' := {T ∈ X' | ∃ p ∈ W, NonzeroScalarProportional (θ (σ p)) (θ T)}
variable {X' θ σ}
omit [Fintype κ] in
theorem dropUnit (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.Closed2 X' (F.coordForm θ) W') :
    F.Closed2 X (F.coordForm fun p => θ (σ p)) {p ∈ X | σ p ∈ W'} := by
  refine closed_of_separating_functions (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := exists_separator_of_closed c (m p hp) fun h => n ⟨hp, h⟩
  exact ⟨_, ⟨k, P, hP, fun _ => trivial, rfl⟩, fun q hq => z _ hq.2, nz⟩
theorem mem_up_iff (m : ∀ p ∈ X, σ p ∈ X') {W : Set A} (c : F.Closed2 X (F.coordForm fun p => θ (σ p)) W) {p : A} (hp : p ∈ X) :
    σ p ∈ up X' θ σ W ↔ p ∈ W :=
  ⟨fun ⟨_, _, hq, h⟩ => (mem_closed_of_proportional c (closed_subset_ambient c hq) hp h).2 hq, fun h => ⟨m p hp, p, h, proportional_refl _⟩⟩
theorem up_preimage_eq_of_subset (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.Closed2 X' (F.coordForm θ) W') (s : W' ⊆ up X' θ σ X) :
    up X' θ σ {p ∈ X | σ p ∈ W'} = W' :=
  Set.ext fun T => ⟨fun ⟨a, p, hp, h⟩ => (mem_closed_of_proportional c (m p hp.1) a h).2 hp.2, fun h =>
    let ⟨a, p, hp, e⟩ := s h; ⟨a, p, ⟨hp, (mem_closed_of_proportional c (m p hp) a e).1 h⟩, e⟩⟩
theorem closed_up_of_closed_image (hClosedSet : F.Closed2 X' (F.coordForm θ) (up X' θ σ X)) {W : Set A}
    (c : F.Closed2 X (F.coordForm fun p => θ (σ p)) W) : F.Closed2 X' (F.coordForm θ) (up X' θ σ W) := by
  refine closed_of_separating_functions (fun _ h => h.1) fun T hT n => ?_
  by_cases h : T ∈ up X' θ σ X
  · obtain ⟨-, p, hp, e⟩ := h
    obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := exists_separator_of_closed c hp fun h => n ⟨hT, p, h, e⟩
    have m : (fun T => eval (θ T) P) ∈ F.coordForm θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
    exact ⟨_, m, fun _ ⟨_, q, hq, e⟩ => (eq_zero_iff_of_proportional m e).2 (z q hq), fun h => nz ((eq_zero_iff_of_proportional m e).1 h)⟩
  · obtain ⟨f, hf, z, nz⟩ := exists_separator_of_closed hClosedSet hT h
    exact ⟨f, hf, fun q ⟨a, p, hp, e⟩ => z q ⟨a, p, closed_subset_ambient c hp, e⟩, nz⟩

theorem fin (n1 : F.hNPos4) (hNormBound35 : F.ApproximateQuadraticFormPrinciple) (hLower8 : F.ProductExpansionNormBounds) (hTransfer50 : F.QuotientByGroupTransfer) (tr : ProjectedTransportBound) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {isSpecial : Set A' → Prop} {family5 : Set (A → ℂ)} {hSpecial : Set A → Prop} {R : A → A → Prop} {N : ℕ}
    (no : F.NoetherianClosedSystem X' (F.coordForm θ)) (outSlot : F.hasSpecialClosure X' (F.coordForm θ) isSpecial) (op : F.OptFinite2 X' (F.coordForm θ) isSpecial)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : isSpecial (up X' θ σ X))
    (hDependsY : F.dim X' (F.coordForm θ) (up X' θ σ X) = N)
    (ac : ∀ p ∈ X, a 1 p = p ∧ ∀ γ ∈ Γ, a γ p ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) p = a δ (a γ p))
    (hR : ∀ p ∈ X, ∀ q, R p q ↔ ∃ γ ∈ Γ, q = a γ p)
    (mv : ∀ γ ∈ Γ, ∀ W, F.Closed2 X' (F.coordForm θ) W → F.Closed2 X (F.coordForm fun p => θ (σ p)) {p ∈ X | σ (a γ p) ∈ W})
    (hFiniteReps : ∃ G₀ : Set G, G₀.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G₀, γ' ∈ Γ ∧ ∀ p ∈ X, NonzeroScalarProportional (θ (σ p)) (θ (σ (a (γ'⁻¹ * γ) p))))
    (sep : ∀ p ∈ X, ∀ q ∈ X, NonzeroScalarProportional (θ (σ p)) (θ (σ q)) → ∃ γ ∈ Γ, q = a γ p)
    (f1 : ∀ f ∈ family5, F.Closed2 X (F.coordForm fun p => θ (σ p)) {p ∈ X | f p = 0} ∧
      ∀ γ ∈ Γ, ∀ p ∈ X, f p = 0 → f (a γ p) = 0)
    (f2 : ∀ h ∈ F.coordForm θ, ∃ f ∈ family5, ∀ p ∈ X, f p = 0 ↔ ∃ γ ∈ Γ, h (σ (a γ p)) = 0)
    (𝒟 : Set (Set A)) (dX : ∀ D ∈ 𝒟, D ⊆ X ∧ ∀ γ ∈ Γ, a γ '' D ∈ 𝒟)
    (s0 : ∀ S, hSpecial S ↔ ∃ D ∈ 𝒟, S = hull2 R D)
    (s1 : ∀ S' ⊆ up X' θ σ X, isSpecial S' ↔ ∃ D ∈ 𝒟, S' = up X' θ σ D) :
    ZilberPinkHolds2 X family5 hSpecial R N := by
  classical
  have nm : ∀ γ ∈ Γ, ∀ p ∈ X, ∀ q ∈ X, NonzeroScalarProportional (θ (σ p)) (θ (σ q)) → NonzeroScalarProportional (θ (σ (a γ p))) (θ (σ (a γ q))) :=
    fun γ hγ p hp q hq e => by
      have u := m _ ((ac p hp).2 γ hγ).1
      exact ((mem_closed_of_proportional (mv γ hγ _ (inter_linear_conditions ne u)) hp hq e).2 ⟨hp, u, proportional_refl _⟩).2.2
  have hClosedSet := (outSlot.1 _ sY).1
  have hSelfClosed : ∀ 𝓕 : Set (A → ℂ), F.Closed2 X 𝓕 X := fun _ => ⟨∅, by simp, by simp⟩
  have hPreimageUpEq : ∀ W, F.Closed2 X (F.coordForm fun p => θ (σ p)) W → {p ∈ X | σ p ∈ up X' θ σ W} = W := fun W c =>
    Set.ext fun p => ⟨fun h => (mem_up_iff m c h.1).1 h.2, fun h => ⟨closed_subset_ambient c h, (mem_up_iff m c (closed_subset_ambient c h)).2 h⟩⟩
  have hUpSubset : ∀ W ⊆ X, up X' θ σ W ⊆ up X' θ σ X := fun W s T ⟨a, p, hp, e⟩ => ⟨a, p, s hp, e⟩
  obtain ⟨hSource3, hTarget2, hOpen, op₁⟩ := tr A A' X (F.coordForm fun p => θ (σ p))
    (fun S => F.Closed2 X (F.coordForm fun p => θ (σ p)) S ∧ isSpecial (up X' θ σ S)) X' _ isSpecial (up X' θ σ) no outSlot ⟨hSelfClosed _, sY⟩
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨closed_up_of_closed_image hClosedSet c, hUpSubset W (closed_subset_ambient c)⟩, fun W c W₁ c₁ e => by rw [← hPreimageUpEq W c, e, hPreimageUpEq W₁ c₁],
      fun W' c => ⟨_, dropUnit m c.1, up_preimage_eq_of_subset m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := dropUnit m (no.union _ _ (closed_up_of_closed_image hClosedSet c) (closed_up_of_closed_image hClosedSet c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [hPreimageUpEq W c, hPreimageUpEq W₁ c₁] at this)
    (by simpa using dropUnit m no.empty) (fun _ => Iff.rfl)
  have hActionInverse : ∀ γ ∈ Γ, ∀ p ∈ X, a γ⁻¹ (a γ p) = p ∧ a γ (a γ⁻¹ p) = p := fun γ hγ p hp =>
    ⟨by rw [← ((ac p hp).2 γ hγ).2 _ (Γ.inv_mem hγ), inv_mul_cancel, (ac p hp).1],
      by rw [← ((ac p hp).2 _ (Γ.inv_mem hγ)).2 _ hγ, mul_inv_cancel, (ac p hp).1]⟩
  have am : ∀ γ ∈ Γ, ∀ p ∈ X, a γ p ∈ X := fun γ hγ p hp => ((ac p hp).2 γ hγ).1
  have hs : ∀ W ⊆ X, hull2 R W = F.hom_isSaturated a Γ W := fun W s => Set.ext fun q =>
    ⟨fun ⟨p, hp, h⟩ => let ⟨γ, x, y⟩ := (hR p (s hp) q).1 h; ⟨γ, x, p, hp, y⟩,
      fun ⟨γ, x, p, hp, y⟩ => ⟨p, hp, (hR p (s hp) q).2 ⟨γ, x, y⟩⟩⟩
  have hSubsetSaturation : ∀ W ⊆ X, W ⊆ F.hom_isSaturated a Γ W := fun W s p hp => ⟨1, Γ.one_mem, p, hp, (ac p (s hp)).1.symm⟩
  obtain ⟨G₀, hGZeroSpec, hFiniteReps⟩ := hFiniteReps
  have hClosedOrbitFinite : ∀ W, F.Closed2 X (F.coordForm fun p => θ (σ p)) W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧
      ∀ γ ∈ Γ, F.Closed2 X (F.coordForm fun p => θ (σ p)) (a γ '' W) := fun W c => by
    refine ⟨(hGZeroSpec.image fun γ => a γ '' W).subset ?_, fun γ hγ => ?_⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨γ', x, y, z⟩ := hFiniteReps γ hγ
      have he := Γ.mul_mem (Γ.inv_mem y) hγ
      have k : ∀ p ∈ X, a γ' (a (γ'⁻¹ * γ) p) = a γ p := fun p hp => by
        rw [← ((ac p hp).2 _ he).2 _ y, mul_inv_cancel_left]
      refine ⟨γ', x, Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have u := am _ (Γ.inv_mem he) p (closed_subset_ambient c hp)
        have v := (hActionInverse _ he p (closed_subset_ambient c hp)).2
        exact ⟨_, (mem_closed_of_proportional c u (am _ he _ u) (z _ u)).1 (by rwa [v]), by rw [← k _ u, v]⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, (mem_closed_of_proportional c (closed_subset_ambient c hp) (am _ he _ (closed_subset_ambient c hp)) (z _ (closed_subset_ambient c hp))).2 hp, k p (closed_subset_ambient c hp)⟩
    · convert mv _ (Γ.inv_mem hγ) _ (closed_up_of_closed_image hClosedSet c) using 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨am γ hγ q (closed_subset_ambient c hq), by rw [(hActionInverse γ hγ q (closed_subset_ambient c hq)).1]; exact (mem_up_iff m c (closed_subset_ambient c hq)).2 hq⟩
      · exact fun h => ⟨_, (mem_up_iff m c (am _ (Γ.inv_mem hγ) p h.1)).1 h.2, (hActionInverse γ hγ p h.1).2⟩
  have hClosedIffSaturated : ∀ W, F.Closed2 X family5 W ↔ F.Closed2 X (F.coordForm fun p => θ (σ p)) W ∧ F.hom_isSaturated a Γ W = W := fun W => by
    constructor
    · intro c
      refine ⟨closed_of_separating_functions (closed_subset_ambient c) fun p hp n => ?_, Set.Subset.antisymm ?_ (hSubsetSaturation W (closed_subset_ambient c))⟩
      · obtain ⟨f, hf, z, nz⟩ := exists_separator_of_closed c hp n
        obtain ⟨h, x, y, w⟩ := exists_separator_of_closed (f1 f hf).1 hp fun h => nz h.2
        exact ⟨h, x, fun q hq => y q ⟨closed_subset_ambient c hq, z q hq⟩, w⟩
      · obtain ⟨T, hT, rfl⟩ := c
        rintro _ ⟨γ, hγ, p, hp, rfl⟩
        exact ⟨am γ hγ p hp.1, fun f hf => (f1 f (hT hf)).2 γ hγ p hp.1 (hp.2 f hf)⟩
    · rintro ⟨c, st⟩
      refine closed_of_separating_functions (closed_subset_ambient c) fun p hp n => ?_
      obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := ((hLower8 A κ X _).1 W c).2.2
        (((hGZeroSpec.inter_of_left Γ).image fun γ => a γ⁻¹ p).toFinset) (by
          simp only [Set.Finite.mem_toFinset]
          rintro _ ⟨γ, hγ, rfl⟩
          exact ⟨am _ (Γ.inv_mem hγ.2) p hp, fun h => n (st.subset ⟨γ, hγ.2, _, h, (hActionInverse γ hγ.2 p hp).2.symm⟩)⟩)
      have mm : (fun T => eval (θ T) P) ∈ F.coordForm θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
      obtain ⟨f, hf, e⟩ := f2 _ mm
      refine ⟨f, hf, fun q hq => (e q (closed_subset_ambient c hq)).2 ⟨1, Γ.one_mem, by rw [(ac q (closed_subset_ambient c hq)).1]; exact z q hq⟩,
        fun h => ?_⟩
      obtain ⟨γ, hγ, h⟩ := (e p hp).1 h
      obtain ⟨γ', x, y, w⟩ := hFiniteReps _ (Γ.inv_mem hγ)
      have := (eq_zero_iff_of_proportional mm (w _ (am γ hγ p hp))).2 h
      rw [← ((ac p hp).2 γ hγ).2 _ (Γ.mul_mem (Γ.inv_mem y) (Γ.inv_mem hγ)), inv_mul_cancel_right] at this
      exact nz _ ((Set.Finite.mem_toFinset _).2 ⟨γ', ⟨x, y⟩, rfl⟩) this
  have hSaturationPreimageUp : ∀ D ⊆ X, F.hom_isSaturated a Γ {p ∈ X | σ p ∈ up X' θ σ D} = F.hom_isSaturated a Γ D := fun D s => by
    refine Set.Subset.antisymm ?_ fun q ⟨γ, x, p, hp, e⟩ => ⟨γ, x, p, ⟨s hp, m p (s hp), p, hp, proportional_refl _⟩, e⟩
    rintro _ ⟨γ, hγ, q, ⟨hq, -, p, hp, e⟩, rfl⟩
    obtain ⟨δ, hδ, rfl⟩ := sep p (s hp) q hq e
    exact ⟨γ * δ, Γ.mul_mem hγ hδ, p, hp, (((ac p (s hp)).2 δ hδ).2 γ hγ).symm⟩
  obtain ⟨familyWitness, -, hFamilyCond, hFamilyProps2, hOptimal3⟩ := hTransfer50 A G a Γ X _ family5
    (fun S => F.Closed2 X (F.coordForm fun p => θ (σ p)) S ∧ isSpecial (up X' θ σ S)) hSpecial hSource3 ac hClosedOrbitFinite hClosedIffSaturated
    (fun S ⟨c, s⟩ γ hγ => by
      obtain ⟨D, hD, e⟩ := (s1 _ (hUpSubset S (closed_subset_ambient c))).1 s
      have c' := (hClosedOrbitFinite S c).2 γ hγ
      refine ⟨c', (s1 _ (hUpSubset _ (closed_subset_ambient c'))).2 ⟨_, (dX D hD).2 γ hγ, Set.Subset.antisymm ?_ ?_⟩⟩
      · rintro T ⟨x, _, ⟨q, hq, rfl⟩, t, ht, y⟩
        obtain ⟨-, p, hp, z⟩ := e.subset ((mem_up_iff m c (closed_subset_ambient c hq)).2 hq)
        obtain ⟨u, hu, w⟩ := nm γ hγ p ((dX D hD).1 hp) q (closed_subset_ambient c hq) z
        exact ⟨x, _, ⟨p, hp, rfl⟩, t * u, mul_ne_zero ht hu, by rw [y, w, mul_smul]⟩
      · rintro T ⟨x, _, ⟨p, hp, rfl⟩, y⟩
        have u := (dX D hD).1 hp
        exact ⟨x, _, ⟨p, (mem_up_iff m c u).1 (e.symm.subset ⟨m p u, p, hp, proportional_refl _⟩), rfl⟩, y⟩)
    (fun S' => (s0 S').trans ⟨fun ⟨D, hD, e⟩ => by
        have s := (s1 _ (hUpSubset D (dX D hD).1)).2 ⟨D, hD, rfl⟩
        refine ⟨_, ⟨dropUnit m (outSlot.1 _ s).1, by rwa [up_preimage_eq_of_subset m (outSlot.1 _ s).1 (hUpSubset D (dX D hD).1)]⟩, ?_⟩
        rw [e, hs D (dX D hD).1, hSaturationPreimageUp D (dX D hD).1],
      fun ⟨S, ⟨c, s⟩, e⟩ => by
        obtain ⟨D, hD, e'⟩ := (s1 _ (hUpSubset S (closed_subset_ambient c))).1 s
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← hSaturationPreimageUp D (dX D hD).1, ← e', hPreimageUpEq S c]⟩⟩) hTarget2
  have hTrans := hOptimal3 (op₁ fun V h _ => op V h)
  refine ⟨⟨fun p hp => ?_, fun W c => (hs W (closed_subset_ambient c)).trans ((hClosedIffSaturated W).1 c).2, hFamilyProps2.1, ?_, hFamilyProps2.2⟩, hTrans,
    hNormBound35 A X family5 hSpecial familyWitness hFamilyProps2 hTrans⟩
  · have sp := Set.singleton_subset_iff.2 hp
    rw [hs _ sp]
    have c := inter_linear_conditions (θ := fun p => θ (σ p)) (fun q h => ne _ (m q h)) hp
    refine ⟨(hClosedIffSaturated _).2 ⟨?_, Set.Subset.antisymm ?_ (hSubsetSaturation _ ?_)⟩, ⟨p, hSubsetSaturation _ sp rfl⟩, fun Y Z hY hZ h => ?_⟩
    · convert ((n1 A X _ hSource3).2.2.1 _ (hClosedOrbitFinite _ c).1 (by rintro _ ⟨γ, x, rfl⟩; exact (hClosedOrbitFinite _ c).2 γ x)).1 using 1
      rw [← hSaturationPreimageUp _ sp]
      ext q
      constructor
      · rintro ⟨γ, x, t, ⟨y, -, _, rfl, z⟩, e⟩
        exact ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e.symm⟩
      · rintro ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e⟩
        exact ⟨γ, x, t, ⟨y, m t y, p, rfl, z⟩, e.symm⟩
    · rintro _ ⟨γ, x, _, ⟨δ, y, _, rfl, rfl⟩, rfl⟩
      exact ⟨γ * δ, Γ.mul_mem x y, _, rfl, (((ac _ hp).2 δ y).2 γ x).symm⟩
    · rintro _ ⟨γ, x, _, rfl, rfl⟩; exact am γ x _ hp
    · have k : ∀ Y, F.Closed2 X family5 Y → p ∈ Y → F.hom_isSaturated a Γ {p} ⊆ Y := fun Y c h q ⟨γ, x, t, y, e⟩ =>
        ((hClosedIffSaturated Y).1 c).2.subset ⟨γ, x, t, y ▸ h, e⟩
      exact (h (hSubsetSaturation _ sp rfl)).imp (k Y hY) (k Z hZ)
  · have := ((n1 A' X' _ no).2.2.2.2 _ (outSlot.1 _ sY)).1
    rw [hDependsY, ← hOpen, ← hFamilyCond] at this
    exact this
end

end MixedShimura2.ProjectiveTransfer
