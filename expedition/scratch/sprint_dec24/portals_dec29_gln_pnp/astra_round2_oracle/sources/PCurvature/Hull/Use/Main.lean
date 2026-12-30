import PCurvature.Hull.Use.Geometric
import PCurvature.Hull.Use.Product
import PCurvature.Hull.Use.Volume

noncomputable section
namespace PCurvatureTheory.Hull
open Filter NumberField Module Real Polynomial Submodule
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {m Λ R : Type} {ι : F →+* ℂ} [Fintype m] [Fintype Λ] [CommRing R] {W : ℕ}

namespace Use

def up : (m × Fin W → R) ≃ₗ[R] Jet m Unit W R where
  toFun v k := v (k.1, k.2 ())
  invFun v k := v (k.1, fun _ => k.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lift (Z : Submodule F (m × Fin W → F)) : Submodule F (Jet m Unit W F) := Z.map (up (R := F)).toLinearMap

variable {Z Z' : Submodule F (m × Fin W → F)} {d : ℝ}

set_option linter.unusedSectionVars false

theorem finrank_lift : finrank F (lift Z) = finrank F Z := LinearEquiv.finrank_map_eq ..

theorem mem_lift {v} : up v ∈ lift Z ↔ v ∈ Z := mem_map_equiv ..

theorem mem_lattice {v} : up v ∈ lattice (lift Z) ↔ v ∈ lattice Z := mem_lift (v := fun k => (v k : F))

theorem almost_lift : Almost d (lift Z) (lift Z') ↔ Almost d Z Z' := by
  rw [Almost, ← show lift (Z ⊓ Z') = lift Z ⊓ lift Z' from map_inf _ up.injective, finrank_lift, finrank_lift, Almost]

theorem mulVec_up (f : Matrix Λ m R) (v) : (onJets f W).mulVec (up v) = up ((onJets₁ f W).mulVec v) := by
  funext k; simp [up, onJets, onJets₁, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem rank_lift (f : Matrix Λ m F) : finrank F ((lift Z).map (onJets f W).mulVecLin) = finrank F (Z.map (onJets₁ f W).mulVecLin) := by
  rw [← finrank_lift, lift, lift, ← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (fun g => finrank F (Z.map g)) (LinearMap.ext (mulVec_up f))

theorem length_lift (𝔞) (f : Matrix Λ m (𝓞 F)) : Hull.length 𝔞 (onJets f W) (lift Z) = Hull.length 𝔞 (onJets₁ f W) Z := by
  have : lattice (lift Z) = up '' lattice Z := Set.ext (up.surjective.forall.2 fun v => mem_lattice.trans up.injective.mem_set_image.symm)
  rw [Hull.length, Hull.length, ← Set.ncard_image_of_injective _ up.injective, this]
  simp only [Set.image_image, mulVec_up]; rfl

theorem lucas_lift (p φ W') : lucas p φ (lift Z) W' = lift (lucas₁ p φ Z W') := by
  have e (i : Unit → Fin p) (z : m × Fin W → F) (μ) (k : Unit → Fin W') :
      ∑ l ∈ Finset.univ.filter fun l : Unit → Fin W => ∀ s, (k s : ℕ) = i s + p * l s, φ (up z (μ, l)) =
      ∑ l ∈ Finset.univ.filter fun l : Fin W => (k () : ℕ) = i () + p * l, φ (z (μ, l)) :=
    Finset.sum_equiv (.funUnique ..) (by simp [Unique.forall_iff]) fun _ _ => rfl
  refine (congrArg (span F) (Set.ext (up.surjective.forall.2 fun v => ?_))).trans (map_span ..).symm
  refine .trans ⟨?_, fun ⟨i, z, hz, h⟩ => ⟨fun _ => i, up z, mem_lift.2 hz, fun μ k => (h μ (k ())).trans (e (fun _ => i) z μ k).symm⟩⟩ up.injective.mem_set_image.symm
  rintro ⟨i, _, ⟨z, hz, rfl⟩, h⟩
  exact ⟨i (), z, hz, fun μ k => (h μ fun _ => k).trans (e i z μ _)⟩

theorem hull_lift (S : Set (m → ℂ[X])) (w L a N) : hullOf ι ((fun f μ => toMvPolynomial () (f μ)) '' S) w L a N = lift (hullOf₁ ι S w L a N) := by
  have e : jet (w * N) '' ((fun f μ => toMvPolynomial () (f μ)) '' S) = (up (R := ℂ)).toLinearMap '' (jet₁ (w * N) '' S) := by
    simp only [Set.image_image]; exact Set.image_congr fun f _ => funext fun k => coeff_toMv ..
  have norm (v : m × Fin (w * N) → ℂ) : ‖up v‖ = ‖v‖ := ((Equiv.refl m).prodCongr (.funUnique Unit _)).surjective.pi_norm_comp v
  rw [hullOf, e, conv_image]
  refine (congrArg (span F) (Set.ext (up.surjective.forall.2 fun v => ?_))).trans (map_span ..).symm
  refine .trans ?_ up.injective.mem_set_image.symm
  refine and_congr ⟨fun h k => h (k.1, fun _ => k.2), fun h k => h _⟩ ?_
  simp only [Set.exists_mem_image, ← norm]; rfl

theorem congruent_lift {𝔞} (h : Congruent 𝔞 d (lift Z) (lift Z')) : Congruent 𝔞 d Z Z' := by
  obtain ⟨Y, le, hd, h⟩ := h
  obtain ⟨Y, rfl⟩ : ∃ X, lift X = Y := map_surjective_of_surjective up.surjective Y
  refine ⟨Y, fun v h => mem_lift.1 (le (mem_lift.2 h)), by rwa [finrank_lift, finrank_lift] at hd, fun v hv => ?_⟩
  obtain ⟨u, hu, h⟩ := up.surjective.exists.1 (h _ (mem_lattice.2 hv))
  exact ⟨u, mem_lattice.1 hu, fun k => h (k.1, fun _ => k.2)⟩

end Use

open Use

variable {w : ℕ} {Z : (F ≃ₐ[ℚ] F) → ∀ N, Submodule F (m × Fin (w * N) → F)}

theorem Geometric₁.between (h : Geometric₁ ι w Z) : Between ι atTop w (fun τ N => lift (Z τ N)) fun τ N => lift (Z τ N) := by
  refine Geometric.between (fun ε hε => ?_) le_rfl
  obtain ⟨S, hS, h⟩ := h ε hε
  exact ⟨_, hS, by simpa only [hull_lift, almost_lift, Fintype.card_unique, pow_one] using h⟩

theorem Geometric₁.of_near (a : ℝ)
    (h : ∀ ε > 0, ∃ᶠ L in atTop, ∃ S, Boxed₁ (.conj ι) S ∧ ∀ τ, ∀ᶠ N : ℕ in atTop,
      Almost (ε * N) (Z τ N) (hullOf₁ ι (S (τ, N)) w L a N) ∧ Near ι (jet₁ (w * N) '' S (τ, N)) (Z τ N) (exp (-L * N)) (ε * N)) :
    Geometric₁ ι w Z := fun ε hε => by
  have pos : 0 < ε / 3 := by positivity
  obtain ⟨L, ⟨S, hS, h⟩, hL, big⟩ := ((h _ pos).and_eventually ((eventually_gt_atTop 0).and
    ((tendsto_id.atTop_mul_const pos).eventually_ge_atTop (finrank ℚ F * |a + 1 + 1| * (card m * w))))).exists
  refine ⟨S, hS, L, a, a + 1, lt_add_one a, fun τ => ?_⟩
  filter_upwards [h τ, poly_le_exp (6 * card m * w) 1 one_pos] with N h le
  have H := h.2.finrank_hull_le (a := a + 1) hL.le (by simpa [mul_assoc] using le)
  rw [← hullOf₁] at H
  have : (finrank F (hullOf₁ ι (S (τ, N)) w L (a + 1) N) : ℝ) ≤ card m * w * N := (Nat.cast_le.2 (finrank_le _)).trans (by simp [mul_assoc])
  replace H := H.trans (show _ ≤ L * (ε / 3 * N) by grw [le_abs_self (a + 1 + 1), this, ← mul_assoc, big, id, mul_assoc])
  refine ⟨h.1.mono (by gcongr; linarith), ((h.1.trans (.of_le (Z' := hullOf₁ ι (S (τ, N)) w L (a + 1) N)
    (hull_conv_mono _ (lt_add_one a).le) le_rfl)).symm (d' := ε / 3 * N + ε / 3 * N) ?_).mono (by linarith)⟩
  linarith [le_of_mul_le_mul_left H hL]

variable [IsGalois ℚ F] (K : TheoremK) (hι : ¬ComplexEmbedding.IsReal ι) {a a' ε : ℝ}
include K hι

theorem Boxed₁.rank_le {S : _ → Set (m → ℂ[X])} (h : Boxed₁ (.conj ι) S) (w : ℕ) (L : ℝ) (ha : a < a') (τ ρ : F ≃ₐ[ℚ] F) (f : Matrix Λ m F) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, finrank F ((hullOf₁ ι (S (ρ, N)) w L a N).map (onJets₁ f _).mulVecLin) ≤
      finrank F ((hullOf₁ ι (S (τ * ρ, N)) w L a' N).map (onJets₁ (f.map τ) _).mulVecLin) + ε * (N : ℝ) :=
  ((Boxed.between h w L ha).rank_le K hι le_rfl τ ρ f hε).mono fun N h => by
    rwa [hull_lift, hull_lift, rank_lift, rank_lift, Fintype.card_unique, pow_one] at h

theorem Boxed₁.finrank_le {S : _ → Set (m → ℂ[X])} (h : Boxed₁ (.conj ι) S) (w : ℕ) (L : ℝ) (ha : a < a') (τ ρ : F ≃ₐ[ℚ] F) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, finrank F (hullOf₁ ι (S (ρ, N)) w L a N) ≤ finrank F (hullOf₁ ι (S (τ, N)) w L a' N) + ε * (N : ℝ) := by
  classical
  filter_upwards [h.rank_le K hι w L ha (τ * ρ⁻¹) ρ (1 : Matrix m m F) hε] with N h
  rwa [Matrix.map_one _ (map_zero _) (map_one _), show onJets₁ (1 : Matrix m m F) (w * N) = 1 from Matrix.blockDiagonal_one, Matrix.mulVecLin_one,
    Submodule.map_id, Submodule.map_id, inv_mul_cancel_right] at h

theorem Geometric₁.rank_le (h : Geometric₁ ι w Z) (τ ρ : F ≃ₐ[ℚ] F) (f : Matrix Λ m F) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, finrank F ((Z ρ N).map (onJets₁ f _).mulVecLin) ≤ finrank F ((Z (τ * ρ) N).map (onJets₁ (f.map τ) _).mulVecLin) + ε * (N : ℝ) := by
  simpa only [rank_lift, Fintype.card_unique, pow_one] using h.between.rank_le K hι le_rfl τ ρ f hε

theorem Geometric₁.length_le (h : Geometric₁ ι w Z) (τ ρ : F ≃ₐ[ℚ] F) (f : Matrix Λ m (𝓞 F)) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (c : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, length (𝔞 ^ ⌊c * N⌋₊) (onJets₁ f _) (Z ρ N) ≤ length (𝔞 ^ ⌊c * N⌋₊) (onJets₁ (f.map (τ • ·)) _) (Z (τ * ρ) N) + ε * N ^ 2 := by
  simpa only [length_lift, Fintype.card_unique] using h.between.length_le K hι le_rfl τ ρ f h𝔞 c hε

theorem Geometric₁.lucas (hZ : Geometric₁ ι w Z) {𝒰 : Ultrafilter ℕ} (top : (𝒰 : Filter ℕ) ≤ atTop) (ρ : F ≃ₐ[ℚ] F) (hε : 0 < ε) : ∃ h > (0 : ℝ),
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsPrime → ↑p ∈ 𝔭 → ∀ φ : F ≃ₐ[ℚ] F, (∀ x : 𝓞 F, φ • x - x ^ p ∈ 𝔭) →
    ∀ t > (0 : ℝ), ∀ᶠ N : ℕ in 𝒰,
      let n := ⌊t * N⌋₊
      Congruent (𝔭 ^ ⌊h * n⌋₊) (ε * (p * n)) (lucas₁ p φ (Z ρ n) _) (Z (φ * ρ) (p * n)) ∧
      Congruent (𝔭 ^ ⌊h * n⌋₊) (ε * (p * n)) (Z (φ * ρ) (p * n)) (lucas₁ p φ (Z ρ n) _) := by
  obtain ⟨h, hh, H⟩ := hZ.between.lucas K hι top ρ hε
  refine ⟨h, hh, H.mono fun p H hp 𝔭 h𝔭 mem φ hφ t ht => ?_⟩
  have := (tendsto_nat_floor_mul_atTop t ht).mono_left top
  filter_upwards [H hp 𝔭 h𝔭 mem φ hφ t ht this (tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hp.pos) this)] with N H
  simp only [lucas_lift, Fintype.card_unique, pow_one] at H
  exact H.imp congruent_lift congruent_lift

end PCurvatureTheory.Hull
