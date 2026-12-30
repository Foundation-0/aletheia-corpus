import PCurvature.Hull.Boxes.Defs
import Mathlib.Algebra.Module.LinearMap.Rat

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open NumberField Module Polynomial

variable {F : Type} [Field F] [NumberField F] {m σ γ α κ κ' : Type} [Fintype σ] [DecidableEq σ] {M : ℕ} (τ : F ≃ₐ[ℚ] F)

theorem house_conj_le (x : F) : house (τ x) ≤ house x :=
  (canonicalEmbedding.norm_le_iff _ _).2 fun φ => norm_embedding_le_house x (φ.comp (τ : F →+* F))

theorem low_conj {r : ℝ} {v : κ → F} (h : Low r v) : Low r (τ ∘ v) := fun k =>
  ⟨map_isIntegral_int τ (h k).1, (house_conj_le τ _).trans (h k).2⟩

theorem conj_rem (b : F) (n : ℕ) (q p) : τ (rem M b n q p) = rem M (τ b) n q p := by
  refine (coeff_map (τ : F →+* F) _).symm.trans ?_
  simp [map_modByMonic _ ((monic_X_sub_C b).pow n), rem]

theorem conj_onLeg (s : σ) {a a' : Matrix (Fin M) (Fin M) F} (h : ∀ q p, τ (a q p) = a' q p) (q p) : τ (onLeg s a q p) = onLeg s a' q p := by
  refine (map_prod τ _ _).trans (Finset.prod_congr rfl fun l _ => ?_)
  split_ifs <;> simp [h, Matrix.one_apply]

def move (e : Env F γ α) : Env F γ α := ⟨τ * e.conj, e.cut, (τ • e.const ·)⟩

theorem conj_eval (e : Env F γ α) : (τ : F →+* F).mapMatrix.comp (Word.eval e M) = Word.eval (σ := σ) (move τ e) M := by
  refine FreeRing.hom_ext fun x => Matrix.ext fun q p => ?_
  simp only [Word.eval, RingHom.comp_apply, FreeRing.lift_of]
  cases x
  · exact conj_onLeg τ _ (conj_rem τ _ _) q p
  · exact conj_onLeg τ _ (fun _ _ => map_intCast τ _) q p
  · obtain rfl | h := eq_or_ne q p
    · simp [Letter.eval, move, -algebraMap_smul]; rfl
    · simp [Letter.eval, h]

theorem conj_mulVec [Fintype κ] (e : Env F γ α) (T : Matrix κ' κ (Word F σ γ α)) (x) :
    τ ∘ (e.mat M T).mulVec x = ((move τ e).mat M T).mulVec (τ ∘ x) := by
  ext k
  simp [Matrix.mulVec, dotProduct, Env.mat, ← conj_eval]

theorem conj_mem_hull {R : Recipe F m σ γ α} {e e' : Env F γ α} (he : move τ e = e') {a : ℝ} {v} (h : v ∈ R.hull e M a) :
    τ ∘ v ∈ R.hull e' M a := by
  subst he
  obtain ⟨x, h, rfl⟩ := h
  refine ⟨τ ∘ x, ?_, (conj_mulVec τ e _ x).symm⟩
  induction h using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span ⟨low_conj τ h.1, conj_mulVec τ e R.test x ▸ low_conj τ h.2⟩
  | zero => simp
  | add x y _ _ h h' => simpa using add_mem h h'
  | smul c x _ h => exact (show τ c • τ ∘ x = τ ∘ (c • x) by ext; simp) ▸ Submodule.smul_mem _ _ h

theorem finrank_conj_le [Fintype κ] {Z Z' : Submodule F (κ → F)} (h : ∀ v ∈ Z, τ ∘ v ∈ Z') : finrank F Z ≤ finrank F Z' := by
  let f : Z →+ Z' := .mk' (fun v => ⟨τ ∘ v, h v v.2⟩) fun x y => by ext; simp
  have := Module.Finite.trans (R := ℚ) F Z'
  have := f.toRatLinearMap.finrank_le_finrank_of_injective fun x y h => Subtype.ext (τ.injective.comp_left (congrArg Subtype.val h))
  rw [← finrank_mul_finrank ℚ F Z, ← finrank_mul_finrank ℚ F Z'] at this
  exact Nat.le_of_mul_le_mul_left this finrank_pos

end PCurvatureTheory.Hull.Boxes
