import PCurvature.Hull.Boxes.Defs
import Mathlib.Order.Filter.FilterProduct

noncomputable section
namespace PCurvatureTheory.Hull.Boxes.Body
open Filter NumberField Real

variable {F : Type} [Field F] [NumberField F] {α I J : Type} [Fintype I] [Fintype J] (ι : F →+* ℂ) {b ε : ℝ}

def coef (s : Stage F α) : FreeRing α →+* ℂ := (ι.comp (algebraMap (𝓞 F) F)).comp (FreeRing.lift s.const)

theorem body_lemma3 (p : FreeRing α) (hε : 0 < ε) : ∀ᶠ s in late F α b, ‖coef ι s p‖ ≤ exp (ε * s.N) := by
  induction p using FreeRing.induction_on generalizing ε with
  | neg_one => exact .of_forall fun s => by simp; positivity
  | of a => exact (boxes_lemma3 a hε).mono fun s h => by simpa [coef] using (norm_embedding_le_house _ ι).trans h
  | add p q hp hq =>
    filter_upwards [hp (half_pos hε), hq (half_pos hε), boxes_lemma9 2 0 (half_pos hε)] with s hp hq h
    rw [← add_halves ε, add_mul, exp_add, map_add]
    nlinarith [norm_add_le (coef ι s p) (coef ι s q)]
  | mul p q hp hq =>
    filter_upwards [hp (half_pos hε), hq (half_pos hε)] with s hp hq
    grw [map_mul, norm_mul, hp, hq, ← exp_add, ← add_mul, add_halves]

theorem body_lemma6 (p : FreeRing α) (hε : 0 < ε) : ∀ᶠ s in late F α b, ‖coef ι s p‖⁻¹ ≤ exp (ε * s.N) := by
  classical
  have hd : 0 < Fintype.card (F →+* ℂ) := Fintype.card_pos
  filter_upwards [eventually_all.2 fun φ : F →+* ℂ => body_lemma3 (b := b) φ p (ε := ε / Fintype.card (F →+* ℂ)) (by positivity)] with s hs
  obtain h0 | h0 := eq_or_ne (FreeRing.lift s.const p) 0
  · simp [coef, h0, exp_nonneg]
  rw [inv_le_iff_one_le_mul₀' (by simpa [coef] using h0)]
  calc 1 ≤ ‖((Algebra.norm ℤ (FreeRing.lift s.const p) : ℚ) : ℂ)‖ := by
        rw [Rat.cast_intCast, Complex.norm_intCast]
        exact mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.2 h0)
    _ = ∏ φ, ‖coef φ s p‖ := by
      rw [Algebra.coe_norm_int, ← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings, norm_prod]
      exact Fintype.prod_bijective (·.toRingHom) ⟨AlgHom.coe_ringHom_injective, fun φ => ⟨φ.toRatAlgHom, rfl⟩⟩ _ _ fun _ => rfl
    _ ≤ _ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ι)]
      gcongr
      calc _ ≤ ∏ _φ ∈ Finset.univ.erase ι, exp (ε / Fintype.card (F →+* ℂ) * s.N) := by gcongr; apply hs
        _ ≤ _ := by
          grw [Finset.prod_const, ← exp_nat_mul, Finset.card_le_univ]
          apply le_of_eq; field_simp

theorem exists_inner {E : Type} [Field E] (A : Matrix I J E) : ∃ G : Matrix J I E, A * G * A = A := by
  classical
  obtain ⟨g, hg⟩ := A.toLin'.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨G, rfl⟩ := g.exists_extend
  refine ⟨G.toMatrix', Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact congr(($hg (A.toLin'.rangeRestrict x)).1)

theorem body_lemma5 (A : Matrix I J (FreeRing α)) : ∀ᶠ s in late F α b,
    ∃ G : Matrix J I ℂ, (∀ j i, ‖G j i‖ ≤ exp (2 * s.N)) ∧ A.map (coef ι s) * G * A.map (coef ι s) = A.map (coef ι s) := by
  refine mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  let germ := Germ.coeRingHom (R := ℂ) (𝒰 : Filter (Stage F α))
  let Φ := germ.comp (RingHom.pi (coef ι))
  let E := Subfield.closure (Φ.range : Set (Germ (𝒰 : Filter (Stage F α)) ℂ))
  obtain ⟨G, hG⟩ := exists_inner (E := E) (A.map fun p => ⟨Φ p, Subfield.subset_closure ⟨p, rfl⟩⟩)
  have (x : E) : ∃ g, germ g = x ∧ ∀ᶠ s in late F α b, ‖g s‖ ≤ exp (2 * s.N) := by
    have := Subfield.mem_closure_iff.1 x.2
    rw [Subring.closure_eq] at this
    obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, e⟩ := this
    refine ⟨fun s => coef ι s p / coef ι s q, e, ?_⟩
    filter_upwards [body_lemma3 ι p one_pos, body_lemma6 ι q one_pos] with s hp hq
    grw [norm_div, div_eq_mul_inv, hp, hq, ← exp_add, one_mul, two_mul]
  choose g hg hle using this
  have h (i : I) (j : J) : ∀ᶠ s in 𝒰, (A.map (coef ι s) * G.map (g · s) * A.map (coef ι s)) i j = coef ι s (A i j) := by
    have : germ (∑ k, (∑ l, RingHom.pi (coef ι) (A i l) * g (G l k)) * RingHom.pi (coef ι) (A k j)) = germ (RingHom.pi (coef ι) (A i j)) := by
      have := congr(E.subtype ($hG i j))
      simp only [Matrix.mul_apply, map_sum, map_mul, hg] at this ⊢
      exact this
    exact (Germ.coe_eq.1 this).mono fun s h => by simpa [Matrix.mul_apply] using h
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (h i), h𝒰 (eventually_all.2 fun j => eventually_all.2 fun i => hle (G j i))] with s h1 h2
  exact ⟨G.map (g · s), h2, Matrix.ext h1⟩

theorem body_lemma7 (A : Matrix I J (FreeRing α)) : ∀ᶠ s in late F α b, ∀ v : J → ℂ, ∀ u ≥ 0, (∀ i, ‖∑ j, coef ι s (A i j) * v j‖ ≤ u) →
    ∃ v' : J → ℂ, (∀ i, ∑ j, coef ι s (A i j) * v' j = 0) ∧ (∀ j, v j = 0 → v' j = 0) ∧ ∀ j, ‖v j - v' j‖ ≤ exp (3 * s.N) * u := by
  classical
  let B (Z : Finset J) : Matrix (I ⊕ J) J (FreeRing α) := .of (Sum.elim (A · ·) fun k j => if j = k then if k ∈ Z then 1 else 0 else 0)
  filter_upwards [eventually_all.2 fun Z => body_lemma5 (b := b) ι (B Z), boxes_lemma9 (Fintype.card (I ⊕ J)) 0 one_pos] with s hs hc v u hu hv
  obtain ⟨G, hle, hG⟩ := hs {j | v j = 0}
  set T := (B {j | v j = 0}).map (coef ι s)
  have hT (x k) : T.mulVec x (.inr k) = if v k = 0 then x k else 0 := by
    simp [T, B, Matrix.mulVec, dotProduct, apply_ite (coef ι s)]
  have h0 : T.mulVec (v - G.mulVec (T.mulVec v)) = 0 := by simp [Matrix.mulVec_sub, ← Matrix.mul_assoc, hG]
  refine ⟨_, fun i => congrFun h0 (.inl i), fun j h => ((hT _ j).trans (ite_eq_left h)).symm.trans (congrFun h0 _), fun j => ?_⟩
  rw [Pi.sub_apply, sub_sub_cancel]
  refine (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (hle j i) (?_ : _ ≤ u)).trans ?_
  · obtain i | k := i
    · exact hv i
    · rw [hT]; split_ifs with h <;> simpa [h] using hu
  · rw [pow_zero, mul_one] at hc
    grw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc, ← mul_assoc, ← exp_add]
    ring_nf; rfl

end PCurvatureTheory.Hull.Boxes.Body
