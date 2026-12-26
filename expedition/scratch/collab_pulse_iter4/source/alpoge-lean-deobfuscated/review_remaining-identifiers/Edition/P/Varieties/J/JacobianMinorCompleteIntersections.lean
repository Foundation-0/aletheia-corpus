/- Reading edition
Evaluates Jacobian minor polynomials, shows oversized minors vanish on complete
intersection zero sets, and lifts complete intersection properties from special to generic
fibers.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties2
namespace JacobianMinor

theorem eval_jacobian_minor2 {N c : ℕ} {A J k : Type} [CommRing A] [CommRing k] (G : J → Poly2 N A) (ι : Fin c → J)
    (κ : Fin c → Fin N) (φ : A →+* k) (x : Fin N → k) :
    eval₂ φ x (jacobianMinor G ι κ) = (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G (ι i)))).det :=
  (eval₂Hom φ x).map_det _

theorem eval_jacobian_minor_succ_eq_zero {N c : ℕ} {A J k : Type} [CommRing A] [Field k] (G : J → Poly2 N A) (hG : IsLocalCompleteIntersection c G)
    (φ : A →+* k) (x : Fin N → k) (hx : On2 (gen G) φ x) (ι : Fin (c + 1) → J) (κ : Fin (c + 1) → Fin N) :
    eval₂ φ x (jacobianMinor G ι κ) = 0 := by
  obtain ⟨ι₀, hIota, h, hh, hNonzero⟩ := hG k φ x hx
  have h0 : eval₂ φ x h ≠ 0 := by
    intro z
    apply hNonzero
    rw [eval₂_mul, z, zero_mul]
  have hz : ∀ j, eval₂ φ x (G j) = 0 := fun j => hx.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  choose q hq using fun j => Ideal.mem_span_range_iff_exists_fun.1 (hh j)
  rw [eval_jacobian_minor2]
  have key : (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G (ι i)))) =
      (Matrix.of fun (i : Fin (c + 1)) (t : Fin c) => (eval₂ φ x h)⁻¹ * eval₂ φ x (q (ι i) t)) *
        (Matrix.of fun (t : Fin c) (j : Fin (c + 1)) => eval₂ φ x (pderiv (κ j) (G (ι₀ t)))) := by
    ext i j
    have e := congrArg (fun f => eval₂Hom φ x (pderiv (κ j) f)) (hq (ι i))
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Function.comp, coe_eval₂Hom, hz,
      zero_mul, add_zero] at e
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_assoc]
    rw [← Finset.mul_sum, e, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  by_contra hd
  have hu := (Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ hd)
  have hr := Matrix.rank_of_isUnit _ hu
  rw [key] at hr
  have h1 := (Matrix.rank_mul_le_left
    (Matrix.of fun (i : Fin (c + 1)) (t : Fin c) => (eval₂ φ x h)⁻¹ * eval₂ φ x (q (ι i) t))
    (Matrix.of fun (t : Fin c) (j : Fin (c + 1)) => eval₂ φ x (pderiv (κ j) (G (ι₀ t))))).trans
    (Matrix.rank_le_width _)
  rw [hr, Fintype.card_fin] at h1
  omega

theorem on_gen_map_iff {N : ℕ} {A B J k : Type} [CommRing A] [CommRing B] [Fintype J] [Field k] (gb : GeneratorLaws) (G : J → Poly2 N A)
    (ψ : A →+* B) (φ : B →+* k) (x : Fin N → k) :
    On2 (gen (quarterMin ψ G)) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ (φ.comp ψ) x (G j) = 0 := by
  rw [((gb N B J (quarterMin ψ G)).1 k φ x).1]
  simp only [quarterMin, eval₂_map]

theorem complete_intersection_generic_of_special {N c d : ℕ} {A E L J : Type} [CommRing A] [Field E] [Field L] [Fintype J] (gb : GeneratorLaws)
    (nz : ProjectiveNullstellensatz) (G : J → Poly2 N A) (hG : ∀ j, (G j).IsHomogeneous d) (ε : A →+* E) (hε : Function.Injective ε)
    (φ : A →+* L) (hs : IsLocalCompleteIntersection c (quarterMin φ G)) : MinorsNonvanishing c (quarterMin ε G) := by
  classical
  let H : J ⊕ ((Fin c → J) × (Fin c → Fin N)) → Poly2 N A := Sum.elim G fun p => jacobianMinor G p.1 p.2
  obtain ⟨u, e, hu, hl⟩ := nz N A _ L H (Sum.elim (fun _ => d) fun _ => c * (d - 1)) φ
    (by
      rintro (j | p)
      · exact hG j
      · exact (gb N A J G).2.2.1 d c hG p.1 p.2)
    (by
      intro k _ ψ x hx
      rw [((gb N A _ H).1 k (ψ.comp φ) x).1] at hx
      obtain ⟨ι, κ, h, -, hNonzero⟩ := hs k ψ x ((on_gen_map_iff gb G φ ψ x).2 ⟨hx.1, fun j => hx.2 (Sum.inl j)⟩)
      apply hNonzero
      have := hx.2 (Sum.inr (ι, κ))
      rw [eval₂_mul, ((gb N A J G).2.2.2 L φ).2.1, eval₂_map]
      exact mul_eq_zero_of_right _ this)
  intro k _ ψ x hx
  by_contra hn
  rw [on_gen_map_iff gb] at hx
  have hon : On2 (gen H) (ψ.comp ε) x := by
    rw [((gb N A _ H).1 k (ψ.comp ε) x).1]
    refine ⟨hx.1, ?_⟩
    rintro (j | p)
    · exact hx.2 j
    · by_contra hp
      refine hn ⟨p.1, p.2, ?_⟩
      rw [((gb N A J G).2.2.2 E ε).2.1, eval₂_map]
      exact hp
  apply hx.1
  funext l
  have h1 := hon.2 _ (hl l)
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exfalso
    apply hu
    have : u = 0 := (ψ.injective.comp hε) (by simpa using h2)
    rw [this, map_zero]
  · exact eq_zero_of_pow_eq_zero h2

end JacobianMinor

open JacobianMinor in
theorem generic_complete_intersection_proof : GeneratorLaws → NullstellensatzSaturation → CompleteIntersectionCriterion → ProjectiveNullstellensatz → GenericSyzygyBasis → weightedSimplex → GenericLciLift := by
  intro gb hReduction ge nz hOrbit hNext N c d A E J _ _ _ _ _ _ _ G hG
  classical
  have hε : Function.Injective (algebraMap A E) := IsFractionRing.injective A E
  haveI : CharZero E := charZero_of_injective_ringHom hε
  obtain ⟨e₀, u₁, hu₁, h₁⟩ := hNext N A J G (fun _ => d) hG
  obtain ⟨q, z, hz, hu1, hu₂, h₂⟩ := hOrbit N A J Unit ((Fin (c + 1) → J) × (Fin (c + 1) → Fin N) × Fin N) G (fun _ => d)
    (fun p _ => X p.2.2 ^ e₀ * jacobianMinor G p.1 p.2.1) (fun _ => 0) hG
  refine ⟨u₁ * hu1, mul_ne_zero hu₁ hu₂, fun L _ φ hφ hs => ?_⟩
  rw [map_mul] at hφ
  refine ge N c E J _ (complete_intersection_generic_of_special gb nz G hG _ hε φ hs) fun ι κ l => ⟨e₀, ?_⟩
  obtain ⟨a, ha⟩ := h₂ L φ (right_ne_zero_of_mul hφ) (fun _ => 1) (fun _ => isHomogeneous_one _ _) (by
    rintro ⟨ι, κ, l⟩
    have hLift := hReduction N c L J (quarterMin φ G) hs (jacobianMinor (quarterMin φ G) ι κ) (AlgebraicClosure L) (algebraMap _ _)
      fun x hx => eval_jacobian_minor_succ_eq_zero _ hs _ x hx ι κ
    have hh : (jacobianMinor (quarterMin φ G) ι κ).IsHomogeneous ((c + 1) * (d - 1)) :=
      (gb N L J (quarterMin φ G)).2.2.1 d (c + 1) (fun j => (hG j).map φ) ι κ
    have hm := (h₁ L φ (left_ne_zero_of_mul hφ) (e₀ + (c + 1) * (d - 1)) (Nat.le_add_right _ _)).1
      (X l ^ e₀ * jacobianMinor (quarterMin φ G) ι κ) ((isHomogeneous_X_pow l e₀).mul hh)
      ((hom_isSaturated (gen (quarterMin φ G))).mul_mem_left _ hLift)
    simpa only [Finset.univ_unique, Finset.sum_singleton, mul_one, map_mul, map_pow, map_X,
      ((gb N A J G).2.2.2 L φ).2.1] using hm)
  have hex : ∃ t, z t () ≠ 0 := by
    by_contra hn
    push Not at hn
    have := ha ()
    simp [hn] at this
  obtain ⟨t, ht⟩ := hex
  have hc : z t () = C ((z t ()).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 ((hz t).1 ()))
  have hb : (z t ()).coeff 0 ≠ 0 := by
    intro h0
    apply ht
    rw [hc, h0, C_0]
  have hb' : algebraMap A E ((z t ()).coeff 0) ≠ 0 := fun h0 => hb (hε (by simpa using h0))
  have hm := (hz t).2 (ι, κ, l)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hm
  have hm' := Ideal.mem_map_of_mem (map (σ := Fin N) (algebraMap A E)) hm
  rw [← ((gb N A J G).2.2.2 E (algebraMap A E)).1] at hm'
  have hMulMem := Ideal.mul_mem_right (C (algebraMap A E ((z t ()).coeff 0))⁻¹) _ hm'
  have e1 : map (σ := Fin N) (algebraMap A E) (z t default) = C (algebraMap A E ((z t ()).coeff 0)) := by
    rw [← map_C (σ := Fin N), ← hc]
  rw [map_mul, e1, mul_assoc, ← C_mul, mul_inv_cancel₀ hb', C_1, mul_one, map_mul, map_pow, map_X,
    ← ((gb N A J G).2.2.2 E (algebraMap A E)).2.1] at hMulMem
  exact hMulMem

end ProjectiveVarieties2
