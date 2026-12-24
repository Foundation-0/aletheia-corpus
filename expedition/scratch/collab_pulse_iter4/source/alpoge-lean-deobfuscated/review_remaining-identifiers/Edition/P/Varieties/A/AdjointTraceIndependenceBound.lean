/- Reading edition
Shows that a polynomial killed by a nonzero scalar in a complete intersection ideal is
killed by a power of the Jacobian determinant, and that complementary variables are
algebraically independent modulo a suitable prime.
-/

import P.Varieties.L.LciReductionViaFlatness
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties2.F.MainReduction8
open MvPolynomial
theorem exists_jacobian_pow_mul_mem {A : Type} [CommRing A] [IsDomain A] {c : ℕ} {F : Fin c → Poly2 c A} {u : A} (u0 : u ≠ 0) {g : Poly2 c A} (m : C u * g ∈ Ideal.span (Set.range F)) :
    ∃ n, jacobianMinor F id id ^ n * g ∈ Ideal.span (Set.range F) := by
  obtain ⟨r, hr⟩ : ∃ r : Poly2 c A ⧸ Ideal.span (Set.range F), r = Ideal.Quotient.mk _ (jacobianMinor F id id) := ⟨_, rfl⟩
  have := JacobianLocalization.flat F Function.injective_id r hr
  obtain ⟨⟨_, n, rfl⟩, w⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r) (Localization.Away r) (Ideal.Quotient.mk _ g)).1
    ((Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Localization.Away r) (mem_nonZeroDivisors_of_ne_zero u0)).right_eq_zero_of_smul (by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A (Poly2 c A ⧸ Ideal.span (Set.range F)), ← map_mul]
      exact (congrArg _ ((map_mul (Ideal.Quotient.mk _) (C u) g).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))).trans (map_zero _)))
  exact ⟨n, Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_mul, map_pow, ← hr]; exact w)⟩

theorem eq_zero_of_rename_mem_prime {N c : ℕ} {k : Type} [Field k] {G : Fin c → Poly2 N k} {κ : Fin c → Fin N} {P : Ideal (Poly2 N k)} (pr : P.IsPrime) (le : gen G ≤ P) (hDetNotMem3 : jacobianMinor G id κ ∉ P)
    (loc : ∀ f ∈ P, ∃ h ∉ P, h * f ∈ gen G) (f : MvPolynomial {i // i ∉ Set.range κ} k) (hf : rename Subtype.val f ∈ P) : f = 0 := by
  classical
  by_contra hContra9
  have inj : Function.Injective κ := fun a b e => by_contra fun n => hDetNotMem3 (by
    rw [show jacobianMinor G id κ = 0 from Matrix.det_zero_of_column_eq n fun i => by simp only [Matrix.of_apply, e]]; exact P.zero_mem)
  obtain ⟨u, u1, hUOther⟩ : ∃ u : Fin N → Poly2 c (MvPolynomial {i // i ∉ Set.range κ} k), (∀ j, u (κ j) = X j) ∧ ∀ i : {i // i ∉ Set.range κ}, u i = C (X i) :=
    ⟨fun i => if h : i ∈ Set.range κ then X h.choose else C (X ⟨i, h⟩), fun j => (dif_pos ⟨j, rfl⟩).trans (congrArg X (inj (Exists.choose_spec (⟨j, rfl⟩ : κ j ∈ Set.range κ)))),
      fun i => dif_neg i.2⟩
  have cs : ∀ i, (∃ j, i = κ j) ∨ ∃ j : {i // i ∉ Set.range κ}, i = j := fun i => (em (i ∈ Set.range κ)).imp (fun ⟨j, e⟩ => ⟨j, e.symm⟩) fun n => ⟨⟨i, n⟩, rfl⟩
  let b : Poly2 c (MvPolynomial {i // i ∉ Set.range κ} k) →ₐ[k] Poly2 N k := aevalTower (rename Subtype.val) (X ∘ κ)
  have be : ∀ g, b (aeval u g) = g := DFunLike.congr_fun (show b.comp (aeval u) = .id k _ from algHom_ext fun i => by
    rcases cs i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp [b, u1, hUOther])
  have hAevalRename : aeval u (rename Subtype.val f) = C f := DFunLike.congr_fun (show (aeval u).comp (rename Subtype.val) = IsScalarTower.toAlgHom k _ _ from
    algHom_ext fun i => by simp [hUOther]) f
  have pd : ∀ j (g : Poly2 N k), pderiv j (aeval u g) = aeval u (pderiv (κ j) g) := fun j g => by
    induction g using MvPolynomial.induction_on with
    | C a => rw [aeval_C, pderiv_C, map_zero]; exact pderiv_C
    | add p q a b => simp only [map_add, a, b]
    | mul_X p i a =>
      have : pderiv j (u i) = aeval (R := k) u (pderiv (κ j) (X i)) := by
        rcases cs i with ⟨l, rfl⟩ | ⟨l, rfl⟩
        · simp only [u1, pderiv_X, Pi.single_apply, inj.eq_iff, apply_ite (aeval u), map_one, map_zero]
        · rw [hUOther, pderiv_C, pderiv_X_of_ne fun e => l.2 ⟨j, e.symm⟩, map_zero]
      simp only [map_mul, pderiv_mul, map_add, a, aeval_X, this]
  have em : jacobianMinor (aeval u ∘ G) id id = aeval u (jacobianMinor G id κ) := (congrArg Matrix.det (Matrix.ext fun i j => pd j (G i))).trans ((aeval u).map_det _).symm
  obtain ⟨h, h0, h1⟩ := loc _ hf
  have z := Ideal.mem_map_of_mem (aeval u) h1
  rw [gen, Ideal.map_span, ← Set.range_comp, map_mul, hAevalRename, mul_comm] at z
  obtain ⟨n, w⟩ := exists_jacobian_pow_mul_mem hContra9 z
  rw [em, ← map_pow, ← map_mul] at w
  have v := Ideal.mem_map_of_mem b w
  rw [be, Ideal.map_span, ← Set.range_comp, show b ∘ aeval u ∘ G = G from _root_.funext fun i => be _] at v
  exact (pr.mem_or_mem (le v)).elim (fun t => hDetNotMem3 (pr.mem_of_pow_mem n t)) h0
end ProjectiveVarieties2.F.MainReduction8
