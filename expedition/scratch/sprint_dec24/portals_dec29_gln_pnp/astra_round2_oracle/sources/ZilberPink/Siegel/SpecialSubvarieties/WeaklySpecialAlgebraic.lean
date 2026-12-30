import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section

namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma eval_smul_of_isHomogeneous {σ : Type} {n : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) : eval (t • x) P = t ^ n * eval x P := by
  classical
  simp only [eval_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hP.degree_eq_sum_deg_support hd]
  ring

private lemma eval_homogeneousComponent_eq_zero {σ : Type} (C : Set (σ → ℂ))
    (hC : ∀ x ∈ C, ∀ t : ℂ, t ≠ 0 → t • x ∈ C) {P : MvPolynomial σ ℂ}
    (hP : ∀ x ∈ C, eval x P = 0) (k : ℕ) : ∀ x ∈ C, eval x (homogeneousComponent k P) = 0 := by
  classical
  intro x hx
  let p : Polynomial ℂ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent i P)) * Polynomial.X ^ i
  have hp : ∀ t : ℂ, p.eval t = eval (t • x) P := by
    intro t
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum,
      eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _), mul_comm]
  have hzero : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := ({0} : Set ℂ)ᶜ) ?_ (Set.finite_singleton 0).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hp, hP _ (hC x hx t ht)]
  by_cases hk : k ≤ P.totalDegree
  · have h := congrArg (fun q => q.coeff k) hzero
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at h
    simpa [Nat.lt_succ_of_le hk] using h
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private lemma exists_dehomogenization {n k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous k) (h0 : P ≠ 0) :
    ∃ S : MvPolynomial (Fin n) ℂ, S ≠ 0 ∧
      ∀ y : Fin n → ℂ, eval y S = eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P := by
  have hev' : ∀ (Q : MvPolynomial (Fin (n + 1)) ℂ) (y : Fin n → ℂ),
      eval y (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) Q) =
        eval (Fin.cons 1 y : Fin (n + 1) → ℂ) Q := by
    intro Q y
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, aeval_X, eval_X]
      congr 1
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have hev := hev' P
  refine ⟨_, fun hS => h0 ?_, hev⟩
  have hall : ∀ y : Fin n → ℂ, eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P = 0 := fun y => by
    rw [← hev, hS, map_zero]
  have hXP : X 0 * P = 0 := by
    apply MvPolynomial.funext
    intro z
    by_cases hz : z 0 = 0
    · simp [hz]
    · have hzs : z = z 0 • (Fin.cons 1 (fun i => z i.succ / z 0) : Fin (n + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp [mul_div_cancel₀ _ hz]
      rw [map_mul, map_zero, hzs, eval_smul_of_isHomogeneous hP, hall, mul_zero, mul_zero]
  rcases mul_eq_zero.mp hXP with h | h
  · exact absurd h (X_ne_zero _)
  · exact h

private lemma exists_homogenization {n : ℕ} {R : MvPolynomial (Fin n) ℂ} (h0 : R ≠ 0) :
    ∃ H : MvPolynomial (Fin (n + 1)) ℂ, H ≠ 0 ∧ ∀ z : Fin (n + 1) → ℂ,
      (z 0 ≠ 0 → eval (fun i => z i.succ / z 0) R = 0) → eval z H = 0 := by
  classical
  set D := R.totalDegree
  let H₀ : MvPolynomial (Fin (n + 1)) ℂ := ∑ k ∈ Finset.range (D + 1),
    X 0 ^ (D - k) * rename Fin.succ (homogeneousComponent k R)
  have hev : ∀ z : Fin (n + 1) → ℂ, z 0 ≠ 0 →
      eval z H₀ = z 0 ^ D * eval (fun i => z i.succ / z 0) R := by
    intro z hz
    have hz' : z ∘ Fin.succ = z 0 • (fun i => z i.succ / z 0) := by
      funext i
      simp [mul_div_cancel₀ _ hz]
    conv_rhs => rw [← sum_homogeneousComponent R]
    simp only [H₀, map_sum, map_mul, map_pow, eval_X, eval_rename, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hz', eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous k R), ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  refine ⟨X 0 * H₀, fun h => h0 ?_, fun z hz => ?_⟩
  · have hH : H₀ = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 (X_ne_zero _)
      · exact h1
    apply MvPolynomial.funext
    intro y
    have h1 := hev (Fin.cons 1 y) (by simp)
    rw [hH, map_zero] at h1
    simpa using h1.symm
  · by_cases h : z 0 = 0
    · simp [h]
    · rw [map_mul, hev z h, hz h]
      simp

variable {g M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}

private lemma act_mem_siegel (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 τ ∈ siegel g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma subset_orb (hL2 : L2) (Γ : Subgroup (Sp g)) (X : Set (Pt g)) :
    X ⊆ orb Γ X := by
  intro x hx
  refine ⟨1, Γ.one_mem, x, hx, ?_⟩
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have hone : toQ ((1 : Sp g) : Mat g ℤ) = 1 := by
    simp [toQ]
  rw [h1, hone, (h3 x).1]

private lemma eq_zero_on_orb (hA2 : A2) (hL : Lvl g M 𝒯) {X : Set (Pt g)} (hX : X ⊆ siegel g)
    {f : Pt g → ℂ} (hf : f ∈ thForms M) (h : ∀ x ∈ X, f x = 0) :
    ∀ x ∈ orb (stab g M) X, f x = 0 := by
  rintro x ⟨γ, hγ, τ', hτ', rfl⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, -, hs⟩ := ((hA2 g M 𝒯 hL).1 γ).1 hγ τ' (hX hτ')
  have h' : eval (thetaNull₂ M τ') P = 0 := h τ' hτ'
  change eval (thetaNull₂ M (act γ.1 τ')) P = 0
  rw [hs, eval_smul_of_isHomogeneous hP, h', mul_zero]

private lemma weaklySpecial_eq_zero_or_eq_zero (hA2 : A2) (hA3 : A3) (hA4 : A4) (hA8 : A8) (hL : Lvl g M 𝒯)
    {𝔩 : Lie g} {τ : Pt g} (hN : Nor 𝔩 τ) :
    ∀ f ∈ thForms M, ∀ f' ∈ thForms M, (∀ x ∈ ws 𝔩 τ, f x * f' x = 0) →
      (∀ x ∈ ws 𝔩 τ, f x = 0) ∨ ∀ x ∈ ws 𝔩 τ, f' x = 0 := by
  intro f hf f' hf' hprod
  obtain ⟨D, Φ, hΦ⟩ := hA3 g 𝔩 τ hN
  have hws : ws 𝔩 τ ⊆ siegel g := fun x hx => hx.1
  have h8 := (hA8 g M 𝒯 hL (ws 𝔩 τ) τ (md 𝔩 τ) D Φ hws hΦ).1
  have hdiff : ∀ f ∈ thForms M, DifferentiableOn ℂ (fun w => f (Φ w)) D := by
    rintro f ⟨k, P, hP, -, rfl⟩
    exact h8 _ ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 k P hP).hol
  have hmem : ∀ w ∈ D, Φ w ∈ ws 𝔩 τ := fun w hw => hΦ.img ▸ Set.mem_image_of_mem Φ hw
  have hall : ∀ (h : Pt g → ℂ), (∀ w ∈ D, h (Φ w) = 0) → ∀ x ∈ ws 𝔩 τ, h x = 0 := by
    intro h hD x hx
    rw [← hΦ.img] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hD w hw
  rcases (hA4 (md 𝔩 τ) D (fun w => f (Φ w)) hΦ.op hΦ.conv (hdiff f hf)).2 (fun w => f' (Φ w))
      (hdiff f' hf') (fun w hw => hprod _ (hmem w hw)) with h | h
  · exact Or.inl (hall f h)
  · exact Or.inr (hall f' h)

private lemma closed_orbit_weaklySpecial (hL2 : L2) (hA2 : A2) (hCONE : ConeFillsClosure) (hL : Lvl g M 𝒯) {𝔩 : Lie g}
    {τ : Pt g} (hN : Nor 𝔩 τ) : Closed (thForms M) (orb (stab g M) (ws 𝔩 τ)) := by
  have hws : ws 𝔩 τ ⊆ siegel g := fun x hx => hx.1
  have hL' := hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL'
  refine ⟨{f | f ∈ thForms M ∧ ∀ x ∈ ws 𝔩 τ, f x = 0}, fun f hf => hf.1, ?_⟩
  ext x
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨act_mem_siegel hL2 γ (hws hτ'),
      fun f hf => eq_zero_on_orb hA2 hL hws hf.1 hf.2 _ ⟨γ, hγ, τ', hτ', rfl⟩⟩
  · rintro ⟨hx, hxf⟩
    have hC := hCONE g M 𝒯 hL 𝔩 τ hN Empty (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    simp only at hC
    set A := cone (Sum.elim (fun _ => 1) (fun e : Empty => e.elim))
      (Sum.elim (fun i τ => thetaNull₂ M τ i) (fun e : Empty => e.elim)) (ws 𝔩 τ)
    have hAs : ∀ z ∈ A, ∀ t : ℂ, t ≠ 0 → t • z ∈ A := by
      rintro z ⟨s, hs, τ', hτ', hz⟩ t ht
      refine ⟨t * s, mul_ne_zero ht hs, τ', hτ', fun i => ?_⟩
      cases i with
      | inl i => simp only [Pi.smul_apply, hz, smul_eq_mul, Sum.elim_inl, pow_one]; ring
      | inr e => exact e.elim
    let y : LevelCharacteristic g M ⊕ Empty → ℂ := Sum.elim (thetaNull₂ M x) (fun e => e.elim)
    have hy : y ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
      rw [mem_zeroLocus_iff]
      intro R hR
      rw [mem_vanishingIdeal_iff] at hR
      have hcomp : ∀ k, eval y (homogeneousComponent k R) = 0 := by
        intro k
        set P : MvPolynomial (LevelCharacteristic g M) ℂ :=
          rename (Sum.elim id (fun e : Empty => e.elim)) (homogeneousComponent k R) with hP
        have hPh : P.IsHomogeneous k := (homogeneousComponent_isHomogeneous k R).rename_isHomogeneous
        have hPev : ∀ z : LevelCharacteristic g M → ℂ,
            eval z P = eval (Sum.elim z (fun e : Empty => e.elim)) (homogeneousComponent k R) := by
          intro z
          rw [hP, eval_rename]
          have hz : z ∘ Sum.elim id (fun e : Empty => e.elim) = Sum.elim z (fun e : Empty => e.elim) := by
            funext i
            cases i with
            | inl i => rfl
            | inr e => exact e.elim
          rw [hz]
        have hf : (fun τ => eval (thetaNull₂ M τ) P) ∈ thForms M := ⟨k, P, hPh, fun _ => Set.mem_univ _, rfl⟩
        have hvan : ∀ x' ∈ ws 𝔩 τ, eval (thetaNull₂ M x') P = 0 := by
          intro x' hx'
          rw [hPev]
          refine eval_homogeneousComponent_eq_zero A hAs (fun z hz => ?_) k _ ⟨1, one_ne_zero, x', hx', fun i => ?_⟩
          · exact hR z hz
          · cases i with
            | inl i => simp
            | inr e => exact e.elim
        have h := hxf _ ⟨hf, hvan⟩
        rw [hPev] at h
        exact h
      show eval y R = 0
      rw [← sum_homogeneousComponent R, map_sum]
      exact Finset.sum_eq_zero fun k _ => hcomp k
    obtain ⟨T, hT, hTne⟩ := hB.chi x hx
    obtain ⟨s, hs, τ', hτ', hyx⟩ := hC y hy ⟨T, hT, by simpa [y] using hTne⟩
    have hpar : Par (thetaNull₂ M τ') (thetaNull₂ M x) := ⟨s, hs, funext fun i => by simpa [y] using hyx (.inl i)⟩
    obtain ⟨γ, hγ, hxγ⟩ := hB.sep τ' (hws hτ') x hx hpar
    exact ⟨γ, hγ, τ', hτ', hxγ⟩

private lemma subvariety_orbit_weaklySpecial (hL2 : L2) (hL9 : L9) (hA2 : A2) (hA3 : A3) (hA4 : A4) (hA8 : A8)
    (hCONE : ConeFillsClosure) (hL : Lvl g M 𝒯) {𝔩 : Lie g} {τ : Pt g} (hN : Nor 𝔩 τ) :
    Subvariety (thForms M) (orb (stab g M) (ws 𝔩 τ)) := by
  have hws : ws 𝔩 τ ⊆ siegel g := fun x hx => hx.1
  have hsub := subset_orb hL2 (stab g M) (ws 𝔩 τ)
  have hsiegel : ∀ x ∈ orb (stab g M) (ws 𝔩 τ), x ∈ siegel g := by
    rintro x ⟨γ, -, τ', hτ', rfl⟩
    exact act_mem_siegel hL2 γ (hws hτ')
  refine ⟨closed_orbit_weaklySpecial hL2 hA2 hCONE hL hN, ⟨τ, hsub (hL9 g 𝔩 τ hN).1⟩, ?_⟩
  rintro Y Z ⟨TY, hTY, rfl⟩ ⟨TZ, hTZ, rfl⟩ hYZ
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨x₁, hx₁, hx₁'⟩, ⟨x₂, hx₂, hx₂'⟩⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at hx₁' hx₂'
  obtain ⟨f, hfY, hf₁⟩ := hx₁' (hsiegel x₁ hx₁)
  obtain ⟨f', hfZ, hf₂⟩ := hx₂' (hsiegel x₂ hx₂)
  have hprod : ∀ x ∈ ws 𝔩 τ, f x * f' x = 0 := by
    intro x hx
    rcases hYZ (hsub hx) with h | h
    · rw [h.2 f hfY, zero_mul]
    · rw [h.2 f' hfZ, mul_zero]
  rcases weaklySpecial_eq_zero_or_eq_zero hA2 hA3 hA4 hA8 hL hN f (hTY hfY) f' (hTZ hfZ) hprod with h | h
  · exact hf₁ (eq_zero_on_orb hA2 hL hws (hTY hfY) h x₁ hx₁)
  · exact hf₂ (eq_zero_on_orb hA2 hL hws (hTZ hfZ) h x₂ hx₂)

private lemma not_algIndependent_orbit_weaklySpecial (hA2 : A2) (hA7 : A7) (hL : Lvl g M 𝒯) {𝔩 : Lie g} {τ : Pt g}
    (hN : Nor 𝔩 τ) (c₀ : LevelCharacteristic g M) (j : Fin (md 𝔩 τ + 1) → LevelCharacteristic g M) :
    ¬ F.AlgebraicIndependentModIdeal (F.aff (thetaNull₂ M) c₀ (orb (stab g M) (ws 𝔩 τ))) j := by
  intro hind
  have hA := hA2 g M 𝒯 hL
  have hform : ∀ i : LevelCharacteristic g M, IsThetaLikeForm M 1 (fun x => thetaNull₂ M x i) := by
    intro i
    have h := hA.2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)
    simpa using h
  obtain ⟨-, hrel⟩ := hA7 g M 𝒯 hL 𝔩 τ hN (LevelCharacteristic g M) (fun _ => 1) (fun i x => thetaNull₂ M x i) hform
  let q : Fin (md 𝔩 τ + 1 + 1) → MvPolynomial (LevelCharacteristic g M) ℂ := Fin.cons (X c₀) (fun i => X (j i))
  obtain ⟨R, hR0, hR⟩ := hrel q
  let C' : Set (Fin (md 𝔩 τ + 1 + 1) → ℂ) :=
    (fun x i => eval x (q i)) '' cone (fun _ : LevelCharacteristic g M => 1) (fun i x => thetaNull₂ M x i) (ws 𝔩 τ)
  have hq : ∀ (t : ℂ) (x : LevelCharacteristic g M → ℂ) i, eval (t • x) (q i) = t * eval x (q i) := by
    intro t x i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [q]
  have hsmul : ∀ y ∈ C', ∀ t : ℂ, t ≠ 0 → t • y ∈ C' := by
    rintro _ ⟨x, ⟨s, hs, x', hx', hx⟩, rfl⟩ t ht
    refine ⟨t • x, ⟨t * s, mul_ne_zero ht hs, x', hx', fun i => ?_⟩, ?_⟩
    · simp [hx i, mul_assoc]
    · funext i
      simp [hq]
  have hRC : ∀ y ∈ C', eval y R = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have h := (mem_vanishingIdeal_iff.1 hR) x hx
    rw [comp_aeval_apply] at h
    simpa using h
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k R ≠ 0 := by
    by_contra h
    push Not at h
    apply hR0
    rw [← sum_homogeneousComponent R]
    simp [h]
  obtain ⟨S, hS0, hS⟩ := exists_dehomogenization (homogeneousComponent_isHomogeneous k R) hk
  apply hS0
  apply hind S
  rw [F.aff, mem_vanishingIdeal_iff]
  rintro _ ⟨x, ⟨hxO, hx0⟩, rfl⟩
  rw [aeval_eq_eval, eval_rename, hS]
  apply eval_homogeneousComponent_eq_zero C' hsmul hRC k
  refine ⟨(thetaNull₂ M x c₀)⁻¹ • thetaNull₂ M x, ?_, ?_⟩
  · obtain ⟨γ, hγ, x', hx', rfl⟩ := hxO
    obtain ⟨s, hs, hs'⟩ := (hA.1 γ).1 hγ x' hx'.1
    refine ⟨(thetaNull₂ M (act γ.1 x') c₀)⁻¹ * s, mul_ne_zero (inv_ne_zero hx0) hs, x', hx', fun i => ?_⟩
    simp [hs', mul_assoc]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [q, hx0]
    · simp [q, F.rat, div_eq_inv_mul]

private lemma exists_algIndependent_orbit_weaklySpecial (hL2 : L2) (hA2 : A2) (hA3 : A3) (hA8 : A8) (hA9 : A9)
    (hL : Lvl g M 𝒯) {𝔩 : Lie g} {τ : Pt g} (hN : Nor 𝔩 τ) :
    ∃ (c₀ : LevelCharacteristic g M) (j : Fin (md 𝔩 τ) → LevelCharacteristic g M),
      (∃ x ∈ orb (stab g M) (ws 𝔩 τ), thetaNull₂ M x c₀ ≠ 0) ∧
        F.AlgebraicIndependentModIdeal (F.aff (thetaNull₂ M) c₀ (orb (stab g M) (ws 𝔩 τ))) j := by
  obtain ⟨D, Φ, hch⟩ := hA3 g 𝔩 τ hN
  obtain ⟨hhol, himm⟩ := hA8 g M 𝒯 hL (ws 𝔩 τ) τ (md 𝔩 τ) D Φ (fun x hx => hx.1) hch
  have hsub : ws 𝔩 τ ⊆ orb (stab g M) (ws 𝔩 τ) := subset_orb hL2 (stab g M) (ws 𝔩 τ)
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hch.op 0 hch.zero
  have htail : ∀ w ∈ Metric.ball (0 : Fin (md 𝔩 τ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply hrD
    rw [mem_ball_zero_iff] at hw ⊢
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
      fun i => norm_le_pi_norm w i.succ) hw
  have hmem : ∀ w ∈ Metric.ball (0 : Fin (md 𝔩 τ + 1) → ℂ) r, Φ (Fin.tail w) ∈ ws 𝔩 τ := fun w hw =>
    hch.img ▸ Set.mem_image_of_mem Φ (htail w hw)
  have hnul : ∀ i : LevelCharacteristic g M, DifferentiableOn ℂ (fun v => thetaNull₂ M (Φ v) i) D := by
    intro i
    have h := ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)).hol
    have h' : HolomorphicOnSiegel (fun τ' : Pt g => thetaNull₂ M τ' i) := by simpa only [eval_X] using h
    exact hhol _ h'
  have hdtail : Differentiable ℂ (fun w : Fin (md 𝔩 τ + 1) → ℂ => Fin.tail w) :=
    differentiable_pi.2 fun i => differentiable_apply i.succ
  have hdiff : DifferentiableOn ℂ
      (fun w : Fin (md 𝔩 τ + 1) → ℂ => (1 + w 0) • thetaNull₂ M (Φ (Fin.tail w))) (Metric.ball 0 r) := by
    refine differentiableOn_pi.2 fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    refine DifferentiableOn.mul ((differentiable_apply 0).const_add 1).differentiableOn ?_
    exact (hnul i).comp hdtail.differentiableOn htail
  obtain ⟨j, hj⟩ := hA9 (md 𝔩 τ + 1) (LevelCharacteristic g M) _ r hr hdiff (himm 1 one_ne_zero)
  refine ⟨j 0, fun i => j i.succ, ?_, ?_⟩
  · by_contra h
    push Not at h
    refine X_ne_zero (R := ℂ) (0 : Fin (md 𝔩 τ + 1)) (hj _ fun w hw => ?_)
    simp only [eval_X, Pi.smul_apply, smul_eq_mul]
    rw [h _ (hsub (hmem w hw)), mul_zero]
  · intro R hR
    by_contra h0
    obtain ⟨H, hH0, hH⟩ := exists_homogenization h0
    refine hH0 (hj H fun w hw => hH _ fun hz => ?_)
    simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
    have hw0 : 1 + w 0 ≠ 0 := left_ne_zero_of_mul hz
    have hx0 : thetaNull₂ M (Φ (Fin.tail w)) (j 0) ≠ 0 := right_ne_zero_of_mul hz
    have hv := (MvPolynomial.mem_vanishingIdeal_iff.1 hR) _
      ⟨Φ (Fin.tail w), ⟨hsub (hmem w hw), hx0⟩, rfl⟩
    have hv' : eval (F.rat (thetaNull₂ M) (j 0) (Φ (Fin.tail w)) ∘ fun i => j i.succ) R = 0 := by
      rw [← eval_rename]
      exact hv
    refine Eq.trans (congrArg (fun y => eval y R) (funext fun i => ?_)) hv'
    simp only [Function.comp_apply, F.rat]
    exact mul_div_mul_left _ _ hw0

private lemma dim_orbit_weaklySpecial (hL2 : L2) (hL9 : L9) (hA2 : A2) (hA3 : A3) (hA4 : A4) (hA7 : A7)
    (hA8 : A8) (hA9 : A9) (hCONE : ConeFillsClosure) (hMOD : MOD) (hK1 : F.K1) (hK2 : F.K2) (hKR : F.KrullDimensionRank)
    (hL : Lvl g M 𝒯) {𝔩 : Lie g} {τ : Pt g} (hN : Nor 𝔩 τ) :
    dim (thForms M) (orb (stab g M) (ws 𝔩 τ)) = md 𝔩 τ := by
  have hsub := subvariety_orbit_weaklySpecial hL2 hL9 hA2 hA3 hA4 hA8 hCONE hL hN
  have hsub' : F.Subvariety (siegel g) (F.fm (thetaNull₂ M)) (orb (stab g M) (ws 𝔩 τ)) := hsub
  have hmod := hMOD g M 𝒯 hL
  obtain ⟨c₀, j, hx, hind⟩ := exists_algIndependent_orbit_weaklySpecial hL2 hA2 hA3 hA8 hA9 hL hN
  have hdim := (hKR (Pt g) (LevelCharacteristic g M) (siegel g) (thetaNull₂ M) 𝒯 hmod).2 _ c₀ hsub' hx
  have hprime := (((hK2 (Pt g) (LevelCharacteristic g M) (siegel g) (thetaNull₂ M) 𝒯 hmod).2 c₀).1 _ hsub' hx).1
  have hrank := (hK1 (LevelCharacteristic g M) _ hprime).1
  change F.dim (siegel g) (F.fm (thetaNull₂ M)) _ = _
  rw [hdim]
  refine le_antisymm ?_ ((hrank _).2 ⟨j, hind⟩)
  by_contra hlt
  obtain ⟨j', hj'⟩ := (hrank (md 𝔩 τ + 1)).1 (Nat.succ_le_of_lt (not_le.1 hlt))
  exact not_algIndependent_orbit_weaklySpecial hA2 hA7 hL hN c₀ j' hj'

end SiegelZilberPink

theorem SiegelZilberPink.WeaklySpecialDomains.weaklySpecialAlgebraicity_of : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.A2 → SiegelZilberPink.A3 → SiegelZilberPink.A4 → SiegelZilberPink.A7 → SiegelZilberPink.A8 → SiegelZilberPink.A9 → SiegelZilberPink.ConeFillsClosure → SiegelZilberPink.MOD → SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.WeaklySpecialAlgebraicity := by
  intro hL2 hL9 hA2 hA3 hA4 hA7 hA8 hA9 hCONE hMOD hK1 hK2 hKR g M 𝒯 hL
  exact ⟨fun 𝔩 τ hN => ⟨SiegelZilberPink.subvariety_orbit_weaklySpecial hL2 hL9 hA2 hA3 hA4 hA8 hCONE hL hN,
      SiegelZilberPink.dim_orbit_weaklySpecial hL2 hL9 hA2 hA3 hA4 hA7 hA8 hA9 hCONE hMOD hK1 hK2 hKR hL hN⟩,
    fun 𝔩 τ hN => SiegelZilberPink.weaklySpecial_eq_zero_or_eq_zero hA2 hA3 hA4 hA8 hL hN⟩
