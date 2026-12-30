import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.ShearedRelationNorms

open MvPolynomial IsogenyEstimate.G IsogenyEstimate.E

lemma pow_seventy_seven_le_two_pow (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 77 ≤ 2 ^ δ := by
  have hL : 10 ≤ Nat.log 2 δ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hδ)
  have hlt : δ < 2 ^ (Nat.log 2 δ).succ := Nat.lt_pow_succ_log_self (by norm_num) δ
  have hle : 2 ^ Nat.log 2 δ ≤ δ := Nat.pow_log_le_self 2 (by omega)
  have key : ∀ L : ℕ, 10 ≤ L → 77 * (L + 1) ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  calc δ ^ 77 ≤ (2 ^ (Nat.log 2 δ).succ) ^ 77 := Nat.pow_le_pow_left hlt.le 77
    _ = 2 ^ (77 * (Nat.log 2 δ + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 ^ Nat.log 2 δ) := Nat.pow_le_pow_right (by norm_num) (key _ hL)
    _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) hle

lemma two_mul_shear_le (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 ^ δ := by
  have h1 : δ ^ 14 + 2 ≤ 2 * δ ^ 14 := by
    have : 2 ≤ δ ^ 14 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  have h2 : δ ^ 62 + 2 ≤ 2 * δ ^ 62 := by
    have : 2 ≤ δ ^ 62 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  calc 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 * ((2 * δ ^ 14) * (2 * δ ^ 62)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = 8 * δ ^ 76 := by ring
    _ ≤ δ * δ ^ 76 := Nat.mul_le_mul_right _ (by omega)
    _ = δ ^ 77 := by ring
    _ ≤ 2 ^ δ := pow_seventy_seven_le_two_pow δ hδ

lemma bound_m (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ ≤ 2 ^ (δ ^ 2) := by
  calc 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ = (2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2))) ^ δ := by
        rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (2 ^ δ) ^ δ := Nat.pow_le_pow_left (two_mul_shear_le δ hδ) δ
    _ = 2 ^ (δ ^ 2) := by rw [← pow_mul, sq]

lemma bound_l (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) ≤ 2 ^ (δ ^ 2) := by
  refine le_trans ?_ (bound_m δ hδ)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mul_pow]
  exact Nat.le_self_pow (by omega) _

def Pre {F : Type} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → IntPolynomialTenVariables) : Prop :=
  z ≤ 10 ∧ (∀ i, (lam i).IsHomogeneous 1 ∧ (mu i).IsHomogeneous 1) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i) ∧
    (∀ i, aeval ξ (lam i) = x i) ∧
    ∀ j : Fin 10, z ≤ j.val → Lead j (m j) ∧ (m j).totalDegree ≤ δ ∧ aeval ξ (m j) = 0 ∧
      aeval ξ (pderiv j (m j)) ≠ 0

def Nrm (z A Bm : ℕ) (lam mu m : Fin 10 → IntPolynomialTenVariables) : Prop :=
  (∀ i, mvNorm (lam i) ≤ A ∧ mvNorm (mu i) ≤ A) ∧ ∀ j : Fin 10, z ≤ j.val → mvNorm (m j) ≤ Bm

lemma pre_of_state {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → IntPolynomialTenVariables} (h : IsState x z δ ξ lam mu m) : Pre x z δ ξ lam mu m := by
  obtain ⟨hz, ⟨hl, hm, hi1, hi2⟩, hx, hT, hv⟩ := h
  exact ⟨hz, fun i => ⟨(hl i).1, (hm i).1⟩, hi1, hi2, hx, fun j hj =>
    ⟨(hT j hj).1, (hT j hj).2.1, (hv j hj).1, (hv j hj).2⟩⟩

lemma state_of_pre {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → IntPolynomialTenVariables} (h : Pre x z δ ξ lam mu m) (hn : Nrm z (2 ^ (δ ^ 2)) (2 ^ (δ ^ 2)) lam mu m) :
    IsState x z δ ξ lam mu m := by
  obtain ⟨hz, hh, hi1, hi2, hx, hj⟩ := h
  exact ⟨hz, ⟨fun i => ⟨(hh i).1, (hn.1 i).1⟩, fun i => ⟨(hh i).2, (hn.1 i).2⟩, hi1, hi2⟩, hx,
    fun j hjz => ⟨(hj j hjz).1, (hj j hjz).2.1, hn.2 j hjz⟩,
    fun j hjz => ⟨(hj j hjz).2.2.1, (hj j hjz).2.2.2⟩⟩

lemma bind_shearInv_shear (h1b : E1b) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (shearInv j c) (shear j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma bind_shear_shearInv (h1b : E1b) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (shear j c) (shearInv j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma aeval_shXi {F : Type} [Field F] (h1b : E1b) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : IntPolynomialTenVariables) :
    aeval (shXi j c ξ) (bind₁ (shear j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have e : (fun i => aeval (shXi j c ξ) (shear j c i)) = ξ := by
    funext i
    have e1 : aeval (shXi j c ξ) (shear j c i) = aeval ξ (bind₁ (shearInv j c) (shear j c i)) := by
      rw [aeval_bind₁]; rfl
    rw [e1, bind_shearInv_shear h1b j c b hb i, aeval_X]
  rw [e]

lemma homog_bind (f : Fin 10 → IntPolynomialTenVariables) (hf : ∀ i, (f i).IsHomogeneous 1) (P : IntPolynomialTenVariables) (hP : P.IsHomogeneous 1) :
    (bind₁ f P).IsHomogeneous 1 := by
  have := hP.aeval (g := f) hf
  simpa using this

lemma homog_shear (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (shear j c i).IsHomogeneous 1 := by
  unfold shear
  split_ifs
  · exact (isHomogeneous_X ℤ i).add (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma homog_shearInv (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (shearInv j c i).IsHomogeneous 1 := by
  unfold shearInv
  split_ifs
  · exact (isHomogeneous_X ℤ i).sub (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma pre_shear {F : Type} [Field F] (h1b : E1b) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → IntPolynomialTenVariables} (h : Pre x z δ ξ lam mu m) (j0 : Fin 10) (hj0 : j0.val < z)
    (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    Pre x z δ (shXi j0 c ξ) (shPol j0 c lam) (shMu j0 c mu) (shPol j0 c m) := by
  obtain ⟨hz, hh, hi1, hi2, hx, hj⟩ := h
  refine ⟨hz, fun i => ⟨homog_bind _ (homog_shear j0 c) _ (hh i).1,
    homog_bind _ (fun k => (hh k).2) _ (homog_shearInv j0 c i)⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [shMu]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (shPol j0 c lam) (mu k)) = shear j0 c := by
      funext k
      show bind₁ (fun i' => bind₁ (shear j0 c) (lam i')) (mu k) = _
      rw [← bind₁_bind₁, hi1 k, bind₁_X_right]
    rw [e, bind_shear_shearInv h1b j0 c b hb i]
  · intro i
    simp only [shPol]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (shMu j0 c mu) (shear j0 c k)) = mu := by
      funext k
      show bind₁ (fun i' => bind₁ mu (shearInv j0 c i')) (shear j0 c k) = mu k
      rw [← bind₁_bind₁, bind_shearInv_shear h1b j0 c b hb k, bind₁_X_right]
    rw [e, hi2 i]
  · intro i
    simp only [shPol]
    rw [aeval_shXi h1b j0 c b hb, hx i]
  · intro j hjz
    obtain ⟨hL, hd, h0, hp⟩ := hj j hjz
    have hlt : j0 < j := by rw [Fin.lt_def]; omega
    have E := h1b 10 j0 c b hb (m j)
    refine ⟨⟨(E.2.2.2.2.2.2 j hlt).1 hL.1, ?_⟩, ?_, ?_, ?_⟩
    · simp only [shPol]; rw [E.1]; exact hL.2
    · simp only [shPol]; rw [E.1]; exact hd
    · simp only [shPol]; rw [aeval_shXi h1b j0 c b hb, h0]
    · simp only [shPol]; rw [(E.2.2.2.2.2.2 j hlt).2, aeval_shXi h1b j0 c b hb]; exact hp

lemma mvNorm_X (i : Fin 10) : mvNorm (X i : IntPolynomialTenVariables) = 1 := by
  have := IsogenyEstimate.G.PolynomialNormAndLatticeGenerators.mvNorm_monomial (σ := Fin 10) (Finsupp.single i 1) 1
  simpa [X] using this

lemma nrm_shear {F : Type} [Field F] (h1b : E1b) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → IntPolynomialTenVariables} (h : Pre x z δ ξ lam mu m) (A Bm : ℕ) (hA : 1 ≤ A)
    (hn : Nrm z A Bm lam mu m) (j0 : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    Nrm z (A * (b + 1)) (Bm * (b + 1) ^ δ) (shPol j0 c lam) (shMu j0 c mu) (shPol j0 c m) := by
  obtain ⟨hz, hh, hi1, hi2, hx, hj⟩ := h
  refine ⟨fun i => ⟨?_, ?_⟩, fun j hjz => ?_⟩
  · simp only [shPol]
    have E := (h1b 10 j0 c b hb (lam i)).2.2.1
    refine E.trans ?_
    apply Nat.mul_le_mul (hn.1 i).1
    calc (b + 1) ^ (lam i).totalDegree ≤ (b + 1) ^ 1 :=
          Nat.pow_le_pow_right (by omega) (hh i).1.totalDegree_le
      _ = b + 1 := pow_one _
  · simp only [shMu]
    have E := (IsogenyEstimate.G.G4subst_holds (Fin 10) (Fin 10) (shearInv j0 c i) mu).1 A hA
      (fun k => (hn.1 k).2)
    refine E.trans ?_
    have hs : mvNorm (shearInv j0 c i) ≤ b + 1 := by
      have E2 := (h1b 10 j0 c b hb (X i)).2.2.2.1
      rw [bind₁_X_right, mvNorm_X, totalDegree_X, one_mul, pow_one] at E2
      exact E2
    have hdeg : A ^ (shearInv j0 c i).totalDegree ≤ A := by
      calc A ^ (shearInv j0 c i).totalDegree ≤ A ^ 1 :=
            Nat.pow_le_pow_right hA (homog_shearInv j0 c i).totalDegree_le
        _ = A := pow_one _
    calc mvNorm (shearInv j0 c i) * A ^ (shearInv j0 c i).totalDegree ≤ (b + 1) * A :=
          Nat.mul_le_mul hs hdeg
      _ = A * (b + 1) := mul_comm _ _
  · simp only [shPol]
    have E := (h1b 10 j0 c b hb (m j)).2.2.1
    refine E.trans ?_
    exact Nat.mul_le_mul (hn.2 j hjz) (Nat.pow_le_pow_right (by omega) (hj j hjz).2.1)

lemma nrm_mono {z A Bm A' Bm' : ℕ} {lam mu m : Fin 10 → IntPolynomialTenVariables} (h : Nrm z A Bm lam mu m)
    (hA : A ≤ A') (hB : Bm ≤ Bm') : Nrm z A' Bm' lam mu m :=
  ⟨fun i => ⟨(h.1 i).1.trans hA, (h.1 i).2.trans hA⟩, fun j hj => (h.2 j hj).trans hB⟩

end IsogenyEstimate.X.ShearedRelationNorms

namespace IsogenyEstimate.X

open MvPolynomial IsogenyEstimate.G IsogenyEstimate.E

theorem shearTransformation_of_e1b (h1b : E1b) : ShearedStateBound := by
  intro F _ _ x z δ ξ lam mu m hδ hS hlm hm j1 j2 c1 c2 hj1 hj2 hc1 hc2
  have hpre := ShearedRelationNorms.pre_of_state hS
  have hn0 : ShearedRelationNorms.Nrm z (2 ^ δ) (2 ^ δ) lam mu m := ⟨hlm, hm⟩
  have hA : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have hpre1 := ShearedRelationNorms.pre_shear h1b hpre j1 hj1 c1 _ hc1
  have hn1 := ShearedRelationNorms.nrm_shear h1b hpre _ _ hA hn0 j1 c1 _ hc1
  have hA1 : 1 ≤ 2 ^ δ * (δ ^ 14 + 1 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpre2 := ShearedRelationNorms.pre_shear h1b hpre1 j2 hj2 c2 _ hc2
  have hn2 := ShearedRelationNorms.nrm_shear h1b hpre1 _ _ hA1 hn1 j2 c2 _ hc2
  have bm := ShearedRelationNorms.bound_m δ hδ
  have bl := ShearedRelationNorms.bound_l δ hδ
  have hb1 : 1 ≤ (δ ^ 62 + 2) ^ δ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb2 : 1 ≤ δ ^ 62 + 2 := by omega
  refine ⟨ShearedRelationNorms.state_of_pre hpre1 (ShearedRelationNorms.nrm_mono hn1 ?_ ?_),
    ShearedRelationNorms.state_of_pre hpre2 (ShearedRelationNorms.nrm_mono hn2 ?_ ?_)⟩
  · refine le_trans ?_ bl
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) = 2 ^ δ * (δ ^ 14 + 2) * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) := Nat.mul_le_mul_left _ hb2
  · refine le_trans ?_ bm
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) ^ δ = 2 ^ δ * (δ ^ 14 + 2) ^ δ * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ := Nat.mul_le_mul_left _ hb1
  · refine le_trans (le_of_eq ?_) bl; ring
  · refine le_trans (le_of_eq ?_) bm; ring

end IsogenyEstimate.X
