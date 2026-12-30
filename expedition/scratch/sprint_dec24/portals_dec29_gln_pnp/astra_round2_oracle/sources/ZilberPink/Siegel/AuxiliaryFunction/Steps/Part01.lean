import ZilberPink.Siegel.AuxiliaryFunction.Steps.Part06

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open Polynomial

def PolynomiallyBounded (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem PolynomiallyBounded.const (k : ℕ) : PolynomiallyBounded fun _ => k := ⟨k, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)⟩
theorem PolynomiallyBounded.id : PolynomiallyBounded fun W => W := ⟨1, fun _ _ => by simp⟩
theorem PolynomiallyBounded.mul {f g : ℕ → ℕ} : PolynomiallyBounded f → PolynomiallyBounded g → PolynomiallyBounded fun W => f W * g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun W h => by rw [pow_add]; exact Nat.mul_le_mul (ha W h) (hb W h)⟩
theorem PolynomiallyBounded.pow {f : ℕ → ℕ} (k : ℕ) : PolynomiallyBounded f → PolynomiallyBounded fun W => f W ^ k
  | ⟨a, ha⟩ => ⟨a * k, fun W h => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha W h) k⟩
theorem PolynomiallyBounded.add {f g : ℕ → ℕ} : PolynomiallyBounded f → PolynomiallyBounded g → PolynomiallyBounded fun W => f W + g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b + 1, fun W h => by
    have h1 := (ha W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    have h3 := Nat.mul_le_mul_left (W ^ (a + b)) h
    rw [pow_succ]; show f W + g W ≤ _; omega⟩

def Bd (x : ℝ) (Y : ℕ) : Prop := 0 ≤ x ∧ x ≤ 2 ^ Y
theorem Bd.mul {x y : ℝ} {a b : ℕ} (h : Bd x a) (h' : Bd y b) : Bd (x * y) (a + b) :=
  ⟨mul_nonneg h.1 h'.1, by rw [pow_add]; exact mul_le_mul h.2 h'.2 h'.1 (by positivity)⟩
theorem Bd.pow {x : ℝ} {a k m : ℕ} (h : Bd x a) (hk : k ≤ m) : Bd (x ^ k) (a * m) :=
  ⟨pow_nonneg h.1 k, (pow_le_pow_left₀ h.1 h.2 k).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left a hk))⟩
theorem Bd.nat {m Y : ℕ} (h : m ≤ Y) : Bd m Y :=
  ⟨by positivity, by exact_mod_cast h.trans Nat.lt_two_pow_self.le⟩
theorem Bd.tp (Y : ℕ) : Bd (2 ^ Y) Y := ⟨by positivity, le_rfl⟩
theorem Bd.two (Y : ℕ) : Bd (2 * 2 ^ Y) (Y + 1) := ⟨by positivity, by rw [pow_succ']⟩
theorem Bd.le {x : ℝ} {a b : ℕ} (h : Bd x a) (l : a ≤ b) : x ≤ 2 ^ b := h.2.trans (pow_le_pow_right₀ one_le_two l)

variable {L : Type} [Field L] [CharZero L] {n : ℕ}

theorem lin (sg : SiegelLemmaRows) {μ τ : Type} [Fintype μ] [Fintype τ] {y : Fin n → L} (hy : AlgebraicIndependent ℚ y)
    (c : μ → τ → L) (G : μ → τ → MvPolynomial (Fin n) ℚ) (F : μ → τ → MvPolynomial (Fin n) ℤ) (α β : τ → L)
    (hα : ∀ t, α t ≠ 0) (hβ : ∀ t, β t ≠ 0) (hG : ∀ m t, jQ y (G m t) = α t * c m t)
    (hF : ∀ m t, intPolyEval y (F m t) = β t * c m t) {D B : ℕ} (hD : ∀ m t i, (G m t).degreeOf i ≤ D) (b1 : 1 ≤ B)
    (hB : ∀ m t s, |(F m t).coeff s| ≤ B) (hc : Fintype.card τ * (D + 1) ^ n < Fintype.card μ) :
    ∃ x : μ → ℤ, x ≠ 0 ∧ (∀ t, ∑ m, x m * c m t = 0) ∧
      ∀ m, |x m| ≤ ((Fintype.card μ * B) ^ Fintype.card μ : ℕ) := by
  classical
  let A : Matrix (τ × (Fin n → Fin (D + 1))) μ ℚ := fun r m =>
    (G m r.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (r.2 i : ℕ))
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) (by simpa using hc))
  have h1 : ∀ t, ∑ m, MvPolynomial.C (x m) * G m t = 0 := fun t => by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero]
    by_cases hs : ∀ i, s i ≤ D
    · have := congrFun (LinearMap.mem_ker.1 hx) (t, fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩)
      change ∑ m, (G m t).coeff (Finsupp.equivFunOnFinite.symm ⇑s) * x m = 0 at this
      simpa [mul_comm] using this
    · refine Finset.sum_eq_zero fun m _ => ?_
      rw [MvPolynomial.notMem_support_iff.1 fun h => hs fun i =>
        (MvPolynomial.monomial_le_degreeOf i h).trans (hD m t i), mul_zero]
  have h2 : ∀ t, ∑ m, (x m : L) * c m t = 0 := fun t => by
    have := congrArg (jQ y) (h1 t)
    simp only [map_sum, map_mul, hG, map_zero, mul_left_comm _ (α t), ← Finset.mul_sum] at this
    simpa using (mul_eq_zero.1 this).resolve_left (hα t)
  have h3 : ∀ t, ∑ m, MvPolynomial.C (x m) * MvPolynomial.map (algebraMap ℤ ℚ) (F m t) = 0 := fun t =>
    algebraicIndependent_iff_injective_aeval.1 hy (by
      simp only [map_sum, map_mul, MvPolynomial.aeval_map_algebraMap, ← jZ_eq_aeval, hF, map_zero,
        mul_left_comm _ (β t), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (by simpa using h2 t))
  obtain ⟨z, z0, hz, hb⟩ := sg (τ × (Fin n →₀ ℕ)) μ (fun r m => (F m r.1).coeff r.2) B b1 (fun r m => hB m r.1 r.2)
    ⟨x, x0, fun r => by
      have := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff r.2) (h3 r.1)
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
      simpa [mul_comm] using this⟩
  refine ⟨z, z0, fun t => ?_, hb⟩
  have h4 : ∑ m, MvPolynomial.C (z m) * F m t = 0 := by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simpa [mul_comm] using hz (t, s)
  have := congrArg (intPolyEval y) h4
  simp only [map_sum, map_mul, hF, map_zero, mul_left_comm _ (β t), ← Finset.mul_sum] at this
  simpa using (mul_eq_zero.1 this).resolve_left (hβ t)

theorem vandermonde_auxiliary {ι Γ : Type} [DecidableEq ι] [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} (B : Finset ι)
    (a r : ι → L) (hr : ∀ i, v (r i) ≤ 1) {γ : Γ} (h : ∀ k < B.card, v (∑ i ∈ B, a i * r i ^ k) ≤ γ) {i₀ : ι}
    (hi : i₀ ∈ B) : v (a i₀ * ∏ σ ∈ B.erase i₀, (r i₀ - r σ)) ≤ γ := by
  have key : ∀ (S : Finset ι) (k : ℕ), S.card + k < B.card →
      v (∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k) ≤ γ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro k hk; simpa using h k (by simpa using hk)
    | insert s S hs ih =>
      intro k hk
      rw [Finset.card_insert_of_notMem hs] at hk
      have e : ∑ i ∈ B, a i * (∏ σ ∈ insert s S, (r i - r σ)) * r i ^ k =
          ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ (k + 1) -
            r s * ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.prod_insert hs]; ring
      rw [e]
      refine v.map_sub_le (ih _ (by omega)) ?_
      rw [v.map_mul]; exact (mul_le_of_le_one_left' (hr s)).trans (ih _ (by omega))
  have := key (B.erase i₀) 0 (Finset.card_erase_lt_of_mem hi)
  rwa [Finset.sum_eq_single_of_mem i₀ hi fun i h1 h2 => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h2, h1⟩) (sub_self _)]; simp, pow_zero, mul_one] at this

theorem linearIndependent_congr_of_forall_eq {ι : Type} {f g : ι → L} (h : LinearIndependent ℚ f) (e : ∀ i, f i = g i) :
    LinearIndependent ℚ g := funext e ▸ h

theorem pow_indep {K : Type} [Field K] [Algebra K L] (u : L) (c : Fin (minpoly K u).natDegree → K)
    (h : ∑ k, algebraMap K L (c k) * u ^ (k : ℕ) = 0) (k : Fin (minpoly K u).natDegree) : c k = 0 :=
  Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := K) u) c (by simpa only [Algebra.smul_def] using h) k

theorem mon_zero {σ : Type} [Fintype σ] [DecidableEq σ] {T : σ → L} (hT : AlgebraicIndependent ℚ T) (u : L) (D : ℕ)
    (z : (σ → Fin D) × Fin (deg T u) → ℤ) (h : ∑ m, (z m : L) * ((∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)) = 0) :
    z = 0 := by
  have h1 : LinearIndependent ℚ fun m : σ → Fin D => ∏ i, T i ^ (m i : ℕ) :=
    linearIndependent_congr_of_forall_eq (((MvPolynomial.basisMonomials σ ℚ).linearIndependent.map' (MvPolynomial.aeval T).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 hT))).comp
      (fun m : σ → Fin D => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) fun m m' e =>
        funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)) fun m => by
      simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  funext m
  rw [Fintype.sum_prod_type_right] at h
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  have h2 : ∑ a : σ → Fin D, (z (a, m.2) : L) * ∏ i, T i ^ (a i : ℕ) = 0 := congrArg Subtype.val
    (pow_indep (K := K0 T) u (fun k => ⟨∑ a : σ → Fin D, (z (a, k) : L) * ∏ i, T i ^ (a i : ℕ), sum_mem fun a _ =>
      mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (T_K0 T i) _)⟩) h m.2)
  have := Fintype.linearIndependent_iff.1 h1 (fun a => (z (a, m.2) : ℚ)) (by simpa [Algebra.smul_def] using h2) m.1
  exact_mod_cast this

theorem ax_holds (p1 : P1) (p3 : P3) (sg : SiegelLemmaRows) (refl : InversionAlgebraicIndependent) (ext : IntegralHomExtension₂) (h4 : H4) (h6 : H6) (prim : SmallPrimitiveElement₂)
    (disc : DiscriminantAsResultant) (aux_existence_result : DerivationExtensionExists) (dsz : DerivationSizeBound) : AuxiliaryFunctionExists := by
  intro n
  obtain ⟨c₀, dsz⟩ := dsz
  let fX : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (fX W + 1) * fX W * (2 * fX W) + fX W ^ c₀
  let f2 : ℕ → ℕ := fun W => fX W + (fX W + (f1 W + 1) * fX W)
  let fν : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let f3 : ℕ → ℕ := fun W => fν W + ((fν W + f2 W) * fν W + fX W * fX W) + (fX W + 1) * fX W
  have bX : PolynomiallyBounded fX := (PolynomiallyBounded.const _).mul (PolynomiallyBounded.id.pow 3)
  have b1 : PolynomiallyBounded f1 := (((bX.add (PolynomiallyBounded.const 1)).mul bX).mul ((PolynomiallyBounded.const 2).mul bX)).add (bX.pow c₀)
  have b2 : PolynomiallyBounded f2 := bX.add (bX.add ((b1.add (PolynomiallyBounded.const 1)).mul bX))
  have bν : PolynomiallyBounded fν := (PolynomiallyBounded.id.pow _).mul PolynomiallyBounded.id
  obtain ⟨c, hc⟩ : PolynomiallyBounded f3 := (bν.add (((bν.add b2).mul bν).add (bX.mul bX))).add ((bX.add (PolynomiallyBounded.const 1)).mul bX)
  refine ⟨c, ?_⟩
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O KK B hKK hN hκ hx hJ hC hS hO hB cnt
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (K0 T) L κ x
  rw [← hKK] at he hu
  set u := ∑ i, (e i : L) * x i with hue
  have hi : IsIntegral (K0 T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (K0 T) KK := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : deg T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have uK : u ∈ KK := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have TK : ∀ i, T i ∈ KK := fun i => KK.algebraMap_mem ⟨T i, T_K0 T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = fX W := ⟨_, rfl⟩
  have w1 : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have w3 : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have w4 : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans w1
  have w5 : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have o2 : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have su : HasPolyHouseBound T u X₂ (2 ^ X) := (HasPolyHouseBound.sum Finset.univ fun i _ => (((HasPolyHouseBound.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((Bd.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((Bd.nat le_rfl).pow le_rfl).mul (Bd.tp X₂))).le (by omega))
  obtain ⟨sd, Δ, Δ0, -, ⟨b, sb, hb⟩, -⟩ := disc _ L T hT u X₂ _ (o2 X) su
  rw [hN'] at sd sb
  obtain ⟨a, Δ', rfl, hΔ'⟩ := (p3 _ Δ 0 0 0).2.2 Δ0
  obtain ⟨δ, hδ⟩ := aux_existence_result _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using lift_aut KK
  have cB : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (K0 T) KK L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (deg T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have mK : ∀ m, mon m ∈ KK := fun m => mul_mem (prod_mem fun i _ => pow_mem (TK i) _) (pow_mem uK _)
  have sp : ∀ k ≤ N, HasPolyHouseBound T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (su.pow k).mono (Nat.mul_le_mul_right _ hk) ((Bd.tp X).pow (by omega)).2
  have sm : ∀ m, HasPolyHouseBound T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (HasPolyHouseBound.prod Finset.univ fun i _ => ((HasPolyHouseBound.var (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => lj δ ext refl h4 h6 hT d0 d1 hN hJ hC hS hO hB g hg
    (Δ' ^ (2 * (Lam N t.1).card)) (mul_mem (mK m) (pow_mem uK t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (Lam N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (Lam N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (o2 _) (o2 _)) (o2 (f1 W))
    (((sm m).mul (sp t.2 (t.2.2.le.trans cB))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (Lam N t.1).card ≤ X := (card_Lam N t.1).trans (w3 _ _ _ (by omega) (by omega) (by omega))
      have hq : PS ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have k1 : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have k2 : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine bd_mono (B := 1) (by positivity) ?_ r1 w5 (o2 X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul k1 k2 (by positivity) (by positivity)
      have s1 := dsz _ L T hT δ 0 d0 d1 u X _ (Lam N t.1) (by omega) (su.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, q1, q2⟩ := (mem_Lam (e := p.1) (m := p.2)).1 hp
          have := w3 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((sb.pow (2 * (Lam N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((Bd.two X).pow (m := X) (by have := w3 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (Bd.tp _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l hG1 hG2 hF1 hF2 using main
  have hκ' := frac_jZ_of_algebraicIndependent (algebraicIndependent_yy hT.1)
  have cμ : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have cν : Fintype.card μ ≤ fν W := by
    rw [cμ, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, zb⟩ := lin sg (algebraicIndependent_yy hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.ne (k0_ne hJ)))
    (fun t => hκ'.ne (by rw [map_pow]; exact pow_ne_zero _ (k0_ne hΔ'))) hG2 hF2
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (hG1 m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (hF1 m t)).2 s).trans (((Bd.nat (Y := X) (by omega)).mul ((Bd.nat (Y := X) (by omega)).mul
        ((Bd.two _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [cμ]; simpa using cnt)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have ΨK : Ψ ∈ KK := sum_mem fun m _ => mul_mem (intCast_mem _ _) (mK m)
  have dK : dif T u ∈ KK := by
    rw [dif, aeval_sum]; exact sum_mem fun i _ => mul_mem (KK.algebraMap_mem _) (pow_mem uK i)
  have Ψ0 : Ψ ≠ 0 := fun e => z0 (mon_zero hT.1 u D₀ z e)
  have sΨ := HasPolyHouseBound.sum Finset.univ fun m _ => ((HasPolyHouseBound.intCast (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast zb m)).mul (sm m)
  refine ⟨⟨Ψ * dif T u, mul_mem ΨK dK⟩, fun e => mul_ne_zero Ψ0 (dif_ne u) (congrArg Subtype.val e),
    (sΨ.mul sd).mono (le_of_eq (by ring)) ((((Bd.nat cν).mul ((((Bd.nat cν).mul (Bd.tp _)).pow cν).mul (Bd.tp _))).mul
      ((Bd.two X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := disc_valuation_of_over hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.ld δ hT.1 d0 d1
  have vO : ∀ (g : L ≃ₐ[K0 T] L), ∀ a ∈ AZ T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.mem_of_mem_integralClosureInt (map_mem_integralClosureInt (g : L →+* L) (aut_T g) ha))
  have van := vandermonde_auxiliary (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => vO _ _ su.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ AZ T := mul_mem sΨ.1 (pow_mem su.1 i)
      obtain ⟨b, hb⟩ := d.rat hB M ⟨_, mul_mem ΨK (pow_mem uK i)⟩ fun σ => hO.mem_of_mem_integralClosureInt (algHom_mem_integralClosureInt σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.vanish δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => vO _ _ m1) hb fun k hk => ?_
      have e1 : DD δ (Lam N k) (Ψ * u ^ i) = ∑ m, (z m : L) * DD δ (Lam N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, DD_const_mul δ (δ.map_intCast _)]
      have e2 : DD δ (Lam N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (DD δ (Lam N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [DD_map_algEquiv δ _ (der_aut δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.pos k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int_le _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, es, hs⟩ := dif_prod (K := K0 T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at es
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), es, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans van
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (vO _ _ su.1)) ((O.valuation_le_one_iff _).1 (vO (g' * g ι) _ su.1))

end SiegelZilberPink.ScaleAuxiliaryFunction
