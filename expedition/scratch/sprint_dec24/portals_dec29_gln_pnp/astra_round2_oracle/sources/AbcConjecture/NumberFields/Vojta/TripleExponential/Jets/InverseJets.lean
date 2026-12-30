module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.InverseJetsFiltrations
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.InverseJetsRecursion

@[expose] public section

noncomputable section

namespace AbcNumberFields.V.Four

open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Aux.HenselBall
open AbcNumberFields.SharpDiscriminant.Rat (wittEval)
open AbcNumberFields.V.Four.InverseJetsAux

section Assembly

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}

private theorem det_map_eq (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (levelZeroJacobian₂ p f).det := by
  rw [RingHom.map_det]
  rfl

private theorem jetWeight_pos {m : ℕ} (v : Fin s × Fin m) : 0 < wW p v := by
  unfold wW
  have := (Fact.out : p.Prime).pos
  positivity

private theorem totalDegree_levelZeroJacobian_le {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (levelZeroJacobian₂ p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((totalDegree_pderiv_le l (f i)).trans (hf i))

open Classical in
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0

private theorem algebraMap_pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec

private theorem pre_zero {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [algebraMap_pre ⟨0, map_zero _⟩, map_zero])

end Assembly

section Bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem invJet_bounds {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (levelZeroJacobian₂ p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    invJet (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (coeffFil (signFil (FractionRing (MvPolynomial (Fin (t + 1)) K))) (wW p) 1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      invJet (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (coeffFil (poleFil (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (levelZeroJacobian₂ p f).det)
          (wW p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      invJet (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (coeffFil (degFil (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (levelZeroJacobian₂ p f).det hΔ)
          (wW p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (levelZeroJacobian₂ p f).det with hΔdef
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hd0 : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (JetPolynomial₂ F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (JetPolynomial₂ F (t + 1) m)).injective p
  set S := JetPolynomial₂ F (t + 1) m with hS
  have hcS : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have hsign : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (signFil F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((levelZeroJacobian₂ p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using totalDegree_adjugate_le (levelZeroJacobian₂ p f) (totalDegree_levelZeroJacobian_le f hf) i l
  have hinv : ∀ k i l, invCoeff p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((levelZeroJacobian₂ p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [invCoeff, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), yVar (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [yVar, hk, dite_true]
  have hqpos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hpoleMem : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (poleFil (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have hdegMem : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (degFil (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have hKR : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have hqN : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨invJet_mem (F := F) p f g hf m _ (coeffFil_mono (signFil_mono F) _ _)
    (fun r => by rw [hcS]; exact C_mem_coeffFil _ _ (hsign _ le_rfl)) 0 1 0 0
    (fun l => C_mem_coeffFil _ _ (hsign _ le_rfl))
    (fun k i l => C_mem_coeffFil _ _ (hsign _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert X_mem_coeffFil (signFil F) (wW p) 1 (l, ⟨k, hk⟩) using 2
      simp [wW])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine invJet_mem (F := F) p f g hf m _ (coeffFil_mono (poleFil_mono Δ) _ _)
      (fun r => by
        rw [hcS]
        exact C_mem_coeffFil _ _ (hpoleMem _ (algebraMap K R r) le_rfl (by simp [hKR])))
      0 2 1 1
      (fun l => C_mem_coeffFil _ _ (hpoleMem _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => C_mem_coeffFil _ _ (by
        rw [hqN]
        exact hpoleMem _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine coeffFil_mono (poleFil_mono Δ) _ _ ?_
          (X_mem_coeffFil (poleFil (L := F) Δ) (wW p) 0 _)
        have := hqpos k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine invJet_mem (F := F) p f g hf m _ (coeffFil_mono (degFil_mono Δ hΔ) _ _)
      (fun r => by
        rw [hcS]
        exact C_mem_coeffFil _ _ (hdegMem _ 0 (algebraMap K R r) (by simp [hKR])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => C_mem_coeffFil _ _ (hdegMem _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => C_mem_coeffFil _ _ (hdegMem _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((levelZeroJacobian₂ p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((levelZeroJacobian₂ p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [hqpos k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine coeffFil_mono (degFil_mono Δ hΔ) _ _ ?_
          (X_mem_coeffFil (degFil (L := F) Δ hΔ) (wW p) 0 _)
        have := hqpos k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i

end Bounds

section Universality

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem eval_eq_of_map {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (levelZeroJacobian₂ p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → JetPolynomial₂ (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (levelZeroJacobian₂ p f).det ^ (2 * wW p v)) *
        invJet (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (levelZeroJacobian₂ p f).det ^ (2 * wW p v) * (x v.1).coeff (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (wittEval p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (levelZeroJacobian₂ p f).det with hΔdef
  obtain ⟨hι, hgen⟩ := invJet_generic p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let yU : Fin (t + 1) × Fin m → U := fun v' =>
    (wittEval p K (genPt p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have hUid : rename (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * wW p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ yU (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun lk : Fin (t + 1) × ℕ => (x lk.1).coeff lk.2
  have hψX : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have hψρ : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun lk : Fin (t + 1) × ℕ => (x lk.1).coeff lk.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, hψX, aeval_X]
  have hψy : ∀ v', ψ (yU v') = (wittEval p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have hmap := map_wittEval p ψ (genPt p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (genPt p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact hψX l n
    rw [hx] at hmap
    rw [← hmap, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun lk : Fin (t + 1) × ℕ => (x lk.1).coeff lk.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← hψX, ← map_pow, ← map_mul, hUid, ← AlgHom.coe_toRingHom, eval₂_comp_left, hψρ]
  congr 1
  funext v'
  exact hψy v'

end Universality

theorem inverseJets_holds : InverseJets := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hlev0 : ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (t + 1)) A),
      (wittEval p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (levelZeroJacobian₂ p f).det := by
    intro A _ _ x
    rw [coeff_zero_wittEval, det_map_eq]
  by_cases hΔ : (levelZeroJacobian₂ p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [hlev0, hΔ, map_zero, zero_pow (by have := jetWeight_pos (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (levelZeroJacobian₂ p f).det with hΔdef
  set d : F := algebraMap R F Δ with hd
  have hqpos : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := totalDegree_det_le (levelZeroJacobian₂ p f) (fun _ => g) (totalDegree_levelZeroJacobian_le f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have hWdef : ∀ v : Fin (t + 1) × Fin m,
      ((wW p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := fun v => by
    simp [wW]
  let ξ : Fin (t + 1) × Fin m → JetPolynomial₂ F (t + 1) m := fun v => invJet (F := F) p f m v.2 v.1
  let ξ' : Fin (t + 1) × Fin m → JetPolynomial₂ F (t + 1) m := fun v => C (d ^ (2 * wW p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have hzN : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' hzN, pow_add, Nat.add_sub_cancel' hzN]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (ξ' v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (invJet_bounds f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * wW p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * wW p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := hqpos v.2
      have hw := hWdef v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → JetPolynomial₂ R (t + 1) m := fun v =>
    ∑ b ∈ (ξ' v).support, monomial b (pre ((ξ' v).coeff b))
  have hηc : ∀ v b, (η v).coeff b = pre ((ξ' v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, pre_zero hinj]
  have hηmap : ∀ v, map (algebraMap R F) (η v) = ξ' v := fun v => by
    ext b
    rw [coeff_map, hηc, algebraMap_pre (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, hηc] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * wW p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, pre_zero hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((invJet_bounds f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [hWdef] at h1
    push_cast at h1 ⊢
    linarith
  · rw [hηc]
    have hr := (invJet_bounds f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * wW p v) = algebraMap R F (pre ((ξ' v).coeff b)) := by
      rw [algebraMap_pre (hexists v b)]
      change _ = (C (d ^ (2 * wW p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases totalDegree_le_of_degFil Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((ξ' v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * wW p v : ℕ) : ℤ) := by
        have hw := hWdef v
        have hq := hqpos v.2
        have hδ' := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * wW p v ≤ 4 * (t + 1 + 1) * (g + 1) * wW p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [hlev0]
    exact eval_eq_of_map f m hΔ η hηmap A x v

end AbcNumberFields.V.Four
