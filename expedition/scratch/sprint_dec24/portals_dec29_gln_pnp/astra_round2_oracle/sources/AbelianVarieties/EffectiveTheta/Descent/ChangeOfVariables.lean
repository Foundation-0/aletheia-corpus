import AbelianVarieties.EffectiveTheta.Descent.Defs

namespace FibrePower

open GaussHyp MvPolynomial NumberField Height Module Function Set

variable {ι ι' σ B B' Z R F : Type} [DecidableEq B] [DecidableEq B'] [CommRing R] [CommRing F] [Algebra R F]

omit [Algebra R F] in
private theorem weighted_eval₂ {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] {w : ι → M} {w' : ι' → M'}
    (T : M →+ M') (g : R →+* F) {h : ι → MvPolynomial ι' F} (hh : ∀ l, (h l).IsWeightedHomogeneous w' (T (w l)))
    {G : MvPolynomial ι R} {k : M} (hG : G.IsWeightedHomogeneous w k) :
    (eval₂ (C.comp g) h G).IsWeightedHomogeneous w' (T k) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun l _ => ?_) _
  rw [map_nsmul]
  exact (hh l).pow _

theorem small_mono {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (h : Small β m G) (hn : m ≤ n) : Small β n G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

theorem Blocked.rename [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    {G : MvPolynomial ι R} (h : Blocked β G) : Blocked β' (rename φ G) := by
  obtain ⟨k, hk⟩ := h
  let T : (B → ℕ) →ₗ[ℕ] B' → ℕ := Fintype.linearCombination ℕ fun b => Pi.single (ψ b) 1
  refine ⟨T k, ?_⟩
  rw [rename_eq_aeval, aeval_def, algebraMap_eq]
  refine weighted_eval₂ T.toAddMonoidHom (RingHom.id R) (fun l => ?_) hk
  rw [show T.toAddMonoidHom (Pi.single (β l) 1) = Pi.single (β' (φ l)) 1 by simp [T, hφ]]
  exact isWeightedHomogeneous_X R _ (φ l)

omit [Algebra R F] in
theorem Blocked.map {β : ι → B} (φ : R →+* F) {G : MvPolynomial ι R} (h : Blocked β G) : Blocked β (map φ G) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun d hd => hk fun e => hd ?_⟩
  rw [coeff_map, e, map_zero]

theorem blocked_unit {G : MvPolynomial ι R} : Blocked (fun _ => ()) G ↔ ∃ k, G.IsHomogeneous k := by
  have key (d : ι →₀ ℕ) : Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d () = Finsupp.weight 1 d := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun ⟨k, hk⟩ => ⟨k (), fun d hd => ?_⟩, fun ⟨k, hk⟩ => ⟨fun _ => k, fun d hd => funext fun _ => ?_⟩⟩
  · rw [← key, hk hd]
  · exact (key d).trans (hk hd)

theorem small_rename [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    (hi : Injective φ) {n : ℕ} {G : MvPolynomial ι ℤ} (h : Small β n G) : Small β' n (rename φ G) := by
  refine ⟨Blocked.rename ψ hφ h.1, (totalDegree_rename_le φ G).trans h.2.1, fun α => ?_⟩
  by_cases e : ∃ u : ι →₀ ℕ, u.mapDomain φ = α
  · obtain ⟨u, rfl⟩ := e
    rw [coeff_rename_mapDomain φ hi]
    exact h.2.2 u
  · rw [coeff_rename_eq_zero φ G α fun u hu => absurd ⟨u, hu⟩ e]
    exact Nat.zero_le n

private theorem slope_C [Fintype ι] (x w : ι → F) (c : R) : slope x w (C c) = 0 := by
  simp [slope]

private theorem slope_add [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    slope x w (p + q) = slope x w p + slope x w q := by
  simp [slope, mul_add, Finset.sum_add_distrib]

private theorem slope_mul [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    slope x w (p * q) = aeval x p * slope x w q + aeval x q * slope x w p := by
  simp only [slope, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem slope_X [Fintype ι] (x w : ι → F) (l : ι) : slope x w (X l : MvPolynomial ι R) = w l := by
  classical
  simp [slope, pderiv_X, Pi.single_apply, apply_ite (aeval x)]

theorem slope_rename [Fintype ι] [Fintype ι'] (φ : ι → ι') (x w : ι' → F) (G : MvPolynomial ι R) :
    slope x w (rename φ G) = slope (x ∘ φ) (w ∘ φ) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [rename_C, slope_C, slope_C]
  | add p q hp hq => rw [map_add, slope_add, slope_add, hp, hq]
  | mul_X p l hp => simp [slope_mul, slope_X, hp, aeval_rename]

theorem aeval_fibre (z : Z → F) (x : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    aeval x (fibre z G) = aeval (Sum.elim z x) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [fibre]
  | add p q hp hq => simpa [fibre] using congrArg₂ (· + ·) hp hq
  | mul_X p l hp =>
    unfold fibre at hp ⊢
    rw [map_mul, map_mul, map_mul, hp]
    cases l <;> simp

theorem slope_fibre [Fintype Z] [Fintype ι] (z : Z → F) (x w : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    slope x w (fibre z G) = slope (Sum.elim z x) (Sum.elim 0 w) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [fibre, aeval_C, MvPolynomial.algebraMap_apply, slope_C, slope_C]
  | add p q hp hq =>
    unfold fibre at hp hq ⊢
    rw [map_add, slope_add, slope_add, hp, hq]
  | mul_X p l hp =>
    have e := aeval_fibre z x p
    unfold fibre at hp e ⊢
    rw [map_mul, slope_mul, slope_mul, hp, e, slope_X, aeval_X]
    cases l <;> simp [slope_C, slope_X]

theorem totalDegree_fibre_le (z : Z → F) (G : MvPolynomial (Z ⊕ ι) ℤ) : (fibre z G).totalDegree ≤ G.totalDegree := by
  rw [fibre, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun l _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  cases l with
  | inl i => simp
  | inr i => exact (isHomogeneous_X F i).totalDegree_le

theorem Blocked.fibre {r : ℕ} (z : Z → F) {G : MvPolynomial (Z ⊕ Fin r × ι) ℤ} (h : Blocked block G) :
    Blocked Prod.fst (fibre z G) := by
  obtain ⟨k, hk⟩ := h
  let T : (Option (Fin r) → ℕ) →+ Fin r → ℕ := (LinearMap.funLeft ℕ ℕ some).toAddMonoidHom
  refine ⟨T k, ?_⟩
  rw [FibrePower.fibre, aeval_def, Subsingleton.elim (algebraMap ℤ _) (C.comp (Int.castRingHom F))]
  refine weighted_eval₂ T (Int.castRingHom F) (fun l => ?_) hk
  cases l with
  | inl i =>
    rw [show T (Pi.single (block (.inl i : Z ⊕ Fin r × ι)) 1) = 0 from
      funext fun j => by simp [T, block, LinearMap.funLeft_apply]]
    exact isWeightedHomogeneous_C _ (z i)
  | inr v =>
    rw [show T (Pi.single (block (.inr v : Z ⊕ Fin r × ι)) 1) = Pi.single v.1 1 from
      funext fun j => by simp [T, block, LinearMap.funLeft_apply, Pi.single_apply]]
    exact isWeightedHomogeneous_X F _ v

end FibrePower
