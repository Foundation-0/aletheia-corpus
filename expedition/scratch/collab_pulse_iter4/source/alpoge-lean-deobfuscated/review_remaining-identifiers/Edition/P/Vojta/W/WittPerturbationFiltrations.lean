/- Reading edition
Defines weighted filtrations and perturbation polynomials, bounds their degrees, and
relates truncated Witt vector corrections to lifted points and nilpotent coordinates.
-/

import P.Vojta.W.WittHenselLiftAndHomogeneousClearing

section

noncomputable section
namespace ArithmeticCore.V.Lifts3.GeomLift
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V ArithmeticCore.V.Finite2
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement2)
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial QuantitativeInputs)

section PrimeSection2
variable {p : ℕ} [Fact p.Prime]

def shiftedFiltration2 {S : Type} [CommRing S] (Φ : WittAuxiliary.Filtration2 S) (m : ℕ) : WittAuxiliary.Filtration2 (WittVector p S) where
  F γ := { carrier := {a | WittAuxiliary.HasWittDegreeBound Φ γ m a}
           zero_mem' := WittAuxiliary.HasWittDegreeBound.zero_wittVector
           add_mem' := fun ha hb => WittAuxiliary.HasWittDegreeBound.add ha hb
           neg_mem' := fun ha => WittAuxiliary.HasWittDegreeBound.neg2 ha }
  one := WittAuxiliary.HasWittDegreeBound.one2
  mul := fun ha hb => WittAuxiliary.HasWittDegreeBound.mul ha hb

theorem shifted_filtration_mono {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (shiftedFiltration2 (p := p) Φ m).F := fun _ _ h _ ha => WittAuxiliary.HasWittDegreeBound.mono hΦ ha h

end PrimeSection2

def coeffwiseFiltration {σ A : Type} [CommRing A] (𝔉 : WittAuxiliary.Filtration2 A) (w : σ → ℕ) (k : ℤ) :
    WittAuxiliary.Filtration2 (MvPolynomial σ A) where
  F x := { carrier := {P | ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a)}
           zero_mem' := fun a => by simp
           add_mem' := fun hP hQ a => by simpa using add_mem (hP a) (hQ a)
           neg_mem' := fun hP a => by rw [coeff_neg]; exact neg_mem (hP a) }
  one := by
    intro a
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using 𝔉.one
    · exact zero_mem _
  mul := by
    intro x y P Q hP hQ a
    classical
    rw [coeff_mul]
    refine sum_mem fun b hb => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have := 𝔉.mul (hP b.1) (hQ b.2)
    convert this using 2
    rw [← hb, map_add]; push_cast; ring

theorem weightedFiltration_mono3 {σ A : Type} [CommRing A] {𝔉 : WittAuxiliary.Filtration2 A} (hMono38 : Monotone 𝔉.F) (w : σ → ℕ)
    (k : ℤ) :
    Monotone (coeffwiseFiltration 𝔉 w k).F := fun _ _ h _ hP a => hMono38 (by linarith) (hP a)

def liftedTotalDegree {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

section Eval
variable {γ ι B : Type} [CommRing B]

theorem specialize_mem_filtration (𝔉 : WittAuxiliary.Filtration2 B) (hMono38 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsVars c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [evalParamsVars, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have hWitness : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h1 : (∏ i ∈ a.support, Sum.elim c x i ^ a i) ∈ 𝔉.F (∑ i ∈ a.support, (a i : ℤ)) :=
    WittAuxiliary.Filtration2.prod_mem 𝔉 fun i _ => by simpa using WittAuxiliary.Filtration2.pow 𝔉 (hWitness i) (a i)
  have h2 := 𝔉.mul (WittAuxiliary.Filtration2.intCast2 𝔉 (Q.coeff a)) h1
  refine hMono38 ?_ (by simpa using h2)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

theorem eval_at_root_mem_filtration (𝔉 : WittAuxiliary.Filtration2 B) (hMono38 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalCoeffPoly c x Θ a ∈ 𝔉.F (liftedTotalDegree a) := by
  rw [evalCoeffPoly, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => ?_
  have h := 𝔉.mul (specialize_mem_filtration 𝔉 hMono38 hc hx (a.coeff k)) (by simpa using WittAuxiliary.Filtration2.pow 𝔉 hΘ k)
  refine hMono38 ?_ h
  have : (a.coeff k).totalDegree + k ≤ liftedTotalDegree a :=
    Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk
  exact_mod_cast this

variable {B' : Type} [CommRing B']

theorem map_evalParamsVars (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (evalParamsVars c x Q) = evalParamsVars (g ∘ c) (g ∘ x) Q := by
  show (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) := funext fun i => by
    cases i <;> rfl
  rw [this]; rfl

theorem map_evalCoeffPoly2 (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (evalCoeffPoly c x Θ a) = evalCoeffPoly (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [evalCoeffPoly, Polynomial.hom_eval₂, evalCoeffPoly]
  congr 1
  exact RingHom.ext fun Q => map_evalParamsVars g c x Q

theorem specialize_sub_mem_ideal (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ thetaBase2 : B}
    (hx : ∀ i, x i - x' i ∈ I)
    (hΘ : Θ - thetaBase2 ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
        evalCoeffPoly c x Θ a - evalCoeffPoly c x' thetaBase2 a ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, map_evalCoeffPoly2, map_evalCoeffPoly2, h1, Ideal.Quotient.eq.2 hΘ]

end Eval

section Weights
variable {p : ℕ} [Fact p.Prime]

def perturbationWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : CoordIndex dep) : ℕ := p ^ v.1.2

theorem sum_slotDegree_eq_weight {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (J : WittMultiIndex fun _ : κ => n) :
    ∑ k, slotDegree p J k = Finsupp.weight (perturbationWeight p) J := by
  induction J using Finsupp.induction_linear with
  | zero => simp [slotDegree]
  | add a b ha hb => simp only [slotDegree, map_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  | single v k => simp [slotDegree, perturbationWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem indexWeight_mul_pow_eq_pPowWeight {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (J : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 J * (p : ℝ) ^ n = (Finsupp.weight (perturbationWeight p) J : ℝ) * p := by
  have h := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ J
  have h1 : indicatorWeight2 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indicatorWeight2]
  have h2 : scaledCoordWeight p n (Finset.univ : Finset ι) = (perturbationWeight p : CoordIndex (fun _ : ι => n) → ℕ) :=
    funext fun v => by simp [scaledCoordWeight, perturbationWeight]
  rw [h1, h2] at h
  linarith

end Weights

section Ideals

def firstOrderIdeal (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) where
  carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
  zero_mem' := by simp
  add_mem' := fun {P Q} hP hQ a ha => by
    classical
    rcases Finset.mem_union.mp (support_add ha) with h | h
    exacts [hP a h, hQ a h]
  smul_mem' := fun c {P} hP a ha => by
    classical
    rw [smul_eq_mul] at ha
    obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
    rcases hP e he with ⟨k, hk⟩ | h
    · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
    · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp))

variable {ν κ A : Type} [CommRing A] [Fintype ν]

theorem X_inr_mem_first_order_ideal (k : κ) : (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ firstOrderIdeal ν κ A := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h
  · subst h; exact .inl ⟨k, by simp⟩
  · exact absurd rfl ha

theorem X_inl_sq_mem_ideal (u : ν) : (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ firstOrderIdeal ν
    κ A := by
  intro a ha
  classical
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

theorem specialize_diff_mem {γ ι B : Type} [CommRing B] (I : Ideal B) (c : γ → B) {x x' : ι → B}
    (hx : ∀ i, x i - x' i ∈ I) (Q : MvPolynomial (γ ⊕ ι) ℤ) : evalParamsVars c x Q - evalParamsVars c x' Q ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, map_evalParamsVars, map_evalParamsVars, h1]

theorem eval_first_order_expansion {γ : Type} (u : ν) (c : γ → MvPolynomial (ν ⊕ κ) A) {ι : Type}
    (x : ι → MvPolynomial (ν ⊕ κ) A) (Θ : MvPolynomial (ν ⊕ κ) A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalCoeffPoly c x (Θ + X (.inl u)) a - evalCoeffPoly c x Θ a - evalCoeffPoly c x Θ
        (Polynomial.derivative a) * X (.inl u) ∈
      firstOrderIdeal ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : (Ideal.Quotient.mk (firstOrderIdeal ν κ A) (X (.inl u))) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact X_inl_sq_mem_ideal u
  rw [map_sub, map_sub, map_mul, map_evalCoeffPoly2, map_evalCoeffPoly2, map_evalCoeffPoly2, map_add]
  simp only [evalCoeffPoly, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

def filtrationIdeal {R : Type} [CommRing R] (𝔉 : WittAuxiliary.Filtration2 R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

end Ideals

section FiltrationSection
variable {σ A : Type} [CommRing A] {𝔉 : WittAuxiliary.Filtration2 A}

theorem mem_weighted_filtration_iff (w : σ → ℕ) (k x : ℤ) (P : MvPolynomial σ A) :
    P ∈ (coeffwiseFiltration 𝔉 w k).F x ↔ ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a) := Iff.rfl

theorem C_mem_filtration (w : σ → ℕ) (k : ℤ) {z : A} {x : ℤ} (hz : z ∈ 𝔉.F x) :
    (C z : MvPolynomial σ A) ∈ (coeffwiseFiltration 𝔉 w k).F x := by
  rw [mem_weighted_filtration_iff]
  intro a
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem X_mem_coeffwiseFiltration (hMono38 : Monotone 𝔉.F) (w : σ → ℕ) {k : ℤ} (hk : 0 ≤ k) (v : σ) :
    (X v : MvPolynomial σ A) ∈ (coeffwiseFiltration 𝔉 w k).F 0 := by
  rw [mem_weighted_filtration_iff]
  intro a
  classical
  rw [coeff_X']
  split_ifs with h
  · exact hMono38 (by rw [zero_add]; exact mul_nonneg hk (Nat.cast_nonneg _)) 𝔉.one
  · exact zero_mem _

end FiltrationSection

section Module2
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B)

def relationDegreeBound : ℕ :=
  max (1 + max (liftedTotalDegree 𝓜.W) (liftedTotalDegree (Polynomial.derivative 𝓜.W))) (2 + 𝓜.dl.totalDegree)

def elementWeightBound [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => liftedTotalDegree (𝓜.el f)) + 2 + 2 * relationDegreeBound 𝓜

variable {S : Type} [CommRing S]

def rootRelationPoly (c : γ → S) (T : Fin s → S) (Θ thetaPrime3 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C thetaPrime3 * (evalCoeffPoly (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    evalCoeffPoly (C ∘ c) (C ∘ T) (C Θ) 𝓜.W - evalCoeffPoly (C ∘ c) (C ∘ T) (C Θ)
        (Polynomial.derivative 𝓜.W) * X (.inl ()))

def relationPoly2 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (evalParamsVars (C ∘ c) (fun i => C (T i) + X (.inr i)) 𝓜.dl - evalParamsVars (C ∘ c) (C ∘ T) 𝓜.dl) *
      (C vb + X (.inl ()))

def rho2 (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) : S :=
  v (𝓜.inv f) * (evalCoeffPoly c (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - evalCoeffPoly c T Θ
      (𝓜.el f) * vb)

theorem relation_mem_variable_ideal (c : γ → S) (T : Fin s → S) (Θ thetaPrime3 : S) :
    rootRelationPoly 𝓜 c T Θ thetaPrime3 ∈ firstOrderIdeal Unit (Fin s) S := by
  have h1 := specialize_sub_mem_ideal (firstOrderIdeal Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
    (x' := C ∘ T) (Θ := C Θ + X (.inl ())) (thetaBase2 := C Θ + X (.inl ()))
    (fun i => by simpa using X_inr_mem_first_order_ideal (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := eval_first_order_expansion (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  have := Ideal.mul_mem_left _ (-C thetaPrime3) (add_mem h1 h2)
  rw [rootRelationPoly]
  convert this using 2
  ring

theorem mem_chartSpace (c : γ → S) (T : Fin s → S) (vb : S) :
    relationPoly2 𝓜 c T vb ∈ firstOrderIdeal Unit (Fin s) S := by
  have h := specialize_diff_mem (firstOrderIdeal Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
      (x' := C ∘ T)
    (fun i => by simpa using X_inr_mem_first_order_ideal (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section FiltrationLemmas2
variable (𝔉 : WittAuxiliary.Filtration2 S) (hMono38 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
  (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1)
include hMono38 hc hT

theorem model_eval_mem_filtration {Θ thetaPrime3 : S} (hΘ : Θ ∈ 𝔉.F 1) (hMem96 : thetaPrime3 ∈ 𝔉.F 1) :
    rootRelationPoly 𝓜 c T Θ thetaPrime3 ∈ (coeffwiseFiltration 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (relationDegreeBound 𝓜) := by
  set 𝔊 := coeffwiseFiltration 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := weightedFiltration_mono3 hMono38 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (X_mem_coeffwiseFiltration hMono38 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => C_mem_filtration _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := eval_at_root_mem_filtration 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
      (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := eval_at_root_mem_filtration 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := 𝔊.mul (eval_at_root_mem_filtration 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (X_mem_coeffwiseFiltration hMono38 _ le_rfl (.inl ()))
  have h4 := sub_mem (sub_mem (hm (le_max_left (liftedTotalDegree 𝓜.W : ℤ)
      (liftedTotalDegree (Polynomial.derivative 𝓜.W))) h1)
    (hm (le_max_left (liftedTotalDegree 𝓜.W : ℤ) (liftedTotalDegree (Polynomial.derivative 𝓜.W))) h2))
    (hm (by simp) h3)
  have h5 := 𝔊.mul (neg_mem (hC hMem96)) h4
  rw [rootRelationPoly]
  refine hm ?_ h5
  simp only [relationDegreeBound]; push_cast; omega

theorem relation_poly_mem_filtration {vb : S} (hvb : vb ∈ 𝔉.F 1) :
    relationPoly2 𝓜 c T vb ∈ (coeffwiseFiltration 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (relationDegreeBound 𝓜) := by
  set 𝔊 := coeffwiseFiltration 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := weightedFiltration_mono3 hMono38 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (X_mem_coeffwiseFiltration hMono38 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => C_mem_filtration _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := specialize_mem_filtration 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := specialize_mem_filtration 𝔊 hm hc' (fun i => hC (hT i)) 𝓜.dl
  have h5 := 𝔊.mul (𝔊.mul (neg_mem (hC hvb)) (sub_mem h1 h2)) (add_mem (hC hvb) (hX (.inl ())))
  rw [relationPoly2]
  refine hm ?_ h5
  simp only [relationDegreeBound]; push_cast; omega

theorem model_value_mem_filtration {Θ vb : S} {v : Φ → S} {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1)
    (hvb : vb ∈ 𝔉.F 1)
    (hWitness : ∀ f, v f ∈ 𝔉.F 1) (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (hEtaPrime4 : η' ∈ 𝔉.F 0) (f : Φ) :
    rho2 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (liftedTotalDegree (𝓜.el f) + 1)) := by
  have h1 := eval_at_root_mem_filtration 𝔉 hMono38 hc (fun i => add_mem (hT i) (hMono38 zero_le_one (hε i)))
    (add_mem hΘ (hMono38 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (hMono38 zero_le_one hEtaPrime4))
  have h3 := 𝔉.mul (eval_at_root_mem_filtration 𝔉 hMono38 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (hWitness _) (sub_mem h2 h3)

end FiltrationLemmas2

theorem relation_mem_ideal (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S}
    (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (hEtaPrime4 : η' ∈ I) (f : Φ) : rho2 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have hX := specialize_sub_mem_ideal I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (thetaBase2 := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : rho2 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((evalCoeffPoly c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
      evalCoeffPoly c T Θ (𝓜.el f)) * (vb + η') + evalCoeffPoly c T Θ (𝓜.el f) * η') := by rw [rho2]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ hX) (I.mul_mem_left _ hEtaPrime4))

variable {S' : Type} [CommRing S']

theorem map_relation_eval (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S)
    (f : Φ) : g (rho2 𝓜 c T Θ vb v ε η η' f) =
      rho2 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [rho2, map_mul, map_sub, map_add, map_evalCoeffPoly2, Function.comp_def]

theorem eval_relation_poly (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ thetaPrime3 : S) :
    eval₂Hom g y (rootRelationPoly 𝓜 c T Θ thetaPrime3) =
        -g thetaPrime3 * (evalCoeffPoly (g ∘ c) (fun i => g (T i) + y (.inr i))
      (g Θ + y (.inl ())) 𝓜.W - evalCoeffPoly (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
      evalCoeffPoly (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [rootRelationPoly, map_mul, map_neg, map_sub, map_add, map_evalCoeffPoly2, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']

theorem map_eval_substitution (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (relationPoly2 𝓜 c T vb) =
        -g vb * (evalParamsVars (g ∘ c) (fun i => g (T i) + y (.inr i)) 𝓜.dl -
      evalParamsVars (g ∘ c) (g ∘ T) 𝓜.dl) * (g vb + y (.inl ())) := by
  simp only [relationPoly2, map_mul, map_neg, map_sub, map_add, map_evalParamsVars, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']

end Module2

section Point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B)

theorem truncEq_iff {A : Type} [CommRing A] (m : ℕ) (a b : WittVector p A) :
    WittCoeffAgreement2 (m + 1) a b ↔ WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := by
  rw [WittAuxiliary.truncate_eq_iff_coeff]
  exact ⟨fun h j hj => h j (Nat.lt_succ_of_le hj), fun h j hj => h j (Nat.le_of_lt_succ hj)⟩

theorem perturbed_point_lift (lift : WittHenselLemma) {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A}
    {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A} {v : Φ → WittVector p A} (b e : Φ)
    (hP : IsPoint2 𝓜 c T Θ v) (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * evalParamsVars c T 𝓜.dl = 1)
    (he : v e * evalCoeffPoly c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (hEpsNil : ∀ i, IsNilpotent ((ε i).coeff 0)) (hEtaNilp : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η =
        WittVector.truncate (m + 1) (-v e * (evalCoeffPoly c (fun i => T i + ε i)
      (Θ + η) 𝓜.W - evalCoeffPoly c T Θ 𝓜.W - evalCoeffPoly c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (hEtaPrime4 : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (evalParamsVars c (fun i => T i + ε i) 𝓜.dl - evalParamsVars c T 𝓜.dl) * (v b + η'))) :
    ∃ (thetaBase2 : WittVector p A) (v' : Φ → WittVector p A), IsPoint2 𝓜 c (T + ε) thetaBase2 v' ∧
      ∀ f, WittCoeffAgreement2 (m + 1) (v' f) (v f * (1 + rho2 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈ nilradical A :=
      fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (hEpsNil i)
  have hNilDiff : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 hEtaNilp
  have hUnit : IsUnit (WittVector.constantCoeff (evalParamsVars c x 𝓜.dl)) := by
    have h := specialize_diff_mem (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← map_evalParamsVars, ← map_evalParamsVars] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hP.1.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : WittCoeffAgreement2 (m + 1) ((Polynomial.C (evalParamsVars c x 𝓜.dl) * Polynomial.X - 1).eval
      (v b + η')) 0 := by
    rw [truncEq_iff]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at hEtaPrime4
    linear_combination (tr (evalParamsVars c T 𝓜.dl)) * hEtaPrime4 +
      (1 - (tr (evalParamsVars c x 𝓜.dl) - tr (evalParamsVars c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have hDerivUnit2 : IsUnit (((Polynomial.derivative
      (Polynomial.C (evalParamsVars c x 𝓜.dl) * Polynomial.X - 1)).eval
      (v b + η')).coeff 0) := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero,
          Polynomial.eval_C]
    exact hUnit
  obtain ⟨d, hd, hdSpec⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hD hDerivUnit2
  have hMulEq : evalParamsVars c x 𝓜.dl * d = 1 := by
    simpa [sub_eq_zero] using hd
  have hW : WittCoeffAgreement2 (m + 1) ((𝓜.W.map (evalParamsVars c x)).eval (Θ + η)) 0 := by
    rw [truncEq_iff, Polynomial.eval_map, map_zero]
    change tr (evalCoeffPoly c x (Θ + η) 𝓜.W) = 0
    have hTrP := congrArg tr hP.2.1
    have hTrE := congrArg tr he
    simp only [map_mul, map_one, map_zero] at hTrP hTrE
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (evalCoeffPoly c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (evalCoeffPoly c x (Θ + η) 𝓜.W)) * hTrE +
      (tr (v e) * tr (evalCoeffPoly c T Θ (Polynomial.derivative 𝓜.W))) * hTrP +
      (tr (evalCoeffPoly c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * hTrE
  have hDerivUnit : IsUnit (((Polynomial.derivative (𝓜.W.map (evalParamsVars c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff (evalCoeffPoly c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := specialize_sub_mem_ideal (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 hNilDiff (Polynomial.derivative 𝓜.W)
    rw [← map_evalCoeffPoly2, ← map_evalCoeffPoly2] at h
    have hu : IsUnit (evalCoeffPoly c T Θ (Polynomial.derivative 𝓜.W)) :=
        IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨thetaBase2, hLiftSpec2, hLiftSpec⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hW hDerivUnit
  rw [Polynomial.eval_map] at hLiftSpec2
  refine ⟨thetaBase2, fun f => d * evalCoeffPoly c x thetaBase2 (𝓜.el f), ⟨IsUnit.of_mul_eq_one d hMulEq, hLiftSpec2, fun f => ?_⟩,
      fun f => ?_⟩
  · change evalParamsVars c x 𝓜.dl * (d * evalCoeffPoly c x thetaBase2 (𝓜.el f)) = evalCoeffPoly c x thetaBase2 (𝓜.el f)
    rw [← mul_assoc, hMulEq, one_mul]
  · rw [truncEq_iff] at hdSpec hLiftSpec ⊢
    have hTraceEq : tr (evalCoeffPoly c x thetaBase2 (𝓜.el f)) = tr (evalCoeffPoly c x (Θ + η) (𝓜.el f)) := by
      rw [map_evalCoeffPoly2, map_evalCoeffPoly2, hLiftSpec]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, hdSpec, hTraceEq]
    simp only [rho2, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (evalCoeffPoly c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (evalCoeffPoly c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf + tr (v f) * hb'

end Point

section Weight
variable {p : ℕ} [Fact p.Prime]

def wittWeightFiltration (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : WittAuxiliary.Filtration2 (CoordPolynomial S fun _ : κ => n) :=
  WittAuxiliary.weightFiltration2 S fun v => -(perturbationWeight p v : ℤ)

theorem witt_polynomial_expansion {S κ : Type} [CommRing S] {n : ℕ} (P : CoordPolynomial S fun _ : κ => n) :
    P ∈ (wittWeightFiltration p S κ n).F 0 := by
  have := (WittAuxiliary.mem_negWeightFiltration_iff_order (R := S) (w := perturbationWeight p) (s := 0) (P := P)).2 fun a _ =>
      Nat.zero_le _
  simpa [wittWeightFiltration] using this

theorem mem_shiftedFiltration {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {m j : ℕ}
    {P : CoordPolynomial S fun _ : κ => m + 1} (h : P ∈ weightAtLeast p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (wittWeightFiltration p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have hw : WittAuxiliary.WeightedOrderAtLeast (perturbationWeight p) (p ^ j) P := fun a ha => by
    have h1 : (p : ℝ) ^ j / p ^ m ≤ indexWeight p 1 a :=
        ((mem_restrictSupport_iff _).1 h) (Finset.mem_coe.2 ha)
    have h2 := indexWeight_mul_pow_eq_pPowWeight (p := p) a
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have key : (p : ℝ) ^ j / p ^ m * p ^ (m + 1) = p ^ j * p := by field_simp; ring
    have h3 : (p : ℝ) ^ j * p ≤ (Finsupp.weight (perturbationWeight p) a : ℝ) * p := by
      rw [← key, ← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_right h3 hp
  have := (WittAuxiliary.mem_negWeightFiltration_iff_order (R := S) (w := perturbationWeight p) (s := p ^ j)).2 hw
  simpa [wittWeightFiltration] using this

theorem coeff_wittVariables_mem {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (wittVariables p (fun _ : κ => m + 1) S i).coeff j ∈ (wittWeightFiltration p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (wittVariables p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [wittVariables, hj]
  rw [h]
  have := WittAuxiliary.X_mem_weightFiltration (R := S) (fun v : CoordIndex (fun _ : κ => m + 1) => -(perturbationWeight p v : ℤ))
      ⟨(i, j), Nat.lt_succ_of_le hj⟩
  simpa [perturbationWeight, wittWeightFiltration] using this

theorem eval_witt_variable {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1) (WittVector.map
        (eval₂Hom g fun x : CoordIndex (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
      (wittVariables p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  have h : (wittVariables p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [wittVariables, hj]
  rw [h]
  exact eval₂Hom_X' _ _ _

theorem weight_of_unit_family {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Fintype κ]
    [DecidableEq κ]
    {m t : ℕ} (ε : CoordinateFamily p κ A) (hε : ∀ J : WittMultiIndex fun _ : κ => m + 1, (t : ℝ) ≤ indexWeight p 1 J →
        ev K _ ε (monomial J 1) = 0)
    (x : CoordIndex (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have htLeVal : (t : ℝ) ≤ indexWeight p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h2 := indexWeight_mul_pow_eq_pPowWeight (p := p) (Finsupp.single x (t * p ^ (m + 1)))
    have hw : Finsupp.weight (perturbationWeight p) (Finsupp.single x (t * p ^ (m + 1))) =
        t * p ^ (m + 1) * p ^ x.1.2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [perturbationWeight, smul_eq_mul]
    rw [hw] at h2
    push_cast at h2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
    have hSingleEval : indexWeight p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * ((p : ℝ) ^ x.1.2 * p) := by
      apply mul_right_cancel₀ hpn.ne'
      rw [h2]; ring
    rw [hSingleEval]
    exact le_mul_of_one_le_right (Nat.cast_nonneg t)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hp1)
  have h0 := hε _ htLeVal
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end Weight

end ArithmeticCore.V.Lifts3.GeomLift
