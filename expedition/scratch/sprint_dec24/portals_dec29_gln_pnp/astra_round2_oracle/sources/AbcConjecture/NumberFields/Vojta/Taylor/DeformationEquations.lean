module
public import AbcConjecture.NumberFields.Vojta.Taylor.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Taylor.Deform
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V AbcNumberFields.V.Types
open AbcNumberFields.SharpDiscriminant.Core (Model Eqn)
open AbcNumberFields.SharpDiscriminant.Rat (Jet RationalSystemLocalFacts)

section Filtrations
variable {p : ℕ} [Fact p.Prime]

def wittFil {S : Type} [CommRing S] (Φ : WittJetsTheory.Fil S) (m : ℕ) : WittJetsTheory.Fil (WittVector p S) where
  F γ := { carrier := {a | WittJetsTheory.ComponentsInFiltration Φ γ m a}
           zero_mem' := WittJetsTheory.ComponentsInFiltration.zero
           add_mem' := fun ha hb => WittJetsTheory.ComponentsInFiltration.add ha hb
           neg_mem' := fun ha => WittJetsTheory.ComponentsInFiltration.neg ha }
  one := WittJetsTheory.ComponentsInFiltration.one
  mul := fun ha hb => WittJetsTheory.ComponentsInFiltration.mul ha hb

theorem wittFil_mono {S : Type} [CommRing S] {Φ : WittJetsTheory.Fil S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (wittFil (p := p) Φ m).F := fun _ _ h _ ha => WittJetsTheory.ComponentsInFiltration.mono hΦ ha h

end Filtrations

def coeffFil {σ A : Type} [CommRing A] (𝔉 : WittJetsTheory.Fil A) (w : σ → ℕ) (k : ℤ) : WittJetsTheory.Fil (MvPolynomial σ A) where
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

theorem coeffFil_mono {σ A : Type} [CommRing A] {𝔉 : WittJetsTheory.Fil A} (h𝔉 : Monotone 𝔉.F) (w : σ → ℕ) (k : ℤ) :
    Monotone (coeffFil 𝔉 w k).F := fun _ _ h _ hP a => h𝔉 (by linarith) (hP a)

def jointDegree {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

section Eval
variable {γ ι B : Type} [CommRing B]

theorem evalAt_mem (𝔉 : WittJetsTheory.Fil B) (h𝔉 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [evalAt, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have hv : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h1 : (∏ i ∈ a.support, Sum.elim c x i ^ a i) ∈ 𝔉.F (∑ i ∈ a.support, (a i : ℤ)) :=
    WittJetsTheory.Fil.prod 𝔉 fun i _ => by simpa using WittJetsTheory.Fil.pow 𝔉 (hv i) (a i)
  have h2 := 𝔉.mul (WittJetsTheory.Fil.intCast 𝔉 (Q.coeff a)) h1
  refine h𝔉 ?_ (by simpa using h2)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

theorem evalRoot_mem (𝔉 : WittJetsTheory.Fil B) (h𝔉 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalRoot c x Θ a ∈ 𝔉.F (jointDegree a) := by
  rw [evalRoot, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => ?_
  have h := 𝔉.mul (evalAt_mem 𝔉 h𝔉 hc hx (a.coeff k)) (by simpa using WittJetsTheory.Fil.pow 𝔉 hΘ k)
  refine h𝔉 ?_ h
  have : (a.coeff k).totalDegree + k ≤ jointDegree a :=
    Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk
  exact_mod_cast this

variable {B' : Type} [CommRing B']

theorem map_evalAt (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (evalAt c x Q) = evalAt (g ∘ c) (g ∘ x) Q := by
  show (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) := funext fun i => by cases i <;> rfl
  rw [this]; rfl

theorem map_evalRoot (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (evalRoot c x Θ a) = evalRoot (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [evalRoot, Polynomial.hom_eval₂, evalRoot]
  congr 1
  exact RingHom.ext fun Q => map_evalAt g c x Q

theorem evalRoot_sub_mem (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ Θ' : B} (hx : ∀ i, x i - x' i ∈ I)
    (hΘ : Θ - Θ' ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : evalRoot c x Θ a - evalRoot c x' Θ' a ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, map_evalRoot, map_evalRoot, h1, Ideal.Quotient.eq.2 hΘ]

end Eval

section Weights
variable {p : ℕ} [Fact p.Prime]

def levelWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : Var dep) : ℕ := p ^ v.1.2

theorem sum_tw {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (J : Mon fun _ : κ => n) :
    ∑ k, tw p J k = Finsupp.weight (levelWeight p) J := by
  induction J using Finsupp.induction_linear with
  | zero => simp [tw]
  | add a b ha hb => simp only [tw, map_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  | single v k => simp [tw, levelWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem deg_mul_pow {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (J : Mon fun _ : ι => n) :
    deg p 1 J * (p : ℝ) ^ n = (Finsupp.weight (levelWeight p) J : ℝ) * p := by
  have h := weight_natWeight_mul_eq_deg (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ J
  have h1 : towerIndicator (Finset.univ : Finset ι) = 1 := funext fun l => by simp [towerIndicator]
  have h2 : wtN p n (Finset.univ : Finset ι) = (levelWeight p : Var (fun _ : ι => n) → ℕ) :=
    funext fun v => by simp [wtN, levelWeight]
  rw [h1, h2] at h
  linarith

end Weights

section Ideals

def farIdeal (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) where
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

theorem X_inr_mem_farIdeal (k : κ) : (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ farIdeal ν κ A := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h
  · subst h; exact .inl ⟨k, by simp⟩
  · exact absurd rfl ha

theorem X_inl_sq_mem_farIdeal (u : ν) : (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ farIdeal ν κ A := by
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

theorem evalAt_sub_mem {γ ι B : Type} [CommRing B] (I : Ideal B) (c : γ → B) {x x' : ι → B}
    (hx : ∀ i, x i - x' i ∈ I) (Q : MvPolynomial (γ ⊕ ι) ℤ) : evalAt c x Q - evalAt c x' Q ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, map_evalAt, map_evalAt, h1]

theorem evalRoot_taylor_mem {γ : Type} (u : ν) (c : γ → MvPolynomial (ν ⊕ κ) A) {ι : Type}
    (x : ι → MvPolynomial (ν ⊕ κ) A) (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalRoot c x (Θ + X (.inl u)) a - evalRoot c x Θ a - evalRoot c x Θ (Polynomial.derivative a) * X (.inl u) ∈
      farIdeal ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : (Ideal.Quotient.mk (farIdeal ν κ A) (X (.inl u))) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact X_inl_sq_mem_farIdeal u
  rw [map_sub, map_sub, map_mul, map_evalRoot, map_evalRoot, map_evalRoot, map_add]
  simp only [evalRoot, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

def filIdeal {R : Type} [CommRing R] (𝔉 : WittJetsTheory.Fil R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

end Ideals

section CoeffFil
variable {σ A : Type} [CommRing A] {𝔉 : WittJetsTheory.Fil A}

theorem mem_coeffFil (w : σ → ℕ) (k x : ℤ) (P : MvPolynomial σ A) :
    P ∈ (coeffFil 𝔉 w k).F x ↔ ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a) := Iff.rfl

theorem C_mem_coeffFil (w : σ → ℕ) (k : ℤ) {z : A} {x : ℤ} (hz : z ∈ 𝔉.F x) :
    (C z : MvPolynomial σ A) ∈ (coeffFil 𝔉 w k).F x := by
  rw [mem_coeffFil]
  intro a
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem X_mem_coeffFil (h𝔉 : Monotone 𝔉.F) (w : σ → ℕ) {k : ℤ} (hk : 0 ≤ k) (v : σ) :
    (X v : MvPolynomial σ A) ∈ (coeffFil 𝔉 w k).F 0 := by
  rw [mem_coeffFil]
  intro a
  classical
  rw [coeff_X']
  split_ifs with h
  · exact h𝔉 (by rw [zero_add]; exact mul_nonneg hk (Nat.cast_nonneg _)) 𝔉.one
  · exact zero_mem _

end CoeffFil

section Equations
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B)

def fixedCostPointDegreeBound : ℕ :=
  max (1 + max (jointDegree 𝓜.W) (jointDegree (Polynomial.derivative 𝓜.W))) (2 + 𝓜.dl.totalDegree)

def deformationBound [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => jointDegree (𝓜.el f)) + 2 + 2 * fixedCostPointDegreeBound 𝓜

variable {S : Type} [CommRing S]

def thetaEquation (c : γ → S) (T : Fin s → S) (Θ ve : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C ve * (evalRoot (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    evalRoot (C ∘ c) (C ∘ T) (C Θ) 𝓜.W - evalRoot (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))

def denEquation (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (evalAt (C ∘ c) (fun i => C (T i) + X (.inr i)) 𝓜.dl - evalAt (C ∘ c) (C ∘ T) 𝓜.dl) * (C vb + X (.inl ()))

def rho (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) : S :=
  v (𝓜.inv f) * (evalRoot c (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - evalRoot c T Θ (𝓜.el f) * vb)

theorem thetaEquation_mem_farIdeal (c : γ → S) (T : Fin s → S) (Θ ve : S) :
    thetaEquation 𝓜 c T Θ ve ∈ farIdeal Unit (Fin s) S := by
  have h1 := evalRoot_sub_mem (farIdeal Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
    (x' := C ∘ T) (Θ := C Θ + X (.inl ())) (Θ' := C Θ + X (.inl ()))
    (fun i => by simpa using X_inr_mem_farIdeal (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := evalRoot_taylor_mem (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  have := Ideal.mul_mem_left _ (-C ve) (add_mem h1 h2)
  rw [thetaEquation]
  convert this using 2
  ring

theorem denEquation_mem_farIdeal (c : γ → S) (T : Fin s → S) (vb : S) :
    denEquation 𝓜 c T vb ∈ farIdeal Unit (Fin s) S := by
  have h := evalAt_sub_mem (farIdeal Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using X_inr_mem_farIdeal (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section Cost
variable (𝔉 : WittJetsTheory.Fil S) (h𝔉 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
  (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1)
include h𝔉 hc hT

theorem thetaEquation_mem_fil {Θ ve : S} (hΘ : Θ ∈ 𝔉.F 1) (hve : ve ∈ 𝔉.F 1) :
    thetaEquation 𝓜 c T Θ ve ∈ (coeffFil 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (fixedCostPointDegreeBound 𝓜) := by
  set 𝔊 := coeffFil 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := coeffFil_mono h𝔉 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (X_mem_coeffFil h𝔉 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 := fun h => C_mem_coeffFil _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := evalRoot_mem 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := evalRoot_mem 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := 𝔊.mul (evalRoot_mem 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (X_mem_coeffFil h𝔉 _ le_rfl (.inl ()))
  have h4 := sub_mem (sub_mem (hm (le_max_left (jointDegree 𝓜.W : ℤ) (jointDegree (Polynomial.derivative 𝓜.W))) h1)
    (hm (le_max_left (jointDegree 𝓜.W : ℤ) (jointDegree (Polynomial.derivative 𝓜.W))) h2))
    (hm (by simp) h3)
  have h5 := 𝔊.mul (neg_mem (hC hve)) h4
  rw [thetaEquation]
  refine hm ?_ h5
  simp only [fixedCostPointDegreeBound]; push_cast; omega

theorem denEquation_mem_fil {vb : S} (hvb : vb ∈ 𝔉.F 1) :
    denEquation 𝓜 c T vb ∈ (coeffFil 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (fixedCostPointDegreeBound 𝓜) := by
  set 𝔊 := coeffFil 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := coeffFil_mono h𝔉 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (X_mem_coeffFil h𝔉 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 := fun h => C_mem_coeffFil _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := evalAt_mem 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := evalAt_mem 𝔊 hm hc' (fun i => hC (hT i)) 𝓜.dl
  have h5 := 𝔊.mul (𝔊.mul (neg_mem (hC hvb)) (sub_mem h1 h2)) (add_mem (hC hvb) (hX (.inl ())))
  rw [denEquation]
  refine hm ?_ h5
  simp only [fixedCostPointDegreeBound]; push_cast; omega

theorem rho_mem_fil {Θ vb : S} {v : Φ → S} {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1)
    (hv : ∀ f, v f ∈ 𝔉.F 1) (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (hη' : η' ∈ 𝔉.F 0) (f : Φ) :
    rho 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (jointDegree (𝓜.el f) + 1)) := by
  have h1 := evalRoot_mem 𝔉 h𝔉 hc (fun i => add_mem (hT i) (h𝔉 zero_le_one (hε i)))
    (add_mem hΘ (h𝔉 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (h𝔉 zero_le_one hη'))
  have h3 := 𝔉.mul (evalRoot_mem 𝔉 h𝔉 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (hv _) (sub_mem h2 h3)

end Cost

theorem rho_mem_ideal (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) {ε : Fin s → S} {η η' : S}
    (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (hη' : η' ∈ I) (f : Φ) : rho 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have hX := evalRoot_sub_mem I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (Θ' := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : rho 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) * ((evalRoot c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
      evalRoot c T Θ (𝓜.el f)) * (vb + η') + evalRoot c T Θ (𝓜.el f) * η') := by rw [rho]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ hX) (I.mul_mem_left _ hη'))

variable {S' : Type} [CommRing S']

theorem map_rho (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S)
    (f : Φ) : g (rho 𝓜 c T Θ vb v ε η η' f) =
      rho 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [rho, map_mul, map_sub, map_add, map_evalRoot, Function.comp_def]

theorem eval₂Hom_thetaEquation (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S) (Θ ve : S) :
    eval₂Hom g y (thetaEquation 𝓜 c T Θ ve) = -g ve * (evalRoot (g ∘ c) (fun i => g (T i) + y (.inr i))
      (g Θ + y (.inl ())) 𝓜.W - evalRoot (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
      evalRoot (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [thetaEquation, map_mul, map_neg, map_sub, map_add, map_evalRoot, Function.comp_def, eval₂Hom_C,
    eval₂Hom_X']

theorem eval₂Hom_denEquation (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S) (vb : S) :
    eval₂Hom g y (denEquation 𝓜 c T vb) = -g vb * (evalAt (g ∘ c) (fun i => g (T i) + y (.inr i)) 𝓜.dl -
      evalAt (g ∘ c) (g ∘ T) 𝓜.dl) * (g vb + y (.inl ())) := by
  simp only [denEquation, map_mul, map_neg, map_sub, map_add, map_evalAt, Function.comp_def, eval₂Hom_C,
    eval₂Hom_X']

end Equations

section Point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B)

theorem eqn_iff_truncate {A : Type} [CommRing A] (m : ℕ) (a b : WittVector p A) :
    Eqn (m + 1) a b ↔ WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := by
  rw [WittJetsTheory.truncate_eq_iff]
  exact ⟨fun h j hj => h j (Nat.lt_succ_of_le hj), fun h j hj => h j (Nat.le_of_lt_succ hj)⟩

theorem exists_isPoint_add (lift : RootLift) {A : Type} [CommRing A] [CharP A p] (m : ℕ) {c : γ → WittVector p A}
    {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A} {v : Φ → WittVector p A} (b e : Φ)
    (hP : IsPoint 𝓜 c T Θ v) (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * evalAt c T 𝓜.dl = 1)
    (he : v e * evalRoot c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (hεn : ∀ i, IsNilpotent ((ε i).coeff 0)) (hηn : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1) (-v e * (evalRoot c (fun i => T i + ε i)
      (Θ + η) 𝓜.W - evalRoot c T Θ 𝓜.W - evalRoot c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (hη' : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (evalAt c (fun i => T i + ε i) 𝓜.dl - evalAt c T 𝓜.dl) * (v b + η'))) :
    ∃ (Θ' : WittVector p A) (v' : Φ → WittVector p A), IsPoint 𝓜 c (T + ε) Θ' v' ∧
      ∀ f, Eqn (m + 1) (v' f) (v f * (1 + rho 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈ nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (hεn i)
  have hΘ0 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 hηn
  have hdl0 : IsUnit (WittVector.constantCoeff (evalAt c x 𝓜.dl)) := by
    have h := evalAt_sub_mem (nilradical A) (WittVector.constantCoeff ∘ c) (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← map_evalAt, ← map_evalAt] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : Eqn (m + 1) ((Polynomial.C (evalAt c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [eqn_iff_truncate]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at hη'
    linear_combination (tr (evalAt c T 𝓜.dl)) * hη' +
      (1 - (tr (evalAt c x 𝓜.dl) - tr (evalAt c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have hDu : IsUnit (((Polynomial.derivative (Polynomial.C (evalAt c x 𝓜.dl) * Polynomial.X - 1)).eval
      (v b + η')).coeff 0) := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero, Polynomial.eval_C]
    exact hdl0
  obtain ⟨d, hd, hdθ⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hD hDu
  have hd1 : evalAt c x 𝓜.dl * d = 1 := by
    simpa [sub_eq_zero] using hd
  have hW : Eqn (m + 1) ((𝓜.W.map (evalAt c x)).eval (Θ + η)) 0 := by
    rw [eqn_iff_truncate, Polynomial.eval_map, map_zero]
    change tr (evalRoot c x (Θ + η) 𝓜.W) = 0
    have hW0 := congrArg tr hP.2.1
    have he' := congrArg tr he
    simp only [map_mul, map_one, map_zero] at hW0 he'
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (evalRoot c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (evalRoot c x (Θ + η) 𝓜.W)) * he' +
      (tr (v e) * tr (evalRoot c T Θ (Polynomial.derivative 𝓜.W))) * hW0 +
      (tr (evalRoot c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * he'
  have hWu : IsUnit (((Polynomial.derivative (𝓜.W.map (evalAt c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff (evalRoot c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := evalRoot_sub_mem (nilradical A) (WittVector.constantCoeff ∘ c) (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 hΘ0 (Polynomial.derivative 𝓜.W)
    rw [← map_evalRoot, ← map_evalRoot] at h
    have hu : IsUnit (evalRoot c T Θ (Polynomial.derivative 𝓜.W)) := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨Θ', hΘ', hΘ'θ⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hW hWu
  rw [Polynomial.eval_map] at hΘ'
  refine ⟨Θ', fun f => d * evalRoot c x Θ' (𝓜.el f), ⟨IsUnit.of_mul_eq_one d hd1, hΘ', fun f => ?_⟩, fun f => ?_⟩
  · change evalAt c x 𝓜.dl * (d * evalRoot c x Θ' (𝓜.el f)) = evalRoot c x Θ' (𝓜.el f)
    rw [← mul_assoc, hd1, one_mul]
  · rw [eqn_iff_truncate] at hdθ hΘ'θ ⊢
    have hel : tr (evalRoot c x Θ' (𝓜.el f)) = tr (evalRoot c x (Θ + η) (𝓜.el f)) := by
      rw [map_evalRoot, map_evalRoot, hΘ'θ]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, hdθ, hel]
    simp only [rho, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (evalRoot c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (evalRoot c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf + tr (v f) * hb'

end Point

section Weight
variable {p : ℕ} [Fact p.Prime]

def epsFil (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : WittJetsTheory.Fil (O S fun _ : κ => n) :=
  WittJetsTheory.filLe S fun v => -(levelWeight p v : ℤ)

theorem epsFil_top {S κ : Type} [CommRing S] {n : ℕ} (P : O S fun _ : κ => n) : P ∈ (epsFil p S κ n).F 0 := by
  have := (WittJetsTheory.mem_filLe_iff_weightGe (R := S) (w := levelWeight p) (s := 0) (P := P)).2 fun a _ => Nat.zero_le _
  simpa [epsFil] using this

theorem mem_epsFil_of_dGe {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {m j : ℕ}
    {P : O S fun _ : κ => m + 1} (h : P ∈ weightedDegreeGE p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (epsFil p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have hw : WittJetsTheory.WeightGe (levelWeight p) (p ^ j) P := fun a ha => by
    have h1 : (p : ℝ) ^ j / p ^ m ≤ deg p 1 a := ((mem_restrictSupport_iff _).1 h) (Finset.mem_coe.2 ha)
    have h2 := deg_mul_pow (p := p) a
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have key : (p : ℝ) ^ j / p ^ m * p ^ (m + 1) = p ^ j * p := by field_simp; ring
    have h3 : (p : ℝ) ^ j * p ≤ (Finsupp.weight (levelWeight p) a : ℝ) * p := by
      rw [← key, ← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_right h3 hp
  have := (WittJetsTheory.mem_filLe_iff_weightGe (R := S) (w := levelWeight p) (s := p ^ j)).2 hw
  simpa [epsFil] using this

theorem uni_coeff_mem_epsFil {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (uni p (fun _ : κ => m + 1) S i).coeff j ∈ (epsFil p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (uni p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [uni, hj]
  rw [h]
  have := WittJetsTheory.X_mem_filLe (R := S) (fun v : Var (fun _ : κ => m + 1) => -(levelWeight p v : ℤ)) ⟨(i, j), Nat.lt_succ_of_le hj⟩
  simpa [levelWeight, epsFil] using this

theorem truncate_map_eval₂Hom_uni {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1) (WittVector.map (eval₂Hom g fun x : Var (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
      (uni p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine WittJetsTheory.truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  have h : (uni p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [uni, hj]
  rw [h]
  exact eval₂Hom_X' _ _ _

theorem isNilpotent_coeff_of_vanish {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Fintype κ] [DecidableEq κ]
    {m t : ℕ} (ε : Pt p κ A) (hε : ∀ J : Mon fun _ : κ => m + 1, (t : ℝ) ≤ deg p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : Var (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hdeg : (t : ℝ) ≤ deg p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h2 := deg_mul_pow (p := p) (Finsupp.single x (t * p ^ (m + 1)))
    have hw : Finsupp.weight (levelWeight p) (Finsupp.single x (t * p ^ (m + 1))) = t * p ^ (m + 1) * p ^ x.1.2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [levelWeight, smul_eq_mul]
    rw [hw] at h2
    push_cast at h2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
    have hdeq : deg p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * ((p : ℝ) ^ x.1.2 * p) := by
      apply mul_right_cancel₀ hpn.ne'
      rw [h2]; ring
    rw [hdeq]
    exact le_mul_of_one_le_right (Nat.cast_nonneg t) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hp1)
  have h0 := hε _ hdeg
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end Weight

end AbcNumberFields.V.Taylor.Deform
