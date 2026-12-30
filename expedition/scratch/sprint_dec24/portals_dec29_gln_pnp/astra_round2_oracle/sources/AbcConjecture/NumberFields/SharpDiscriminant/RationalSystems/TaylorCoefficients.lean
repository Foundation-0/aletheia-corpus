module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems
public import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
public import AbcConjecture.Preliminaries.WittJets.Carry
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems.TaylorRelationWeights
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem eq_zero_of_mem_support_C {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h

theorem deg_zero_mon (ω : ι → ℝ) : deg p ω (0 : Mon dep) = 0 := by
  rw [deg, map_zero]

theorem deg_add_mon (ω : ι → ℝ) (a b : Mon dep) : deg p ω (a + b) = deg p ω a + deg p ω b := by
  rw [deg, deg, deg, map_add]

theorem deg_single_one (v : Var dep) : deg p 1 (Finsupp.single v 1) = dv p v := by
  rw [deg, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

variable [Fact p.Prime]

theorem C_mem_dLe {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : O K dep) ∈ weightedDegreeLE p dep K ω γ :=
  mem_dLe.2 fun a ha => by rw [eq_zero_of_mem_support_C ha, deg_zero_mon]; exact hγ

theorem C_mem_dGe {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : O K dep) ∈ weightedDegreeGE p dep K ω γ :=
  mem_dGe.2 fun a ha => by rw [eq_zero_of_mem_support_C ha, deg_zero_mon]; exact hγ

theorem one_mem_dLe {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : O K dep) ∈ weightedDegreeLE p dep K ω γ := by
  rw [← C_1]; exact C_mem_dLe 1 hγ

theorem one_mem_dGe {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : O K dep) ∈ weightedDegreeGE p dep K ω γ := by
  rw [← C_1]; exact C_mem_dGe 1 hγ

theorem X_mem_dLe [Nontrivial K] {γ : ℝ} (v : Var dep) (h : dv p v ≤ γ) : (X v : O K dep) ∈ weightedDegreeLE p dep K 1 γ :=
  mem_dLe.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, deg_single_one]; exact h

theorem X_mem_dGe [Nontrivial K] {γ : ℝ} (v : Var dep) (h : γ ≤ dv p v) : (X v : O K dep) ∈ weightedDegreeGE p dep K 1 γ :=
  mem_dGe.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, deg_single_one]; exact h

theorem dLe_mono {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weightedDegreeLE p dep K ω γ ≤ weightedDegreeLE p dep K ω γ' :=
  fun _ hQ => mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem dGe_anti {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : weightedDegreeGE p dep K ω γ ≤ weightedDegreeGE p dep K ω γ' :=
  fun _ hQ => mem_dGe.2 fun a ha => h.trans (mem_dGe.1 hQ a ha)

end degrees

section filtrations
variable {S σ : Type} [CommRing S]

theorem pow_mem_fil (Φ : WittJetsTheory.Fil S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem prod_pow_mem_fil (Φ : WittJetsTheory.Fil S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    exact Φ.mul (pow_mem_fil Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem isobaric_prod_pow {Φ : WittJetsTheory.Fil S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, WittJetsTheory.ComponentsInFiltration Φ γ m (z v)) :
    WittJetsTheory.ComponentsInFiltration Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WittJetsTheory.ComponentsInFiltration.one : WittJetsTheory.ComponentsInFiltration Φ 0 m (1 : WittVector p S))
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).of_eq (by push_cast; ring)

end filtrations

section coefficients
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def coeffSub (M : ℝ → Submodule K A) : AddSubgroup (O A dep) where
  carrier := {P | ∀ J, P.coeff J ∈ M (deg p 1 J)}
  add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J)

variable {p}

theorem mem_coeffSub {M : ℝ → Submodule K A} {P : O A dep} :
    P ∈ coeffSub p M ↔ ∀ J, P.coeff J ∈ M (deg p 1 J) := Iff.rfl

variable (p dep)

def coeffFil (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : WittJetsTheory.Fil (O A dep) where
  F γ := coeffSub p (M γ)
  one := mem_coeffSub.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, deg_zero_mon]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := mem_coeffSub.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have hJ : deg p 1 x.1 + deg p 1 x.2 = deg p 1 J := by
      rw [← deg_add_mon, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (mem_coeffSub.1 ha x.1) (mem_coeffSub.1 hb x.2))
    rwa [hJ] at this

end coefficients

section bands
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def baseDeg : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem baseDeg_nonneg : 0 ≤ baseDeg p n := by
  unfold baseDeg; positivity

theorem normedDegree_eq_pow_mul_baseDeg (v : Var fun _ : ι => n) : dv p v = (p : ℝ) ^ v.1.2 * baseDeg p n := by
  simp only [dv, baseDeg]; ring

variable (p K n ι) in
def incrementDegreeSubmodule (γ : ℤ) (s : ℝ) : Submodule K (Jet K n ι) := if (γ : ℝ) * baseDeg p n ≤ s then ⊤ else ⊥

theorem mem_incrementDegreeSubmodule_of_le {γ : ℤ} {s : ℝ} {x : Jet K n ι} (h : (γ : ℝ) * baseDeg p n ≤ s) :
    x ∈ incrementDegreeSubmodule p K n ι γ s := by
  simp [incrementDegreeSubmodule, h]

theorem eq_zero_of_mem_incrementDegreeSubmodule {γ : ℤ} {s : ℝ} {x : Jet K n ι} (hx : x ∈ incrementDegreeSubmodule p K n ι γ s)
    (h : ¬ (γ : ℝ) * baseDeg p n ≤ s) : x = 0 := by
  simpa [incrementDegreeSubmodule, h] using hx

variable (p K n ι) in
def incFil : WittJetsTheory.Fil (O (Jet K n ι) fun _ : ι => n) :=
  coeffFil p _ (incrementDegreeSubmodule p K n ι) (mem_incrementDegreeSubmodule_of_le (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * baseDeg p n ≤ s
    · by_cases h2 : (δ : ℝ) * baseDeg p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * baseDeg p n ≤ s + t := by linarith
        simp [incrementDegreeSubmodule, h1, h2, h3]
      · simp [incrementDegreeSubmodule, h2]
    · simp [incrementDegreeSubmodule, h1]

theorem mem_incFil {γ : ℤ} {P : O (Jet K n ι) fun _ : ι => n} :
    P ∈ (incFil p K n ι).F γ ↔ ∀ J, P.coeff J ∈ incrementDegreeSubmodule p K n ι γ (deg p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def totFil : WittJetsTheory.Fil (O (Jet K n ι) fun _ : ι => n) :=
  coeffFil p _ (fun γ s => weightedDegreeLE p (fun _ : ι => n) K 1 (γ * baseDeg p n - s)) (one_mem_dLe (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * baseDeg p n - (s + t) = (γ * baseDeg p n - s) + (δ * baseDeg p n - t) := by
        push_cast; ring
      show x * y ∈ weightedDegreeLE p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * baseDeg p n - (s + t))
      rw [e]; exact dLe_mul hx hy

theorem mem_totFil {γ : ℤ} {P : O (Jet K n ι) fun _ : ι => n} :
    P ∈ (totFil p K n ι).F γ ↔ ∀ J, P.coeff J ∈ weightedDegreeLE p (fun _ : ι => n) K 1 (γ * baseDeg p n - deg p 1 J) := Iff.rfl

theorem totFil_mono : Monotone (totFil p K n ι).F := fun γ δ h _ hP => mem_totFil.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine dLe_mono ?_ (mem_totFil.1 hP J)
  nlinarith [baseDeg_nonneg (p := p) (n := n)]

variable (K) in
def relationWeightSubmodule (r : Pt p κ (Jet K n ι)) (lo hi e : ℝ) : Submodule K (Jet K n ι) :=
  (weightedDegreeGE p (fun _ : κ => n) K 1 lo ⊓ weightedDegreeLE p (fun _ : κ => n) K 1 hi).map (ev K (fun _ : κ => n) r).toLinearMap *
    weightedDegreeLE p (fun _ : ι => n) K 1 e

variable {r : Pt p κ (Jet K n ι)}

theorem relationWeightSubmodule_mul {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : relationWeightSubmodule K r lo₁ hi₁ e₁ * relationWeightSubmodule K r lo₂ hi₂ e₂ ≤ relationWeightSubmodule K r lo hi e := by
  subst hl hh he
  unfold relationWeightSubmodule
  rw [mul_mul_mul_comm]
  have h1 : (weightedDegreeGE p (fun _ : κ => n) K 1 lo₁ ⊓ weightedDegreeLE p (fun _ : κ => n) K 1 hi₁).map (ev K (fun _ : κ => n) r).toLinearMap *
      (weightedDegreeGE p (fun _ : κ => n) K 1 lo₂ ⊓ weightedDegreeLE p (fun _ : κ => n) K 1 hi₂).map (ev K (fun _ : κ => n) r).toLinearMap ≤
      (weightedDegreeGE p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ weightedDegreeLE p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨dGe_mul (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, dLe_mul (Submodule.mem_inf.1 hQ).2 (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : weightedDegreeLE p (fun _ : ι => n) K 1 e₁ * weightedDegreeLE p (fun _ : ι => n) K 1 e₂ ≤ weightedDegreeLE p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => dLe_mul ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)

theorem relationWeightSubmodule_mono {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    relationWeightSubmodule K r lo hi e ≤ relationWeightSubmodule K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (dGe_anti hl) (dLe_mono hh)) hx) (dLe_mono he hy)

theorem mul_mem_relationWeightSubmodule {lo hi e e' : ℝ} {x y : Jet K n ι} (hx : x ∈ relationWeightSubmodule K r lo hi e)
    (hy : y ∈ weightedDegreeLE p (fun _ : ι => n) K 1 e') : x * y ∈ relationWeightSubmodule K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold relationWeightSubmodule at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => dLe_mul ha hb :
      weightedDegreeLE p (fun _ : ι => n) K 1 e * weightedDegreeLE p (fun _ : ι => n) K 1 e' ≤ weightedDegreeLE p (fun _ : ι => n) K 1 (e + e')) hw)) h

theorem mem_relationWeightSubmodule_of_dLe {lo hi e : ℝ} {x : Jet K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ weightedDegreeLE p (fun _ : ι => n) K 1 e) : x ∈ relationWeightSubmodule K r lo hi e := by
  have h1 : (1 : Jet K n ι) ∈ (weightedDegreeGE p (fun _ : κ => n) K 1 lo ⊓ weightedDegreeLE p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨one_mem_dGe hl, one_mem_dLe hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h

variable (K r) in
def relFil (c : ℝ) : WittJetsTheory.Fil (O (Jet K n ι) fun _ : ι => n) :=
  coeffFil p _ (fun γ s => relationWeightSubmodule K r (γ * baseDeg p n - s) (γ * baseDeg p n) (c * (γ * baseDeg p n) - s))
    (mem_relationWeightSubmodule_of_dLe (by simp) (by simp) (one_mem_dLe (by simp))) fun γ δ s t =>
      relationWeightSubmodule_mul (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem mem_relFil {c : ℝ} {γ : ℤ} {P : O (Jet K n ι) fun _ : ι => n} :
    P ∈ (relFil K r c).F γ ↔ ∀ J, P.coeff J ∈
      relationWeightSubmodule K r (γ * baseDeg p n - deg p 1 J) (γ * baseDeg p n) (c * (γ * baseDeg p n) - deg p 1 J) := Iff.rfl

theorem mem_relFil_of {c : ℝ} {γ δ : ℤ} {P : O (Jet K n ι) fun _ : ι => n} (hI : P ∈ (incFil p K n ι).F γ)
    (hT : P ∈ (totFil p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (relFil K r c).F γ :=
  mem_relFil.2 fun J => by
    by_cases h : (γ : ℝ) * baseDeg p n ≤ deg p 1 J
    · refine mem_relationWeightSubmodule_of_dLe (by linarith) (mul_nonneg (by exact_mod_cast hγ) baseDeg_nonneg) ?_
      have := mem_totFil.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [eq_zero_of_mem_incrementDegreeSubmodule (mem_incFil.1 hI J) h]; exact zero_mem _

end bands

section witt
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

theorem map_wittEval {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (wittEval p K x P) = wittEval p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (wittEval p K x) = wittEval p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [wittEval, WittVector.map_coeff, hφ]
    · simp [wittEval]
  exact RingHom.congr_fun e P

theorem wittEval_coeff_congr {α S : Type} [CommRing S] [Algebra K S] {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a)) (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (wittEval p K x P).coeff j = (wittEval p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (wittEval p K x) = (WittVector.truncate N).comp (wittEval p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [wittEval]) fun i => by simpa [wittEval] using h i
  exact WittTaylor.truncate_eq_iff.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
def basePt : Pt p ι (O (Jet K n ι) fun _ : ι => n) :=
  Pt.map (C : Jet K n ι →+* O (Jet K n ι) fun _ : ι => n) (uni p (fun _ : ι => n) K)

variable (p K n ι) in
def shiftPt : Pt p ι (O (Jet K n ι) fun _ : ι => n) := basePt p K n ι + uni p (fun _ : ι => n) (Jet K n ι)

theorem cop_wittEval_coeff (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    cop p (fun _ : ι => n) K ((wittEval p K (uni p (fun _ : ι => n) K) P).coeff j) =
      (wittEval p K (shiftPt p K n ι) P).coeff j := by
  have h1 : cop p (fun _ : ι => n) K ((wittEval p K (uni p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (shiftPt p K n ι) : Jet K n ι →+* O (Jet K n ι) fun _ : ι => n)
        (wittEval p K (uni p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, map_wittEval _ (fun a => by simp)]
  exact wittEval_coeff_congr (fun l => truncate_map_uni (shiftPt p K n ι) l) P hj

theorem wittEval_basePt (P : MvPolynomial ι (WittVector p K)) :
    wittEval p K (basePt p K n ι) P =
      WittVector.map (C : Jet K n ι →+* O (Jet K n ι) fun _ : ι => n) (wittEval p K (uni p (fun _ : ι => n) K) P) :=
  (map_wittEval _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

theorem isobaric_incrementFil_zero {m : ℕ} (a : WittVector p (O (Jet K n ι) fun _ : ι => n)) :
    WittJetsTheory.ComponentsInFiltration (incFil p K n ι) 0 m a := fun j _ => mem_incFil.2 fun J => mem_incrementDegreeSubmodule_of_le (by
  have := deg_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)

omit [Fact p.Prime] in
theorem isobaric_incrementFil_universalPoint {m : ℕ} (hm : m < n) (l : ι) :
    WittJetsTheory.ComponentsInFiltration (incFil p K n ι) 1 m (uni p (fun _ : ι => n) (Jet K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine mem_incFil.2 fun J => ?_
  classical
  rw [WittTaylor.uni_coeff_mkVar (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine mem_incrementDegreeSubmodule_of_le ?_
    rw [← h, deg_single_one, normedDegree_eq_pow_mul_baseDeg]
    simp [WittTaylor.mkVar]
  · exact zero_mem _

theorem algebraMap_mem_totFil (a : K) :
    algebraMap K (O (Jet K n ι) fun _ : ι => n) a ∈ (totFil p K n ι).F 0 := mem_totFil.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, deg_zero_mon, MvPolynomial.algebraMap_eq]; exact C_mem_dLe a (by simp)
  · exact zero_mem _

theorem isobaric_totalFil_basePt {m : ℕ} (hm : m < n) (l : ι) : WittJetsTheory.ComponentsInFiltration (totFil p K n ι) 1 m (basePt p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine mem_totFil.2 fun J => ?_
    classical
    simp only [basePt, Pt.map, WittVector.map_coeff, WittTaylor.uni_coeff_mkVar (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, deg_zero_mon, sub_zero]
      refine X_mem_dLe _ (le_of_eq ?_)
      rw [normedDegree_eq_pow_mul_baseDeg]; simp [WittTaylor.mkVar]
    · exact zero_mem _

theorem isobaric_totalFil_universalPoint {m : ℕ} (hm : m < n) (l : ι) :
    WittJetsTheory.ComponentsInFiltration (totFil p K n ι) 1 m (uni p (fun _ : ι => n) (Jet K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine mem_totFil.2 fun J => ?_
  classical
  rw [WittTaylor.uni_coeff_mkVar (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, deg_single_one, normedDegree_eq_pow_mul_baseDeg]
    exact one_mem_dLe (by simp [WittTaylor.mkVar])
  · exact zero_mem _

theorem isobaric_totalFil_shiftPt {m : ℕ} (hm : m < n) (l : ι) : WittJetsTheory.ComponentsInFiltration (totFil p K n ι) 1 m (shiftPt p K n ι l) :=
  (isobaric_totalFil_basePt hm l).add (isobaric_totalFil_universalPoint hm l)

theorem isobaric_totalFil_wittEval {m : ℕ} {z : ι → WittVector p (O (Jet K n ι) fun _ : ι => n)}
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (totFil p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : WittJetsTheory.ComponentsInFiltration (totFil p K n ι) c m (wittEval p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine WittJetsTheory.ComponentsInFiltration.sum fun a ha => ?_
  rw [wittEval, eval₂Hom_monomial]
  have h1 : WittJetsTheory.ComponentsInFiltration (totFil p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    WittJetsTheory.ComponentsInFiltration.cst (fun w => algebraMap_mem_totFil w) (P.coeff a)
  have h2 := isobaric_prod_pow (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono totFil_mono ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith

theorem isobaric_incrementFil_sub {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    WittJetsTheory.ComponentsInFiltration (incFil p K n ι) 1 m (wittEval p K (shiftPt p K n ι) P - wittEval p K (basePt p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [wittEval, eval₂Hom_C, sub_self]; exact WittJetsTheory.ComponentsInFiltration.zero
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : wittEval p K (shiftPt p K n ι) (P * X l) - wittEval p K (basePt p K n ι) (P * X l) =
        wittEval p K (shiftPt p K n ι) P * uni p (fun _ : ι => n) (Jet K n ι) l +
          (wittEval p K (shiftPt p K n ι) P - wittEval p K (basePt p K n ι) P) * basePt p K n ι l := by
      simp only [map_mul, wittEval, eval₂Hom_X', shiftPt, Pi.add_apply]
      ring
    rw [e]
    exact (((isobaric_incrementFil_zero _).mul (isobaric_incrementFil_universalPoint hm l)).of_eq (zero_add 1)).add
      ((hP.mul (isobaric_incrementFil_zero _)).of_eq (add_zero 1))

theorem coord_mem_relationWeightSubmodule {r : Pt p κ (Jet K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * baseDeg p n) (hh : (p : ℝ) ^ j * baseDeg p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ relationWeightSubmodule K r lo hi e := by
  have h1 : (r i).coeff j ∈ (weightedDegreeGE p (fun _ : κ => n) K 1 lo ⊓ weightedDegreeLE p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (WittTaylor.mkVar i j hj), Submodule.mem_inf.2
      ⟨X_mem_dGe _ (by rw [normedDegree_eq_pow_mul_baseDeg]; exact hl), X_mem_dLe _ (by rw [normedDegree_eq_pow_mul_baseDeg]; exact hh)⟩, by
        exact ev_X r _⟩
  have h := Submodule.mul_mem_mul h1 (one_mem_dLe (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rw [mul_one] at h
  exact h

theorem C_coeff_mem_relFil {r : Pt p κ (Jet K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ} (hj : j < n) :
    (C ((r i).coeff j) : O (Jet K n ι) fun _ : ι => n) ∈ (relFil K r c).F (1 * (p : ℤ) ^ j) :=
  mem_relFil.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, deg_zero_mon, sub_zero, sub_zero]
      exact coord_mem_relationWeightSubmodule i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) baseDeg_nonneg))
    · exact zero_mem _

theorem cop_coeff_mem_relFil (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ) (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    cop p (fun _ : ι => n) K ((wittEval p K (uni p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (relFil K (fun i => wittEval p K (uni p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [cop_wittEval_coeff _ hj]
  have hT : WittJetsTheory.ComponentsInFiltration (totFil p K n ι) c (n - 1)
      (wittEval p K (shiftPt p K n ι) (F i) - wittEval p K (basePt p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (isobaric_totalFil_wittEval (isobaric_totalFil_shiftPt hm) c _ (hF i)).add
      (isobaric_totalFil_wittEval (isobaric_totalFil_basePt hm) c _ (hF i)).neg
  have hG : WittJetsTheory.ComponentsInFiltration (relFil K (fun i => wittEval p K (uni p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (wittEval p K (shiftPt p K n ι) (F i) - wittEval p K (basePt p K n ι) (F i)) := fun j' hj' =>
    mem_relFil_of (isobaric_incrementFil_sub hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : WittJetsTheory.ComponentsInFiltration (relFil K (fun i => wittEval p K (uni p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (wittEval p K (basePt p K n ι) (F i)) := fun j' hj' => by
    rw [wittEval_basePt, WittVector.map_coeff]
    exact C_coeff_mem_relFil (r := fun i => wittEval p K (uni p (fun _ : ι => n) K) (F i)) (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : wittEval p K (basePt p K n ι) (F i) +
      (wittEval p K (shiftPt p K n ι) (F i) - wittEval p K (basePt p K n ι) (F i)) =
      wittEval p K (shiftPt p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h

theorem cop_ev_monomial_mem (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ) (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : Mon fun _ : κ => n) :
    cop p (fun _ : ι => n) K
        (ev K (fun _ : κ => n) (fun i => wittEval p K (uni p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (relFil K (fun i => wittEval p K (uni p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact prod_pow_mem_fil _ a.support _ (fun v => a v) _ fun v _ => cop_coeff_mem_relFil F c hF v.1.1 v.2

omit [Fact p.Prime] in
theorem deg_eq_weight (a : Mon fun _ : κ => n) :
    deg p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * baseDeg p n := by
  rw [deg, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [normedDegree_eq_pow_mul_baseDeg]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

theorem taylor_monomial_mem [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : Mon fun _ : ι => n) (a : Mon fun _ : κ => n) (hta : t ≤ deg p 1 a)
    (hak : deg p 1 a ≤ k) {B : Jet K n ι} (hB : B ∈ weightedDegreeLE p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => wittEval p K (uni p (fun _ : ι => n) K) (F i)) (monomial a 1) * B) ∈
      relationWeightSubmodule K (fun i => wittEval p K (uni p (fun _ : ι => n) K) (F i)) (t - deg p 1 I) k (b + c * k) := by
  classical
  rw [D_mul]
  refine sum_mem fun x hx => ?_
  have hx' : deg p 1 x.1 + deg p 1 x.2 = deg p 1 I := by
    rw [← deg_add_mon, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := mem_relFil.1 (cop_ev_monomial_mem F c hF a) x.1
  rw [← deg_eq_weight] at h1
  have h3 := mul_mem_relationWeightSubmodule h1 (D_dLe x.2 hB)
  have hx1 : 0 ≤ deg p 1 x.1 := deg_nonneg (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ deg p 1 x.2 := deg_nonneg (ω := 1) (fun _ => zero_le_one) _
  have hck : (c : ℝ) * deg p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact relationWeightSubmodule_mono (by linarith) hak (by linarith) h3

end witt

end AbcNumberFields.SharpDiscriminant.RationalSystems.TaylorRelationWeights

namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat TaylorRelationWeights

theorem thickTaylor : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), TaylorRelationWeightBound p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (taylor_monomial_mem F c k t b hF I a
      (mem_dGe.1 (Submodule.mem_inf.1 hQ).1 a ha) (mem_dLe.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end AbcNumberFields.SharpDiscriminant.RationalSystems
