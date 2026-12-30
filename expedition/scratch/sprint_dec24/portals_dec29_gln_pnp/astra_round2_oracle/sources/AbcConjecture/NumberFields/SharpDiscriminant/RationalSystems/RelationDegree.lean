module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.RetractionStatements
public import AbcConjecture.Preliminaries.WittJets.Carry

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.SharpDiscriminant.Core

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

theorem dLe_mono_right {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    weightedDegreeLE p (fun _ : ι => n) K ω γ ≤ weightedDegreeLE p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact mem_dLe.2 fun a ha => (mem_dLe.1 hP a ha).trans h

theorem C_mem_dLe_zero {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) : (C r : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
  classical
  refine mem_dLe.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [deg]

def scaledDegreeFil {ι : Type} (τ : ι → ℝ) (u : ℝ) : WittJetsTheory.Fil (Jet K n ι) where
  F x := (weightedDegreeLE p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : Jet K n ι) ∈ weightedDegreeLE p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact C_mem_dLe_zero p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weightedDegreeLE p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact dLe_mul ha hb

theorem scaledDegreeFil_mono {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (scaledDegreeFil p K n τ u).F := by
  intro x y hxy P hP
  exact dLe_mono_right p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP

theorem algebraMap_mem_scaledDegreeFil {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (Jet K n ι) r ∈ (scaledDegreeFil p K n τ u).F 0 := by
  show algebraMap K (Jet K n ι) r ∈ weightedDegreeLE p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact C_mem_dLe_zero p K τ r

theorem isobaric_universalPoint_scaledDegreeFil {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    WittJetsTheory.ComponentsInFiltration (scaledDegreeFil p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (uni p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (uni p (fun _ : ι => n) K l).coeff j ∈
    weightedDegreeLE p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (uni p (fun _ : ι => n) K l).coeff j = MvPolynomial.X (⟨(l, j), hjn⟩ : Var fun _ : ι => n) by simp [uni, hjn]; rfl]
  refine mem_dLe.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : Var fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : Var fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : Var fun _ : ι => n => τ v.1.1 * dv p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : Var fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

theorem isobaric_evalHom_map {σ S : Type} [CommRing S] [Algebra K S] {Φ : WittJetsTheory.Fil S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ} {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, WittJetsTheory.ComponentsInFiltration Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    WittJetsTheory.ComponentsInFiltration Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine WittJetsTheory.ComponentsInFiltration.sum fun a ha => ?_
  have hprod : ∀ s : Finset σ, WittJetsTheory.ComponentsInFiltration Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittJetsTheory.ComponentsInFiltration.one
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).of_eq (by push_cast; ring)
  refine ((WittJetsTheory.ComponentsInFiltration.cst hK (P.coeff a)).mul (hprod a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

end

theorem relationDegree : RelationDegree := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := scaledDegreeFil_mono p K n (ι := α ⊕ β) τ hu
  have hK := algebraMap_mem_scaledDegreeFil p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, WittJetsTheory.ComponentsInFiltration (scaledDegreeFil p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (uni p (fun _ : α ⊕ β => n) K l) :=
    fun l => isobaric_universalPoint_scaledDegreeFil p K n (fun l => (hτ l).2) l hj
  have hD : WittJetsTheory.ComponentsInFiltration (scaledDegreeFil p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (denWitt p K n (β := β) den) :=
    isobaric_evalHom_map p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, WittJetsTheory.ComponentsInFiltration (scaledDegreeFil p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (wittEval p K (fun a => uni p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => isobaric_evalHom_map p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (denWitt p K n (β := β) den).coeff j ∈
        weightedDegreeLE p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : WittJetsTheory.ComponentsInFiltration (scaledDegreeFil p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show WittJetsTheory.ComponentsInFiltration _ _ j (wittEval p K (fun a => uni p (fun _ : α ⊕ β => n) K (.inl a)) den *
        uni p (fun _ : α ⊕ β => n) K (.inr l) -
        wittEval p K (fun a => uni p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact WittJetsTheory.ComponentsInFiltration.add ((hD.mul (huni (.inr l))).of_eq (by ring)) ((hW l).neg.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        weightedDegreeLE p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end AbcNumberFields.SharpDiscriminant.RationalSystems
