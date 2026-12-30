module
public import AbcConjecture.NumberFields.Vojta.Taylor.Statement
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.FrobeniusSubrings
public import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
public import AbcConjecture.Preliminaries.WittJets.Carry

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Taylor.AffineWeights
open AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.SharpDiscriminant.Rat (Jet)

section weights

def levelWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : Var dep) : ℤ := (p : ℤ) ^ v.1.2

theorem weight_const_mul {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem weight_levelWeight_nonneg {ι : Type} {dep : ι → ℕ} (a : Mon dep) :
    0 ≤ Finsupp.weight (levelWeight p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [levelWeight, nsmul_eq_mul]; positivity

theorem one_le_weight_levelWeight {ι : Type} {dep : ι → ℕ} {a : Mon dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (levelWeight p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have hv := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • levelWeight p w := fun w _ => by
    simp only [levelWeight, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [levelWeight, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hv
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem deg_mul_pow {ι : Type} {n : ℕ} (hn : 0 < n) (a : Mon fun _ : ι => n) :
    deg p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (levelWeight p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [deg]
  | add a b ha hb => rw [deg_add, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [deg, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, dv, levelWeight, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem weight_le_of_deg_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : Mon fun _ : ι => n} {c : ℕ}
    (h : deg p 1 a ≤ c) : Finsupp.weight (levelWeight p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := deg_mul_pow (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (levelWeight p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem deg_le_of_weight_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : Mon fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (levelWeight p) a ≤ c * (p : ℤ) ^ (n - 1)) : deg p 1 a ≤ c := by
  have h1 := deg_mul_pow (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (levelWeight p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem mem_dLe_of_mem_filLe {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n) {f : Jet K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (WittJetsTheory.filLe K (levelWeight p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ weightedDegreeLE p _ K 1 c :=
  mem_dLe.2 fun a ha => deg_le_of_weight_le hn ((WittJetsTheory.mem_filLe.1 hf a ha).trans hx)

end weights

section coeffFil
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def coeffFil : WittJetsTheory.Fil (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (WittJetsTheory.filLe K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (WittJetsTheory.filLe K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b = (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (WittJetsTheory.filLe K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem coeffFil_mono : Monotone (coeffFil K wz ws).F := by
  intro x y hxy f hf b
  exact WittJetsTheory.filLe_mono wz (sub_le_sub_right hxy _) (hf b)

theorem C_mem_coeffFil {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (WittJetsTheory.filLe K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (coeffFil K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem X_mem_coeffFil (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (coeffFil K wz ws).F (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (WittJetsTheory.filLe K wz).one
  · exact zero_mem _

end coeffFil

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_map_C {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : Pt p ι B)
    (R : O K dep) : ev K dep (Pt.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := map_ev (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem ev_uni_monomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (I : Mon dep) :
    ev K dep (uni p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := ev_uni (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem coeff_ev_add_uni {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : Pt p ι B)
    (R : O K dep) (I : Mon dep) :
    (ev K dep (Pt.map (C : B →+* O B dep) x + uni p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [taylor (Pt.map C x) (uni p dep B) R (s := insert I (cop p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [ev_map_C, ev_uni_monomial, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ hJ
    rw [ev_map_C, ev_uni_monomial, coeff_C_mul, coeff_monomial, if_neg hJ, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem universal_inFiltration_of_X_mem {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WittJetsTheory.Fil (O R dep)) {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : Var dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WittJetsTheory.ComponentsInFiltration Φ γ m (uni p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (uni p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [uni, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (uni p dep R l).coeff j = 0 := by simp [uni, hj]
    rw [hc]
    exact zero_mem _

theorem ev_monomial_mem {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WittJetsTheory.Fil S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p ι S} {γ : ℤ} (hz : ∀ l, WittJetsTheory.ComponentsInFiltration Φ γ (n - 1) (z l))
    (a : Mon fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (levelWeight p) a) := by
  unfold ev
  refine Φ.aeval_le hm hK (fun v => γ * levelWeight p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), weight_const_mul]

end taylor

end AbcNumberFields.V.Taylor.AffineWeights
