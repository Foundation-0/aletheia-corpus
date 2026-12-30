module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.GridVanishing.IntegerGrid

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.GridSpan
open MvPolynomial WittJetsTheory

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section witt
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : Fil S} {m : ℕ} {σ : Type}

theorem isobaric_intCast (c : ℤ) : ComponentsInFiltration Φ 0 m (c : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (Int.castRingHom S)), WittVector.map_coeff, zero_mul]
  exact Φ.intCast _

theorem isobaric_aeval_of_totalDegree_le (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, ComponentsInFiltration Φ γ m (u i))
    {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : ComponentsInFiltration Φ (e₀ * γ) m (aeval u P) := by
  rw [aeval_def, eval₂_eq]
  refine ComponentsInFiltration.sum fun a ha => ?_
  have hprod : ∀ s : Finset σ, ComponentsInFiltration Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ComponentsInFiltration.one
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eq (by push_cast; ring)
  refine ((isobaric_intCast _).mul (hprod a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem isobaric_aeval_sub_aeval (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, ComponentsInFiltration Φ 0 m (c i)) (hu : ∀ i, ComponentsInFiltration Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    ComponentsInFiltration Φ γ m (aeval u P - aeval c P) := by
  have hu0 : ∀ i, ComponentsInFiltration Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using ComponentsInFiltration.zero
  | add P Q hP hQ =>
    have e : aeval u (P + Q) - aeval c (P + Q) = (aeval u P - aeval c P) + (aeval u Q - aeval c Q) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : aeval u (P * X i) - aeval c (P * X i) =
        (aeval u P - aeval c P) * u i + aeval c P * (u i - c i) := by
      rw [map_mul, map_mul, aeval_X, aeval_X]; ring
    have hcP : ComponentsInFiltration Φ 0 m (aeval c P) := by simpa using isobaric_aeval_of_totalDegree_le hm le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).of_eq (add_zero γ)).add ((hcP.mul (hu i)).of_eq (zero_add γ))

theorem map_aeval_int {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A) (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, aeval_X]

theorem aeval_intPoint (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (auxiliaryPoint p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  have := map_aeval_int (Int.castRingHom (WittVector p S)) z P
  rw [aeval_eq_eval] at this
  exact this.symm

theorem frobenius_intPoint {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : Pt.frob k (auxiliaryPoint p S z) = auxiliaryPoint p S z := by
  funext l
  exact Function.iterate_fixed (map_intCast _ _) _

theorem frob_sub {ι : Type} (k : ι → ℕ) (x y : Pt p ι S) : Pt.frob k (x - y) = Pt.frob k x - Pt.frob k y := by
  funext l
  exact iterate_map_sub _ _ _ _

theorem coeff_frob [CharP S p] {ι : Type} (k : ι → ℕ) (x : Pt p ι S) (l : ι) (j : ℕ) :
    (Pt.frob k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff _ _ _

theorem frob_mem [CharP S p] {ι : Type} (k : ι → ℕ) (x : Pt p ι S) (l : ι) {γ : ℤ} (h : ComponentsInFiltration Φ γ m (x l))
    {j : ℕ} (hj : j ≤ m) : (Pt.frob k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [coeff_frob]
  convert Φ.pow (h j hj) (p ^ k l) using 2
  push_cast
  ring
end witt

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def xi (Ξ : ι → MvPolynomial (Fin d) ℤ) : Pt p ι (O K fun _ : Fin d => n) :=
  Pt.frob (fun l => n - dep l) fun l => aeval (uni p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem ev_subst (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : O K dep) :
    ev K _ (auxiliaryPoint p K z) (ev K dep (xi p n K dep Ξ) R) = ev K dep (auxiliaryPoint p K fun l => eval z (Ξ l)) R := by
  rw [map_ev, ← frobenius_intPoint fun l => n - dep l]
  refine DFunLike.congr_fun (ev_congr fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) (auxiliaryPoint p K z) : _ →+* K)
      (aeval (uni p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (auxiliaryPoint p K (fun l => eval z (Ξ l)) l) := by
    rw [auxiliaryPoint, ← aeval_intPoint, map_aeval_int, map_aeval_int, map_aeval_int]
    congr 2
    funext i
    exact truncate_map_uni (K := K) (dep := fun _ : Fin d => n) (auxiliaryPoint p K z) i
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, coeff_frob, Pt.map, WittVector.map_coeff, xi,
    coeff_frob, map_pow, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem sum_tw (hn : ∀ l, dep l ≤ n) (a : Mon dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (tw p a l : ℤ) : ℤ) : ℝ) * p = deg p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [deg_eq_tw]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_sub₀ _ hp (hn l), Pi.one_apply]
  field_simp

theorem weight_top (a : Mon fun _ : Fin d => n) :
    ((Finsupp.weight (wtN p n Finset.univ) a : ℕ) : ℝ) * p = deg p 1 a * (p : ℝ) ^ n := by
  rw [← towerIndicator_univ_eq_one]
  exact weight_natWeight_mul_eq_deg (fun _ => le_rfl) _ a

theorem subst_dLe (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (hΞ : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ} {R : O K dep}
    (hR : R ∈ weightedDegreeLE p dep K 1 N) : ev K dep (xi p n K dep Ξ) R ∈ weightedDegreeLE p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (degFil p (fun _ : Fin d => n) K n Finset.univ).F := filLe_mono _
  have h : ev K dep (xi p n K dep Ξ) R ∈
      (degFil p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine ev_mem_fil _ hm (fun c => C_mem_filLe _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine frob_mem (fun l => n - dep l) (fun l => aeval (uni p (fun _ : Fin d => n) K) (Ξ l)) l
        (isobaric_aeval_of_totalDegree_le hm zero_le_one (fun i => ?_) (hΞ l)) (le_refl j)
      simpa using uni_isobaric_degFil (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_tw hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_dLe.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine mem_dLe.2 fun a ha => ?_
  have h1 := mem_filLe.1 h a ha
  rw [weight_cast, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, weight_top] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem subst_indGt (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : O K dep}
    (hR : R ∈ indGt dep K (auxiliaryPoint p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (xi p n K dep Ξ) R ∈ indGt _ K (auxiliaryPoint p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := indFil (fun _ : Fin d => n) K n Finset.univ (auxiliaryPoint p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => filLe_mono _ hxy hQ
  have hK : ∀ c : K, algebraMap K _ c ∈ Φ.F 0 := fun c => by
    change tr _ K (auxiliaryPoint p K ω) (algebraMap K _ c) ∈ (filLe K _).F 0
    rw [AlgHom.commutes]
    exact C_mem_filLe _ c
  set η : Pt p ι (O K fun _ : Fin d => n) := Pt.frob (fun l => n - dep l)
    ((fun l => aeval (uni p (fun _ : Fin d => n) K) (Ξ l)) - auxiliaryPoint p _ fun l => eval ω (Ξ l)) with hη
  have e : xi p n K dep Ξ = Pt.map (algebraMap K _) (auxiliaryPoint p K fun l => eval ω (Ξ l)) + η := by
    rw [hη, frob_sub, frobenius_intPoint, Pt.map_integerPoint, xi, add_sub_cancel]
  have h : ev K dep η (tr dep K (auxiliaryPoint p K fun l => eval ω (Ξ l)) R) ∈ Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine ev_mem_fil Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine frob_mem (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply, auxiliaryPoint, ← aeval_intPoint]
      refine isobaric_aeval_sub_aeval hm (by norm_num) (fun i => isobaric_intCast _) (fun i => ?_) _
      have := uni_sub_isobaric_indFil (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ (auxiliaryPoint p K ω) i
        (hj.trans_le (hn l))
      rwa [Pt.map_integerPoint, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_tw hn]
      exact mul_lt_mul_of_pos_right (mem_dGt.1 hR a ha) (by positivity)
  rw [ev_tr, ← e] at h
  refine mem_dGt.2 fun a ha => ?_
  have h1 := mem_filLe.1 h a ha
  have h2 : Finsupp.weight (fun v => -(wtN p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (wtN p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, weight_top] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end AbcFoundations.WittJets.WittPolynomials.GridSpan
