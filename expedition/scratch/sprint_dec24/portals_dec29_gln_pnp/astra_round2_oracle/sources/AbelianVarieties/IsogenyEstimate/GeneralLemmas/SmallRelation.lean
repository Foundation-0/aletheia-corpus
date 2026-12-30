import Mathlib
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G.SmallLinearRelation

open Matrix

def gram {κ S : Type} [Fintype S] (f : κ → S → ℤ) : Matrix κ κ ℤ :=
  fun p q => ∑ x, f p x * f q x

theorem gram_det_ne_zero {κ S : Type} [Fintype κ] [DecidableEq κ] [Fintype S] (f : κ → S → ℤ)
    (hf : LinearIndependent ℚ (fun p x => (f p x : ℚ))) : (gram f).det ≠ 0 := by
  intro h
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hu0
  have key : ∀ p, ∑ q, (∑ x, f p x * f q x) * u q = 0 := fun p => by
    simpa [gram, mulVec, dotProduct] using congrFun hu p
  have hsq : ∑ x, (∑ p, u p * f p x) * (∑ p, u p * f p x) = 0 := by
    have e : ∑ x, (∑ p, u p * f p x) * (∑ p, u p * f p x) =
        ∑ p, u p * ∑ q, (∑ x, f p x * f q x) * u q := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [e]
    simp [key]
  have hx : ∀ x, ∑ p, u p * f p x = 0 := fun x =>
    (Finset.sum_mul_self_eq_zero_iff _ _).mp hsq x (Finset.mem_univ x)
  have hli := Fintype.linearIndependent_iff.mp hf (fun p => (u p : ℚ)) (by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact_mod_cast hx x)
  funext p
  exact_mod_cast hli p

theorem gram_cramer {κ S : Type} [Fintype κ] [DecidableEq κ] [Fintype S] (f : κ → S → ℤ)
    (g : S → ℤ)
    (hg : (fun x => (g x : ℚ)) ∈ Submodule.span ℚ (Set.range (fun p x => (f p x : ℚ)))) :
    ∀ x, ∑ p, (gram f).cramer (fun p => ∑ y, f p y * g y) p * f p x = (gram f).det * g x := by
  set c := (gram f).cramer (fun p => ∑ y, f p y * g y) with hcdef
  have hc := Matrix.mulVec_cramer (gram f) (fun p => ∑ y, f p y * g y)
  set r : S → ℤ := fun x => ∑ p, c p * f p x - (gram f).det * g x with hrdef
  have horth : ∀ q, ∑ x, f q x * r x = 0 := by
    intro q
    have h1 := congrFun hc q
    simp only [mulVec, dotProduct, gram, Pi.smul_apply, smul_eq_mul] at h1
    have e : ∑ x, f q x * r x = ∑ p, (∑ x, f q x * f p x) * c p - (gram f).det * ∑ y, f q y * g y := by
      simp only [hrdef, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
        ring
      · refine Finset.sum_congr rfl fun x _ => ?_
        ring
    rw [e, h1, sub_self]
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hg
  have hr : ∀ x, (r x : ℚ) = ∑ p, ((c p : ℚ) - (gram f).det * γ p) * f p x := by
    intro x
    have := congrFun hγ x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [hrdef, sub_mul, Finset.sum_sub_distrib]
    push_cast
    rw [← this, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hsq : ∑ x, (r x : ℚ) * r x = 0 := by
    calc ∑ x, (r x : ℚ) * r x
        = ∑ x, (∑ p, ((c p : ℚ) - (gram f).det * γ p) * f p x) * r x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hr x]
      _ = ∑ p, ((c p : ℚ) - (gram f).det * γ p) * ((∑ x, f p x * r x : ℤ) : ℚ) := by
          push_cast
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
          ring
      _ = 0 := by simp [horth]
  intro x
  have h0 := (Finset.sum_mul_self_eq_zero_iff _ _).mp hsq x (Finset.mem_univ x)
  have h0' : r x = 0 := by exact_mod_cast h0
  simp only [hrdef] at h0'
  linarith

end IsogenyEstimate.G.SmallLinearRelation

namespace IsogenyEstimate.G.SmallLinearRelation

open Matrix

theorem abs_le_vecNorm {ι : Type} (v : ι →₀ ℤ) (x : ι) : |v x| ≤ (IsogenyEstimate.G.vecNorm v : ℤ) := by
  classical
  unfold IsogenyEstimate.G.vecNorm
  push_cast
  by_cases hx : x ∈ v.support
  · have := Finset.single_le_sum (f := fun y => ((v y).natAbs : ℤ)) (fun y _ => by positivity) hx
    simpa [Int.natCast_natAbs] using this
  · rw [Finsupp.notMem_support_iff.mp hx]
    simp only [abs_zero]
    exact Finset.sum_nonneg fun y _ => by positivity

theorem sum_abs_eq_vecNorm {ι : Type} (v : ι →₀ ℤ) (S : Finset ι) (hS : v.support ⊆ S) :
    ∑ x : S, |v x| = (IsogenyEstimate.G.vecNorm v : ℤ) := by
  classical
  unfold IsogenyEstimate.G.vecNorm
  push_cast
  rw [Finset.sum_coe_sort S (fun x => |v x|)]
  symm
  refine Finset.sum_subset hS fun x _ hx => ?_
  rw [Finsupp.notMem_support_iff.mp hx, abs_zero]

theorem inner_le {ι : Type} (h : ℕ) (v w : ι →₀ ℤ) (S : Finset ι) (hS : v.support ⊆ S)
    (hv : IsogenyEstimate.G.vecNorm v ≤ 2 ^ h) (hw : IsogenyEstimate.G.vecNorm w ≤ 2 ^ h) :
    |∑ x : S, v x * w x| ≤ 4 ^ h := by
  have hv' : (IsogenyEstimate.G.vecNorm v : ℤ) ≤ 2 ^ h := by exact_mod_cast hv
  have hw' : (IsogenyEstimate.G.vecNorm w : ℤ) ≤ 2 ^ h := by exact_mod_cast hw
  calc |∑ x : S, v x * w x| ≤ ∑ x : S, |v x * w x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : S, |v x| * 2 ^ h := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_le_vecNorm w x).trans hw') (abs_nonneg _)
    _ = (IsogenyEstimate.G.vecNorm v : ℤ) * 2 ^ h := by rw [← Finset.sum_mul, sum_abs_eq_vecNorm v S hS]
    _ ≤ 2 ^ h * 2 ^ h := mul_le_mul_of_nonneg_right hv' (by positivity)
    _ = 4 ^ h := by rw [← mul_pow]; norm_num

theorem num_bound (n h k : ℕ) (hk : k ≤ n) :
    ((k.factorial • ((4 : ℤ) ^ h) ^ k : ℤ)) ≤ 2 ^ (n * (2 * h + n)) := by
  rw [nsmul_eq_mul]
  have h1 : k.factorial ≤ 2 ^ (n * n) := by
    calc k.factorial ≤ n.factorial := Nat.factorial_le hk
      _ ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * n) := by rw [← pow_mul]
  have h2 : ((4 : ℕ) ^ h) ^ k ≤ 2 ^ (2 * h * n) := by
    calc ((4 : ℕ) ^ h) ^ k ≤ ((4 : ℕ) ^ h) ^ n := Nat.pow_le_pow_right (by positivity) hk
      _ = 2 ^ (2 * h * n) := by rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_assoc]
  have h3 : k.factorial * ((4 : ℕ) ^ h) ^ k ≤ 2 ^ (n * (2 * h + n)) := by
    calc k.factorial * ((4 : ℕ) ^ h) ^ k ≤ 2 ^ (n * n) * 2 ^ (2 * h * n) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (n * (2 * h + n)) := by rw [← pow_add]; congr 1; ring
  exact_mod_cast h3

end IsogenyEstimate.G.SmallLinearRelation

namespace IsogenyEstimate.G

open Matrix

theorem exists_small_int_relation : IsogenyEstimate.G.G5 := by
  classical
  intro ι n h Ψ i₀ hnorm hex
  obtain ⟨v, hv0, hv⟩ := hex
  set S : Finset ι := Finset.univ.biUnion fun i => (Ψ i).support with hSdef
  have hsupp : ∀ i, (Ψ i).support ⊆ S := fun i x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hzero : ∀ x : ι, x ∉ S → ∀ i, Ψ i x = 0 := fun x hx i =>
    Finsupp.notMem_support_iff.mp fun h' => hx (hsupp i h')
  let colq : {i : Fin n // i ≠ i₀} → S → ℚ := fun u x => (Ψ u x : ℚ)
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ colq
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let f : κ → S → ℤ := fun p x => Ψ (a p) x
  have hfq : (fun p (x : S) => ((f p x : ℤ) : ℚ)) = colq ∘ a := rfl
  have hg : (fun x : S => ((Ψ i₀ x : ℤ) : ℚ)) ∈
      Submodule.span ℚ (Set.range (fun p (x : S) => ((f p x : ℤ) : ℚ))) := by
    rw [hfq, hspan]
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨fun u => -(v u) / v i₀, ?_⟩
    funext x
    have hx := hv x
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀] at hx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colq]
    have e : ∑ u : {i : Fin n // i ≠ i₀}, -v u / v i₀ * (Ψ u x : ℚ) =
        -(∑ u : {i : Fin n // i ≠ i₀}, v u * (Ψ u x : ℚ)) / v i₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [e]
    field_simp
    linarith
  have hdet := SmallLinearRelation.gram_det_ne_zero f hli
  have hrel := SmallLinearRelation.gram_cramer f (fun x => Ψ i₀ x) hg
  set G := SmallLinearRelation.gram f with hGdef
  set c := G.cramer (fun p => ∑ y, f p y * Ψ i₀ y) with hcdef
  have hent : ∀ i j : Fin n, |∑ x : S, Ψ i x * Ψ j x| ≤ 4 ^ h := fun i j =>
    SmallLinearRelation.inner_le h (Ψ i) (Ψ j) S (hsupp i) (hnorm i) (hnorm j)
  have hk : Fintype.card κ ≤ n := by
    have := Fintype.card_le_of_injective a ha
    simp only [Fintype.card_subtype_compl, Fintype.card_fin] at this
    omega
  have hdetb : |G.det| ≤ 2 ^ (n * (2 * h + n)) := by
    refine le_trans (Matrix.det_le (abv := AbsoluteValue.abs) (x := (4 : ℤ) ^ h) ?_)
      (SmallLinearRelation.num_bound n h _ hk)
    intro p q
    exact hent _ _
  have hcb : ∀ p, |c p| ≤ 2 ^ (n * (2 * h + n)) := by
    intro p
    rw [hcdef, Matrix.cramer_apply]
    refine le_trans (Matrix.det_le (abv := AbsoluteValue.abs) (x := (4 : ℤ) ^ h) ?_)
      (SmallLinearRelation.num_bound n h _ hk)
    intro q r
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hent _ _
    · exact hent _ _
  refine ⟨fun i => (if i = i₀ then G.det else 0) - ∑ p, if ((a p : Fin n)) = i then c p else 0,
    ?_, ?_, ?_⟩
  · have : ∀ p, ((a p : Fin n)) ≠ i₀ := fun p => (a p).2
    simpa [this] using hdet
  · intro i
    by_cases hi : i = i₀
    · simp only [hi]
      have : ∀ p, ((a p : Fin n)) ≠ i₀ := fun p => (a p).2
      simpa [this] using hdetb
    · simp only [hi, if_false, zero_sub, abs_neg]
      by_cases hp : ∃ p, ((a p : Fin n)) = i
      · obtain ⟨p₀, hp₀⟩ := hp
        rw [Finset.sum_eq_single p₀]
        · simpa [hp₀] using hcb p₀
        · intro p _ hne
          have : ((a p : Fin n)) ≠ i := fun h' => hne (ha (Subtype.ext (h'.trans hp₀.symm)))
          simp [this]
        · simp
      · push Not at hp
        simp [hp]
  · intro x
    have e : ∑ i, ((if i = i₀ then G.det else 0) - ∑ p, if ((a p : Fin n)) = i then c p else 0) * Ψ i x =
        G.det * Ψ i₀ x - ∑ p, c p * Ψ (a p) x := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp
    rw [e]
    by_cases hx : x ∈ S
    · have := hrel ⟨x, hx⟩
      simp only [f] at this
      linarith
    · simp [hzero x hx]

end IsogenyEstimate.G
