module

public import AbcConjecture.Foundations.Heights.PlaceTransfer.Scale
import AbcConjecture.Foundations.Preliminaries.HadamardSpaces.ProductFixedPoints

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R) {u : ℕ → ℕ}

theorem mem_supp {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ supp m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem weight_pos {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ supp m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (mem_supp.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)

theorem sum_supp_log (m : ℕ) : ∑ ℓ ∈ supp m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

theorem weightedSqDist_nonneg (n n' : S.Pts) (i : ℕ) : 0 ≤ S.weightedDistSq u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (weight_pos h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))

theorem weightedSqDist_triangle (n n' n'' : S.Pts) (i : ℕ) : S.weightedDistSq u n n'' i ≤ 2 * S.weightedDistSq u n n' i + 2 * S.weightedDistSq u n' n'' i := by
  simp only [weightedDistSq, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have tri := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := tri.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (weight_pos h).le]

theorem sum_dist_sq_le (n n' : S.Pts) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ supp (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.weightedDistSq u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (supp (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (weight_pos h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using weight_pos h
    field_simp
  · rw [sum_supp_log, weightedDistSq]
    field_simp

theorem _root_.AbcFoundations.Heights.exists_twist_of_blocks {A : Arith} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).vol (n k ℓ) = 0) :
    ∃ (ν : Arith.Twist A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ supp (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ supp (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ supp (v k') → ℓ ∈ supp (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ supp (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => supp (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_,
    fun _ => rfl, fun cop f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have disj : Pairwise fun k k' => Disjoint (supp (v k)) (supp (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (cop h).disjoint_primeFactors (mem_supp.1 h₁) (mem_supp.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => disj h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (disj h) (hc ℓ k hℓ) hℓ
    rw [← e]

variable (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R)
include hu

theorem tendsto_depth :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((LimitPlaceIndex.fin u).depth R)) :=
  hu.2.1.tendsto_log.1

theorem pt_o : S.BdPts u (fun _ _ => Chain.o) ∧ (S.place (.fin u)).ν 0 = S.pt u fun _ _ => Chain.o := by
  simpa only [HCone.smul_zero, Place.nu_zero] using (S.finLink hu).ν_pt 0 _ rep_zero

theorem exists_fixedPts (Γ : ℕ → Subgroup GG) (p : (S.place (.fin u)).B)
    (hp : ∀ h : GroupSeq, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.BdPts u n ∧ S.pt u n = p ∧ ∀ i, ∀ ℓ ∈ supp (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.finLink hu
  obtain ⟨n, bd, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => Hadamard.exists_fixed_near (G := Γ i) (X := S.A.X) (supp (u i)) (fun _ => weight_pos)
    (fun ℓ => (S.A.pl ℓ).cconv_vol) (fun _ => Chain.o) (fun g ℓ => (S.A.vol_smul ℓ g.1 Chain.o).2) (n i)
    fun g ℓ => ⟨S.A.B_univ ℓ ▸ Set.mem_univ _, (S.A.vol_smul ℓ g.1 _).1.trans (bd.1 i ℓ)⟩
  choose n' h mem fix near using one
  obtain ⟨bdh, eh⟩ := link.smul_pt (fun i => h i) n bd
  have moved := link.dist_pt _ _ bdh bd
  rw [← eh, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at moved
  have close : Tendsto (S.weightedDistSq u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.weightedSqDist_nonneg _ _) (fun i => ?_) (by simpa using moved.const_mul 2)
    rw [weightedDistSq, weightedDistSq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (near i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have bd' : S.BdPts u n' := by
    obtain ⟨C, hC⟩ := bd.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.weightedSqDist_triangle (u := u) n' n (fun _ _ => Chain.o) i]
  refine ⟨n', bd', ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.dist_pt _ _ bd' bd) close))

theorem tendsto_sum_b {x : S.X} {y} {n : S.Pts} (hy : S.Rep y x.1) (hn : S.BdPts u n) :
    Tendsto (fun i => (∑ ℓ ∈ supp (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((LimitPlaceIndex.fin u).depth R * (S.place (.fin u)).auxiliaryFunction₃ x (S.pt u n))) := by
  refine ((tendsto_depth hu).mul ((S.finLink hu).busemann_pt x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp

theorem sum_dist_le {n : S.Pts} (hn : S.BdPts u n) {a : ℝ}
    (ha : (LimitPlaceIndex.fin u).depth R * dist (S.pt u n) ((S.place (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ supp (u i), dist (n i ℓ) Chain.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (LimitPlaceIndex.fin u).depth R * dist (S.pt u n) ((S.place (.fin u)).ν 0) :=
    mul_nonneg hu.2.1.tendsto_log.2 dist_nonneg
  have lim := ((tendsto_depth hu).pow 2).mul ((S.finLink hu).dist_pt _ _ hn (S.pt_o hu).1)
  rw [← (S.pt_o hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.scales]
    with i hi h2 ⟨hl, hJ, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.sum_dist_sq_le (u := u) n (fun _ _ => Chain.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp

end Setup
end AbcFoundations.Heights
