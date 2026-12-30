import PCurvature.KatzTheorems.HigherDerivatives
import PCurvature.KatzTheorems.Kronecker.Main
import PCurvature.Defs
namespace PCurvatureTheory.Katz
open Polynomial Filter IsLocalRing
open HahnSeries (single)
open scoped LaurentSeries PowerSeries Matrix
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {C : Matrix ι ι K⸨X⸩} {w : ι → K⸨X⸩} {a : ℤ}

def Expands (C : Matrix ι ι K⸨X⸩) (w : ι → K⸨X⸩) : Prop :=
  ∀ j k, ∃ c : ℚ →₀ K, ∀ P : K[X], (aeval (nabla C) P w j).coeff k = c.sum fun e x => x * P.eval (e : K)

theorem expands (hC : ∀ i j, C i j ∈ global K) (hw : ∀ j, w j ∈ global K) (hs : w ∈ stable C a) {ε : ℤˣ}
    (h : ∀ᶠ v in large K, ∀ j k, v.valuation ((aeval (nabla C) (falling ε (char v)) w j).coeff k) < 1) : Expands C w := fun j k => by
  obtain ⟨P, hP, hr⟩ := exists_recurrence hs (k + 1)
  have hv : ∀ᶠ v in large K, ∀ n, v.valuation (((nabla C ^ (n + char v)) w j).coeff k - ((nabla C ^ (n + 1)) w j).coeff k) < 1 := by
    filter_upwards [h, exists_reduction hC hw, eventually_prime] with v h ⟨C', w', e⟩ hp n
    have h0 : aeval (nabla C') (falling ε (char v)) w' = 0 := by ext j k; exact (e _ j k).2 (h j k)
    obtain ⟨Q, hQ⟩ := (falling_dvd (K := ResidueField v) ε hp).mul_left (X ^ n)
    have h1 : (X ^ (n + char v) - X ^ (n + 1) : ℤ[X]).map (Int.castRingHom _) = Q * (falling ε (char v)).map (Int.castRingHom _) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X]; linear_combination hQ
    have := (e (X ^ (n + char v) - X ^ (n + 1)) j k).1 (by
      rw [← aeval_int, h1, map_mul, Module.End.mul_apply, aeval_int, h0]; simp)
    simpa using this
  obtain ⟨c, hc⟩ := kronecker (fun n => isAlgebraic_pow hC hw n j k) hP
    (fun n => by simpa [aeval_eq_sum_range, pow_add] using hr n j k (by omega)) hv
  refine ⟨c, fun P => ?_⟩
  induction P using Polynomial.induction_on' with
  | add _ _ h h' => simp [h, h', mul_add]
  | monomial n b => simp [hc, Finsupp.mul_sum, mul_left_comm]

def eigen (C : Matrix ι ι K⸨X⸩) : Set (ι → K⸨X⸩) := {y | ∃ e : ℚ, nabla C y = (e : K) • y}

theorem Expands.approx (h : Expands C w) (hs : w ∈ stable C a) (m : ℤ) : ∃ y ∈ Submodule.span K⸨X⸩ (eigen C), w - y ∈ deep K ι m := by
  choose c hc using h
  have lag (s : Finset ℚ) (e : ℚ) : ∃ z ∈ stable C a, ∀ j k, (c j k).support ⊆ s →
      (z j).coeff k = c j k e ∧ (nabla C z j).coeff k = c j k e * e := by
    let P := Lagrange.interpolate s (Rat.cast : ℚ → K) (Pi.single e 1)
    refine ⟨_, aeval_mem_stable hs P, fun j k h => ?_⟩
    have (Q : K[X]) : (aeval (nabla C) (Q * P) w j).coeff k = c j k e * Q.eval (e : K) := by
      have hP {x} (hx : c j k x ≠ 0) : P.eval (x : K) = _ :=
        Lagrange.eval_interpolate_at_node _ Rat.cast_injective.injOn (h (Finsupp.mem_support_iff.2 hx))
      rw [hc, Finsupp.sum_eq_single e (fun x hx he => by simp [hP hx, he]) (by simp)]
      by_cases h0 : c j k e = 0
      · simp [h0]
      · simp [hP h0]
    exact ⟨by simpa using this 1, by simpa using this X⟩
  have zero j k e (hk : k < a) : c j k e = 0 := by
    obtain ⟨z, hz, h⟩ := lag (c j k).support e
    exact (h j k subset_rfl).1.symm.trans (hz 0 j k hk)
  have fin m : ∃ s : Finset ℚ, ∀ j, ∀ k < m, (c j k).support ⊆ s :=
    ⟨(Finset.univ ×ˢ Finset.Ico a m).biUnion fun x => (c x.1 x.2).support, fun j k hk e he => Finset.mem_biUnion.2
      ⟨(j, k), by simpa [hk] using mt (zero j k e) (Finsupp.mem_support_iff.1 he), he⟩⟩
  obtain ⟨y, hy⟩ : ∃ y : ℚ → ι → K⸨X⸩, ∀ e j k, (y e j).coeff k = c j k e :=
    ⟨fun e j => .ofSuppBddBelow (c j · e) ⟨a, fun k hk => not_lt.1 (mt (zero j k e) hk)⟩, fun _ _ _ => rfl⟩
  obtain ⟨s, h⟩ := fin m
  refine ⟨∑ e ∈ s, y e, sum_mem fun e _ => Submodule.subset_span ⟨e, funext fun j => ?_⟩, fun j k hk => ?_⟩
  · obtain ⟨b, hb, hC⟩ := exists_deep (C · j)
    ext k
    obtain ⟨s, h⟩ := fin (k + 1 - b)
    obtain ⟨z, -, hz⟩ := lag s e
    have h1 j : Deep (k + 1 - b) ((y e - z) j) := fun l hl => by simp [hy, (hz j l (h j l hl)).1]
    have h2 : (nabla C (y e - z) j).coeff k = 0 := by
      rw [nabla_apply, HahnSeries.coeff_add, (h1 j).euler k (by omega), Deep.sum (fun i => (h1 i).mul (hC i)) k (by omega), add_zero]
    simpa [sub_eq_zero, hy, (hz j k (h j k (by omega))).2, mul_comm] using h2
  · have := hc j k 1
    rw [Finsupp.sum_of_support_subset _ (h j k hk) _ (by simp)] at this
    simpa [hy, sub_eq_zero] using this

variable [DecidableEq ι]

theorem exists_eigenbasis (hs : ∀ i, ∃ a, Pi.single i 1 ∈ stable C a) (h : ∀ i, Expands C (Pi.single i 1)) :
    ∃ W : Matrix ι ι K⸨X⸩, W.det ≠ 0 ∧ ∀ i, W i ∈ eigen C := by
  have top : ⊤ ≤ Submodule.span K⸨X⸩ (eigen C) := by
    by_contra ht
    obtain ⟨f, h0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 (mt ge_of_eq ht))
    obtain ⟨b, -, hb⟩ := exists_deep fun i => f fun j => if i = j then 1 else 0
    refine h0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring (eq_zero_of_deep (a := b) fun m => ?_))
    obtain ⟨y, hy, hd⟩ := (h i).approx (hs i).choose_spec m
    have : Deep (m + b) (f (Pi.single i 1 - y)) := by
      rw [f.pi_apply_eq_sum_univ]; exact .sum fun j => (hd j).mul (hb j)
    rwa [map_sub, LinearMap.mem_ker.1 (hf hy), sub_zero] at this
  let b := Module.Basis.ofSpan top
  let e := (Pi.basisFun K⸨X⸩ ι).indexEquiv b
  exact ⟨.of (b ∘ e), ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1
    (b.linearIndependent.comp e e.injective))).ne_zero, fun i => Module.Basis.ofSpan_subset top ⟨e i, rfl⟩⟩

theorem puiseux_of_eigenbasis {u : K[X]} {B : Matrix ι ι K[X]} (hu : u ≠ 0) {W : Matrix ι ι K⸨X⸩} (hW : W.det ≠ 0)
    (h : ∀ i, W i ∈ eigen (ratio u (-Bᵀ))) : Puiseux u B := by
  choose e he using h
  obtain ⟨m, -, hm⟩ := exists_deep fun x : ι × ι => W x.1 x.2
  have lift {f : K⸨X⸩} (h : Deep (-m + m) f) : ∃ g : K⟦X⟧, HahnSeries.ofPowerSeries ℤ K g = f :=
    ⟨.mk (f.coeff ·), by
      ext k; rw [PowerSeries.coeff_coe]; split_ifs with hk
      exacts [(h k (by omega)).symm, by simp [abs_of_nonneg (not_lt.1 hk)]]⟩
  have der (g : K⟦X⟧) : HahnSeries.ofPowerSeries ℤ K (.X * PowerSeries.derivative (R := K) g) = euler (HahnSeries.ofPowerSeries ℤ K g) := by
    ext k
    rw [coeff_euler, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs with hk
    · simp
    lift k to ℕ using not_lt.1 hk
    rw [Int.natAbs_natCast]
    rcases k with _ | k
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
  choose H hH using fun j i => lift ((deep_single (-m) 1).mul (hm (i, j)))
  refine ⟨.of H, fun i => m - e i, fun h0 => ?_, Matrix.ext fun j i => HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
  · have : (HahnSeries.ofPowerSeries ℤ K).mapMatrix (.of H) = (single (-m) 1 : K⸨X⸩) • Wᵀ := Matrix.ext hH
    have := congrArg Matrix.det this
    rw [← RingHom.map_det, h0] at this
    simp [hW] at this
  have h1 := congrFun ((he i).trans (smul_row ..)) j
  have h2 := subst_ne_zero 1 hu
  have h3 : HahnSeries.ofPowerSeries ℤ K (algebraMap ℚ K⟦X⟧ (m - e i)) = (m : K⸨X⸩) - single (0 : ℤ) (e i : K) := by
    rw [map_sub, map_sub, map_intCast, map_intCast, PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]; simp only [eq_ratCast]; rfl
  simp only [nabla_apply, ratio, Matrix.map_apply, Matrix.neg_apply, Matrix.transpose_apply, map_neg, Pi.smul_apply, smul_eq_mul,
    ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib] at h1
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, smul_eq_mul, map_mul, map_add, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, der]
  simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.of_apply, Matrix.map_apply, hH, h3, ← subst_one, euler_mul, euler_single]
  rw [Finset.sum_congr rfl fun _ _ => mul_rotate' .., ← Finset.mul_sum, eq_sub_of_add_eq h1]
  push_cast; field_simp; ring

theorem Arith.puiseux {q u : K[X]} {A B : Matrix ι ι K[X]} {ε : ℤˣ} (h : Arith q A) (hq : q ≠ 0) (hu : u ≠ 0)
    (hv : ∀ᶠ v in large K, Vanishes v q A (char v)) (e : ratio u (-Bᵀ) = Katz.conn ε q A) : Puiseux u B := by
  have hs := h.stable ε hq (hv.frequently.mono fun _ h => ⟨_, h⟩)
  obtain ⟨W, hW, he⟩ := exists_eigenbasis hs fun i => expands (h.conn ε) (row_mem_global i) (hs i).choose_spec
    (((h.falling ε hq i).and hv).mono fun _ h => h.1 _ h.2)
  exact puiseux_of_eigenbasis hu hW (e ▸ he)

end PCurvatureTheory.Katz
