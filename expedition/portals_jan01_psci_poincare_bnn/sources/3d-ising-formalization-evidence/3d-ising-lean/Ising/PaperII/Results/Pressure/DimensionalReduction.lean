import Ising.PaperII.Results.Definitions.ExactSolution
import Ising.PaperII.Results.Definitions.Anisotropy
import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Planar.Onsager.Main
import Ising.PaperII.Arithmetic.SpinReversal.Reduce

/-!
# Paper II, revision 7431775a: new results, part C

Theorems: dimensional_reduction.

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- In `ZMod L` with `L ≥ 3`, `1 ≠ 0` and `2 ≠ 0`. -/
theorem chR74C_aux_zmod_ne {L : ℕ} (hL : 3 ≤ L) : (1 : ZMod L) ≠ 0 ∧ (1 + 1 : ZMod L) ≠ 0 := by
  constructor
  · intro h
    have h1 := (ZMod.natCast_eq_zero_iff 1 L).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd one_pos h1
    omega
  · intro h
    rw [one_add_one_eq_two] at h
    have h1 := (ZMod.natCast_eq_zero_iff 2 L).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos h1
    omega

/-- The adjacency of `dirGraph`: `y = x + e_i` or `x = y + e_i`, with `x ≠ y`. -/
theorem chR74C_aux_adj {d L : ℕ} (i : Fin d) (x y : TorusD d L) :
    (dirGraph d L i).Adj x y ↔
      x ≠ y ∧ (y = x + Pi.single i 1 ∨ x = y + Pi.single i 1) := by
  have key : ∀ a b : TorusD d L,
      ((∀ j, j ≠ i → a j = b j) ∧ b i = a i + 1) ↔ b = a + Pi.single i 1 := by
    intro a b
    constructor
    · rintro ⟨h1, h2⟩
      funext j
      by_cases hj : j = i
      · subst hj
        simp [h2]
      · simp [hj, h1 j hj]
    · rintro rfl
      exact ⟨fun j hj ↦ by simp [hj], by simp⟩
  simp only [dirGraph, SimpleGraph.fromRel_adj, key]

/-- For `L ≥ 3` the bonds `{x, x + e_i}` are distinct. -/
theorem chR74C_aux_edge_inj {d L : ℕ} (hL : 3 ≤ L) (i : Fin d) :
    Function.Injective fun x : TorusD d L ↦ s(x, x + Pi.single i 1) := by
  intro x x' hx
  rcases Sym2.eq_iff.1 hx with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · exfalso
    have h3 : x' + (Pi.single i 1 + Pi.single i 1) = x' + 0 := by
      rw [add_zero, ← add_assoc, ← h1, h2]
    have h4 := congrFun (add_left_cancel h3) i
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h4
    exact (chR74C_aux_zmod_ne hL).2 h4

/-- For `L ≥ 3` the bonds of `dirGraph d L i` are the pairs `{x, x + e_i}`. -/
theorem chR74C_aux_edgeFinset {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (i : Fin d) :
    (dirGraph d L i).edgeFinset =
      Finset.univ.image fun x : TorusD d L ↦ s(x, x + Pi.single i 1) := by
  have hne : ∀ x : TorusD d L, x ≠ x + Pi.single i 1 := by
    intro x h
    have h5 : x + 0 = x + Pi.single i 1 := by rwa [add_zero]
    have h4 := congrFun (add_left_cancel h5) i
    simp only [Pi.single_eq_same, Pi.zero_apply] at h4
    exact (chR74C_aux_zmod_ne hL).1 h4.symm
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, chR74C_aux_adj,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, rfl | rfl⟩
      · exact ⟨a, rfl⟩
      · exact ⟨b, Sym2.eq_swap⟩
    · rintro ⟨x, hx⟩
      rcases Sym2.eq_iff.1 hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne x, Or.inl rfl⟩
      · exact ⟨(hne x).symm, Or.inr rfl⟩

/-- A sum over the bonds of `dirGraph d L i`, `L ≥ 3`, is a sum over the sites. -/
theorem chR74C_aux_sum_edges {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (i : Fin d) {M : Type*}
    [AddCommMonoid M] (f : TorusD d L → TorusD d L → M) (hf : ∀ a b, f a b = f b a) :
    ∑ e ∈ (dirGraph d L i).edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ x, f x (x + Pi.single i 1) := by
  rw [chR74C_aux_edgeFinset hL i,
    Finset.sum_image fun x _ y _ h ↦ chR74C_aux_edge_inj hL i h]
  rfl

/-- For `L ≥ 3`, `e_i(S)` counted on `dirGraph` is the library's `p2N_ei`. -/
theorem chR74C_aux_edgesIn {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (i : Fin d)
    (S : Finset (TorusD d L)) :
    edgesIn (dirGraph d L i) S = Ising3D.p2N_ei (Ising3D.p2N_tu fun _ : Fin d ↦ L) S i := by
  rw [edgesIn, chR74C_aux_edgeFinset hL i, Finset.filter_image,
    Finset.card_image_of_injective _ (chR74C_aux_edge_inj hL i), Ising3D.p2N_ei]
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, Ising3D.p2N_tu]

/-- For `L ≥ 3` the challenge's `Q_V^{(d)}` is the library's `p2N_QTX` of the cube of side `L`. -/
theorem chR74C_aux_Q {d L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    anisoQ d L = Ising3D.p2N_QTX fun _ : Fin d ↦ L := by
  rw [anisoQ, Ising3D.p2N_QTX, Ising3D.p2N_QT, Ising3D.p2N_Q, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_comm, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, chR74C_aux_edgesIn hL i S, Ising3D.p2N_pi]

/-- `G_m^{(d)}` of the challenge is the library's `p2N_G d m`, `m ≥ 1`. -/
theorem chR74C_aux_G (d m : ℕ) (hm : 1 ≤ m) :
    anisoG d m = Ising3D.p2N_toQ d (Ising3D.p2N_G d m) := by
  have h1 := (Ising3D.p2N_G_spec (fun _ : Fin d ↦ 2 * m + 1) m hm (fun _ ↦ by omega) 0).2.2.2
  have h2 : logDerivCoeff (anisoQ d (2 * m + 1)) m =
      Ising3D.p2B_H (Ising3D.p2N_QTX fun _ : Fin d ↦ 2 * m + 1) m := by
    rw [chR74C_aux_Q (by omega)]
    rfl
  have hV : ((2 * m + 1 : ℕ) : ℚ) ^ d ≠ 0 := by positivity
  rw [anisoG, h2, h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_neg, map_mul,
    map_natCast, smul_neg, neg_neg, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow,
    smul_smul, inv_mul_cancel₀ hV, one_smul]
  rfl

/-- `C_n^{(d)}` of the challenge is the library's `p2N_C d n`, `n ≥ 1`. -/
theorem chR74C_aux_C (d n : ℕ) (hn : 1 ≤ n) :
    anisoC d n = Ising3D.p2N_toQ d (Ising3D.p2N_C d n) := by
  have hc : ((Nat.choose (2 * n) n : ℚ) / 2) = ((Nat.centralBinom n / 2 : ℕ) : ℚ) := by
    rw [Nat.cast_div_charZero (Nat.two_dvd_centralBinom_of_one_le (by omega)),
      Nat.centralBinom_eq_two_mul_choose]
    norm_num
  rw [anisoC, Ising3D.p2N_C, Ising3D.p2D_fwd, map_add, map_natCast, map_sum, hc, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_mul, map_natCast, chR74C_aux_G d m (Finset.mem_Icc.1 hm).1, Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul]

/-- For `L ≥ 3` the challenge's anisotropic partition function is the library's `p2N_ZT` of the
cube of side `L`. -/
theorem chR74C_aux_Z {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (K : Fin d → ℝ) (h : ℝ) :
    anisoPartitionFn d L K h = Ising3D.p2N_ZT (fun _ : Fin d ↦ L) K h := by
  classical
  have hs : ∀ (S : Finset (TorusD d L)) x,
      (((if x ∈ S then -1 else 1 : ℤˣ) : ℤ) : ℝ) = Ising3D.spin S x := by
    intro S x
    unfold Ising3D.spin
    split_ifs <;> simp
  rw [anisoPartitionFn, Ising3D.p2N_ZT]
  symm
  refine Finset.sum_bij' (fun S _ ↦ fun x ↦ if x ∈ S then -1 else 1)
    (fun σ _ ↦ Finset.univ.filter fun x ↦ σ x = -1) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _) (fun S _ ↦ ?_) (fun σ _ ↦ ?_) (fun S _ ↦ ?_)
  · ext x
    by_cases hx : x ∈ S <;> simp [hx]
  · funext x
    rcases Int.units_eq_one_or (σ x) with h1 | h1 <;> simp [h1]
  · rw [Ising3D.p2N_wT, Fintype.sum_prod_type_right]
    simp only [chR74C_aux_sum_edges hL, hs, Ising3D.p2N_tu, Finset.mul_sum]

/-- For `K_i ≥ 0` the challenge's anisotropic pressure is the library's `p2N_psi`. -/
theorem chR74C_aux_pressure {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    anisoPressure d K h = Ising3D.p2N_psi K h := by
  have hdiag : Tendsto (fun n : ℕ ↦ fun _ : Fin d ↦ n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨Finset.univ.sup b, fun n hn i ↦
      (Finset.le_sup (Finset.mem_univ i)).trans hn⟩
  have h1 := (Ising3D.p2N_psiT_tendsto K hK h).comp hdiag
  refine Tendsto.limUnder_eq (h1.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h2 : Ising3D.p2N_psiT (fun _ : Fin d ↦ n + 1) K h =
      Real.log (anisoPartitionFn d (n + 1) K h) / ((n + 1 : ℕ) : ℝ) ^ d := by
    rw [Ising3D.p2N_psiT, ← chR74C_aux_Z (by omega), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow]
  exact h2

/-- For `K_i ≥ 0` and every `h`, the series `Σ_{n ≥ 1} C_n^{(d)}(𝐲) η^n/n` of the challenge sums to
`log(2 cosh h) + Σ K_i - ψ_{dD}(𝐊, h)`. -/
theorem chR74C_aux_series {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    HasSum (fun n : ℕ ↦ MvPolynomial.aeval (fun i ↦ Real.exp (-4 * K i)) (anisoC d (n + 1)) /
        ((n : ℝ) + 1) * (1 / (4 * Real.cosh h ^ 2)) ^ (n + 1))
      (Real.log (2 * Real.cosh h) + ∑ i, K i - anisoPressure d K h) := by
  obtain ⟨h1, h2, -⟩ := Ising3D.p2N_directional_pressure K hK h
  have h3 := h1.of_abs.hasSum
  rw [← hasSum_nat_add_iff' 1] at h3
  have h4 := (Ising3D.p2N_log_terms K h).1
  rw [chR74C_aux_pressure K hK h, h2]
  convert h3 using 1
  · funext n
    rw [chR74C_aux_C d (n + 1) (by omega), Ising3D.p2N_aeval_toQ]
    push_cast
    rfl
  · simp only [Finset.sum_range_one, Ising3D.p2N_C_zero, map_zero, zero_div, zero_mul, sub_zero]
    linarith

/-- Values of integer polynomials commute with ring homomorphisms. -/
theorem chR74C_aux_ev_hom {d : ℕ} {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (y : Fin d → A) (P : MvPolynomial (Fin d) ℤ) :
    Ising3D.p2N_ev (fun i ↦ f (y i)) P = f (Ising3D.p2N_ev y P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Clause (1) of C98: on the diagonal, `C_n^{(3)}` is the challenge's `C_n`. -/
theorem chR74C_aux_diagonal (n : ℕ) :
    MvPolynomial.aeval (fun _ : Fin 3 ↦ (X : ℚ[X])) (anisoC 3 n) = Cpoly n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [anisoC, Cpoly]
  · rw [chR74C_aux_C 3 n hn, Ising3D.p2N_C_diagonal_rat, ch_Cpoly_eq n hn]

/-- Clause (2) of C98: `C_n^{(3)}(y_1, y_2, 1) = C_n^{(2)}(y_1, y_2)` for the challenge's
coefficients. -/
theorem chR74C_aux_reduce_C (n : ℕ) :
    MvPolynomial.aeval ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1, 1]
      (anisoC 3 n) = anisoC 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [anisoC]
  · have hy : (fun i ↦ Ising3D.p2N_toQ 2
        (![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1, 1] i)) =
        ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1, 1] := by
      funext i
      fin_cases i <;> simp [Ising3D.p2N_toQ]
    rw [chR74C_aux_C 3 n hn, chR74C_aux_C 2 n hn, ← Ising3D.p2N_reduce_GC_three.2 n,
      Ising3D.p2N_aeval_toQ, ← chR74C_aux_ev_hom, hy]

/-- **C98 (the reduction to the square lattice, 7431775a).** (01:77-85) "If we allow the coupling
between planes to vary … we can recover the square-lattice model by setting this coupling to zero.
We prove that the reduction holds coefficient by coefficient for every field, with the two couplings
in each plane kept independent. At zero field the reduced series sums to Onsager's integral." (1)
The anisotropic coefficients specialize to the challenge's `C_n` at equal couplings; (2) at `y_3 =
1` they are the square-lattice coefficients, with `y_1`, `y_2` independent; (3) for every field the
series gives the anisotropic pressure; (4) at `K_3 = 0` the cubic pressure is the square-lattice
pressure and the reduced series gives it for every field; (5) at zero field it sums to Onsager's
integral. -/
theorem dimensional_reduction :
    (∀ n : ℕ, MvPolynomial.aeval (fun _ : Fin 3 ↦ (X : ℚ[X])) (anisoC 3 n) = Cpoly n) ∧
    (∀ n : ℕ, MvPolynomial.aeval
        ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1, 1] (anisoC 3 n) =
      anisoC 2 n) ∧
    (∀ K : Fin 3 → ℝ, (∀ i, 0 ≤ K i) → ∀ h : ℝ,
      HasSum (fun n : ℕ ↦ MvPolynomial.aeval (fun i ↦ Real.exp (-4 * K i)) (anisoC 3 (n + 1)) /
          ((n : ℝ) + 1) * (1 / (4 * Real.cosh h ^ 2)) ^ (n + 1))
        (Real.log (2 * Real.cosh h) + ∑ i, K i - anisoPressure 3 K h)) ∧
    (∀ K₁ K₂ : ℝ, 0 ≤ K₁ → 0 ≤ K₂ → ∀ h : ℝ,
      anisoPressure 3 ![K₁, K₂, 0] h = anisoPressure 2 ![K₁, K₂] h ∧
      HasSum (fun n : ℕ ↦ MvPolynomial.aeval ![Real.exp (-4 * K₁), Real.exp (-4 * K₂)]
            (anisoC 2 (n + 1)) / ((n : ℝ) + 1) * (1 / (4 * Real.cosh h ^ 2)) ^ (n + 1))
        (Real.log (2 * Real.cosh h) + K₁ + K₂ - anisoPressure 2 ![K₁, K₂] h)) ∧
    ∀ K₁ K₂ : ℝ, 0 ≤ K₁ → 0 ≤ K₂ →
      Real.log 2 + K₁ + K₂ - ∑' n : ℕ, MvPolynomial.aeval ![Real.exp (-4 * K₁),
          Real.exp (-4 * K₂)] (anisoC 2 (n + 1)) / (((n : ℝ) + 1) * 4 ^ (n + 1)) =
        Real.log 2 + 1 / (8 * Real.pi ^ 2) *
          ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
            Real.log (Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) * Real.cos θ₁ -
              Real.sinh (2 * K₂) * Real.cos θ₂) := by
  refine ⟨chR74C_aux_diagonal, chR74C_aux_reduce_C, fun K hK h ↦ chR74C_aux_series K hK h, ?_⟩
  have hK2 : ∀ K₁ K₂ : ℝ, 0 ≤ K₁ → 0 ≤ K₂ → ∀ i, 0 ≤ ![K₁, K₂] i := by
    intro K₁ K₂ h₁ h₂ i
    fin_cases i
    · exact h₁
    · exact h₂
  have hS : ∀ K₁ K₂ : ℝ, 0 ≤ K₁ → 0 ≤ K₂ → ∀ h : ℝ,
      HasSum (fun n : ℕ ↦ MvPolynomial.aeval ![Real.exp (-4 * K₁), Real.exp (-4 * K₂)]
            (anisoC 2 (n + 1)) / ((n : ℝ) + 1) * (1 / (4 * Real.cosh h ^ 2)) ^ (n + 1))
        (Real.log (2 * Real.cosh h) + K₁ + K₂ - anisoPressure 2 ![K₁, K₂] h) := by
    intro K₁ K₂ h₁ h₂ h
    have h1 := chR74C_aux_series ![K₁, K₂] (hK2 K₁ K₂ h₁ h₂) h
    have h2 : (fun i ↦ Real.exp (-4 * ![K₁, K₂] i)) =
        ![Real.exp (-4 * K₁), Real.exp (-4 * K₂)] := Ising3D.p2N_y_two K₁ K₂
    rw [h2, Fin.sum_univ_two, ← add_assoc] at h1
    exact h1
  refine ⟨fun K₁ K₂ h₁ h₂ h ↦ ⟨?_, hS K₁ K₂ h₁ h₂ h⟩, fun K₁ K₂ h₁ h₂ ↦ ?_⟩
  · have h3 : ∀ i, 0 ≤ ![K₁, K₂, (0 : ℝ)] i := by
      rw [← Ising3D.p2N_snoc_two]
      exact Ising3D.p2N_snoc_nonneg _ (hK2 K₁ K₂ h₁ h₂) 0 le_rfl
    rw [chR74C_aux_pressure _ h3, chR74C_aux_pressure _ (hK2 K₁ K₂ h₁ h₂),
      ← Ising3D.p2N_snoc_two, Ising3D.p2N_reduce_pressure _ (hK2 K₁ K₂ h₁ h₂)]
  · have h1 := hS K₁ K₂ h₁ h₂ 0
    have h2 : (fun n : ℕ ↦ MvPolynomial.aeval ![Real.exp (-4 * K₁), Real.exp (-4 * K₂)]
          (anisoC 2 (n + 1)) / ((n : ℝ) + 1) * (1 / (4 * Real.cosh 0 ^ 2)) ^ (n + 1)) =
        fun n : ℕ ↦ MvPolynomial.aeval ![Real.exp (-4 * K₁), Real.exp (-4 * K₂)]
          (anisoC 2 (n + 1)) / (((n : ℝ) + 1) * 4 ^ (n + 1)) := by
      funext n
      rw [Real.cosh_zero, one_pow, mul_one, one_div, inv_pow, ← div_eq_mul_inv, div_div]
    rw [h2, Real.cosh_zero, mul_one] at h1
    rw [h1.tsum_eq, chR74C_aux_pressure _ (hK2 K₁ K₂ h₁ h₂)]
    have h3 := Ising3D.p2U_onsager K₁ K₂ h₁ h₂
    rw [Ising3D.p2N_OnsagerAt] at h3
    rw [show Real.log 2 + K₁ + K₂ - (Real.log 2 + K₁ + K₂ - Ising3D.p2N_psi ![K₁, K₂] 0) =
      Ising3D.p2N_psi ![K₁, K₂] 0 by ring, h3]
    rfl

end IsingGalois
