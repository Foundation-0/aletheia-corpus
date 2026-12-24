/- Reading edition
Defines matrices with entries in a valuation subring and comparison up to integral
invertible factors, proving closure, equivalence relation properties, a projector
criterion and descent of homomorphism representations.
-/

import P.PureShimura.W.WeightSupportedMatricesAndGoodPrimes
import P.PureShimura.W.WeylTransportAndBruhatResidueSplitting
import P.PureShimura.I.IwasawaDecompositionOverValuationRings

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.On2
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra
open Transfer4 (WeightedLieData)
open SecondAuxIndex (AdmissibleRing)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
def Support2 (g : Matrix a b F) : Prop := ∀ i j, g i j ∈ O
def UniformPowerComparison (E E' : Matrix (Fin n) b F) : Prop := ∃ k k' : SquareMatrix n F, Support2 O k ∧ Support2 O k' ∧ k' * k = 1 ∧ E' = k * E
variable {O} {E E' E'' : Matrix (Fin n) b F}
theorem Support2.mul [Fintype b] {g : Matrix a b F} {h : Matrix b c F} (u : Support2 O g) (v : Support2 O h) : Support2 O (g * h) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (u i k) (v k j)
theorem Support2.add {g h : Matrix a b F} (u : Support2 O g) (v : Support2 O h) : Support2 O (g + h) := fun i j => add_mem (u i j) (v i j)
theorem Support2.sub2 {g h : Matrix a b F} (u : Support2 O g) (v : Support2 O h) : Support2 O (g - h) := fun i j => sub_mem (u i j) (v i j)
theorem Support2.smul {g : Matrix a b F} (u : Support2 O g) {x : F} (h : x ∈ O) : Support2 O (x • g) := fun i j => mul_mem h (u i j)
theorem supportedOn_diagonal {d : Fin n → F} (h : ∀ i, d i ∈ O) : Support2 O (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, zero_mem _]
theorem supportedOn_one2 : Support2 O (1 : SquareMatrix n F) := supportedOn_diagonal fun _ => one_mem _
theorem UniformPowerComparison.refl2 : UniformPowerComparison O E E := ⟨1, 1, supportedOn_one2, supportedOn_one2, one_mul _, (Matrix.one_mul _).symm⟩
theorem UniformPowerComparison.symm : UniformPowerComparison O E E' → UniformPowerComparison O E' E := fun ⟨k, k', u, v, e, r⟩ =>
  ⟨k', k, v, u, mul_eq_one_comm.1 e, by rw [r, ← Matrix.mul_assoc, e, Matrix.one_mul]⟩
theorem UniformPowerComparison.trans : UniformPowerComparison O E E' → UniformPowerComparison O E' E'' → UniformPowerComparison O E E'' := fun ⟨k, k', u, v, e, r⟩ ⟨h, h', u', v', e', r'⟩ =>
  ⟨h * k, k' * h', u'.mul u, v.mul v', by rw [mul_assoc, ← mul_assoc h', e', one_mul, e], by rw [r', r, Matrix.mul_assoc]⟩
theorem UniformPowerComparison.mul [Fintype b] (h : UniformPowerComparison O E E') (g : Matrix b c F) : UniformPowerComparison O (E * g) (E' * g) :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_assoc]⟩
theorem UniformPowerComparison.smul (h : UniformPowerComparison O E E') (x : F) : UniformPowerComparison O (x • E) (x • E') :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_smul]⟩
theorem UniformPowerComparison.of_smul3 {x : F} (z : x ≠ 0) (h : UniformPowerComparison O (x • E) (x • E')) : UniformPowerComparison O E E' := by
  simpa only [inv_smul_smul₀ z] using h.smul x⁻¹
theorem uniform_comparison_unit_map {W : Type} [CommRing W] {f : W →+* F} (h : ∀ w, f w ∈ O) {k : SquareMatrix n W} (u : IsUnit k) : UniformPowerComparison O E (k.map f * E) :=
  let ⟨k', e⟩ := u.exists_left_inv
  ⟨k.map f, k'.map f, fun _ _ => h _, fun _ _ => h _, by rw [← Matrix.map_mul, e]; exact map_one f.mapMatrix, rfl⟩

variable {A A' g g' : SquareMatrix n F}
theorem proj (e : A' * A = 1) {x : Fin n → F} (hx : ∀ i, x i ∈ O) (S : Fin n → Prop) [DecidablePred S]
    (h : ∀ i j, S i → ¬ S j → ∃ c ∈ O, c * (x j - x i) = 1) (u : Support2 O (A * diagonal x * A')) :
    Support2 O (A * diagonal (fun i => if S i then 1 else 0) * A') := by
  have k : ∀ c ∈ O, Support2 O (A * diagonal (fun _ => c) * A') := fun c m => by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_eq_one_comm.1 e]; exact supportedOn_one2.smul m
  let C : Subsemiring (Fin n → F) :=
    { carrier := {d | Support2 O (A * diagonal d * A')}
      mul_mem' := fun u v => by
        have := Support2.mul u v
        rwa [mul_assoc, ← mul_assoc A', ← mul_assoc A', e, one_mul, ← mul_assoc, mul_assoc A, diagonal_mul_diagonal] at this
      one_mem' := k 1 (one_mem _)
      add_mem' := fun u v => by have := Support2.add u v; rwa [← add_mul, ← mul_add, diagonal_add] at this
      zero_mem' := k 0 (zero_mem _) }
  let y : Fin n → C := fun i => ⟨x, u⟩ + ⟨_, k _ (neg_mem (hx i))⟩
  obtain ⟨r, s, t⟩ : IsCoprime (∏ i with S i, y i) (∏ j with ¬ S j, y j) :=
    .prod_left fun i hi => .prod_right fun j hj => by
      obtain ⟨c, m, q⟩ := h i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      exact ⟨⟨_, k c m⟩, ⟨_, k _ (neg_mem m)⟩, Subtype.ext (funext fun z => by
        show c * (x z + -x i) + -c * (x z + -x j) = 1
        linear_combination q)⟩
  have z : ∀ (T : Finset _) i, i ∈ T → (∏ j ∈ T, y j).1 i = 0 := fun T i m => by
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_apply]
    exact Finset.prod_eq_zero m (add_neg_cancel _)
  have w : (fun i => if S i then 1 else 0) = (s * ∏ j with ¬ S j, y j).1 := funext fun i => by
    have q : r.1 i * (∏ i with S i, y i).1 i + s.1 i * (∏ j with ¬ S j, y j).1 i = 1 := congrFun (congrArg Subtype.val t) i
    show _ = s.1 i * (∏ j with ¬ S j, y j).1 i
    split_ifs with d
    · rwa [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero, zero_add, eq_comm] at q
    · rw [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero]
  exact w ▸ (s * ∏ j with ¬ S j, y j).2

variable {H : WeightedLieData n l} {μ : Fin l → ℤ}
variable (H μ F) in
def HasIntegralGrading (w : ℤ) : SquareMatrix n F := diagonal fun i => if H.wt i ⬝ᵥ μ = w then 1 else 0
theorem of_inv (γ : TaggedIndex H O.toSubring) (h : harm H.L g) (e : g * g' = 1) (u : Support2 O g) : Support2 O g' := by
  obtain ⟨κ, k⟩ := ((isUnit_iff_isUnit_det _).2 γ.killingMatrix2).exists_left_inv
  have k' : κ.map O.toSubring.subtype * killingMatrix2 H.L F = 1 := by
    rw [← LatticeModel.TriBits.killingMatrix_map2 O.toSubring.subtype, ← Matrix.map_mul, k]; exact map_one O.toSubring.subtype.mapMatrix
  rw [← one_mul g', ← k', ← h.killingMatrix2 e, mul_assoc, mul_assoc, e, mul_one]
  exact Support2.mul (fun i j => (κ i j).2) (Support2.mul (fun i j => u j i) fun i j => intCast_mem O _)
theorem intervalGrading (γ : AdmissibleRing H O.toSubring) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : harm H.L A) (e : A * A' = 1) (hk : g' ∈ G H ⊤ ⊤) (ia : Support2 O g)
    (e1 : A = g * g') (h1 : Support2 O (A * HasIntegralGrading F H μ 1 * A')) (h2 : Support2 O (A * HasIntegralGrading F H (-μ) 1 * A')) :
    ∃ m m', harm H.L m' ∧ m' * m = 1 ∧ m' ∈ TaggedSlotIndex H F (hPrimeCase ⊤ μ) ∧ Support2 O (A * m) ∧ Support2 O (m' * A') := by
  have δ := (γ.map O.toSubring.subtype).toTaggedIndex
  have hP : ∀ j, Support2 O (A * HasIntegralGrading F H μ (H.wt j ⬝ᵥ μ) * A') := fun j => by
    have := abs_le.1 (w j)
    obtain q | q | q : H.wt j ⬝ᵥ μ = 1 ∨ H.wt j ⬝ᵥ μ = -1 ∨ H.wt j ⬝ᵥ μ = 0 := by omega
    · rwa [q]
    · simpa only [q, HasIntegralGrading, dotProduct_neg, neg_eq_iff_eq_neg] using h2
    · have := (supportedOn_one2.sub2 h1).sub2 h2
      rw [← e, ← sub_mul, ← sub_mul, ← mul_one_sub, ← mul_sub, HasIntegralGrading, HasIntegralGrading, ← diagonal_one, diagonal_sub, diagonal_sub] at this
      convert this using 3
      refine congrArg diagonal (funext fun i => ?_)
      have := abs_le.1 (w i)
      rw [q, dotProduct_neg]
      split_ifs <;> first | omega | simp
  obtain ⟨ρ, hRho, r1, -⟩ := γ.standard_statement.refine μ
  obtain ⟨k', hk', hkSpec, -⟩ := δ.G_le_units hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := γ.exists_decomp4 (μ := ρ) (fun i a _ => hRho i a) hk'
  have z : ∀ v ∈ hPrimeCase ⊤ μ, v ∈ (⊤ : AuxVar2 l) ∧ v ⬝ᵥ μ = 0 := fun v => SecondAuxIndex.mem_kernel_lattice_iff.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.mem_parabolic_rev z (mul_mem (δ.unipotent_le_parabolic z (fun v a b => SecondAuxIndex.mem_kernel_lattice_iff.2 ⟨a, b⟩) r1 hu) (δ.mem_parabolic_of_levi z (T_le_G ht)))
  obtain ⟨k₁, hk₁, hk1Spec, -⟩ := δ.G_le_units hk₀
  obtain ⟨m', hm', m1, hmSpec⟩ := δ.G_le_units hm
  have b : Support2 O (A * (m * N)) := by
    rw [← e2, e1, mul_assoc, ← mul_one (u * t), ← hk1Spec, ← mul_assoc (u * t), ← mul_assoc g', hkSpec, one_mul]
    exact ia.mul (G_entries_mem γ.two hk₁)
  have c1 : ∀ s, HasIntegralGrading F H μ s * m = m * HasIntegralGrading F H μ s := fun s => Matrix.ext fun i j => by
    rw [HasIntegralGrading, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt i - H.wt j ∈ hPrimeCase ⊤ μ
    · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (z _ c).2)]
    · rw [SecondAuxIndex.mem_weightSpace_of_mem hm i j c, zero_mul, zero_mul]
  have hAm : Support2 O (A * m) := fun i j => by
    have := (hP j).mul b i j
    rw [mul_assoc, ← mul_assoc A', mul_eq_one_comm.1 e, one_mul, mul_assoc, ← mul_assoc _ m, c1, mul_assoc, ← mul_assoc,
      Matrix.mul_apply] at this
    rw [← mul_one (A * m), Matrix.mul_apply]
    convert this using 3 with s
    rw [HasIntegralGrading, diagonal_mul]
    split_ifs with c
    · rw [one_mul, eq_comm, ← sub_eq_zero]
      exact (δ.mem_upper_iff.1 hN).2 s j fun q => by have := q.2; rw [sub_dotProduct, c] at this; omega
    · rw [zero_mul]
      exact one_apply_ne fun q => c (q ▸ rfl)
  exact ⟨m, m', (δ.G_le_heightSubmodule hm').1, hmSpec, SecondAuxIndex.mem_weightSpace_of_mem hm', hAm, of_inv γ.toTaggedIndex (h.mul (δ.G_le_heightSubmodule hm).1) (SecondAuxIndex.mul_inv_pair e m1) hAm⟩
def IntegralConjugation : Prop := LatticeModel.ForAllLargePrimes fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → TaggedIndex H O.toSubring ∧ ∀ A A' : SquareMatrix n F, harm H.L A → A * A' = 1 →
    Support2 O (A * HasIntegralGrading F H μ 1 * A') → Support2 O (A * HasIntegralGrading F H (-μ) 1 * A') →
    ∃ m m', harm H.L m' ∧ m' * m = 1 ∧ m' ∈ TaggedSlotIndex H F (hPrimeCase ⊤ μ) ∧ Support2 O (A * m) ∧ Support2 O (m' * A')
theorem integral_conjugation : IntegralConjugation := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := domain_automorphism_properties3 n l H σ
  obtain ⟨c', h'⟩ := SecondAuxIndex.exists_factorial_threshold σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := SecondAuxIndex.exists_right_inv_of_isUnit (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.toTaggedIndex, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact intervalGrading γ w a e (K_eq_G_top (γ.map O.toSubring.subtype).two ▸ hk) (Support2.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
theorem has_hom_rep_of_injective_map {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (bounds_pull : Function.Injective f) {M : SquareMatrix n R}
    (h : harm H.L (f.mapMatrix M)) : harm H.L M :=
  homogeneous_trans fun i => sub_eq_zero.1 (Matrix.map_injective bounds_pull (show f.mapMatrix _ = f.mapMatrix _ by rw [map_ad_intertwiner_defect, h, sub_self, map_zero]))

end PureShimura2.FrobeniusChartsAndTransfer.On2
