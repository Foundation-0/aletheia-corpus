/- Reading edition
Establishes integrality and self-duality of the standard rational lattice and relates
quotient actions on torsion labels to exponentiated symplectic pairings.
-/

import P.Periods.A.ArithmeticThetaSystemsAndFixedClasses
import P.Periods.T.ThetaTranslateSeparationByDuality

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Matrix

variable {g k m n : ℕ} {L : AddSubgroup (RatCharSpace (Fin g))} {a a' a'' b b' l t : RatCharSpace (Fin g)}

theorem withTensor_add2 (a b : RatCharSpace (Fin g)) : withTensor (a + b) = withTensor a + withTensor b := by ext <;> simp [withTensor]

theorem withTensor_zero : withTensor (0 : RatCharSpace (Fin g)) = 0 := by ext <;> simp [withTensor]

theorem withTensor_smul (c : ℚ) (a : RatCharSpace (Fin g)) : withTensor (c • a) = (c : ℝ) • withTensor a := by ext <;> simp [withTensor]

theorem withTensor_nsmul2 (c : ℕ) (a : RatCharSpace (Fin g)) : withTensor (c • a) = (c : ℝ) • withTensor a := by ext <;> simp [withTensor]

theorem withTensor_ratTorsionRep (b : LayeredIndex (Fin g) m) : withTensor (hpq2 b) = point2 b := by ext <;> simp [withTensor, hpq2, point2]

theorem sym_withTensor_eq_ratSymp (a b : RatCharSpace (Fin g)) : sym (withTensor a) (withTensor b) = hyPolar a b := by simp [sym, hyPolar, withTensor, dotProduct]

theorem ratSymp_add_left (a a' b : RatCharSpace (Fin g)) : hyPolar (a + a') b = hyPolar a b + hyPolar a' b := by simp [hyPolar]; ring

theorem ratSymp_add_right (a b b' : RatCharSpace (Fin g)) : hyPolar a (b + b') = hyPolar a b + hyPolar a b' := by simp [hyPolar]; ring

theorem ratSymp_smul_left (c : ℚ) (a b : RatCharSpace (Fin g)) : hyPolar (c • a) b = c * hyPolar a b := by simp [hyPolar]; ring

theorem ratSymp_smul_right (c : ℚ) (a b : RatCharSpace (Fin g)) : hyPolar a (c • b) = c * hyPolar a b := by simp [hyPolar]; ring

theorem ratSymp_nsmul_left (c : ℕ) (a b : RatCharSpace (Fin g)) : hyPolar (c • a) b = c * hyPolar a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, ratSymp_smul_left]

theorem ratSymp_nsmul_right (c : ℕ) (a b : RatCharSpace (Fin g)) : hyPolar a (c • b) = c * hyPolar a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, ratSymp_smul_right]

theorem ratSymp_antisymm2 (a b : RatCharSpace (Fin g)) : hyPolar a b = -hyPolar b a := by simp [hyPolar, dotProduct_comm]

theorem nsmul_inv_smul (n₀ : n ≠ 0) (a : RatCharSpace (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def ofIntPair2 (l : (Fin g → ℤ) × (Fin g → ℤ)) : RatCharSpace (Fin g) := (fun i => l.1 i, fun i => l.2 i)

theorem withTensor_ofIntPair (l : (Fin g → ℤ) × (Fin g → ℤ)) : withTensor (ofIntPair2 l) = localShiftPoint l := by
  ext <;> simp [withTensor, localShiftPoint, ofIntPair2]

theorem mem_intLattice_iff : a ∈ intLattice (Fin g) ↔ ∃ l, a = ofIntPair2 l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [ofIntPair2, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [ofIntPair2]⟩, fun i _ => ⟨l.2 i, by simp [ofIntPair2]⟩⟩

theorem ofIntPair_mem_intLattice (l : (Fin g → ℤ) × (Fin g → ℤ)) : ofIntPair2 l ∈ intLattice (Fin g) :=
  mem_intLattice_iff.2 ⟨l, rfl⟩

theorem withTensor_injective : Function.Injective (withTensor : RatCharSpace (Fin g) → V (Fin g)) := fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem exists_int_symp (ha : a ∈ intLattice (Fin g)) (hb : b ∈ intLattice (Fin g)) : ∃ z : ℤ, hyPolar a b = z := by
  obtain ⟨l, rfl⟩ := mem_intLattice_iff.1 ha
  obtain ⟨l', rfl⟩ := mem_intLattice_iff.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [hyPolar, ofIntPair2, dotProduct]⟩

theorem mem_intLattice_of_ratSymp_int (h : ∀ l ∈ intLattice (Fin g), ∃ z : ℤ, hyPolar l a = z) : a ∈ intLattice (Fin g) := by
  obtain ⟨l, e⟩ := exists_int_pair_of_integral_symp (x := withTensor a) fun l => (h _ (ofIntPair_mem_intLattice l)).imp fun z hz => by
    rw [← withTensor_ofIntPair, sym_withTensor_eq_ratSymp, hz, Rat.cast_intCast]
  exact mem_intLattice_iff.2 ⟨l, withTensor_injective (by rw [e, withTensor_ofIntPair])⟩

theorem exists_rational_eq {x : V (Fin g)} (h : IsRat x) : ∃ a, withTensor a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • ofIntPair2 l, by
    rw [withTensor_smul, withTensor_ofIntPair, ← h, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem exists_nsmul_mem_intLattice (a : RatCharSpace (Fin g)) : ∃ n ≠ 0, n • a ∈ intLattice (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem nsmul_mem_of_dvd2 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace HasLabelSymmetry
variable {u v : AddMonoid.End (RatCharSpace (Fin g) ⧸ L)}

theorem add (h : HasLabelSymmetry u n a a') (h' : HasLabelSymmetry u n b b') : HasLabelSymmetry u n (a + b) (a' + b') := by
  rw [HasLabelSymmetry, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem nsmul5 (h : HasLabelSymmetry u n a a') (c : ℕ) : HasLabelSymmetry u n (c • a) (c • a') := by
  rw [HasLabelSymmetry, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, map_nsmul, h]

theorem inv_smul_of_mul (h : HasLabelSymmetry u (n * m) a a') : HasLabelSymmetry u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [HasLabelSymmetry, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : HasLabelSymmetry u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : HasLabelSymmetry u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [nsmul_inv_smul (right_ne_zero_of_mul n₀)] using h.inv_smul_of_mul.nsmul5 c

theorem exists_eq_add_nsmul (h : HasLabelSymmetry u n a a') (h' : HasLabelSymmetry u n a a'') (n₀ : n ≠ 0) : ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, nsmul_inv_smul n₀, nsmul_inv_smul n₀, add_neg_cancel_left]⟩

theorem smul_mem_of_mem_integral_lattice (h : HasLabelSymmetry u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).nsmul5 m
  rw [HasLabelSymmetry, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem of_mul2 (h : HasLabelSymmetry (v * u) n a a'') (h' : HasLabelSymmetry u n a a') : HasLabelSymmetry v n a' a'' := by
  rw [HasLabelSymmetry, ← h', ← h]
  rfl

end HasLabelSymmetry

namespace ArithmeticThetaSystem
variable {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {σ : Γ}

variable (X) in
theorem exists_nsmul_mem (a : RatCharSpace (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := exists_nsmul_mem_intLattice a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem exists_int_symp (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, hyPolar a b = z :=
  PeriodLatticeRealization.exists_int_symp (X.le ha) (X.le hb)

theorem exists_labelSymmetry (σ : Γ) (n₀ : n ≠ 0) (a : RatCharSpace (Fin g)) : ∃ a', HasLabelSymmetry (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : RatCharSpace (Fin g)))
  exact ⟨n • y, by rw [HasLabelSymmetry, smul_comm, nsmul_inv_smul n₀, hy]⟩

theorem HasLabelSymmetry.of_dvd3 {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : HasLabelSymmetry (X.action σ) n a a') : HasLabelSymmetry (X.action σ) m a a' :=
  h.mono n₀ hm

theorem labelSymmetry_inv (h : HasLabelSymmetry (X.action σ) n a a') : HasLabelSymmetry (X.action σ⁻¹) n a' a :=
  HasLabelSymmetry.of_mul2 (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem exists_labelSymmetry_preimage (σ : Γ) (n₀ : n ≠ 0) (a' : RatCharSpace (Fin g)) :
    ∃ a, HasLabelSymmetry (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (exists_labelSymmetry σ⁻¹ n₀ a').imp fun _ h => ⟨by simpa only [inv_inv] using labelSymmetry_inv h, fun _ => h.smul_mem_of_mem_integral_lattice n₀⟩

theorem galois_exp_symp {b b' : RatCharSpace (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (hb : n • b ∈ X.lattice)
    (h : HasLabelSymmetry (X.action σ) (2 * n) a a') (h' : HasLabelSymmetry (X.action σ) (2 * n) b b') :
    σ.1 (ex (hyPolar a b : ℚ)) = ex (hyPolar a' b' : ℚ) := by
  obtain ⟨m, m₀, e⟩ := X.pairing σ a b
  have n₁ : 2 * n ≠ 0 := by positivity
  have N₀ : 2 * n * m ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_labelSymmetry (X := X) σ N₀ a
  obtain ⟨y, hy⟩ := exists_labelSymmetry (X := X) σ N₀ b
  rw [e x y (hx.mono N₀ (dvd_mul_left _ _)) (hy.mono N₀ (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.exists_eq_add_nsmul (hx.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨l', hl', rfl⟩ := h'.exists_eq_add_nsmul (hy.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨z₁, h₁⟩ := exists_int_symp (h.smul_mem_of_mem_integral_lattice n₁ ha) hl'
  obtain ⟨z₂, h₂⟩ := exists_int_symp hl (h'.smul_mem_of_mem_integral_lattice n₁ hb)
  obtain ⟨z₃, h₃⟩ := exists_int_symp hl hl'
  refine PiIExponential.ex_eq_of_sub_even (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [ratSymp_nsmul_left] at h₁
  rw [ratSymp_nsmul_right] at h₂
  simp only [ratSymp_add_left, ratSymp_add_right, ratSymp_nsmul_left, ratSymp_nsmul_right, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end ArithmeticThetaSystem

end PeriodLatticeRealization
