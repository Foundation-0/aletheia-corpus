import Ising.Shared.HighField.Operator.Definitions
import Ising.Shared.HighField.Operator.ShearTrace
import Ising.Shared.Foundations.BondsDensity
import Ising.Shared.Foundations.BoxSplit

/-!
# AOO construction, stage S8: the sheared torus is a box with twisted wrap bonds

The group homomorphism `q : ℤ³ → ℤ/M × (ℤ/L)²`, `q x = (x₀ + x₁ + x₂, (-x₀, -x₁))`
(`aooShearMap`) is the inverse of the coordinate map `(n, i₁, i₂) ↦ (-i₁, -i₂, n + i₁ + i₂)` of
the source; its kernel is the period lattice `⟨(-L, 0, L), (0, -L, L), (0, 0, M)⟩`, and it maps
the lattice step `e_d` to the step "next layer, minus the predecessor offset `d_{d+1}`"
(`aooShearMap_add_unitVec`). The box `[0, L) × [0, L) × [0, M)` is a fundamental domain
(`aooShearMap_injOn`, `aooShearMap_image_box`).

Consequently `tr T^M` is the sum over the spin configurations of the box of the exponential of
`Σ_{y, d} K s(y) s(y + e_d) + h Σ_y s(y)`, the sum over ALL pairs `(y, d)` with `y` in the box
and `s` extended periodically (`aooShear_exponent_eq`), whereas the free partition function of
the box keeps only the pairs with `y + e_d` in the box. The `2LM + L²` remaining pairs are the
seam; each changes the exponent by at most `K`, whence
`|log tr T^M - log Z_box| ≤ K (2LM + L²)` (`aooShear_abs_log_trace_sub_le`).
-/

namespace Ising3D

/-- The predecessor offset `d_j` reduced to the layer torus `(ℤ/L)²`. -/
def aooShearDir (L : ℕ) (j : Fin 3) : AooTL L :=
  (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L))

/-- The quotient map `q : ℤ³ → ℤ/M × (ℤ/L)²`, `q x = (x₀ + x₁ + x₂, (-x₀, -x₁))`: the layer
index and the position in the layer of a site of the cubic lattice. -/
def aooShearMap (L M : ℕ) (x : Site) : ZMod M × AooTL L :=
  (((x 0 + x 1 + x 2 : ℤ) : ZMod M), (((-x 0 : ℤ) : ZMod L), ((-x 1 : ℤ) : ZMod L)))

/-- The lattice step `e_d` goes to the next layer and subtracts the offset `d_{d+1}` (indices
of the offsets mod `3`): the three bonds at a site are its three predecessor bonds. -/
theorem aooShearMap_add_unitVec (L M : ℕ) (x : Site) (d : Fin 3) :
    aooShearMap L M (x + unitVec d) =
      ((aooShearMap L M x).1 + 1, (aooShearMap L M x).2 - aooShearDir L (d + 1)) := by
  fin_cases d <;> simp [aooShearMap, aooShearDir, aooDir, unitVec, Prod.ext_iff]
  · constructor <;> ring
  · constructor <;> ring
  · ring

/-- Two integers of `[0, n)` with the same residue mod `n` are equal. -/
theorem aooShear_eq_of_intCast_eq {n : ℕ} {a b : ℤ} (ha : 0 ≤ a) (ha' : a < n) (hb : 0 ≤ b)
    (hb' : b < n) (h : ((a : ℤ) : ZMod n) = ((b : ℤ) : ZMod n)) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have h0 : b - a = 0 := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- The quotient map is injective on the box `[0, L) × [0, L) × [0, M)`. -/
theorem aooShearMap_injOn (L M : ℕ) : Set.InjOn (aooShearMap L M) (box ![L, L, M]) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Ico] at hx hy
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  have hy0 := hy 0
  have hy1 := hy 1
  have hy2 := hy 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx0 hx1 hx2 hy0 hy1 hy2
  simp only [aooShearMap, Prod.mk.injEq, Int.cast_neg, neg_inj] at hxy
  obtain ⟨h2, h0, h1⟩ := hxy
  have e0 : x 0 = y 0 := aooShear_eq_of_intCast_eq hx0.1 hx0.2 hy0.1 hy0.2 h0
  have e1 : x 1 = y 1 := aooShear_eq_of_intCast_eq hx1.1 hx1.2 hy1.1 hy1.2 h1
  rw [e0, e1] at h2
  simp only [Int.cast_add, add_right_inj] at h2
  have e2 : x 2 = y 2 := aooShear_eq_of_intCast_eq hx2.1 hx2.2 hy2.1 hy2.2 h2
  funext i
  fin_cases i
  exacts [e0, e1, e2]

/-- The quotient map sends the box `[0, L) × [0, L) × [0, M)` onto `ℤ/M × (ℤ/L)²`: the box is
a fundamental domain of the period lattice. -/
theorem aooShearMap_image_box (L M : ℕ) [NeZero L] [NeZero M] :
    (box ![L, L, M]).image (aooShearMap L M) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_image_of_injOn (aooShearMap_injOn L M), card_box]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fintype.card_prod,
    ZMod.card]
  ring

/-- Sums over `ℤ/M × (ℤ/L)²` are sums over the box. -/
theorem aooShear_sum_box (L M : ℕ) [NeZero L] [NeZero M] {β : Type*} [AddCommMonoid β]
    (F : ZMod M × AooTL L → β) :
    ∑ x ∈ box ![L, L, M], F (aooShearMap L M x) = ∑ p, F p := by
  rw [← aooShearMap_image_box L M, Finset.sum_image (aooShearMap_injOn L M)]

/-- The spin configuration of the box (its set of minus spins) of a family `f` of layer
configurations: the site `x` carries the spin of the layer `f (q x).1` at the position
`(q x).2`. -/
def aooShearConf (L M : ℕ) (f : ZMod M → Finset (AooTL L)) : Finset Site :=
  (box ![L, L, M]).filter fun x ↦ (aooShearMap L M x).2 ∈ f (aooShearMap L M x).1

/-- The periodic spin field on `ℤ³` of a family `f` of layer configurations. -/
def aooShearSpin (L M : ℕ) (f : ZMod M → Finset (AooTL L)) (x : Site) : ℝ :=
  aooSpinOf (f (aooShearMap L M x).1) (aooShearMap L M x).2

/-- The periodic spin field takes the values `±1`. -/
theorem aooShear_abs_spin (L M : ℕ) (f : ZMod M → Finset (AooTL L)) (x : Site) :
    |aooShearSpin L M f x| = 1 := by
  unfold aooShearSpin aooSpinOf
  split_ifs <;> simp

/-- On the box, the spins of the configuration `aooShearConf` are the periodic spin field. -/
theorem aooShear_spin_conf (L M : ℕ) (f : ZMod M → Finset (AooTL L)) {x : Site}
    (hx : x ∈ box ![L, L, M]) : spin (aooShearConf L M f) x = aooShearSpin L M f x := by
  simp [spin, aooShearSpin, aooSpinOf, aooShearConf, hx]

/-- Sums over the spin configurations of the box are sums over the families of layer
configurations. -/
theorem aooShear_sum_powerset (L M : ℕ) [NeZero L] [NeZero M] {β : Type*} [AddCommMonoid β]
    (F : Finset Site → β) :
    ∑ S ∈ (box ![L, L, M]).powerset, F S =
      ∑ f : ZMod M → Finset (AooTL L), F (aooShearConf L M f) := by
  symm
  refine Finset.sum_nbij (aooShearConf L M) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro f _
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · intro f _ g _ hfg
    funext k
    ext i
    obtain ⟨x, hx, hxq⟩ : ∃ x ∈ box ![L, L, M], aooShearMap L M x = (k, i) := by
      have := Finset.mem_univ (k, i)
      rw [← aooShearMap_image_box L M] at this
      exact Finset.mem_image.1 this
    have h1 : x ∈ aooShearConf L M f ↔ i ∈ f k := by simp [aooShearConf, hx, hxq]
    have h2 : x ∈ aooShearConf L M g ↔ i ∈ g k := by simp [aooShearConf, hx, hxq]
    rw [← h1, ← h2, hfg]
  · intro S hS
    have hS' := Finset.mem_powerset.1 (Finset.mem_coe.1 hS)
    refine ⟨fun k ↦ Finset.univ.filter fun i ↦ ∃ x ∈ S, aooShearMap L M x = (k, i),
      Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    ext x
    simp only [aooShearConf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, y, hy, hyq⟩
      have hyx : y = x := aooShearMap_injOn L M (hS' hy) hx hyq
      exact hyx ▸ hy
    · intro hx
      exact ⟨hS' hx, x, hx, rfl⟩

/-- The pair term of the transfer exponent in lattice coordinates: the bonds between
consecutive layers with offset `d_{d+1}` are the lattice bonds of direction `d`. -/
theorem aooShear_sum_pair (L M : ℕ) [NeZero L] [NeZero M] (f : ZMod M → Finset (AooTL L))
    (d : Fin 3) :
    ∑ k : ZMod M, ∑ i : AooTL L,
        aooSpinOf (f (k + 1)) i * aooSpinOf (f k) (i + aooShearDir L (d + 1)) =
      ∑ y ∈ box ![L, L, M], aooShearSpin L M f y * aooShearSpin L M f (y + unitVec d) := by
  have h := aooShear_sum_box L M fun p ↦
    aooSpinOf (f p.1) p.2 * aooSpinOf (f (p.1 + 1)) (p.2 - aooShearDir L (d + 1))
  simp only [aooShearSpin, aooShearMap_add_unitVec]
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addRight (aooShearDir L (d + 1))) fun i ↦
    aooSpinOf (f k) i * aooSpinOf (f (k + 1)) (i - aooShearDir L (d + 1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Equiv.coe_addRight, add_sub_cancel_right, mul_comm]

/-- The field term of the transfer exponent in lattice coordinates. -/
theorem aooShear_sum_field (L M : ℕ) [NeZero L] [NeZero M] (f : ZMod M → Finset (AooTL L)) :
    ∑ k : ZMod M, ∑ i : AooTL L, aooSpinOf (f (k + 1)) i =
      ∑ y ∈ box ![L, L, M], aooShearSpin L M f y := by
  have h := aooShear_sum_box L M fun p ↦ aooSpinOf (f p.1) p.2
  simp only [aooShearSpin]
  rw [h, Fintype.sum_prod_type]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) fun k ↦ ∑ i, aooSpinOf (f k) i

/-- The exponent of a closed path of layer configurations in lattice coordinates:
`Σ_{y ∈ box} Σ_d K s(y) s(y + e_d) + h Σ_{y ∈ box} s(y)` for the periodic spin field `s`. -/
theorem aooShear_exponent_eq (L M : ℕ) [NeZero L] [NeZero M] (K h : ℝ)
    (f : ZMod M → Finset (AooTL L)) :
    ∑ k : ZMod M, ∑ i : AooTL L, aooSpinOf (f (k + 1)) i *
        (∑ j : Fin 3, K * aooSpinOf (f k) (i + aooShearDir L j) + h) =
      ∑ b ∈ box ![L, L, M] ×ˢ (Finset.univ : Finset (Fin 3)),
          K * aooShearSpin L M f b.1 * aooShearSpin L M f (b.1 + unitVec b.2) +
        h * ∑ y ∈ box ![L, L, M], aooShearSpin L M f y := by
  have e0 := aooShear_sum_pair L M f 0
  have e1 := aooShear_sum_pair L M f 1
  have e2 := aooShear_sum_pair L M f 2
  have ef := aooShear_sum_field L M f
  rw [show ((0 : Fin 3) + 1) = 1 from rfl] at e0
  rw [show ((1 : Fin 3) + 1) = 2 from rfl] at e1
  rw [show ((2 : Fin 3) + 1) = 0 from rfl] at e2
  have hL : ∀ (k : ZMod M) (i : AooTL L), aooSpinOf (f (k + 1)) i *
      (∑ j : Fin 3, K * aooSpinOf (f k) (i + aooShearDir L j) + h) =
      K * (aooSpinOf (f (k + 1)) i * aooSpinOf (f k) (i + aooShearDir L 0)) +
        K * (aooSpinOf (f (k + 1)) i * aooSpinOf (f k) (i + aooShearDir L 1)) +
        K * (aooSpinOf (f (k + 1)) i * aooSpinOf (f k) (i + aooShearDir L 2)) +
        h * aooSpinOf (f (k + 1)) i := by
    intro k i
    rw [Fin.sum_univ_three]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ hL k i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e0, e1, e2, ef, Finset.sum_product_right, Fin.sum_univ_three]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- The Boltzmann weight of the box at the configuration `aooShearConf`, in terms of the
periodic spin field. -/
theorem aooShear_boltzmann_conf (L M : ℕ) (K h : ℝ) (f : ZMod M → Finset (AooTL L)) :
    boltzmann (box ![L, L, M]) (fun _ ↦ K) h (aooShearConf L M f) =
      Real.exp (∑ b ∈ bonds (box ![L, L, M]),
          K * aooShearSpin L M f b.1 * aooShearSpin L M f (b.1 + unitVec b.2) +
        h * ∑ y ∈ box ![L, L, M], aooShearSpin L M f y) := by
  have h1 : ∑ b ∈ bonds (box ![L, L, M]), K * spin (aooShearConf L M f) b.1 *
        spin (aooShearConf L M f) (b.1 + unitVec b.2) =
      ∑ b ∈ bonds (box ![L, L, M]),
        K * aooShearSpin L M f b.1 * aooShearSpin L M f (b.1 + unitVec b.2) :=
    Finset.sum_congr rfl fun b hb ↦ by
      rw [aooShear_spin_conf L M f (mem_bonds_iff.1 hb).1,
        aooShear_spin_conf L M f (mem_bonds_iff.1 hb).2]
  have h2 : ∑ x ∈ box ![L, L, M], spin (aooShearConf L M f) x =
      ∑ y ∈ box ![L, L, M], aooShearSpin L M f y :=
    Finset.sum_congr rfl fun y hy ↦ aooShear_spin_conf L M f hy
  rw [← h1, ← h2]
  rfl

/-- The seam: exactly `LM + LM + L²` pairs (site of the box, direction) are not bonds of the
box `[0, L) × [0, L) × [0, M)`. -/
theorem aooShear_card_seam {L M : ℕ} (hL : 0 < L) (hM : 0 < M) :
    ((box ![L, L, M] ×ˢ (Finset.univ : Finset (Fin 3))) \ bonds (box ![L, L, M])).card =
      L * M + L * M + L * L := by
  have hsub : bonds (box ![L, L, M]) ⊆ box ![L, L, M] ×ˢ Finset.univ :=
    Finset.filter_subset _ _
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  rw [card_bonds_box, Finset.card_product, card_box, Finset.card_univ, Fintype.card_fin] at h1
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := Nat.exists_eq_succ_of_ne_zero hL.ne'
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := Nat.exists_eq_succ_of_ne_zero hM.ne'
  simp [Fin.sum_univ_three, Fin.prod_univ_three] at h1
  nlinarith [h1]

/-- **Opening the seams**: the logarithm of `tr T^M` and the logarithm of the free partition
function of the box `[0, L) × [0, L) × [0, M)` differ by at most `K` times the number
`2LM + L²` of seam bonds. -/
theorem aooShear_abs_log_trace_sub_le (L M : ℕ) [NeZero L] [NeZero M] {K : ℝ} (hK : 0 ≤ K)
    (h : ℝ) :
    |Real.log ((aooTransfer L K h ^ M).trace) -
        Real.log (partitionFn (box ![L, L, M]) (fun _ ↦ K) h)| ≤
      K * (L * M + L * M + L * L) := by
  have hsub : bonds (box ![L, L, M]) ⊆ box ![L, L, M] ×ˢ Finset.univ :=
    Finset.filter_subset _ _
  have htr : (aooTransfer L K h ^ M).trace = ∑ f : ZMod M → Finset (AooTL L),
      Real.exp (∑ b ∈ box ![L, L, M] ×ˢ (Finset.univ : Finset (Fin 3)),
          K * aooShearSpin L M f b.1 * aooShearSpin L M f (b.1 + unitVec b.2) +
        h * ∑ y ∈ box ![L, L, M], aooShearSpin L M f y) := by
    rw [aooShear_trace_pow_zmod]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← aooShear_exponent_eq L M K h f, Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦ rfl
  have hZ : partitionFn (box ![L, L, M]) (fun _ ↦ K) h =
      ∑ f : ZMod M → Finset (AooTL L), Real.exp (∑ b ∈ bonds (box ![L, L, M]),
          K * aooShearSpin L M f b.1 * aooShearSpin L M f (b.1 + unitVec b.2) +
        h * ∑ y ∈ box ![L, L, M], aooShearSpin L M f y) := by
    rw [partitionFn, aooShear_sum_powerset]
    exact Finset.sum_congr rfl fun f _ ↦ aooShear_boltzmann_conf L M K h f
  rw [htr, hZ]
  refine abs_log_sum_exp_sub_log_sum_exp_le Finset.univ_nonempty fun f _ ↦ ?_
  rw [← Finset.sum_sdiff hsub]
  have hcard := aooShear_card_seam (Nat.pos_of_ne_zero (NeZero.ne L))
    (Nat.pos_of_ne_zero (NeZero.ne M))
  have hbd : |∑ b ∈ (box ![L, L, M] ×ˢ (Finset.univ : Finset (Fin 3))) \ bonds (box ![L, L, M]),
      K * aooShearSpin L M f b.1 * aooShearSpin L M f (b.1 + unitVec b.2)| ≤
      K * (L * M + L * M + L * L) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    have : ∀ b ∈ (box ![L, L, M] ×ˢ (Finset.univ : Finset (Fin 3))) \ bonds (box ![L, L, M]),
        |K * aooShearSpin L M f b.1 * aooShearSpin L M f (b.1 + unitVec b.2)| = K := by
      intro b _
      rw [abs_mul, abs_mul, aooShear_abs_spin, aooShear_abs_spin, abs_of_nonneg hK, mul_one,
        mul_one]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  refine le_trans (le_of_eq ?_) hbd
  congr 1
  ring

end Ising3D
