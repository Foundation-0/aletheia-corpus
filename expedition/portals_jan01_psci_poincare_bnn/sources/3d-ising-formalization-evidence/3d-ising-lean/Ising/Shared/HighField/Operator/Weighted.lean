import Ising.Shared.Foundations.Prelude

/-!
# Weighted `ℓ¹` union algebras (AOO construction, stage S1, generic part)

The AOO construction works in Banach algebras of series `Σ_B f_B n_B` in occupancy monomials,
with the idempotent product `n_A n_B = n_{A ∪ B}` and a weighted `ℓ¹` norm
`Σ_B ω(B) |f_B|`. This file builds such an algebra once, over an arbitrary index type `ι` that is
a join-semilattice with bottom, finite lower sets and a submultiplicative weight `ω ≥ 1`
(`AooIndex ι`):

* `AooFun ι` is the commutative `ℂ`-algebra of ALL coefficient families `ι → ℂ` with the union
  convolution `(f * g) c = Σ_{a ⊔ b = c} f a * g b` (a finite sum). The ring axioms are obtained
  from the evaluation transform `aooEv f t = Σ_{a ≤ t} f a`, an injective map into functions with
  the pointwise product (`aooEv_injective`, `aooEv_conv`);
* `AooWl1 ι` is the subalgebra of weighted summable families, a commutative Banach algebra with
  `‖1‖ = 1` (`aooWl1_norm_eq`, `aooWl1_mul_apply`).

The two instances used by the construction are `Finset α` (weight `1 + 2|B|`, the incoming
algebra) and `Finset α × Finset β` (weight `1 + 2|B|` on the second, incoming, component: the
mixed outgoing/incoming algebra), together with the inclusion `aooWl1Inr` of the incoming
algebra into the mixed one and the outgoing coefficients `aooWl1Slice`.
-/

open Finset

namespace Ising3D

noncomputable section

/-- Index data of a weighted union algebra: a join-semilattice with bottom whose lower sets
`{a | a ≤ b}` are finite (`lower b`), with a weight `wt ≥ 1`, `wt ⊥ = 1`, that is
submultiplicative for the join, `wt (a ⊔ b) ≤ wt a * wt b`. -/
class AooIndex (ι : Type*) [SemilatticeSup ι] [OrderBot ι] where
  /-- The finite set of the elements below a given one. -/
  lower : ι → Finset ι
  /-- Membership in `lower b` is `a ≤ b`. -/
  mem_lower : ∀ {a b : ι}, a ∈ lower b ↔ a ≤ b
  /-- The weight `ω`. -/
  wt : ι → ℝ
  /-- The weight is at least one. -/
  one_le_wt : ∀ a : ι, 1 ≤ wt a
  /-- The weight of the bottom element is one. -/
  wt_bot : wt ⊥ = 1
  /-- The weight is submultiplicative for the join. -/
  wt_sup_le : ∀ a b : ι, wt (a ⊔ b) ≤ wt a * wt b

/-- The incoming index: finite sets `B` with the union as join and the weight `1 + 2|B|`. -/
instance aooIndexFinset {α : Type*} [DecidableEq α] : AooIndex (Finset α) where
  lower := Finset.powerset
  mem_lower := Finset.mem_powerset
  wt B := 1 + 2 * (B.card : ℝ)
  one_le_wt B := le_add_of_nonneg_right (by positivity)
  wt_bot := by simp
  wt_sup_le A B := by
    have h : ((A ⊔ B).card : ℝ) ≤ A.card + B.card := by
      exact_mod_cast Finset.card_union_le A B
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) (Nat.cast_nonneg (α := ℝ) B.card)]

/-- The mixed index: pairs `(C, B)` of an outgoing and an incoming finite set with the
componentwise union and the weight `1 + 2|B|` of the incoming component. -/
instance aooIndexProd {α β : Type*} [DecidableEq α] [DecidableEq β] :
    AooIndex (Finset α × Finset β) where
  lower p := p.1.powerset ×ˢ p.2.powerset
  mem_lower := by
    intro a b
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    exact Iff.rfl
  wt p := 1 + 2 * (p.2.card : ℝ)
  one_le_wt p := le_add_of_nonneg_right (by positivity)
  wt_bot := by simp
  wt_sup_le p q := by
    have h : ((p ⊔ q).2.card : ℝ) ≤ p.2.card + q.2.card := by
      exact_mod_cast Finset.card_union_le p.2 q.2
    nlinarith [Nat.cast_nonneg (α := ℝ) p.2.card, Nat.cast_nonneg (α := ℝ) q.2.card,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) p.2.card) (Nat.cast_nonneg (α := ℝ) q.2.card)]

/-- The type of all coefficient families `ι → ℂ`, carrying the union convolution as its
product. -/
@[implicit_reducible]
def AooFun (ι : Type*) : Type _ := ι → ℂ

/-- Coefficient families form an additive group (pointwise operations). -/
instance aooFun_addCommGroup (ι : Type*) : AddCommGroup (AooFun ι) :=
  inferInstanceAs (AddCommGroup (ι → ℂ))

/-- Coefficient families form a complex vector space (pointwise operations). -/
instance aooFun_module (ι : Type*) : Module ℂ (AooFun ι) := inferInstanceAs (Module ℂ (ι → ℂ))

section Generic

variable {ι : Type*} [SemilatticeSup ι] [OrderBot ι] [AooIndex ι]

/-- The weight is nonnegative. -/
theorem aooWt_nonneg (a : ι) : 0 ≤ AooIndex.wt a := zero_le_one.trans (AooIndex.one_le_wt a)

/-- The weight is positive. -/
theorem aooWt_pos (a : ι) : 0 < AooIndex.wt a := zero_lt_one.trans_le (AooIndex.one_le_wt a)

/-- The evaluation transform `(aooEv f) t = Σ_{a ≤ t} f a` (for finite sets: the value of the
series `Σ_B f_B n_B` at the indicator configuration of `t`). -/
def aooEv (f : AooFun ι) (t : ι) : ℂ := ∑ a ∈ AooIndex.lower t, f a

/-- The evaluation transform is additive. -/
theorem aooEv_add (f g : AooFun ι) : aooEv (f + g) = aooEv f + aooEv g :=
  funext fun _ ↦ Finset.sum_add_distrib

/-- The evaluation transform of zero. -/
theorem aooEv_zero : aooEv (0 : AooFun ι) = 0 := funext fun _ ↦ Finset.sum_const_zero

/-- The evaluation transform commutes with scalar multiplication. -/
theorem aooEv_smul (r : ℂ) (f : AooFun ι) : aooEv (r • f) = r • aooEv f :=
  funext fun _ ↦ (Finset.mul_sum _ _ _).symm

variable [DecidableEq ι]

/-- The finite set of the pairs `(a, b)` with join `a ⊔ b = c`. -/
def aooFiber (c : ι) : Finset (ι × ι) :=
  (AooIndex.lower c ×ˢ AooIndex.lower c).filter fun p ↦ p.1 ⊔ p.2 = c

/-- A pair lies in `aooFiber c` exactly when its join is `c`. -/
theorem mem_aooFiber {c : ι} {p : ι × ι} : p ∈ aooFiber c ↔ p.1 ⊔ p.2 = c := by
  simp only [aooFiber, mem_filter, mem_product, AooIndex.mem_lower, and_iff_right_iff_imp]
  rintro rfl
  exact ⟨le_sup_left, le_sup_right⟩

/-- Summation over the fibres of the join: for a finite set `s` of values,
`Σ_{c ∈ s} Σ_{a ⊔ b = c} H (a, b)` is the sum of `H` over the pairs, taken in the lower sets of
`s`, whose join lies in `s`. -/
theorem aooFiber_sum {M : Type*} [AddCommMonoid M] (s : Finset ι) (H : ι × ι → M) :
    ∑ c ∈ s, ∑ p ∈ aooFiber c, H p =
      ∑ p ∈ ((s.biUnion AooIndex.lower) ×ˢ (s.biUnion AooIndex.lower)).filter
        (fun p ↦ p.1 ⊔ p.2 ∈ s), H p := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ι × ι ↦ p.1 ⊔ p.2) (t := s)
    (fun p hp ↦ (mem_filter.1 hp).2)]
  refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [mem_aooFiber, mem_filter, mem_product, mem_biUnion, AooIndex.mem_lower]
  constructor
  · rintro rfl
    exact ⟨⟨⟨⟨_, hc, le_sup_left⟩, ⟨_, hc, le_sup_right⟩⟩, hc⟩, rfl⟩
  · exact fun h ↦ h.2

/-- The evaluation transform is injective (Möbius inversion, by induction on the size of the
lower set). -/
theorem aooEv_injective : Function.Injective (aooEv : AooFun ι → ι → ℂ) := by
  intro f g h
  have key : ∀ n : ℕ, ∀ t : ι, (AooIndex.lower t).card ≤ n → f t = g t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have := Finset.card_pos.2 ⟨t, AooIndex.mem_lower.2 (le_refl t)⟩
      omega
    | succ n ih =>
      intro t ht
      have h1 := congrFun h t
      simp only [aooEv] at h1
      rw [← Finset.add_sum_erase _ _ (AooIndex.mem_lower.2 (le_refl t)),
        ← Finset.add_sum_erase _ _ (AooIndex.mem_lower.2 (le_refl t))] at h1
      have h2 : ∑ a ∈ (AooIndex.lower t).erase t, f a =
          ∑ a ∈ (AooIndex.lower t).erase t, g a := by
        refine Finset.sum_congr rfl fun a ha ↦ ih a ?_
        have hat : a ≤ t := AooIndex.mem_lower.1 (Finset.mem_of_mem_erase ha)
        have hne : a ≠ t := Finset.ne_of_mem_erase ha
        have hsub : AooIndex.lower a ⊆ (AooIndex.lower t).erase t := by
          intro b hb
          have hba : b ≤ a := AooIndex.mem_lower.1 hb
          refine Finset.mem_erase.2 ⟨?_, AooIndex.mem_lower.2 (hba.trans hat)⟩
          rintro rfl
          exact hne (le_antisymm hat hba)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (AooIndex.mem_lower.2 (le_refl t))] at hcard
        have hpos := Finset.card_pos.2 ⟨t, AooIndex.mem_lower.2 (le_refl t)⟩
        omega
      rw [h2] at h1
      exact add_right_cancel h1
  funext t
  exact key _ t le_rfl

/-- The union convolution `(f * g) c = Σ_{a ⊔ b = c} f a * g b`. -/
def aooConv (f g : AooFun ι) : AooFun ι := fun c ↦ ∑ p ∈ aooFiber c, f p.1 * g p.2

/-- The evaluation transform turns the union convolution into the pointwise product. -/
theorem aooEv_conv (f g : AooFun ι) (t : ι) :
    aooEv (aooConv f g) t = aooEv f t * aooEv g t := by
  unfold aooEv aooConv
  rw [aooFiber_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [mem_filter, mem_product, mem_biUnion, AooIndex.mem_lower]
  constructor
  · rintro ⟨⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩, _⟩
    exact ⟨h1.trans ha, h2.trans hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨t, le_rfl, h1⟩, ⟨t, le_rfl, h2⟩⟩, sup_le h1 h2⟩

omit [AooIndex ι] in
/-- The unit of the union convolution: the monomial `n_⊥` of the bottom element. -/
instance aooFun_one : One (AooFun ι) := ⟨fun a ↦ if a = ⊥ then 1 else 0⟩

/-- The product of coefficient families is the union convolution. -/
instance aooFun_mul : Mul (AooFun ι) := ⟨aooConv⟩

/-- The evaluation transform is multiplicative. -/
theorem aooEv_mul (f g : AooFun ι) : aooEv (f * g) = aooEv f * aooEv g :=
  funext (aooEv_conv f g)

/-- The evaluation transform of the unit `n_⊥` is the constant one. -/
theorem aooEv_one : aooEv (1 : AooFun ι) = 1 := by
  funext t
  show ∑ a ∈ AooIndex.lower t, (if a = ⊥ then (1 : ℂ) else 0) = 1
  rw [Finset.sum_ite_eq' (AooIndex.lower t) ⊥ (fun _ ↦ (1 : ℂ))]
  simp [AooIndex.mem_lower]

/-- Coefficient families with the union convolution form a commutative ring: the ring axioms
are transported along the injective evaluation transform. -/
instance aooFun_commRing : CommRing (AooFun ι) where
  __ := (inferInstance : AddCommGroup (AooFun ι))
  mul := (· * ·)
  one := 1
  mul_assoc f g h := aooEv_injective (by simp only [aooEv_mul, mul_assoc])
  one_mul f := aooEv_injective (by simp only [aooEv_mul, aooEv_one, one_mul])
  mul_one f := aooEv_injective (by simp only [aooEv_mul, aooEv_one, mul_one])
  left_distrib f g h := aooEv_injective (by simp only [aooEv_mul, aooEv_add, mul_add])
  right_distrib f g h := aooEv_injective (by simp only [aooEv_mul, aooEv_add, add_mul])
  zero_mul f := aooEv_injective (by simp only [aooEv_mul, aooEv_zero, zero_mul])
  mul_zero f := aooEv_injective (by simp only [aooEv_mul, aooEv_zero, mul_zero])
  mul_comm f g := aooEv_injective (by simp only [aooEv_mul, mul_comm])

/-- Coefficient families with the union convolution form a complex algebra. -/
instance aooFun_algebra : Algebra ℂ (AooFun ι) :=
  Algebra.ofModule
    (fun r f g ↦ aooEv_injective (by simp only [aooEv_mul, aooEv_smul, smul_mul_assoc]))
    (fun r f g ↦ aooEv_injective (by simp only [aooEv_mul, aooEv_smul, mul_smul_comm]))

/-- Coefficients of a product in `AooFun`. -/
theorem aooFun_mul_apply (f g : AooFun ι) (c : ι) :
    (f * g) c = ∑ p ∈ aooFiber c, f p.1 * g p.2 := rfl

omit [AooIndex ι] in
/-- Coefficients of the unit of `AooFun`. -/
theorem aooFun_one_apply (a : ι) : (1 : AooFun ι) a = if a = ⊥ then 1 else 0 := rfl

/-- Partial sums of the weighted norm of a union convolution are bounded by the product of the
weighted norms: `Σ_{c ∈ s} ω(c) |(f * g) c| ≤ (Σ_a ω(a) |f a|) (Σ_b ω(b) |g b|)`. -/
theorem aooConv_sum_le {f g : AooFun ι} (hf : Summable fun a ↦ AooIndex.wt a * ‖f a‖)
    (hg : Summable fun a ↦ AooIndex.wt a * ‖g a‖) (s : Finset ι) :
    ∑ c ∈ s, AooIndex.wt c * ‖(f * g) c‖ ≤
      (∑' a, AooIndex.wt a * ‖f a‖) * ∑' a, AooIndex.wt a * ‖g a‖ := by
  have hF : ∀ a : ι, 0 ≤ AooIndex.wt a * ‖f a‖ := fun a ↦
    mul_nonneg (aooWt_nonneg a) (norm_nonneg _)
  have hG : ∀ a : ι, 0 ≤ AooIndex.wt a * ‖g a‖ := fun a ↦
    mul_nonneg (aooWt_nonneg a) (norm_nonneg _)
  calc ∑ c ∈ s, AooIndex.wt c * ‖(f * g) c‖
      ≤ ∑ c ∈ s, ∑ p ∈ aooFiber c,
          (AooIndex.wt p.1 * ‖f p.1‖) * (AooIndex.wt p.2 * ‖g p.2‖) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        calc AooIndex.wt c * ‖(f * g) c‖
            ≤ AooIndex.wt c * ∑ p ∈ aooFiber c, ‖f p.1‖ * ‖g p.2‖ := by
              refine mul_le_mul_of_nonneg_left ?_ (aooWt_nonneg c)
              rw [aooFun_mul_apply]
              exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ norm_mul _ _)
          _ = ∑ p ∈ aooFiber c, AooIndex.wt c * (‖f p.1‖ * ‖g p.2‖) := Finset.mul_sum _ _ _
          _ ≤ _ := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hc : p.1 ⊔ p.2 = c := mem_aooFiber.1 hp
              have hw := AooIndex.wt_sup_le p.1 p.2
              rw [hc] at hw
              calc AooIndex.wt c * (‖f p.1‖ * ‖g p.2‖)
                  ≤ (AooIndex.wt p.1 * AooIndex.wt p.2) * (‖f p.1‖ * ‖g p.2‖) :=
                    mul_le_mul_of_nonneg_right hw (by positivity)
                _ = _ := by ring
    _ = ∑ p ∈ ((s.biUnion AooIndex.lower) ×ˢ (s.biUnion AooIndex.lower)).filter
          (fun p ↦ p.1 ⊔ p.2 ∈ s),
          (AooIndex.wt p.1 * ‖f p.1‖) * (AooIndex.wt p.2 * ‖g p.2‖) := aooFiber_sum s _
    _ ≤ ∑ p ∈ (s.biUnion AooIndex.lower) ×ˢ (s.biUnion AooIndex.lower),
          (AooIndex.wt p.1 * ‖f p.1‖) * (AooIndex.wt p.2 * ‖g p.2‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun p _ _ ↦ mul_nonneg (hF p.1) (hG p.2)
    _ = (∑ a ∈ s.biUnion AooIndex.lower, AooIndex.wt a * ‖f a‖) *
          ∑ b ∈ s.biUnion AooIndex.lower, AooIndex.wt b * ‖g b‖ := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
    _ ≤ _ := mul_le_mul (hf.sum_le_tsum _ fun a _ ↦ hF a) (hg.sum_le_tsum _ fun a _ ↦ hG a)
        (Finset.sum_nonneg fun a _ ↦ hG a) (tsum_nonneg hF)

variable (ι) in
/-- The subalgebra of the weighted summable coefficient families,
`Σ_a ω(a) |f a| < ∞`. -/
def aooWl1Sub : Subalgebra ℂ (AooFun ι) where
  carrier := {f | Summable fun a ↦ AooIndex.wt a * ‖f a‖}
  mul_mem' := by
    intro f g hf hg
    exact summable_of_sum_le (fun c ↦ mul_nonneg (aooWt_nonneg c) (norm_nonneg _))
      (fun s ↦ aooConv_sum_le hf hg s)
  add_mem' := by
    intro f g hf hg
    refine Summable.of_nonneg_of_le (fun a ↦ mul_nonneg (aooWt_nonneg a) (norm_nonneg _))
      (fun a ↦ ?_) (hf.add hg)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (aooWt_nonneg a)
  algebraMap_mem' := by
    intro r
    refine summable_of_ne_finset_zero (s := {⊥}) fun a ha ↦ ?_
    have ha' : a ≠ ⊥ := by simpa using ha
    rw [Algebra.algebraMap_eq_smul_one]
    show AooIndex.wt a * ‖r * (if a = ⊥ then (1 : ℂ) else 0)‖ = 0
    simp [ha']

variable (ι) in
/-- The weighted `ℓ¹` union algebra over the index `ι`: coefficient families `f : ι → ℂ` with
`‖f‖ = Σ_a ω(a) |f a| < ∞` and the union convolution as product. The coefficient of `f` at `a`
is `f.1 a`. -/
abbrev AooWl1 : Type _ := ↥(aooWl1Sub ι)

/-- The defining summability of an element of the weighted `ℓ¹` algebra. -/
theorem aooWl1_summable (f : AooWl1 ι) : Summable fun a ↦ AooIndex.wt a * ‖f.1 a‖ := f.2

/-- Coefficients of a sum. -/
@[simp]
theorem aooWl1_add_apply (f g : AooWl1 ι) (a : ι) : (f + g).1 a = f.1 a + g.1 a := rfl

/-- Coefficients of a difference. -/
@[simp]
theorem aooWl1_sub_apply (f g : AooWl1 ι) (a : ι) : (f - g).1 a = f.1 a - g.1 a := rfl

/-- Coefficients of the negative. -/
@[simp]
theorem aooWl1_neg_apply (f : AooWl1 ι) (a : ι) : (-f).1 a = -f.1 a := rfl

/-- Coefficients of zero. -/
@[simp]
theorem aooWl1_zero_apply (a : ι) : (0 : AooWl1 ι).1 a = 0 := rfl

/-- Coefficients of a scalar multiple. -/
@[simp]
theorem aooWl1_smul_apply (r : ℂ) (f : AooWl1 ι) (a : ι) : (r • f).1 a = r * f.1 a := rfl

/-- Coefficients of the unit. -/
theorem aooWl1_one_apply (a : ι) : (1 : AooWl1 ι).1 a = if a = ⊥ then 1 else 0 := rfl

/-- The product of the weighted `ℓ¹` algebra is the finite union convolution. -/
theorem aooWl1_mul_apply (f g : AooWl1 ι) (c : ι) :
    (f * g).1 c = ∑ p ∈ aooFiber c, f.1 p.1 * g.1 p.2 := rfl

/-- The weighted embedding `f ↦ (ω(a) f a)_a` of the weighted `ℓ¹` algebra into `ℓ¹`. -/
def aooToLp : AooWl1 ι →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 1 where
  toFun f := ⟨fun a ↦ (AooIndex.wt a : ℂ) * f.1 a, by
    refine memℓp_gen ?_
    have h := aooWl1_summable f
    simpa [Complex.norm_real, abs_of_nonneg (aooWt_nonneg _)] using h⟩
  map_add' f g := by
    ext a
    rw [lp.coeFn_add, Pi.add_apply]
    exact mul_add _ _ _
  map_smul' r f := by
    ext a
    simp only [aooWl1_smul_apply, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Coordinates of the weighted embedding. -/
theorem aooToLp_apply (f : AooWl1 ι) (a : ι) :
    (aooToLp f : ι → ℂ) a = (AooIndex.wt a : ℂ) * f.1 a := rfl

/-- The weighted embedding is injective. -/
theorem aooToLp_injective : Function.Injective (aooToLp : AooWl1 ι → lp (fun _ : ι ↦ ℂ) 1) := by
  intro f g h
  refine Subtype.ext (funext fun a ↦ ?_)
  have h1 : (aooToLp f : ι → ℂ) a = (aooToLp g : ι → ℂ) a := by rw [h]
  rw [aooToLp_apply, aooToLp_apply] at h1
  exact mul_left_cancel₀ (by exact_mod_cast (aooWt_pos a).ne') h1

/-- The `ℓ¹` norm of the weighted embedding is the weighted norm. -/
theorem aooToLp_norm (f : AooWl1 ι) : ‖aooToLp f‖ = ∑' a, AooIndex.wt a * ‖f.1 a‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num) (aooToLp f)]
  simp [aooToLp_apply, Complex.norm_real, abs_of_nonneg (aooWt_nonneg _)]

/-- The weighted norm is submultiplicative for the union convolution. -/
theorem aooToLp_norm_mul_le (f g : AooWl1 ι) :
    ‖aooToLp (f * g)‖ ≤ ‖aooToLp f‖ * ‖aooToLp g‖ := by
  rw [aooToLp_norm, aooToLp_norm, aooToLp_norm]
  exact (aooWl1_summable (f * g)).tsum_le_of_sum_le fun s ↦ aooConv_sum_le f.2 g.2 s

/-- The weighted `ℓ¹` union algebra is a normed commutative ring for the weighted norm
`‖f‖ = Σ_a ω(a) |f a|` (induced from `ℓ¹` by the weighted embedding). -/
instance aooWl1_normedCommRing : NormedCommRing (AooWl1 ι) :=
  { NormedAddCommGroup.induced (AooWl1 ι) (lp (fun _ : ι ↦ ℂ) 1) aooToLp aooToLp_injective,
    (inferInstance : CommRing (AooWl1 ι)) with
    norm_mul_le := aooToLp_norm_mul_le }

/-- **Norm formula** of the weighted `ℓ¹` algebra: `‖f‖ = Σ_a ω(a) |f a|`. -/
theorem aooWl1_norm_eq (f : AooWl1 ι) : ‖f‖ = ∑' a, AooIndex.wt a * ‖f.1 a‖ :=
  aooToLp_norm f

/-- The weighted `ℓ¹` union algebra is a normed complex algebra. -/
instance aooWl1_normedAlgebra : NormedAlgebra ℂ (AooWl1 ι) :=
  { (inferInstance : Algebra ℂ (AooWl1 ι)) with
    norm_smul_le := fun r f ↦ by
      show ‖aooToLp (r • f)‖ ≤ ‖r‖ * ‖aooToLp f‖
      rw [map_smul, norm_smul] }

/-- The unit of the weighted `ℓ¹` union algebra has norm one. -/
instance aooWl1_normOneClass : NormOneClass (AooWl1 ι) where
  norm_one := by
    rw [aooWl1_norm_eq, tsum_eq_single ⊥]
    · simp [aooWl1_one_apply, AooIndex.wt_bot]
    · intro a ha
      simp [aooWl1_one_apply, ha]

/-- The weighted `ℓ¹` union algebra is complete: the weighted embedding is an isometry onto
`ℓ¹`. -/
instance aooWl1_completeSpace : CompleteSpace (AooWl1 ι) := by
  have hiso : Isometry (aooToLp : AooWl1 ι → lp (fun _ : ι ↦ ℂ) 1) :=
    AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
  have hsurj : Function.Surjective (aooToLp : AooWl1 ι → lp (fun _ : ι ↦ ℂ) 1) := by
    intro g
    have hg : Summable fun a ↦ ‖(g : ι → ℂ) a‖ := by
      have h := (lp.memℓp g).summable (by norm_num)
      simpa using h
    refine ⟨⟨fun a ↦ (g : ι → ℂ) a / (AooIndex.wt a : ℂ), ?_⟩, ?_⟩
    · show Summable fun a ↦ AooIndex.wt a * ‖(g : ι → ℂ) a / (AooIndex.wt a : ℂ)‖
      refine hg.congr fun a ↦ ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (aooWt_nonneg a),
        mul_div_cancel₀ _ (aooWt_pos a).ne']
    · ext a
      rw [aooToLp_apply]
      exact mul_div_cancel₀ _ (by exact_mod_cast (aooWt_pos a).ne')
  exact (hiso.isUniformInducing.completeSpace_congr hsurj).2 inferInstance

/-- Each weighted coefficient is bounded by the norm: `ω(a) |f a| ≤ ‖f‖`. -/
theorem aooWl1_wt_mul_norm_apply_le (f : AooWl1 ι) (a : ι) :
    AooIndex.wt a * ‖f.1 a‖ ≤ ‖f‖ := by
  rw [aooWl1_norm_eq]
  exact (aooWl1_summable f).le_tsum a fun b _ ↦ mul_nonneg (aooWt_nonneg b) (norm_nonneg _)

/-- Each coefficient is bounded by the norm: `|f a| ≤ ‖f‖`. -/
theorem aooWl1_norm_apply_le (f : AooWl1 ι) (a : ι) : ‖f.1 a‖ ≤ ‖f‖ :=
  (le_mul_of_one_le_left (norm_nonneg _) (AooIndex.one_le_wt a)).trans
    (aooWl1_wt_mul_norm_apply_le f a)

/-- The monomial `n_a`: the coefficient family that is `1` at `a` and `0` elsewhere. -/
def aooWl1Single (a : ι) : AooWl1 ι :=
  ⟨fun b ↦ if b = a then 1 else 0, by
    refine summable_of_ne_finset_zero (s := {a}) fun b hb ↦ ?_
    have hb' : b ≠ a := by simpa using hb
    simp [hb']⟩

/-- Coefficients of a monomial. -/
theorem aooWl1Single_apply (a b : ι) : (aooWl1Single a).1 b = if b = a then 1 else 0 := rfl

/-- The norm of the monomial `n_a` is its weight. -/
theorem norm_aooWl1Single (a : ι) : ‖aooWl1Single a‖ = AooIndex.wt a := by
  rw [aooWl1_norm_eq, tsum_eq_single a]
  · simp [aooWl1Single_apply]
  · intro b hb
    simp [aooWl1Single_apply, hb]

/-- The evaluation transform of the monomial `n_a` is the indicator of `{t | a ≤ t}`. -/
theorem aooEv_aooWl1Single (a t : ι) :
    aooEv (aooWl1Single a).1 t = if a ∈ AooIndex.lower t then 1 else 0 := by
  show ∑ b ∈ AooIndex.lower t, (if b = a then (1 : ℂ) else 0) = _
  rw [Finset.sum_ite_eq' (AooIndex.lower t) a (fun _ ↦ (1 : ℂ))]

/-- Monomials multiply by the join: `n_a n_b = n_{a ⊔ b}`. -/
theorem aooWl1Single_mul (a b : ι) :
    aooWl1Single a * aooWl1Single b = aooWl1Single (a ⊔ b) := by
  refine Subtype.ext (aooEv_injective (funext fun t ↦ ?_))
  show aooEv ((aooWl1Single a).1 * (aooWl1Single b).1) t = _
  rw [aooEv_mul, Pi.mul_apply, aooEv_aooWl1Single, aooEv_aooWl1Single, aooEv_aooWl1Single]
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t <;> simp [ha, hb, AooIndex.mem_lower]

/-- The unit is the monomial of the bottom element. -/
theorem aooWl1Single_bot : aooWl1Single (⊥ : ι) = 1 := rfl

end Generic

section Mixed

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The weight of the incoming index is `1 + 2|B|`. -/
theorem aooWt_finset (B : Finset α) : AooIndex.wt B = 1 + 2 * (B.card : ℝ) := rfl

/-- The weight of the mixed index is `1 + 2|B|` for the incoming component `B`. -/
theorem aooWt_prod (p : Finset α × Finset β) : AooIndex.wt p = 1 + 2 * (p.2.card : ℝ) := rfl

/-- The outgoing coefficient `F_C` of a mixed series: the incoming series `B ↦ F (C, B)`. -/
def aooWl1Slice (F : AooWl1 (Finset α × Finset β)) (C : Finset α) : AooWl1 (Finset β) :=
  ⟨fun B ↦ F.1 (C, B), by
    have h := (aooWl1_summable F).comp_injective (Prod.mk_right_injective C)
    show Summable fun B : Finset β ↦ AooIndex.wt B * ‖F.1 (C, B)‖
    refine h.congr fun B ↦ ?_
    rw [aooWt_finset, Function.comp_apply, aooWt_prod]⟩

/-- Coefficients of an outgoing coefficient. -/
@[simp]
theorem aooWl1Slice_apply (F : AooWl1 (Finset α × Finset β)) (C : Finset α) (B : Finset β) :
    (aooWl1Slice F C).1 B = F.1 (C, B) := rfl

/-- Outgoing coefficients are additive. -/
theorem aooWl1Slice_sub (F G : AooWl1 (Finset α × Finset β)) (C : Finset α) :
    aooWl1Slice (F - G) C = aooWl1Slice F C - aooWl1Slice G C := rfl

/-- The norms of the outgoing coefficients of a mixed series are summable. -/
theorem summable_norm_aooWl1Slice (F : AooWl1 (Finset α × Finset β)) :
    Summable fun C ↦ ‖aooWl1Slice F C‖ := by
  have h := (aooWl1_summable F).prod
  refine h.congr fun C ↦ ?_
  rw [aooWl1_norm_eq]
  rfl

/-- The norm of a mixed series is the sum of the norms of its outgoing coefficients:
`‖F‖ = Σ_C ‖F_C‖`. -/
theorem tsum_norm_aooWl1Slice (F : AooWl1 (Finset α × Finset β)) :
    ∑' C, ‖aooWl1Slice F C‖ = ‖F‖ := by
  rw [aooWl1_norm_eq, (aooWl1_summable F).tsum_prod]
  refine tsum_congr fun C ↦ ?_
  rw [aooWl1_norm_eq]
  rfl

/-- Coefficient-level inclusion of incoming series as outgoing-constant mixed series. -/
def aooFunInr (f : AooFun (Finset β)) : AooFun (Finset α × Finset β) :=
  fun p ↦ if p.1 = ∅ then f p.2 else 0

/-- The evaluation transform of an outgoing-constant mixed series is that of the incoming
series, at the incoming component. -/
theorem aooEv_aooFunInr (f : AooFun (Finset β)) (t : Finset α × Finset β) :
    aooEv (aooFunInr (α := α) f) t = aooEv f t.2 := by
  show ∑ p ∈ t.1.powerset ×ˢ t.2.powerset, (if p.1 = ∅ then f p.2 else 0) =
    ∑ B ∈ t.2.powerset, f B
  rw [Finset.sum_product, Finset.sum_eq_single ∅]
  · simp
  · intro C _ hC
    simp [hC]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- Summability transfers along the inclusion `B ↦ (∅, B)`. -/
theorem aooFunInr_summable (f : AooWl1 (Finset β)) :
    Summable fun p : Finset α × Finset β ↦ AooIndex.wt p * ‖aooFunInr (α := α) f.1 p‖ := by
  have hinj : Function.Injective fun B : Finset β ↦ ((∅ : Finset α), B) :=
    Prod.mk_right_injective _
  refine (hinj.summable_iff ?_).1 (aooWl1_summable f)
  intro p hp
  have hp1 : p.1 ≠ ∅ := fun h ↦ hp ⟨p.2, Prod.ext h.symm rfl⟩
  simp [aooFunInr, hp1]

/-- **Inclusion of the incoming algebra into the mixed algebra** (outgoing-constant series), a
ring homomorphism. -/
def aooWl1Inr : AooWl1 (Finset β) →+* AooWl1 (Finset α × Finset β) where
  toFun f := ⟨aooFunInr f.1, aooFunInr_summable f⟩
  map_one' := by
    refine Subtype.ext (funext fun p ↦ ?_)
    show (if p.1 = ∅ then (if p.2 = ⊥ then (1 : ℂ) else 0) else 0) = if p = ⊥ then 1 else 0
    rcases p with ⟨C, B⟩
    by_cases hC : C = ∅ <;> by_cases hB : B = ∅ <;> simp [hC, hB, Prod.ext_iff]
  map_mul' f g := by
    refine Subtype.ext (aooEv_injective (funext fun t ↦ ?_))
    show aooEv (aooFunInr (f.1 * g.1)) t = aooEv (aooFunInr f.1 * aooFunInr g.1) t
    rw [aooEv_aooFunInr, aooEv_mul, aooEv_mul, Pi.mul_apply, Pi.mul_apply, aooEv_aooFunInr,
      aooEv_aooFunInr]
  map_zero' := by
    refine Subtype.ext (funext fun p ↦ ?_)
    show (if p.1 = ∅ then (0 : ℂ) else 0) = 0
    simp
  map_add' f g := by
    refine Subtype.ext (funext fun p ↦ ?_)
    show (if p.1 = ∅ then f.1 p.2 + g.1 p.2 else 0) =
      (if p.1 = ∅ then f.1 p.2 else 0) + (if p.1 = ∅ then g.1 p.2 else 0)
    split <;> simp

/-- Coefficients of an outgoing-constant mixed series. -/
theorem aooWl1Inr_apply (f : AooWl1 (Finset β)) (p : Finset α × Finset β) :
    (aooWl1Inr (α := α) f).1 p = if p.1 = ∅ then f.1 p.2 else 0 := rfl

/-- The inclusion of the incoming algebra into the mixed algebra is isometric. -/
theorem norm_aooWl1Inr (f : AooWl1 (Finset β)) : ‖aooWl1Inr (α := α) f‖ = ‖f‖ := by
  have hinj : Function.Injective fun B : Finset β ↦ ((∅ : Finset α), B) :=
    Prod.mk_right_injective _
  rw [aooWl1_norm_eq, aooWl1_norm_eq, ← hinj.tsum_eq]
  · refine tsum_congr fun B ↦ ?_
    simp [aooWl1Inr_apply, aooWt_prod, aooWt_finset]
  · intro p hp
    by_contra hne
    have hp1 : p.1 ≠ ∅ := fun h ↦ hne ⟨p.2, Prod.ext h.symm rfl⟩
    exact hp (by simp [aooWl1Inr_apply, hp1])

end Mixed

end

end Ising3D
