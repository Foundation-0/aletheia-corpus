module

public import AbcConjecture.Foundations.Spectral.Tensor.DirectSum
public import AbcConjecture.Foundations.Spectral.Tensor.Teleportation
import AbcConjecture.Foundations.Spectral.Tensor.SubringRestriction

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem IsIntegerRestriction.res {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsIntegerRestriction S T) : Res S T :=
  let ⟨_, hA⟩ := h; ⟨_, hA⟩

protected theorem IsIntegerRestriction.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : IsIntegerRestriction S T)
    (h' : IsIntegerRestriction T U) : IsIntegerRestriction S U :=
  intRestriction_iff_resIn_bot.2 ((intRestriction_iff_resIn_bot.1 h).trans (intRestriction_iff_resIn_bot.1 h'))

protected theorem IsIntegerRestriction.sub {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℤ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * T fun v => g v (x v)) : IsIntegerRestriction S T :=
  intRestriction_iff_resIn_bot.2 (ResIn.sub _ (fun _ _ => intCast_mem _ _) g h)

theorem IsIntegerRestriction.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : IsIntegerRestriction S T :=
  intRestriction_iff_resIn_bot.2 (ResIn.sub' g h)

theorem IsIntegerRestriction.extend {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : IsIntegerRestriction S T :=
  intRestriction_iff_resIn_bot.2 (ResIn.extend e he h h0)

protected theorem IsIntegerRestriction.refl (S : (∀ v, X v) → ℚ) : IsIntegerRestriction S S := IsIntegerRestriction.sub' (fun _ x => x) fun _ => rfl

protected theorem IsIntegerRestriction.kr {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : IsIntegerRestriction S T) (h' : IsIntegerRestriction S' T') :
    IsIntegerRestriction (kr S S') (kr T T') :=
  intRestriction_iff_resIn_bot.2 ((intRestriction_iff_resIn_bot.1 h).kr (intRestriction_iff_resIn_bot.1 h'))

protected theorem IsIntegerRestriction.intRestriction_kroneckerPi {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, IsIntegerRestriction (S i) (T i)) :
    IsIntegerRestriction (tensorProdFamily S) (tensorProdFamily T) :=
  intRestriction_iff_resIn_bot.2 (ResIn.subringRestriction_kroneckerPi fun i => intRestriction_iff_resIn_bot.1 (h i))

protected theorem IsIntegerRestriction.pw {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsIntegerRestriction S T) (n : ℕ) : IsIntegerRestriction (pw n S) (pw n T) :=
  IsIntegerRestriction.intRestriction_kroneckerPi (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem IsIntegerRestriction.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsIntegerRestriction S T)
    (f : V → V') : IsIntegerRestriction (push f S) (push f T) :=
  intRestriction_iff_resIn_bot.2 ((intRestriction_iff_resIn_bot.1 h).push f)

theorem IsIntegerRestriction.integral {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsIntegerRestriction S T) (hT : Integral T) :
    Integral S :=
  integral_iff_mem_bot.2 ((intRestriction_iff_resIn_bot.1 h).mem (integral_iff_mem_bot.1 hT))

protected theorem IsIntegerRestriction.sum [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, IsIntegerRestriction (S i) T) :
    IsIntegerRestriction (∑ i, S i) (AbcFoundations.kr (unitOn (A := ι) univ) T) :=
  intRestriction_iff_resIn_bot.2 (ResIn.sum fun i => intRestriction_iff_resIn_bot.1 (h i))

theorem IsIntegerRestriction.intRestriction_localSum {A : Type} [Fintype A] (u : V) (a : X u → A → ℤ) (G : A → (∀ v, X v) → ℚ) :
    IsIntegerRestriction (fun z => ∑ t, (a (z u) t : ℚ) * G t z) (attachIndex u G) :=
  intRestriction_iff_resIn_bot.2 (ResIn.subringRestriction_localSum u (fun x t => (a x t : ℚ)) (fun _ _ => intCast_mem _ _) G)

private theorem exists_common_den {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, (q : ℚ) * f i ∈ (⊥ : Subring ℚ) := by
  refine ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  exact mul_mem (intCast_mem _ _) (natCast_mem _ _)

protected theorem Res.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : Res S T)
    (h' : Res T U) : Res S U :=
  res_iff_resIn.2 ((res_iff_resIn.1 h).trans (res_iff_resIn.1 h'))

protected theorem Res.sub {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : Res S T :=
  res_iff_resIn.2 (ResIn.sub a (fun _ _ => Subring.mem_top _) g h)

theorem Res.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : Res S T := (IsIntegerRestriction.sub' g h).res

protected theorem Res.refl (S : (∀ v, X v) → ℚ) : Res S S := (IsIntegerRestriction.refl S).res

protected theorem Res.kr {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : Res S T) (h' : Res S' T') : Res (kr S S') (kr T T') :=
  res_iff_resIn.2 ((res_iff_resIn.1 h).kr (res_iff_resIn.1 h'))

protected theorem Res.restriction_kroneckerPi {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, Res (S i) (T i)) :
    Res (tensorProdFamily S) (tensorProdFamily T) :=
  res_iff_resIn.2 (ResIn.subringRestriction_kroneckerPi fun i => res_iff_resIn.1 (h i))

protected theorem Res.pw {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : Res S T) (n : ℕ) : Res (pw n S) (pw n T) :=
  Res.restriction_kroneckerPi (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem Res.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : Res S T)
    (f : V → V') : Res (push f S) (push f T) :=
  res_iff_resIn.2 ((res_iff_resIn.1 h).push f)

protected theorem Res.sum [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, Res (S i) T) :
    Res (∑ i, S i) (AbcFoundations.kr (unitOn (A := ι) univ) T) :=
  res_iff_resIn.2 (ResIn.sum fun i => res_iff_resIn.1 (h i))

theorem Res.restriction_localSum {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (G : A → (∀ v, X v) → ℚ) :
    Res (fun z => ∑ t, a (z u) t * G t z) (attachIndex u G) :=
  res_iff_resIn.2 (ResIn.subringRestriction_localSum u a (fun _ _ => Subring.mem_top _) G)

protected theorem Res.smul [Nonempty V] (c : ℚ) (T : (∀ v, X v) → ℚ) : Res (c • T) T := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact Res.sub (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by simp

theorem Res.ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : Res S T) (hS : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA⟩ := h
  exact hS ((funext hA).trans (tableImage_zero A))

theorem Res.rankOne [Nonempty V] (a : ∀ v, X v → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    Res (fun x : ∀ v, X v => ∏ v, a v (x v)) T := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hT
  have h : Res (fun x : ∀ v, X v => ∏ v, a v (x v)) ((T y₀)⁻¹ • T) :=
    Res.sub a (fun v _ => y₀ v) fun x => by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀, mul_one]
  exact h.trans (Res.smul _ T)

protected theorem Res.unit [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (T : (∀ v, X v) → ℚ) (e : A → ∀ v, X v)
    (h : ∀ x, T x ≠ 0 → x ∈ Set.range e) : Res T (unitOn (A := A) (univ : Finset V)) := by
  classical
  let one : (V → Unit) → ℚ := fun _ => 1
  let c : A → ℚ := fun a => T (e a) / #{b | e b = e a}
  let S : A → (∀ v, X v) → ℚ := fun a => c a • fun x => ∏ v, if x v = e a v then 1 else 0
  have hS : ∀ a, Res (S a) one := fun a =>
    (Res.smul _ _).trans (Res.rankOne (fun v x => if x = e a v then 1 else 0) one_ne_zero)
  have hT : T = ∑ a, S a := funext fun x => by
    have hterm : ∀ a, S a x = if e a = x then T x / #{b | e b = x} else 0 := fun a => by
      by_cases ha : e a = x
      · simp [S, c, ha]
      · obtain ⟨v, hv⟩ := Function.ne_iff.1 ha
        simp only [S, Pi.smul_apply, smul_eq_mul, ha, ite_false]
        rw [prod_eq_zero (mem_univ v) (ite_eq_right hv.symm), mul_zero]
    rw [Finset.sum_apply, sum_congr rfl fun a _ => hterm a, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hx : T x = 0
    · simp [hx]
    obtain ⟨a, ha⟩ := h x hx
    have hcard : (#{b | e b = x} : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simpa using ha⟩)
    field_simp
  rw [hT]
  exact (Res.sum hS).trans (Res.sub' (fun _ z => z.1) fun z => mul_one _)

theorem Res.exists_intRestriction_of_restriction {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : Res S T) :
    ∃ q : ℕ, 0 < q ∧ IsIntegerRestriction ((q : ℚ) ^ Fintype.card V • S) T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨q, hq, hZ⟩ := exists_common_den fun i : Σ v, X v × Y v => A i.1 i.2.1 i.2.2
  refine ⟨q, hq, intRestriction_iff_resIn_bot.2 ⟨fun v x y => q * A v x y, fun v x y => hZ ⟨v, x, y⟩, funext fun x => ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, hA, tensorImage, prod_mul_distrib, prod_const, card_univ, mul_sum, mul_assoc]

private theorem unitOn_of_const {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ∀ u ∈ S, ∀ v ∈ S, z u = z v) : unitOn S z = 1 :=
  ite_eq_left h

private theorem unitOn_of_not_const {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ¬∀ u ∈ S, ∀ v ∈ S, z u = z v) : unitOn S z = 0 :=
  ite_eq_right h

theorem kronecker_ne_zero₂ {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : kr S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, y v), mul_ne_zero hx hy⟩

theorem kroneckerPi_ne_zero {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, T i ≠ 0) :
    tensorProdFamily T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem tensorPow_ne_zero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (n : ℕ) : pw n T ≠ 0 :=
  kroneckerPi_ne_zero (X := fun _ : Fin n => X) fun _ => hT

theorem push_ne_zero {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (f : V → V') : push f T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ => x, hx⟩

theorem unitOn_ne_zero {A : Type} [DecidableEq A] [Nonempty A] (S : Finset V) : unitOn (A := A) S ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => Classical.arbitrary A, by simp [unitOn]⟩

protected theorem Integral.kr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : Integral S) (hT : Integral T) :
    Integral (kr S T) :=
  integral_iff_mem_bot.2 fun _ => mul_mem (integral_iff_mem_bot.1 hS _) (integral_iff_mem_bot.1 hT _)

protected theorem Integral.integral_kroneckerPi {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ}
    (h : ∀ i, Integral (T i)) : Integral (tensorProdFamily T) :=
  integral_iff_mem_bot.2 fun _ => prod_mem fun i _ => integral_iff_mem_bot.1 (h i) _

protected theorem Integral.pw {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) : Integral (pw n T) :=
  Integral.integral_kroneckerPi (X := fun _ : Fin n => X) fun _ => hT

protected theorem Integral.push {T : (∀ v, X v) → ℚ} (hT : Integral T) (f : V → V') : Integral (push f T) :=
  fun _ => hT _

theorem integral_unitOn {A : Type} [DecidableEq A] (S : Finset V) : Integral (unitOn (A := A) S) := by
  refine integral_iff_mem_bot.2 fun z => ?_
  unfold unitOn
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem exists_integral_smul (T : (∀ v, X v) → ℚ) : ∃ q : ℕ, 0 < q ∧ Integral ((q : ℚ) • T) :=
  let ⟨q, hq, hZ⟩ := exists_common_den T
  ⟨q, hq, integral_iff_mem_bot.2 hZ⟩

def ZEquiv (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop := IsIntegerRestriction S T ∧ IsIntegerRestriction T S

theorem ZEquiv.of_equiv {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, X v ≃ Y v)
    (h : ∀ x, S x = T fun v => e v (x v)) : ZEquiv S T :=
  ⟨IsIntegerRestriction.sub' (fun v => e v) h, IsIntegerRestriction.sub' (fun v => (e v).symm) fun y => by simp only [h, Equiv.apply_symm_apply]⟩

theorem kronecker_comm (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : ZEquiv (kr S T) (kr T S) :=
  ZEquiv.of_equiv (fun _ => Equiv.prodComm _ _) fun _ => mul_comm _ _

theorem kronecker_tensor_assoc (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (U : (∀ v, Z v) → ℚ) :
    ZEquiv (kr (kr S T) U) (kr S (kr T U)) :=
  ZEquiv.of_equiv (fun _ => Equiv.prodAssoc _ _ _) fun _ => mul_assoc _ _ _

theorem tensorPow_add₂ (T : (∀ v, X v) → ℚ) (m n : ℕ) : ZEquiv (pw (m + n) T) (kr (pw m T) (pw n T)) :=
  ZEquiv.of_equiv (fun _ => (Fin.appendEquiv m n).symm) fun _ => Fin.prod_univ_add _

theorem tensorPow_mul (T : (∀ v, X v) → ℚ) (m n : ℕ) : ZEquiv (pw (m * n) T) (pw m (pw n T)) := by
  refine ZEquiv.of_equiv
    (fun _ => (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)) fun z => ?_
  rw [pw, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl

theorem tensorPow_one (T : (∀ v, X v) → ℚ) : ZEquiv (pw 1 T) T :=
  ZEquiv.of_equiv (fun _ => Equiv.funUnique _ _) fun _ => Fin.prod_univ_one _

theorem tensorPow_kronecker (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n : ℕ) :
    ZEquiv (pw n (kr S T)) (kr (pw n S) (pw n T)) :=
  ZEquiv.of_equiv (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => prod_mul_distrib

theorem unitOn_mono {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
    (h : Fintype.card A ≤ Fintype.card B) : IsIntegerRestriction (unitOn (A := A) S) (unitOn (A := B) S) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine IsIntegerRestriction.sub' (fun _ => e) fun z => ?_
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [unitOn_of_const hz, unitOn_of_const fun u hu v hv => congrArg e (hz u hu v hv)]
  · rw [unitOn_of_not_const hz, unitOn_of_not_const fun h => hz fun u hu v hv => e.injective (h u hu v hv)]

theorem kronecker_unitOn_zEquiv {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (S : Finset V) :
    ZEquiv (kr (unitOn (A := A) S) (unitOn (A := B) S)) (unitOn (A := A × B) S) :=
  ZEquiv.of_equiv (fun _ => Equiv.refl _) fun z => by
    simp only [kr, unitOn, Equiv.refl_apply, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one]

theorem tensorPow_unitOn_intEquiv {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (n : ℕ) :
    ZEquiv (pw n (unitOn (A := A) S)) (unitOn (A := Fin n → A) S) := by
  refine ZEquiv.of_equiv (fun _ => Equiv.refl _) fun z => ?_
  change ∏ i, unitOn S (fun v => z v i) = unitOn S z
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [unitOn_of_const hz]
    exact prod_eq_one fun i _ => unitOn_of_const fun u hu v hv => congrFun (hz u hu v hv) i
  · rw [unitOn_of_not_const hz]
    by_contra hne
    refine hz fun u hu v hv => funext fun i => ?_
    by_contra hi
    exact hne (prod_eq_zero (mem_univ i) (unitOn_of_not_const fun h => hi (h u hu v hv)))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]

theorem IsIntegerRestriction.intRestriction_directSum [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) : IsIntegerRestriction (T i) (tensorDirectSum T) :=
  IsIntegerRestriction.sub' (fun _ x => ⟨i, x⟩) fun x => (directSum_apply_mk T i x).symm

theorem IsIntegerRestriction.sum_zRes_tensorDirectSum {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, IsIntegerRestriction (S i) (T i)) :
    IsIntegerRestriction (∑ i, S i) (AbcFoundations.tensorDirectSum T) :=
  intRestriction_iff_resIn_bot.2 (ResIn.sum_resIn_tensorDirectSum fun i => intRestriction_iff_resIn_bot.1 (h i))

theorem Res.sum_res_tensorDirectSum {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, Res (S i) (T i)) :
    Res (∑ i, S i) (AbcFoundations.tensorDirectSum T) :=
  res_iff_resIn.2 (ResIn.sum_resIn_tensorDirectSum fun i => res_iff_resIn.1 (h i))

protected theorem Integral.integral_directSum {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, Integral (T i)) : Integral (tensorDirectSum T) := by
  refine integral_iff_mem_bot.2 fun z => sum_mem fun i _ => ?_
  split_ifs
  exacts [integral_iff_mem_bot.1 (h i) _, zero_mem _]

theorem directSum_eq_sum_intRestriction (T : ∀ i, (∀ v, W i v) → ℚ) :
    ∃ S : ι → (∀ v, Σ i, W i v) → ℚ, tensorDirectSum T = ∑ i, S i ∧ ∀ i, IsIntegerRestriction (S i) (T i) :=
  ⟨directSumTerm T, directSum_eq_sum_directSumTerm T, fun i => IsIntegerRestriction.extend (fun v => Sigma.mk (β := fun i => W i v) i)
    (fun _ => sigma_mk_injective) (directSumTerm_mk T i) fun _ => directSumTerm_mem_range⟩
end

def wireSystem {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type) [∀ e, DecidableEq (A e)]
    (z : V → ∀ e, A e) : ℚ :=
  if ∀ e, z (en e false) e = z (en e true) e then 1 else 0

theorem IsIntegerRestriction.zres_att_kr_unitOn {A : Type} [Fintype A] [DecidableEq A] (u q : V) (G : A → (∀ v, X v) → ℚ) :
    IsIntegerRestriction (attachIndex q G) (AbcFoundations.kr (attachIndex u G) (unitOn (A := A) {u, q})) := by
  classical
  by_cases h : u = q
  · subst h
    exact IsIntegerRestriction.sub' (fun _ x => (x, x.2)) fun z => by simp [kr, unitOn]
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun z => hA.elim (z q).2⟩
  obtain ⟨B, -, hB⟩ := transfer_relation (X := X) u q h a₀
  exact intRestriction_iff_resIn_bot.2 ⟨_, fun _ _ _ => ite_mem_subring (one_mem _) (zero_mem _), hB G⟩

theorem IsIntegerRestriction.push_update [Fintype V'] [DecidableEq V'] (T : (∀ v, X v) → ℚ) (f : V → V') (v : V) (q : V')
    (B : Finset (X v)) (hB : ∀ x, T x ≠ 0 → x v ∈ B) :
    IsIntegerRestriction (AbcFoundations.push (Function.update f v q) T)
      (AbcFoundations.kr (AbcFoundations.push f T) (unitOn (A := Fin B.card) {f v, q})) := by
  classical
  let e : Fin B.card → X v := fun t => B.equivFin.symm t
  let G : Fin B.card → (V' → ∀ w, X w) → ℚ := fun t z => T (Function.update (fun w => z (f w) w) v (e t))
  have hread : IsIntegerRestriction (AbcFoundations.push (Function.update f v q) T) (attachIndex q G) := by
    have hsum : AbcFoundations.push (Function.update f v q) T =
        fun z => ∑ t, ((if e t = z q v then 1 else 0 : ℤ) : ℚ) * G t z := funext fun z => by
      have hz : AbcFoundations.push (Function.update f v q) T z = T (Function.update (fun w => z (f w) w) v (z q v)) := by
        refine congrArg T (funext fun w => ?_)
        by_cases hw : w = v
        · subst hw
          simp
        · simp [hw]
      rw [hz]
      by_cases hm : z q v ∈ B
      · rw [Fintype.sum_eq_single (B.equivFin ⟨_, hm⟩)]
        · simp [G, e]
        · intro t ht
          have : e t ≠ z q v := fun h => ht (B.equivFin.symm_apply_eq.1 (Subtype.ext h))
          simp [this]
      · have hne : ∀ t, e t ≠ z q v := fun t h => hm (h ▸ (B.equivFin.symm t).2)
        simp only [hne, ite_false, Int.cast_zero, zero_mul, sum_const_zero]
        by_contra hT
        exact hm (by simpa using hB _ hT)
    rw [hsum]
    exact IsIntegerRestriction.intRestriction_localSum (X := fun _ : V' => ∀ w, X w) q (fun x t => if e t = x v then 1 else 0) G
  have hwrite : IsIntegerRestriction (attachIndex (f v) G) (AbcFoundations.push f T) := by
    refine IsIntegerRestriction.sub' (fun _ z => Function.update z.1 v (e z.2)) fun z => congrArg T (funext fun w => ?_)
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  exact hread.trans ((IsIntegerRestriction.zres_att_kr_unitOn (f v) q G).trans (hwrite.kr (IsIntegerRestriction.refl _)))

section
variable {P : Type}

theorem Placed.natsLe_nats (x : Placed P) : x.NatsLe x.nats :=
  ⟨fun _ => univ, fun _ _ _ => mem_univ _, le_rfl⟩

theorem Placed.NatsLe.nonneg {x : Placed P} {N : ℝ} (h : x.NatsLe N) : 0 ≤ N :=
  let ⟨_, _, hA⟩ := h
  (sum_nonneg fun _ _ => Real.log_natCast_nonneg _).trans hA

theorem Placed.NatsLe.mono {x : Placed P} {N N' : ℝ} (h : x.NatsLe N) (hN : N ≤ N') : x.NatsLe N' :=
  let ⟨A, hs, hA⟩ := h
  ⟨A, hs, hA.trans hN⟩

theorem Placed.NatsLe.exists_small {T : (∀ v, X v) → ℚ} {y : V → P} {N : ℝ} (h : (at' T y).NatsLe N) :
    ∃ A : ∀ v, Finset (X v), ∑ v, Real.log (A v).card ≤ N ∧ (∀ z, T z ≠ 0 → ∀ v, z v ∈ A v) ∧
      ZEquiv T fun z : ∀ v, A v => T fun v => z v := by
  obtain ⟨A, hA, hN⟩ := h
  refine ⟨A, hN, hA, IsIntegerRestriction.extend (fun _ => Subtype.val) (fun _ => Subtype.val_injective) (fun _ => rfl) ?_,
    IsIntegerRestriction.sub' (fun _ => Subtype.val) fun _ => rfl⟩
  exact fun x hx v => ⟨⟨x v, hA x hx v⟩, rfl⟩
end

end AbcFoundations
