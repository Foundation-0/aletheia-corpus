module

public import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLengthLemmas
public import AbcConjecture.Foundations.HadamardValuedLattices.ChainHadamard
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

structure NormSys (R : Type) [CommRing R] extends Len.{u} R where
  o : toPP.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toPP.Sub ι)
  o_mem : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  inf_comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.comap t ∈ L ι
  map_sup_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R), t * s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.comap s ∈ L κ
  oplus_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.oplus B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toPP.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  shift_rel : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  shift_o : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, o_mem ι⟩).1 ∧
    rel (shift s ι ⟨_, o_mem ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  shift_map : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, map_sup_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  shift_comap : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, inf_comap_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.comap t
  shift_split : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R)
    (h : t * s = 1) (A : L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.comap s
  shift_oplus : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, oplus_mem' A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.oplus (shift r κ B).1

namespace NormSys
variable {R : Type} [CommRing R] (N : NormSys.{u} R) (ι : Type) [Fintype ι]
def vol {ι : Type} [Fintype ι] (A : N.toPP.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal
section Basic
variable {N ι} {A B : N.toPP.Sub ι}
private theorem fin_rel (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩) (N.rel_triangle A _ B)
private theorem rel_sub_rel {D : N.toPP.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (hD : D ∈ N.L ι) (h : D ≤ A)
    (h' : D ≤ B) : (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hAB := (N.L ι).inf_mem hA hB
  have e := N.rel_add (le_inf h h') inf_le_left
  have e' := N.rel_add (le_inf h h') inf_le_right
  rw [N.rel_inf] at e
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm, N.rel_inf]] at e'
  rw [e, e', ENNReal.toReal_add (fin_rel hA hB) (fin_rel hAB hD), ENNReal.toReal_add (fin_rel hB hA) (fin_rel hAB hD)]
  ring
private theorem vol_sub (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.vol A - N.vol B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have ho := N.o_mem ι
  have hD := (N.L ι).inf_mem ((N.L ι).inf_mem hA hB) ho
  have lA : A ⊓ B ⊓ N.o.pow ι ≤ A := inf_le_left.trans inf_le_left
  have lB : A ⊓ B ⊓ N.o.pow ι ≤ B := inf_le_left.trans inf_le_right
  rw [vol, vol, rel_sub_rel hA ho hD lA inf_le_right, rel_sub_rel hB ho hD lB inf_le_right, rel_sub_rel hA hB hD lA lB]
  ring
private theorem vol_sub_of_le (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.vol A - N.vol B = (N.rel A B).toReal := by
  rw [vol_sub hA hB, N.rel_of_le h, ENNReal.toReal_zero, sub_zero]
private theorem rel_eq_of_le (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.vol A - N.vol B) := by
  rw [vol_sub_of_le hA hB h, ENNReal.ofReal_toReal (fin_rel hA hB)]
private theorem shift_zero (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])
private theorem vol_shift_eq (s : ℝ) (A : N.L ι) :
    N.vol (N.shift s ι A).1 = N.vol A.1 + N.vol (N.shift s ι ⟨_, N.o_mem ι⟩).1 := by
  have h := vol_sub (N.shift s ι A).2 (N.shift s ι ⟨_, N.o_mem ι⟩).2
  rw [N.shift_rel, N.shift_rel] at h
  rw [vol.eq_1 N A.1, ← h, sub_add_cancel]
private theorem vol_shift_of_nonneg {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.vol (N.shift s ι A).1 = N.vol A.1 + s * Fintype.card ι := by
  obtain ⟨h, h'⟩ := N.shift_o s ι hs
  rw [vol_shift_eq, vol.eq_1 N (N.shift s ι _).1, h', N.rel_of_le h, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_zero, sub_zero]
end Basic
variable {N ι} in
theorem vol_modular (A B : N.L ι) : N.vol (A ⊔ B).1 + N.vol (A ⊓ B).1 = N.vol A.1 + N.vol B.1 := by
  have h := vol_sub_of_le (A ⊔ B).2 B.2 le_sup_right
  have h' := vol_sub_of_le A.2 (A ⊓ B).2 inf_le_left
  rw [Sublattice.coe_sup, N.toPreLen.rel_sup_left] at h
  rw [Sublattice.coe_inf, N.rel_inf] at h'
  rw [Sublattice.coe_sup, Sublattice.coe_inf]
  linarith
theorem vol_strictMono : StrictMono fun A : N.L ι => N.vol A.1 := fun A B h => by
  have := ENNReal.toReal_pos (fun e => h.not_ge (N.strict e)) (fin_rel B.2 A.2)
  rwa [← vol_sub_of_le B.2 A.2 h.le, sub_pos] at this
theorem vol_up (a : ℕ → N.L ι) (h : Monotone a) (hb : BddAbove (Set.range fun n => N.vol (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.vol (a n).1) atTop (𝓝 (N.vol b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.up (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.vol (a 0).1)) <| iSup_le fun n => by
      rw [rel_eq_of_le (a n).2 (a 0).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, zero_add] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_sub (N.vol B)
  rw [ENNReal.toReal_zero, sub_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← vol_sub_of_le mem (a n).2 (N.strict (h₀ n)), sub_sub_cancel]
theorem vol_down (a : ℕ → N.L ι) (h : Antitone a) (hb : BddBelow (Set.range fun n => N.vol (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.vol (a n).1) atTop (𝓝 (N.vol b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.down (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.vol (a 0).1 - C)) <| iSup_le fun n => by
      rw [rel_eq_of_le (a 0).2 (a n).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, add_zero] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_add (N.vol B)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← vol_sub_of_le (a n).2 mem (N.strict (h₀ n)), add_sub_cancel]
theorem vol_shift (s : ℝ) (A : N.L ι) : N.vol (N.shift s ι A).1 = N.vol A.1 + s * Fintype.card ι := by
  rcases le_total 0 s with hs | hs
  · exact vol_shift_of_nonneg hs A
  · have h := vol_shift_of_nonneg (neg_nonneg.2 hs) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shift_zero] at h
    linarith
theorem vol_o : N.vol (N.o.pow ι) = 0 := sub_self _
instance : ShiftLat (N.L ι) where
  val A := N.vol A.1
  modular := vol_modular
  strict := N.vol_strictMono ι
  up := N.vol_up ι
  down := N.vol_down ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  val_shift := N.vol_shift ι
  base := ⟨_, N.o_mem ι⟩
  val_base := N.vol_o ι
  base_chain s hs := (N.shift_o s ι hs).1
abbrev X := Chain (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]
theorem rel_ne_top (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := fin_rel A.2 B.2
theorem rel_eq_ofReal (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (ValLat.rel A B) := by
  rw [← N.rel_inf]
  exact rel_eq_of_le A.2 (A ⊓ B).2 inf_le_left
theorem vol_sub_vol (A B : N.L ι) : N.vol A.1 - N.vol B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal :=
  vol_sub A.2 B.2
private theorem map_comap_eq_inf_ker {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R} {p : Matrix κ ι R}
    {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) (X : N.toPP.Sub ι) :
    (X.comap j).map j = X ⊓ PP.Sub.comap p ⊥ := by
  refine PP.Sub.ext fun x => ⟨?_, fun ⟨hx, hp⟩ => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, PP.Sub.mem_comap.2 (PP.Sub.mem_bot.2 (by rw [act_act, h₄, act_zero]))⟩
  · have e : act N.W j (act N.W r x) = x := by
      have := act_one (R := R) x
      rwa [← h₃, act_add, act_mul, act_mul, PP.Sub.mem_bot.1 (PP.Sub.mem_comap.1 hp), map_zero, add_zero] at this
    exact ⟨act N.W r x, PP.Sub.mem_comap.2 (e.symm ▸ hx), e⟩
theorem vol_split {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (j : Matrix ι μ R)
    (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1) (h₂ : p * s = 1)
    (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toPP.Sub ι} (hA : A ∈ N.L ι) :
    N.vol A = N.vol (A.comap j) + N.vol (A.map p) := by
  have hj := (N.map_mem' r j h₁).2
  have hp := (N.map_mem' p s h₂).1
  have snake : ∀ X ∈ N.L ι, ∀ D ∈ N.L ι, D ≤ X → N.vol X - N.vol D =
      N.vol (X.map p) - N.vol (D.map p) + (N.vol (X.comap j) - N.vol (D.comap j)) := fun X hX D hD h => by
    rw [vol_sub_of_le hX hD h, vol_sub_of_le (hp X hX) (hp D hD) (PP.Sub.map_mono p h),
      vol_sub_of_le (hj X hX) (hj D hD) (PP.Sub.comap_mono j h),
      ← ENNReal.toReal_add (fin_rel (hp X hX) (hp D hD)) (fin_rel (hj X hX) (hj D hD)),
      ← N.toPreLen.rel_map_left j, map_comap_eq_inf_ker h₃ h₄, ← N.toPreLen.rel_eq_map_add_ker p h]
  have hD := (N.L ι).inf_mem hA (N.o_mem ι)
  have e := snake A hA _ hD inf_le_left
  have e' := snake _ (N.o_mem ι) _ hD inf_le_right
  rw [PP.Sub.map_pow h₂, PP.Sub.comap_pow_split h₁, vol_o, vol_o, vol_o] at e'
  linarith
omit [Fintype ι] in
private theorem selection_symm_mul_selection [DecidableEq ι] (e : κ ≃ ι) : sel R e.symm * sel R e = 1 := by
  rw [sel_mul_sel_eq_sel_comp, e.self_comp_symm, sel_id_eq_one]
private theorem comap_equiv_mem (e : κ ≃ ι) {X : N.toPP.Sub κ} (hX : X ∈ N.L κ) : X.comap (sel R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (selection_symm_mul_selection e)).2 X hX
private theorem shift_comap_equiv (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, comap_equiv_mem e X.2⟩).1 = (N.shift s κ X).1.comap (sel R e) := by
  classical
  exact (N.shift_split s _ _ (selection_symm_mul_selection e) X).2
private def optionProd (ι J : Type) : (ι × J) ⊕ ι ≃ ι × Option J where
  toFun := Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none)
  invFun p := p.2.elim (.inr p.1) fun j => .inl (p.1, j)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_, _ | _⟩ <;> rfl
theorem pi_mem {J : Type} [Fintype J] {A : J → N.toPP.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    PP.Sub.pi A ∈ N.L (ι × J) := by
  revert A
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ {A : J → N.toPP.Sub ι}, (∀ j, A j ∈ N.L ι) → PP.Sub.pi A ∈ N.L (ι × J)) ?_ ?_ ?_ J
  · intro α β _ e ih A h
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    convert comap_equiv_mem ((Equiv.refl ι).prodCongr e) (ih fun a => h (e a)) using 1
    refine PP.Sub.ext fun x => ?_
    rw [PP.Sub.mem_comap_selection_iff, PP.Sub.mem_pi, PP.Sub.mem_pi]
    exact e.surjective.forall
  · intro A _
    rw [PP.Sub.eq_of_isEmpty (PP.Sub.pi A) (N.o.pow _)]
    exact N.o_mem _
  · intro α _ ih A h
    convert comap_equiv_mem (optionProd ι α) (N.oplus_mem' _ (ih fun a => h (some a)) _ (h none)) using 1
    refine PP.Sub.ext fun x => ?_
    rw [PP.Sub.mem_comap_selection_iff, PP.Sub.mem_oplus, PP.Sub.mem_pi, PP.Sub.mem_pi, Option.forall, and_comm]
    rfl
private theorem pow_comap_equiv (e : κ ≃ ι) (U : N.toPP.Sub Unit) : (U.pow κ).comap (sel R e) = U.pow ι := by
  classical
  exact PP.Sub.comap_pow_split (selection_symm_mul_selection e) U
private theorem pow_mem_shift (A : N.L Unit) : ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι := by
  have equiv : ∀ {α β : Type} [Fintype α] [Fintype β] (_ : α ≃ β),
      (∃ h : A.1.pow α ∈ N.L α, ∀ s, (N.shift s α ⟨A.1.pow α, h⟩).1 = (N.shift s Unit A).1.pow α) →
      ∃ h : A.1.pow β ∈ N.L β, ∀ s, (N.shift s β ⟨A.1.pow β, h⟩).1 = (N.shift s Unit A).1.pow β := by
    rintro α β _ _ e ⟨h, hs⟩
    refine ⟨pow_comap_equiv e A.1 ▸ comap_equiv_mem e h, fun s => ?_⟩
    have := shift_comap_equiv s e ⟨_, h⟩
    simpa only [hs, pow_comap_equiv] using this
  refine Fintype.induction_empty_option (P := fun ι _ => ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact equiv e ih
  · refine ⟨?_, fun s => PP.Sub.eq_of_isEmpty _ _⟩
    rw [PP.Sub.eq_of_isEmpty (A.1.pow _) (N.o.pow _)]
    exact N.o_mem _
  · rintro α _ ⟨h, hs⟩
    refine equiv (Equiv.optionEquivSumPUnit.{0} α).symm ?_
    have e : ∀ U : N.toPP.Sub Unit, U.pow (α ⊕ Unit) = (U.pow α).oplus U := fun U => by
      rw [PP.Sub.pow_sum, PP.Sub.pow_unit]
    refine ⟨e A.1 ▸ N.oplus_mem' _ h _ A.2, fun s => ?_⟩
    have := N.shift_oplus s ⟨_, h⟩ A
    simpa only [hs, e] using this
theorem pow_mem {A : N.toPP.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := (pow_mem_shift ⟨A, h⟩).1
end Laws
end NormSys

end AbcFoundations
