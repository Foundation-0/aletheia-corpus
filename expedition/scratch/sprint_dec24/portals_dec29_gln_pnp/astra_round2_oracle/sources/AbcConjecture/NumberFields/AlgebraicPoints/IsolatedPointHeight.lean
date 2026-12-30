import AbcConjecture.NumberFields.AlgebraicPoints.FrameStatements
import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

noncomputable section
namespace AbcNumberFields.Points
open AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws AbcVojtaHyperbolicity Height
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open Fintype (card)
open AbcNumberFields.Relative (At TangentTo height)
variable {F : Type} [Field F]

namespace IsolatedHeightOf
variable {γ ι : Type}

theorem aeval_subst (c : γ → F) (y : ι → F) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem subst_rename_inl {σ ν : Type} (c : γ → F) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    subst c (rename (Sum.map id (Sum.inl : σ → σ ⊕ ν)) f) = rename Sum.inl (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem pderiv_inr_rename_inl {σ ν : Type} (j : ν) (q : MvPolynomial σ F) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hj => ?_
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename Sum.inl q hj)
  exact Sum.inl_ne_inr hi

def system {σ : Type} {r : ℕ} (𝓛 : Locus σ r) (i : σ ⊕ Fin r) : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ i

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem bounded_system {𝓛 : Locus σ r} {g : ℕ} (h : 𝓛.Size g) (i : σ ⊕ Fin r) : Bounded g (system 𝓛 i) := by
  rcases i with i | j
  · exact bounded_rename (h.2.1 i) _
  · exact h.2.2 j

theorem etaleAt_system {𝓛 : Locus σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (h : At 𝓛 c₀ x V A) (hs : 𝓛.s = 0) :
    EtaleAt (∅ : Finset (σ ⊕ Fin r)) (fun i => subst c₀ (system 𝓛 i)) x := by
  have hT : ∀ i, i ∉ Finset.univ.map 𝓛.e := fun i hi => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 hi
    exact absurd j.2 (by omega)
  refine ⟨fun i _ => ?_, fun v _ hv => ?_⟩
  · rcases i with i | j
    · simp only [system, Sum.elim_inl, subst_rename_inl, aeval_rename]
      exact h.etale.1 i (hT i)
    · have := h.zero j
      simp only [system, Sum.elim_inr, aeval_subst]
      simpa [evalAt, aeval_def] using this
  · have hfree : (fun i => v (.inl i)) = 0 := by
      refine h.etale.2 _ (fun l hl => absurd hl (hT l)) fun i _ => ?_
      have := hv (.inl i) (Finset.notMem_empty _)
      simpa [Fintype.sum_sum_type, system, subst_rename_inl, pderiv_rename Sum.inl_injective,
        pderiv_inr_rename_inl, aeval_rename, eval_rename] using this
    have hdep : (fun j => v (.inr j)) = 0 := by
      by_contra hne
      apply h.jacobian_ne
      rw [jacobian, AlgHom.map_det]
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, funext fun j => ?_⟩
      have := hv (.inr j) (Finset.notMem_empty _)
      rw [Fintype.sum_sum_type] at this
      simp only [system, Sum.elim_inr, fun i => congrFun hfree i, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    funext l
    rcases l with l | l
    · exact congrFun hfree l
    · exact congrFun hdep l

theorem eval₂_optionEquivLeft (c : γ → F) (y : F) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp

theorem mul_le_of_polyDominating {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : a * b ≤ G b ∧ b ≤ G b := by
  have key : a * b ≤ (a + b + 2) ^ 2 ∧ b ≤ (a + b + 2) ^ 2 :=
    ⟨by nlinarith, (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow two_ne_zero _)⟩
  have hpow : (a + b + 2) ^ 2 ≤ fair a b :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  exact ⟨key.1.trans (hpow.trans (hG.2 b)), key.2.trans (hpow.trans (hG.2 b))⟩

theorem le_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (mul_le_of_polyDominating hG _).2

theorem ht_le [NumberField F] {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (hroot : Lang.RootHeight G)
    (hpar : EtaleParameters a G) {g : ℕ} {𝓛 : Locus σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (hcard : card σ + r ≤ a)
    (hsize : 𝓛.Size g) (h : At 𝓛 c₀ x V A) (hs : 𝓛.s = 0) (l : σ ⊕ Fin r) :
    ht (x l) ≤ G (G (G g)) * height c₀ := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < fair a g := by unfold fair; positivity
    exact hpos.trans_le (hG.2 g)
  obtain ⟨P, hPb, hP0, hPx⟩ := hpar (G g) F F 𝓛.γ (σ ⊕ Fin r) c₀ ∅ (system 𝓛) (X (.inr l)) x
    (by simp [Fintype.card_sum]; omega)
    (fun i => bounded_mono ((mul_le_of_polyDominating hG g).2) (bounded_system hsize i))
    (bounded_mono hg (bounded_X _)) (etaleAt_system h hs)
  set e : 𝓛.γ ⊕ Option ↥(∅ : Finset (σ ⊕ Fin r)) → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ (f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F), f = fun _ => f none := by
    intro f; funext o; rcases o with _ | ⟨t, ht⟩
    · rfl
    · exact absurd ht (Finset.notMem_empty t)
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c₀).toRingHom y =
      aeval (Sum.elim c₀ fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c₀) ∘ e = Sum.elim c₀ fun _ => y := by
      funext o; rcases o with k | o <;> rfl
    rw [eval₂_optionEquivLeft, aeval_rename, hcomp]
  have hsub : ∀ f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F, aeval f (subst c₀ P) =
      aeval (Sum.elim c₀ fun _ => f none) P := by
    intro f; rw [aeval_subst]; conv_lhs => rw [hunique f]
  have hbound := hroot (G (G g)) F 𝓛.γ c₀ (x l) _ (boundedPoly_optionEquivLeft (bounded_rename hPb e))
    (by
      by_contra hall
      push Not at hall
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c₀ P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [hall])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  exact hbound

omit [Fintype σ] [DecidableEq σ] in
theorem height_nonneg [NumberField F] {𝓛 : Locus σ r} {c₀ : 𝓛.γ → F}
    : 0 ≤ height c₀ := by
  unfold height
  have : ∀ k, 0 ≤ ht (c₀ k) := fun k => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k
  linarith

end IsolatedHeightOf

open IsolatedHeightOf in
theorem isolatedHeightOf : IsolatedHeightOf := by
  intro a G G' hstep hroot hpar F _ _ σ _ _ r g 𝓛 c₀ x V A hcard hsize h hs
  have hcoord := ht_le hstep.1 hroot hpar hcard hsize h hs
  have hconst : ((a * G (G (G g)) : ℕ) : ℝ) ≤ G' g := by
    have h1 : a * G (G (G g)) ≤ G^[4] g := (mul_le_of_polyDominating hstep.1 _).1
    have h2 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact le_iterate hstep.1 5 _
    exact_mod_cast (h1.trans h2).trans (hstep.2 g)
  calc ∑ l, ht (x l) ≤ ∑ _l : σ ⊕ Fin r, (G (G (G g)) : ℝ) * height c₀ :=
        Finset.sum_le_sum fun l _ => hcoord l
    _ = ((card σ + r : ℕ) : ℝ) * (G (G (G g)) * height c₀) := by
        simp [Finset.sum_const, Fintype.card_sum]
    _ ≤ ((a * G (G (G g)) : ℕ) : ℝ) * height c₀ := by
        rw [Nat.cast_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (Nat.cast_nonneg _) height_nonneg)
    _ ≤ G' g * height c₀ := mul_le_mul_of_nonneg_right hconst height_nonneg

end AbcNumberFields.Points
