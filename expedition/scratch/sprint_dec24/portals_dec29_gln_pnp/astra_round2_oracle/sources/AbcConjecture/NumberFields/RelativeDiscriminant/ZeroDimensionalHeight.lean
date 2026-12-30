import AbcConjecture.NumberFields.RelativeDiscriminant.Descent
import AbcConjecture.NumberFields.Vojta.Effective.Polynomials.PolynomialSize

noncomputable section
namespace AbcNumberFields.Relative
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcVojtaHyperbolicity (ht)

namespace ZeroStateOf
variable {k γ ι : Type} [Field k]

theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedLaws σ σ g g' P P).1 hg hP

theorem bounded_X {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedLaws σ σ 0 0 0 0).2.2.1 i

theorem bounded_rename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → τ) :
    Bounded g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := boundedLaws σ τ g 0 P 0
  exact h hP f

theorem boundedPoly_optionEquivLeft {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : Bounded g R) :
    BoundedPoly g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedLaws σ σ g 0 0 0
  exact h R hR

theorem aeval_subst (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem eval₂_optionEquivLeft (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ height c := by
  unfold height
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg (c j)
  linarith

theorem le_and_mul_lt_of_polyDominating {b : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have hpow : (b + n + 2) ^ 2 ≤ fair b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (hpow.trans (hG.2 n)), hlt.trans_le (hpow.trans (hG.2 n))⟩

theorem le_iterate {b : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_and_mul_lt_of_polyDominating hG _).1

theorem ht_le [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating b G) (hroot : Lang.RootHeight G)
    (hpar : EtaleParameters b G) {d g : ℕ} {𝓛 : Locus (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hd : d ≤ b)
    (hsize : 𝓛.Size g) (hst : IsState 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * height c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < fair b g := by unfold fair; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := hpar (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => bounded_mono (le_and_mul_lt_of_polyDominating hG g).1 (hsize.2.1 i))
    (bounded_mono hg (bounded_X _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [eval₂_optionEquivLeft, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [aeval_subst]; conv_lhs => rw [hunique f]
  have hbound := hroot (G (G g)) k 𝓛.γ c (a l) _ (boundedPoly_optionEquivLeft (bounded_rename hPb e))
    (by
      by_contra hall
      push Not at hall
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [hall])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [height] using hbound

end ZeroStateOf

open ZeroStateOf in
theorem zeroStateOf : ZeroStateOf := by
  intro b G G' hstep hroot hpar k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := hstep.1
  set N := G (G (G g))
  have hH := one_le_height c
  have hcoord : ∑ l, ht (a l) ≤ d * (N * height c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * height c :=
          Finset.sum_le_sum fun l _ => ht_le hG hroot hpar hd hsize hst hs l
      _ = d * (N * height c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (le_and_mul_lt_of_polyDominating hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply', Function.iterate_zero_apply]
    have h9 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact le_iterate hG 5 _
    exact h1.trans_le ((h4 ▸ h9).trans (hstep.2 g))
  have hconstR : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < height c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * height c) + d * height c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * height c := by push_cast; ring
    _ < G' g * height c := mul_lt_mul_of_pos_right hconstR hpos

end AbcNumberFields.Relative
