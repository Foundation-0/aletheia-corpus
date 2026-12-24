/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import OAI.NumberTheory.RankCircuits.XL.Seed.Echo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Filter Topology DirSeries

/-! Dirichlet limits taken from an echo. -/

namespace Echo

variable {E F : Echo} {z w : ℂ}

/-- A continuous remainder on the closed half-plane keeps the information
needed for prime counts in intervals, as well as the residue at one. -/
def Load (E : Echo) (z : ℂ) :=
  ∃ F : ℂ → ℂ, ContinuousOn F {s | 1 ≤ s.re} ∧
    ∀ s : ℂ, 1 < s.re → E.slope s = F s + z / (s - 1)

lemma Load.limit (h : E.Load z) :
    Tendsto (fun x : ℝ ↦ (x - 1 : ℂ) * E.slope x) (𝓝[>] 1) (𝓝 z) := by
  obtain ⟨F, hc, e⟩ := h
  have t : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝 1) := by
    simpa [ContinuousWithinAt] using
      (Complex.continuous_ofReal.continuousWithinAt (x := 1) (s := Set.Ioi 1))
  have u : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝[{s : ℂ | 1 ≤ s.re}] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨t, by filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x) using hx.le⟩
  have ht := ((t.sub_const 1).mul ((hc 1 (by simp)).tendsto.comp u)).add_const z
  rw [sub_self, zero_mul, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have nx : (x:ℂ)-1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hx.ne'
  rw [Function.comp_apply, e x hx, mul_add, mul_div_cancel₀ _ nx]

lemma Load.add (h : E.Load z) (g : F.Load w) : (E+F).Load (z+w) := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨k,hk,ek⟩ := g
  refine ⟨_,hf.add hk,fun s hs => ?_⟩
  rw [Pi.add_apply, add_div, add_add_add_comm, ← ef s hs, ← ek s hs]
  exact (slope_hasSum (E+F) hs).unique
    (((E.slope_hasSum hs).add (F.slope_hasSum hs)).congr_fun fun _ ↦ by simp [add_mul])

lemma Load.mul (h : E.Load z) (c : ℂ) : (c • E).Load (c*z) := by
  obtain ⟨f,hf,ef⟩ := h
  refine ⟨_,hf.const_mul c,fun s hs => ?_⟩
  rw [mul_div_assoc, ← mul_add, ← ef s hs]
  exact (slope_hasSum (c • E) hs).unique
    (((E.slope_hasSum hs).mul_left c).congr_fun fun _ ↦ by simp [mul_assoc])

lemma Load.sub (h : E.Load z) (g : F.Load w) : (E-F).Load (z-w) := by
  simpa [sub_eq_add_neg] using h.add (g.mul (-1))

lemma load_small (h : ∀ᶠ p in cofinite, E (p,1) = 0) : E.Load 0 := by
  have ha : Abs E.logWt (2/3) := by
    obtain ⟨B,hB,b⟩ := E.bound
    have tail : Abs (fun q ↦ if q.k = 1 then 0 else E.logWt q) (2/3) :=
      abs_of_power_bound 2 (by norm_num) (by norm_num) B hB fun q ↦ by
        split
        · simp
        · intro _
          refine ⟨by exact_mod_cast (by have := q.k_pos; omega : 2 ≤ q.k), ?_⟩
          rw [logWt,norm_div,Complex.norm_natCast]
          exact (div_le_self (norm_nonneg _) (by exact_mod_cast q.k_pos)).trans (b q)
    refine Summable.congr_cofinite tail
      ((h.image (fun p ↦ ((p,1) : PP))).subset ?_)
    rintro ⟨p,k⟩ hn
    by_cases hk : k = 1
    · subst k
      exact ⟨p,fun (he : E (p,1) = 0) ↦ hn (by simp [logWt,he]),rfl⟩
    · exact (hn (by simp [PP.k,hk])).elim
  refine ⟨E.slope,fun s hs => ?_,fun s _ => by simp⟩
  exact ((ha.diff (by norm_num : (2:ℝ)/3 < 3/4)).hasDerivAt
    (lt_of_lt_of_le (by norm_num) (show 1 ≤ s.re from hs))).continuousAt.continuousWithinAt

lemma Load.nn_all (h : E.Load z) (hn : ∀ q, 0 ≤ (E q).re) : 0 ≤ z.re := by
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h.limit) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have hs := Complex.reCLM.hasSum (E.slope_hasSum (show 1 < (x:ℂ).re from hx))
  have hp : 0 ≤ (E.slope x).re := hs.nonneg (fun q ↦ by
    have hw : wt x (ppn q) = ↑(Real.exp (-x * Real.log (ppn q))) := by simp [wt]
    simpa [hw, Complex.mul_re, -Complex.ofReal_exp] using mul_nonneg (hn q)
      (mul_nonneg (PNT.logp_pos q.p).le (Real.exp_pos (-x * Real.log (ppn q))).le))
  simpa [Complex.mul_re] using mul_nonneg (sub_nonneg.mpr hx.le) hp

lemma Load.nn (h : E.Load z) (hn : ∀ᶠ p in cofinite, 0 ≤ (E (p,1)).re) : 0 ≤ z.re := by
  obtain ⟨B,hB,b⟩ := E.bound
  let F : Echo := ⟨fun q ↦ if 0 ≤ (E q).re then 0 else E q,B,hB,
    fun q ↦ by beta_reduce; split; simpa; exact b q⟩
  have hf : F.Load 0 := load_small (hn.mono fun p hp ↦ ite_eq_left hp)
  rw [← sub_zero z]
  refine (h.sub hf).nn_all fun q ↦ ?_
  change 0 ≤ (E q - if 0 ≤ (E q).re then 0 else E q).re
  split <;> simp_all

end Echo

/-- Dirichlet score on the primes. -/
def Score (f : Nat.Primes → ℂ) (z : ℂ) : Prop :=
  ∃ E : Echo, E.Load z ∧ ∀ᶠ p in cofinite, E (p,1) = f p

namespace Score

variable {f g : Nat.Primes → ℂ} {z w : ℂ}

lemma congr (h : Score f z) (e : f =ᶠ[cofinite] g) : Score g z :=
  let ⟨E,h,a⟩ := h; ⟨E,h, (a.and e).mono (fun _ h ↦ h.1.trans h.2)⟩

lemma zero : Score (fun _ ↦ 0) 0 := ⟨0,Echo.load_small (by simp),by simp⟩

lemma add (a : Score f z) (b : Score g w) : Score (fun p ↦ f p + g p) (z+w) :=
  let ⟨E,h,u⟩ := a; let ⟨F,j,v⟩ := b
  ⟨_,h.add j,(u.and v).mono fun _ k ↦ by rw [Echo.add_apply,k.1,k.2]⟩

lemma mul (a : Score f z) (c : ℂ) : Score (fun p ↦ c * f p) (c*z) :=
  let ⟨_,h,u⟩ := a; ⟨_,h.mul c,u.mono fun _ k ↦ by rw [Echo.smul_apply,k]⟩

lemma sum {ι : Type*} {F : ι → Nat.Primes → ℂ} {z : ι → ℂ}
    (t : Finset ι) (h : ∀ i ∈ t, Score (F i) (z i)) :
    Score (fun p ↦ ∑ i ∈ t, F i p) (∑ i ∈ t, z i) := by
  induction t using Finset.induction with
  | empty => simpa using zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

lemma le (a : Score f z) (b : Score g w)
    (h : ∀ᶠ p in cofinite, (f p).re ≤ (g p).re) : z.re ≤ w.re := by
  obtain ⟨E,hE,u⟩ := a
  obtain ⟨F,hF,v⟩ := b
  rw [← sub_nonneg, ← Complex.sub_re]
  apply (hF.sub hE).nn
  filter_upwards [h,u,v] with p hp hx hy
  simpa [hx,hy]

lemma freq (h : Score f z) (pos : 0 < z.re) : ∃ᶠ p in cofinite, f p ≠ 0 :=
  fun e ↦ pos.not_ge (h.le zero (e.mono fun p hp ↦ by simp [not_ne_iff.mp hp]))

end Score

lemma load_entire (P : Prop) (E : Echo) {f : ℂ → ℂ} (d : Differentiable ℂ f)
    (n : ∀ s : ℂ, s.re = 1 → f s ≠ 0)
    (h : ∀ s : ℂ, 1 < s.re → f s = E.L s * (if P then s-1 else 1)) :
    E.Load (if P then 1 else 0) := by
  have ne (s : ℂ) (hs : 1 < s.re) : s-1 ≠ 0 :=
    sub_ne_zero.mpr (fun e => by simp [e] at hs)
  refine ⟨fun s => -(deriv f s / f s),fun s hs => ?_, fun s hs => ?_⟩
  · have nz : f s ≠ 0 := by
      rcases (show 1 ≤ s.re from hs).eq_or_lt with h'|h'
      · exact n s h'.symm
      rw [h s h']
      apply mul_ne_zero (E.L_ne _)
      split
      · exact ne _ h'
      · exact one_ne_zero
    exact (((d.analyticAt s).deriv.continuousAt.div (d s).continuousAt nz).neg).continuousWithinAt
  have he : f =ᶠ[𝓝 s] (fun z ↦ E.L z * (if P then z-1 else 1)) :=
    (show ∀ᶠ z in 𝓝 s, 1 < z.re from (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs).mono h
  have hp := E.hasDerivAt hs
  have hx := E.L_ne s
  have hn := ne s hs
  dsimp only
  rw [he.self_of_nhds, he.deriv_eq]
  by_cases hc : P
  · simp only [hc, ite_true]
    rw [(hp.fun_mul ((hasDerivAt_id' _).sub_const 1)).deriv]
    field_simp
    ring
  · simp only [hc, ite_false,mul_one]
    rw [hp.deriv]
    field_simp
    ring
