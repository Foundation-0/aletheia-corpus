module
public import AbcConjecture.NumberFields.Vojta.Cover.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Cover
open AbcFoundations AbcFoundations.WittJets.WittPolynomials Polynomial

namespace Trace

theorem aeval_mem_of_weight_le {K R σ : Type} [Field K] [CommRing R] [Algebra K R] (F : ℝ → Submodule K R)
    (hF : Monotone F) (h1 : (1 : R) ∈ F 0) (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b))
    (w : σ → ℝ) (f : σ → R) (hf : ∀ v, f v ∈ F (w v)) (Q : MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : MvPolynomial.aeval f Q ∈ F γ := by
  have hpow : ∀ v (k : ℕ), f v ^ k ∈ F (k * w v) := by
    intro v k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v := by push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih (hf v)
  have hmon : ∀ m : σ →₀ ℕ, m.prod (fun v k => f v ^ k) ∈ F (Finsupp.weight w m) := by
    intro m
    refine Finsupp.induction m ?_ ?_
    · simpa using h1
    · intro v k m _ _ ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k => f x ^ k) (pow_zero _), map_add, Finsupp.weight_single,
        nsmul_eq_mul]
      exact hmul _ _ _ _ (hpow v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (hmon m))

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem jetSpan_mono : Monotone (jetSpan p K n x) := by
  intro a b hab y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨Q, mem_dLe.2 fun m hm => (mem_dLe.1 hQ m hm).trans hab, rfl⟩

theorem mul_mem_jetSpan {a b : ℝ} {y z : S} (hy : y ∈ jetSpan p K n x a) (hz : z ∈ jetSpan p K n x b) :
    y * z ∈ jetSpan p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hz
  exact Submodule.mem_map.2 ⟨Q * R, dLe_mul hQ hR, by simp⟩

theorem one_mem_jetSpan : (1 : S) ∈ jetSpan p K n x 0 := by
  classical
  refine Submodule.mem_map.2 ⟨1, mem_dLe.2 fun m hm => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp [deg]
  · exact absurd rfl hm

theorem intCast_mul_mem_jetSpan (m : ℤ) {γ : ℝ} {y : S} (hy : y ∈ jetSpan p K n x γ) :
    (m : S) * y ∈ jetSpan p K n x γ := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem coeff_mem_jetSpan (v : Var fun _ : η => n) : (x v.1.1).coeff v.1.2 ∈ jetSpan p K n x (dv p v) := by
  classical
  refine Submodule.mem_map.2 ⟨MvPolynomial.X v, mem_dLe.2 fun m hm => ?_, by simp [ev]⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [deg, Finsupp.weight_single]

theorem esymm_mem_jetSpan {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ jetSpan p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with hbN | hbN
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact hbN)]
    simp
  · have hprod : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
      rw [hs, Multiset.map_map]; rfl
    have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
    rw [hprod, hcard, Nat.sub_sub_self hbN] at hc
    obtain ⟨l, hl⟩ := he (N - b) (by omega)
    have hsb : s.esymm b = (-1) ^ b * (x l).coeff 0 := by
      rw [← hl, hc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨b, rfl⟩, one_mul]
    rw [hsb]
    have hv : (x l).coeff 0 ∈ jetSpan p K n x ((p : ℝ) / p ^ n) := by
      simpa [dv] using coeff_mem_jetSpan (K := K) x (⟨(l, 0), hn⟩ : Var fun _ : η => n)
    rcases neg_one_pow_eq_or S b with h | h <;> rw [h]
    · simpa using hv
    · simpa using neg_mem hv

theorem psum_mem_jetSpan {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ jetSpan p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  have key : ∀ a : ℕ, MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      jetSpan p K n x (a * ((p : ℝ) / p ^ n)) := by
    intro a
    refine Nat.strong_induction_on a fun a ih => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := intCast_mul_mem_jetSpan x (N : ℤ) (one_mem_jetSpan (K := K) (n := n) x)
      simpa [MvPolynomial.psum] using h
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
      · have h := intCast_mul_mem_jetSpan x ((-1) ^ (a + 1) * a) (esymm_mem_jetSpan (K := K) x e hn he ha)
        push_cast at h
        refine jetSpan_mono (K := K) (n := n) x ?_ h
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      · obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
        have hc2' : 0 < c.1 ∧ c.1 < a := by simpa using hc2
        have h := intCast_mul_mem_jetSpan x ((-1) ^ c.1)
          (mul_mem_jetSpan x (esymm_mem_jetSpan (K := K) x e hn he hc2'.1) (ih c.2 (by omega)))
        push_cast at h
        rw [← mul_assoc] at h
        refine jetSpan_mono (K := K) (n := n) x ?_ h
        have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]
  simpa [MvPolynomial.psum] using key a

variable (K n) in
def traceSpan {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ jetSpan p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

theorem traceSpan_mono {N : ℕ} (e : Fin N → S) : Monotone (traceSpan K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, jetSpan_mono x (by linarith) hs, rfl⟩

theorem one_mem_traceSpan {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ traceSpan K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using one_mem_jetSpan (K := K) (n := n) x, by funext i; simp⟩

theorem mul_mem_traceSpan {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ traceSpan K n x e a) (hg : g ∈ traceSpan K n x e b) : f * g ∈ traceSpan K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold traceSpan at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t, jetSpan_mono x (le_of_eq ?_) (mul_mem_jetSpan x hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

theorem sum_mem_of_mem_traceSpan {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ traceSpan K n x e γ) : ∑ i, f i ∈ jetSpan p K n x γ := by
  let L : (Fin N → S) →ₗ[K] S :=
    { toFun := fun f => ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  suffices h : traceSpan K n x e γ ≤ (jetSpan p K n x γ).comap L from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have h := mul_mem_jetSpan x hs (psum_mem_jetSpan (K := K) x e hn he a)
  rw [sub_add_cancel] at h
  change ∑ i, e i ^ a * s ∈ jetSpan p K n x γ
  rw [← Finset.sum_mul, mul_comm]
  exact h

end

end Trace

open Trace in
theorem powerSums : PowerSums := by
  intro p _ K _ _ n N η S _ _ x e k hn he y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sum_mem_of_mem_traceSpan x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine aeval_mem_of_weight_le (traceSpan K n x e) (traceSpan_mono x e) (one_mem_traceSpan x e)
    (fun a b f g => mul_mem_traceSpan x e) (fun v => (1 : Option η → ℝ) v.1.1 * dv p v) _ ?_ Q k
    fun m hm => mem_dLe.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, jetSpan_mono x (le_of_eq (by simp [dv]))
        (one_mem_jetSpan (K := K) (n := n) x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by simpa [dv] using coeff_mem_jetSpan (K := K) x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end AbcNumberFields.V.Cover
