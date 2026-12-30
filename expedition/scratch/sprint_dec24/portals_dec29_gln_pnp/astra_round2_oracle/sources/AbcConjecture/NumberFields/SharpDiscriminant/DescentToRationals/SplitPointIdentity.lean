module
public import AbcConjecture.NumberFields.SharpDiscriminant.DescentToRationals.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Loc.SplitPointIdentityOf
open Polynomial AbcFoundations.WittJets.WittPolynomials AbcNumberFields.V.Cover

section spans
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem pow_mem (hSL : SpanLaws) {x : η → WittVector p S} {s : S} {d : ℝ} (h : s ∈ jetSpan p K n x d) (e : ℕ) :
    s ^ e ∈ jetSpan p K n x (e * d) := by
  induction e with
  | zero => simpa using (hSL p K n η S x).2.1
  | succ e ih => simpa [pow_succ, add_mul] using (hSL p K n η S x).2.2.1 _ _ _ _ ih h

theorem prod_mem (hSL : SpanLaws) {x : η → WittVector p S} {V : Type} (s : Finset V) (f : V → S) (d : V → ℝ)
    (h : ∀ v ∈ s, f v ∈ jetSpan p K n x (d v)) : ∏ v ∈ s, f v ∈ jetSpan p K n x (∑ v ∈ s, d v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hSL p K n η S x).2.1
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    exact (hSL p K n η S x).2.2.1 _ _ _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem mem_of_le (hSL : SpanLaws) {x : η → WittVector p S} {s : S} {d d' : ℝ} (h : s ∈ jetSpan p K n x d)
    (hd : d ≤ d') : s ∈ jetSpan p K n x d' := (hSL p K n η S x).1 hd h

theorem inSpan_mono (hSL : SpanLaws) {x : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : InSpan p K n x c a) (hc : c ≤ c') : InSpan p K n x c' a := fun j hj =>
  mem_of_le hSL (h j hj) (by gcongr)

theorem inSpan_zero (hSL : SpanLaws) (x : η → WittVector p S) (c : ℕ) : InSpan p K n x c 0 :=
  inSpan_mono hSL (by simpa using (hSL p K n η S x).2.2.2.2.1 0) (Nat.cast_nonneg c)

theorem inSpan_sum (hSL : SpanLaws) (x : η → WittVector p S) (c : ℕ) {V : Type} (s : Finset V)
    (f : V → WittVector p S) (h : ∀ v ∈ s, InSpan p K n x c (f v)) : InSpan p K n x c (∑ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inSpan_zero hSL x c
  | insert v s hv ih =>
    rw [Finset.sum_insert hv]
    exact ((hSL p K n η S x).2.2.2.2.2.1 c _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).1

theorem inSpan_pow (hSL : SpanLaws) (x : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (h : InSpan p K n x c a) (e : ℕ) : InSpan p K n x (e * c : ℕ) (a ^ e) := by
  induction e with
  | zero => simpa using (hSL p K n η S x).2.2.2.2.1 1
  | succ e ih => simpa [pow_succ, add_mul] using (hSL p K n η S x).2.2.2.2.2.2.1 _ _ _ _ ih h

theorem inSpan_eval (hSL : SpanLaws) (x : η → WittVector p S) {c c₁ G : ℕ} (P : (WittVector p S)[X])
    (hP : P.natDegree ≤ G) (hc : ∀ k, InSpan p K n x c (P.coeff k)) {θ : WittVector p S}
    (hθ : InSpan p K n x c₁ θ) : InSpan p K n x (c + G * c₁ : ℕ) (P.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine inSpan_sum hSL x _ _ _ fun k hk => ?_
  have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact inSpan_mono hSL ((hSL p K n η S x).2.2.2.2.2.2.1 _ _ _ _ (hc k) (inSpan_pow hSL x hθ k))
    (by push_cast; gcongr)

omit [CharP K p] in
theorem inSpan_teich {x : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (h : InSpan p K n x c a) : InSpan p K n x c (WittVector.teichmuller p (a.coeff 0)) := fun j hj => by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]; exact Submodule.zero_mem _

end spans


section monomials
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]

omit [Fact p.Prime] in
theorem ev_monomial (F : Pt p ι S) (m : Mon dep) (c : K) :
    ev K dep F (MvPolynomial.monomial m c) = c • ∏ v ∈ m.support, (F v.1.1).coeff v.1.2 ^ m v := by
  rw [ev, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]

omit [Fact p.Prime] in
theorem deg_eq_sum (ω : ι → ℝ) (m : Mon dep) :
    deg p ω m = ∑ v ∈ m.support, (m v : ℝ) * (ω v.1.1 * dv p v) := by
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end monomials

section clear
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

theorem clear_mem (hSL : SpanLaws) (hCI : ClearInverse) {ι η ζ S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : ι → WittVector p S) (v u : S) (hvu : v * u = 1) (hv : InSpan p K n x 1 (WittVector.teichmuller p v))
    (Y : η → WittVector p S) (hY : ∀ j, InSpan p K n x 1 (Y j)) (Z : ζ → WittVector p S) (c : ℕ)
    (hZ : ∀ i, InSpan p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x) c (Z i))
    (R : O K fun _ : η ⊕ ζ => n) (k κ₀ : ℕ) (hk : R ∈ weightedDegreeLE p _ K 1 k) (hκ : R ∈ weightedDegreeLE p _ K (Sum.elim 0 1) κ₀) :
    v ^ (c * κ₀ * p ^ (n - 1)) * ev K _ (Sum.elim Y Z) R ∈ jetSpan p K n x (k + 2 * (c * κ₀) : ℕ) := by
  classical
  rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [ev_monomial, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
  have hL : ∏ w ∈ m.support with w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      jetSpan p K n x (∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * dv p w) := by
    refine prod_mem hSL _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact pow_mem hSL (by simpa [dv] using hY j l hl) _
    · cases (Finset.mem_filter.1 hw).2
  have hR : ∏ w ∈ m.support with ¬ w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      jetSpan p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x)
        (∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (c * dv p w)) := by
    refine prod_mem hSL _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact ((Finset.mem_filter.1 hw).2 rfl).elim
    · exact pow_mem hSL (by simpa [dv, mul_div_assoc] using hZ i l hl) _
  have hsum := mem_dLe.1 hk m hm
  have hsumκ := mem_dLe.1 hκ m hm
  rw [deg_eq_sum, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hsum
  rw [deg_eq_sum, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hsumκ
  have e1 : ∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * dv p w) = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · simp
      · cases (Finset.mem_filter.1 hw).2
  have e2 : ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * dv p w) =
      ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * dv p w :=
    Finset.sum_congr rfl fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · simp
  simp only [Pi.one_apply, one_mul] at hsum
  rw [e1, e2, zero_add] at hsumκ
  have hnn : 0 ≤ ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * dv p w :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (varDegree_pos w).le
  have hR' := hCI p K n ι S x v u 1 (c * κ₀) hn hvu (by simpa using hv) _ (mem_of_le hSL hR (by
    simp only [mul_left_comm _ (c : ℝ), ← Finset.mul_sum]; push_cast; gcongr))
  have hmul := (hSL p K n ι S x).2.2.1 _ _ _ _ hL hR'
  refine mem_of_le hSL (by rw [mul_left_comm]; exact hmul) ?_
  push_cast; linarith

end clear

section trace
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {Ω : Type} [Field Ω] [Algebra K Ω]
  {η' J A : Type} [Fintype J] [Fintype A] [DecidableEq J]

def family (r : η' → WittVector p Ω) (t : J → A → Ω) : η' ⊕ J → WittVector p (A → Ω) :=
  Sum.elim (fun l => WittVector.map (Pi.constRingHom A Ω) (r l)) fun j => WittVector.teichmuller p (t j)

theorem normedDegree_eq_pow_div (hn : 0 < n) {ι : Type} (w : Var fun _ : ι => n) : dv p w = (p : ℝ) ^ w.1.2 / (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [dv, Nat.add_sub_cancel, pow_succ]
  field_simp

theorem trace_mem (hSL : SpanLaws) (hTB : TraceBound) [CharP K p] (hn : 0 < n) (r : η' → WittVector p Ω)
    (t : J → A → Ω) (e : A → Ω) (j₀ : J) (ht : ∀ a, t j₀ a = 1)
    (hchar : ∀ j k, (∏ a, (X - C (e a * t j a))).coeff k ∈ jetSpan p K n r (1 / (p : ℝ) ^ (n - 1)))
    (htr : ∀ μ : J → ℕ, (∀ j, μ j < Fintype.card A) →
      ∑ a, ∏ j, (e a * t j a) ^ μ j ∈ jetSpan p K n r (1 / (p : ℝ) ^ (n - 1)))
    (Q : O K fun _ : η' ⊕ J => n) (D : ℕ) (hQ : Q ∈ weightedDegreeLE p _ K 1 D) :
    ∑ a, e a ^ (p ^ (n - 1) * D) * ev K _ (family r t) Q a ∈ jetSpan p K n r (2 * D + 1 : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hι : (1 : ℝ) ≤ (p : ℝ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hι0 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by linarith
  set N := p ^ (n - 1) * D with hN
  let Bf : ℕ → Submodule K Ω := fun d => jetSpan p K n r (d / (p : ℝ) ^ (n - 1))
  have hBm : Monotone Bf := fun a b h => (hSL p K n η' Ω r).1 (by gcongr)
  have hB1 : (1 : Ω) ∈ Bf 0 := by simpa [Bf] using (hSL p K n η' Ω r).2.1
  have hBmul : ∀ a b, Bf a * Bf b ≤ Bf (a + b) := fun a b => Submodule.mul_le.2 fun y hy z hz => by
    simpa [Bf, add_div] using (hSL p K n η' Ω r).2.2.1 _ _ y z hy hz
  rw [Q.as_sum, map_sum]
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hdeg := mem_dLe.1 hQ m hm
  simp_rw [ev_monomial, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, mul_smul_comm, ← Finset.smul_sum]
  refine Submodule.smul_mem _ _ ?_
  by_cases hz : ∃ w ∈ m.support, w.1.1.isRight ∧ w.1.2 ≠ 0
  · obtain ⟨⟨⟨l | j, lv⟩, hl⟩, hw, h1, h2⟩ := hz
    · cases h1
    have h0 : ∀ a, ((family r t (Sum.inr j)).coeff lv a) ^ m ⟨(Sum.inr j, lv), hl⟩ = 0 := fun a => by
      simp [family, WittVector.teichmuller_coeff_pos p _ lv (Nat.pos_of_ne_zero h2),
        zero_pow (Finsupp.mem_support_iff.1 hw)]
    rw [Finset.sum_eq_zero fun a _ => by rw [Finset.prod_eq_zero hw (h0 a), mul_zero]]
    exact Submodule.zero_mem _
  push Not at hz
  set sL := m.support.filter fun w => w.1.1.isLeft
  set sR := m.support.filter fun w => ¬ w.1.1.isLeft
  let g : (Var fun _ : η' ⊕ J => n) → J := fun w => w.1.1.elim (fun _ => j₀) id
  let μ₀ : J → ℕ := fun j => ∑ w ∈ sR with g w = j, m w
  let kb : ℕ := ∑ w ∈ sL, m w * p ^ w.1.2
  let B : Ω := ∏ w ∈ sL, (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w
  have hμ₀ : ∑ j, μ₀ j = ∑ w ∈ sR, m w := Finset.sum_fiberwise sR g _
  have hdeg' : ((kb + ∑ j, μ₀ j : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ D := by
    refine le_trans (le_of_eq ?_) hdeg
    rw [deg_eq_sum, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft), hμ₀]
    simp only [kb, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Pi.one_apply, one_mul, normedDegree_eq_pow_div hn]; ring
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [Pi.one_apply, one_mul, normedDegree_eq_pow_div hn]
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · rw [hz _ (Finset.mem_filter.1 hw).1 rfl]; simp [div_eq_mul_inv]
  have hkN : kb + ∑ j, μ₀ j ≤ N := by
    have := (div_le_iff₀ hι0).1 hdeg'
    rw [hN]; exact_mod_cast (by linarith : ((kb + ∑ j, μ₀ j : ℕ) : ℝ) ≤ (p : ℝ) ^ (n - 1) * D)
  let μ : J → ℕ := fun j => μ₀ j + if j = j₀ then N - ∑ j, μ₀ j else 0
  have hμ : ∑ j, μ j = N := by
    simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have hB : B ∈ Bf kb := by
    have := prod_mem (K := K) (n := n) hSL (x := r) sL
      (fun w => (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w) (fun w => (m w : ℝ) * dv p w) fun w hw => by
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · have h := (hSL p K n η' Ω r).2.2.2.1 l lv hl
        rw [one_mul] at h
        exact pow_mem hSL h _
      · cases (Finset.mem_filter.1 hw).2
    refine mem_of_le hSL this (le_of_eq ?_)
    simp only [kb, normedDegree_eq_pow_div hn]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  have key := hTB K Ω Bf J A (fun j a => e a * t j a) hBm hB1 hBmul
    (fun j k => by simpa [Bf] using hchar j k) (fun μ hμ => by simpa [Bf] using htr μ hμ) B kb μ hB
  rw [hμ] at key
  have hsum : ∑ a, e a ^ N * ∏ w ∈ m.support, (family r t w.1.1).coeff w.1.2 a ^ m w =
      ∑ a, B * ∏ j, (e a * t j a) ^ μ j := Finset.sum_congr rfl fun a _ => by
    rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
    have hL : ∏ w ∈ sL, ((family r t w.1.1).coeff w.1.2 a) ^ m w = B :=
      Finset.prod_congr rfl fun w hw => by
        rcases w with ⟨⟨l | j, lv⟩, hl⟩
        · simp [family, WittVector.map_coeff]
        · cases (Finset.mem_filter.1 hw).2
    have hR : ∏ w ∈ sR, ((family r t w.1.1).coeff w.1.2 a) ^ m w = ∏ j, t j a ^ μ₀ j := by
      rw [← Finset.prod_fiberwise sR g]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
      rcases w with ⟨⟨l | j', lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw1).2 rfl).elim
      · obtain rfl : lv = 0 := hz _ (Finset.mem_filter.1 hw1).1 rfl
        obtain rfl : j' = j := hw2
        simp [family]
    rw [hL, hR]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμ]
    rw [mul_left_comm]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = j₀
    · subst hj; simp [ht]
    · simp [μ, hj]
  rw [hsum]
  refine mem_of_le hSL key ?_
  rw [div_le_iff₀ hι0]
  have h1 : ((kb : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_right _ _) hkN
  have h2 : (N : ℝ) = (p : ℝ) ^ (n - 1) * D := by rw [hN]; push_cast; ring
  push_cast
  nlinarith

end trace

section vectors
variable {p : ℕ} [Fact p.Prime] {Ω A : Type} [CommRing Ω]

def ofFun (w : A → WittVector p Ω) : WittVector p (A → Ω) := WittVector.mk p fun j a => (w a).coeff j

def proj (a : A) : WittVector p (A → Ω) →+* WittVector p Ω := WittVector.map (Pi.evalRingHom (fun _ : A => Ω) a)

theorem proj_ofFun (w : A → WittVector p Ω) (a : A) : proj a (ofFun w) = w a := by
  ext j; simp [proj, ofFun, WittVector.map_coeff]

theorem proj_comp_const (a : A) : (proj (p := p) a).comp (WittVector.map (Pi.constRingHom A Ω)) = RingHom.id _ :=
  RingHom.ext fun w => by ext j; simp [proj, WittVector.map_coeff]

theorem proj_teich (a : A) (f : A → Ω) : proj a (WittVector.teichmuller p f) = WittVector.teichmuller p (f a) :=
  WittVector.map_teichmuller _ _ _

theorem coeff_apply (w : WittVector p (A → Ω)) (j : ℕ) (a : A) : w.coeff j a = (proj a w).coeff j := by
  simp [proj, WittVector.map_coeff]

theorem ext_proj {w w' : WittVector p (A → Ω)} (h : ∀ a, proj a w = proj a w') : w = w' :=
  WittVector.ext fun j => funext fun a => by rw [coeff_apply, coeff_apply, h]

theorem proj_eval (a : A) (P : (WittVector p Ω)[X]) (w : WittVector p (A → Ω)) :
    proj a ((P.map (WittVector.map (Pi.constRingHom A Ω))).eval w) = P.eval (proj a w) := by
  rw [← eval_map_apply, Polynomial.map_map, proj_comp_const, Polynomial.map_id]

theorem ev_apply {K : Type} [Field K] [Algebra K Ω] {ι : Type} {dep : ι → ℕ} (F : Pt p ι (A → Ω)) (Q : O K dep)
    (a : A) : ev K dep F Q a = ev K dep (fun l => proj a (F l)) Q := by
  have : (Pi.evalAlgHom K (fun _ : A => Ω) a).comp (ev K dep F) = ev K dep (fun l => proj a (F l)) :=
    MvPolynomial.algHom_ext fun v => by simp [ev, coeff_apply]
  exact DFunLike.congr_fun this Q

end vectors

theorem coeff_zero_pow {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (w : WittVector p R) (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := map_pow WittVector.constantCoeff w m

theorem coeff_zero_mem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
    (hn : 0 < n) {x : η → WittVector p S} {w : WittVector p S} (h : InSpan p K n x 1 w) :
    w.coeff 0 ∈ jetSpan p K n x (1 / (p : ℝ) ^ (n - 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have := h 0 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (1 : ℝ) * p ^ (0 + 1) / p ^ (m + 1) = 1 / p ^ (m + 1 - 1) := by
    rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  rw [e] at this; exact this

theorem pow_mul_inv {p : ℕ} [Fact p.Prime] (n : ℕ) : ((p ^ (n - 1) : ℕ) : ℝ) * (1 / (p : ℝ) ^ (n - 1)) = 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  push_cast; field_simp

theorem natDegree_lagrange_le {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) :
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_erase_le).trans (Finset.card_univ (α := ι)).le

theorem natDegree_prod_le_card {R ι : Type} [CommRing R] [Fintype ι] (θ : ι → R) :
    (∏ σ, (X - C (θ σ))).natDegree ≤ Fintype.card ι :=
  (natDegree_prod_le _ _).trans <| (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by simp

end AbcNumberFields.SharpDiscriminant.Loc.SplitPointIdentityOf

namespace AbcNumberFields.SharpDiscriminant.Loc
open Polynomial AbcFoundations.WittJets.WittPolynomials AbcNumberFields.V.Cover AbcNumberFields.SharpDiscriminant.Loc.SplitPointIdentityOf

theorem splitPointIdentityOf_alt : SplitPointIdentityOf := by
  intro hSL hRJ hCI hLag hTB δ n
  obtain ⟨c₁, hc₁⟩ := hRJ δ 2 n
  obtain ⟨c₂, hc₂⟩ := hRJ 1 (3 + δ * c₁) n
  refine ⟨c₂ + 1, ?_⟩
  intro p _ K Ω _ _ _ _ κ₀ k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE hOk hvp hforms hRk hRκ hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set vp0 := T.vp.coeff 0 with hvp0
  set k₂ := k2 (c₂ + 1) κ₀ k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.coefficientMap₄ a] (Sum.elim (T.y · a) fun v => ![T.th v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := family r t
  let u : A → Ω := fun _ => vp0⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, InSpan p K n x 1 (x l) := (hSL p K n _ _ x).2.2.2.1
  have hx' : ∀ o, InSpan p K n x' 1 (x' o) := (hSL p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, InSpan p K n x' c a → InSpan p K n x' c' b →
      InSpan p K n x' (c + c' : ℕ) (a * b) := (hSL p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, InSpan p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have hteich : ∀ j, InSpan p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : InSpan p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, InSpan p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * vp0⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (hteich j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => ofFun fun a => T.th i (T.s i a)
  have hpΘ : ∀ i a, proj a (Θ i) = T.th i (T.s i a) := fun i a => proj_ofFun _ a
  have hder : ∀ i τ, (derivative (∏ σ, (X - C (T.th i σ)))).eval (T.th i τ) = T.g' i τ := fun i τ => by
    have := hLag _ _ (T.th i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, Tab.g', ← this]
    simp
  have hΘ : ∀ i, InSpan p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.th i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * vp0⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((natDegree_prod_le_card _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := hforms (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact inSpan_mono hSL (hconst l) (by norm_num)
    · refine ext_proj fun a => ?_
      rw [proj_eval, map_zero, hpΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (hOk.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeff_apply, derivative_map, proj_eval, hpΘ, hder]
      show (T.ia i a).coeff 0 * vp0⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact inSpan_mono hSL (hteich (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let lagW : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.lag i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (lagW i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (lagW i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => ofFun fun a => T.z i (T.s i a)
  have hpZ : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => proj_ofFun _ a
  have hpL' : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval, hpΘ]; exact hLag _ _ (T.th i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval, hpΘ]; exact hLag _ _ (T.th i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, InSpan p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    inSpan_eval hSL x' _ (natDegree_map_le.trans ((natDegree_lagrange_le _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := hforms (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, InSpan p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    inSpan_eval hSL x' _ (natDegree_map_le.trans ((natDegree_lagrange_le _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := hforms (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hZ : ∀ i, InSpan p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = vp0 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (hOk.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * vp0⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact inSpan_mono hSL (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact inSpan_mono hSL (((hSL p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact inSpan_mono hSL (inSpan_zero hSL x' 0) (by push_cast; positivity)
    · refine ext_proj fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, hpL', hpL, hpZ]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeff_apply, hpL', WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * vp0⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * vp0⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeff_apply (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * vp0⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * vp0⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * vp0⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact inSpan_mono hSL (hmul' _ _ _ _ (hinv _) (inSpan_teich (hL i))) (by push_cast; linarith)
    · exact inSpan_mono hSL (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have hv : InSpan p K n x 1 (WittVector.teichmuller p fun _ : A => vp0) := hx (.inr (.inl 1))
  have hclear := clear_mem hSL hCI hn x (fun _ => vp0) u (funext fun _ => mul_inv_cancel₀ hvp) hv Y (fun j => hx _)
    Z c₂ hZ R k κ₀ hRk hRκ
  have hqu := pow_mem hSL (coeff_zero_mem hn (hx (.inr (.inl 2)))) q
  have hvv := pow_mem hSL (coeff_zero_mem hn hv) (κ₀ * q)
  rw [pow_mul_inv] at hqu
  rw [Nat.cast_mul, mul_assoc, pow_mul_inv, mul_one] at hvv
  have hW := (hSL p K n _ _ x).2.2.1 _ _ _ _ ((hSL p K n _ _ x).2.2.1 _ _ _ _ hqu hvv) hclear
  obtain ⟨QW, hQW, hWeq⟩ := Submodule.mem_map.1 (mem_of_le hSL hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, k2]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) κ₀,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * κ₀)]))
  have hWa : ∀ a, ev K _ x QW a = (T.coefficientMap₄ a).coeff 0 ^ q * vp0 ^ (κ₀ * q) * (vp0 ^ (c₂ * κ₀ * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun hWeq a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ev_apply]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, family, proj_teich, t, st]
    · exact hpZ i a
  have htrace := trace_mem hSL hTB hn r t (fun a => (T.ep a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := hforms (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have hmap : (∏ a, (X - C (T.yy j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.ep a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← hmap, coeff_map, ← hl]
      exact coeff_zero_mem hn ((hSL p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := hforms (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.ep a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.yy j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeff_zero_mem hn ((hSL p K n _ _ r).2.2.2.1 l)) QW k₂ hQW
  obtain ⟨l₀, hl₀⟩ := hforms (Or.inl rfl)
  have hnv := pow_mem hSL (coeff_zero_mem hn ((hSL p K n _ _ r).2.2.2.1 l₀)) q
  rw [pow_mul_inv, hl₀] at hnv
  refine ⟨T.nv.coeff 0 ^ q * ∑ a, (T.ep a).coeff 0 ^ (q * k₂) * ev K _ x QW a,
    mem_of_le hSL ((hSL p K n _ _ r).2.2.1 _ _ _ _ hnv htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.coefficientMap₄ a).coeff 0 * T.β.coeff 0 * vp0 ^ ((c₂ + 1) * κ₀ + 1) := fun a => by
    rw [← (hOk.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_zero_pow]
  have hvpsum : vp0 = T.nv.coeff 0 * ∑ a, (T.ep a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff hOk.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * vp0 ^ q * ev K _ x QW a := fun a => by
    rw [hWa a, hc₀ a, hbe a]
    ring
  have hfrob : (∑ a, (T.ep a).coeff 0 ^ k₂) ^ q = ∑ a, (T.ep a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * vp0 ^ q = c₀ * (T.nv.coeff 0 ^ q * ∑ a, (T.ep a).coeff 0 ^ (q * k₂)) by
    rw [hvpsum, mul_pow, hfrob]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

end AbcNumberFields.SharpDiscriminant.Loc
