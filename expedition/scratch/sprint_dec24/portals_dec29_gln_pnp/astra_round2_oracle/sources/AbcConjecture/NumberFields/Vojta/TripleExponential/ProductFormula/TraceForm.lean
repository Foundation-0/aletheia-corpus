module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula
import AbcConjecture.NumberFields.Vojta.Cover.JetSpans
import AbcConjecture.NumberFields.Vojta.Cover.ClearDenominator
import AbcConjecture.NumberFields.Vojta.Cover.PowerSums

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials Polynomial AbcNumberFields.V.Cover

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem inSpan_mono (hL : SpanLaws) {c c' : ℝ} {a : WittVector p S} (h : InSpan p K n x c a)
    (hc : c ≤ c') : InSpan p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem inSpan_mono_nat (hL : SpanLaws) {c c' : ℕ} {a : WittVector p S} (h : InSpan p K n x c a)
    (hc : c ≤ c') : InSpan p K n x c' a :=
  inSpan_mono hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem inSpan_zero (c : ℝ) : InSpan p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem inSpan_gen (hL : SpanLaws) (l : η) : InSpan p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem inSpan_int (hL : SpanLaws) (c : ℕ) (m : ℤ) : InSpan p K n x c (m : WittVector p S) :=
  inSpan_mono hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem inSpan_add (hL : SpanLaws) {c : ℕ} {a b : WittVector p S} (ha : InSpan p K n x c a)
    (hb : InSpan p K n x c b) : InSpan p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem inSpan_neg (hL : SpanLaws) {c : ℕ} {a : WittVector p S} (ha : InSpan p K n x c a) :
    InSpan p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem inSpan_mul (hL : SpanLaws) {c c' : ℕ} {a b : WittVector p S} (ha : InSpan p K n x c a)
    (hb : InSpan p K n x c' b) : InSpan p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem inSpan_sum (hL : SpanLaws) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, InSpan p K n x c (f i)) : InSpan p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (InSpan p K n x c) (fun _ _ => inSpan_add hL) (inSpan_zero _) h

private theorem inSpan_pow (hL : SpanLaws) {c : ℕ} {a : WittVector p S} (ha : InSpan p K n x c a) (m : ℕ) :
    InSpan p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using inSpan_int hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact inSpan_mul hL ih ha

private theorem inSpan_eval (hL : SpanLaws) {c D : ℕ} (q : (WittVector p S)[X]) (θ : WittVector p S)
    (hq : ∀ m, InSpan p K n x c (q.coeff m)) (hθ : InSpan p K n x c θ) (hD : q.natDegree ≤ D) :
    InSpan p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine inSpan_sum hL _ _ fun m hm => inSpan_mono_nat hL (inSpan_mul hL (hq m) (inSpan_pow hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem inSpan_teichmuller {c : ℝ} {a : WittVector p S} (h : InSpan p K n x c a) :
    InSpan p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem constantCoeff_eq {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem pow_coeff_zero {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← constantCoeff_eq, map_pow, constantCoeff_eq]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev diag : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeff_apply (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem ext_proj {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeff_apply, coeff_apply, h]

private theorem proj_diag (i : Fin N) (a : WittVector p Ω) : proj i (diag a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_mk (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_eval (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map diag).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (diag (p := p) (Ω := Ω) (N := N)) = RingHom.id _ := RingHom.ext (proj_diag i)
  rw [this, Polynomial.map_id]

private theorem eval_coeff_zero (q : (WittVector p Ω)[X]) {a b : WittVector p Ω} (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← constantCoeff_eq a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← constantCoeff_eq b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem sum_coeff_zero_apply {M : ℕ} (c : Fin (M + 1) → WittVector p Ω) (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), diag (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← constantCoeff_eq, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, constantCoeff_eq, constantCoeff_eq, WittVector.map_coeff]
  rfl

end Roots

private theorem solve_linear {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F) (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring


section Bounds

private theorem cube_le_of_polyDominating {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (x : ℕ) : (x + 2) ^ 3 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  have h3 : 3 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2)
  calc (x + 2) ^ 3 ≤ (a + x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

private theorem add_two_le_of_polyDominating {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (x : ℕ) : x + 2 ≤ G x :=
  le_trans (Nat.le_self_pow (by norm_num) _) (cube_le_of_polyDominating hG x)

private theorem le_iterate_of_polyDominating {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (i x : ℕ) : x ≤ G^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (Nat.le_add_right _ 2) (add_two_le_of_polyDominating hG _))

private theorem exponent_add_degree_le {a : ℕ} {G G' : ℕ → ℕ} (hS : Step a G G') {N M k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)))) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + k) := by
  obtain ⟨hG, hG'⟩ := hS
  have hc := cube_le_of_polyDominating hG
  have hx := add_two_le_of_polyDominating hG
  set b := N + M + k with hb
  set y₁ := G b
  set y₂ := G y₁
  set y₃ := G y₂
  set y₄ := G y₃
  have e₁ := hx b
  have e₂ := hx y₁
  have e₃ := hx y₂
  have e₄ := hx y₃
  have hc₂ : c₂ ≤ y₂ := h₂.trans (hG.1 (by omega))
  have ht : 1 + (1 + M * c₂ + M * (N + 2)) ≤ y₃ := by
    have hM : M ≤ y₂ := by omega
    have hN : N + 2 ≤ y₂ := by omega
    have m₁ : M * c₂ ≤ y₂ * y₂ := Nat.mul_le_mul hM hc₂
    have m₂ : M * (N + 2) ≤ y₂ * y₂ := Nat.mul_le_mul hM hN
    have hcube := hc y₂
    nlinarith
  have hc₄ : c₄ ≤ y₄ := h₄.trans (hG.1 ht)
  have hfin : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G y₄ := by
    have hk : k ≤ y₄ := by omega
    have hN : N + 4 ≤ y₄ + 4 := by omega
    have m₁ : c₄ * k ≤ y₄ * y₄ := Nat.mul_le_mul hc₄ hk
    have m₂ : (N + 4) * (c₄ * k + 1) ≤ (y₄ + 4) * (y₄ * y₄ + 1) := Nat.mul_le_mul hN (by omega)
    have hcube := hc y₄
    nlinarith
  have h5 : G y₄ = G^[5] b := rfl
  have h9 : G^[5] b ≤ G^[9] b := by
    rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 5 (le_iterate_of_polyDominating hG 4 b)
  rw [h5] at hfin
  exact hfin.trans (h9.trans (hG' b))

end Bounds

theorem traceImplicitOf_holds : TraceImplicitOf := by
  intro a G G' hS hR N M n k hna hn
  obtain ⟨c₂, hc₂le, hc₂⟩ := hR N 2 n hna
  obtain ⟨c₄, hc₄le, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n hna
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), exponent_add_degree_le hS hc₂le hc₄le, Nat.succ_pos _, ?_⟩
  intro p hp K hK hKp η ζ Ω hΩ hKΩ x ε Z b R hw hx hZ hRk
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have hgN : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin N → Ω, v = fun i => (weight ε i).coeff 0 := ⟨_, rfl⟩
  have hvde : ∀ i, v i = d i * e i := fun i => by
    simp only [hv, hd, he, weight, ← hg, WittVector.mul_coeff_zero]
  have hv0 : ∀ i, v i ≠ 0 := fun i => by rw [hv]; exact hw i
  have hd0 : ∀ i, d i ≠ 0 := fun i => by
    have h := hv0 i; rw [hvde i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := hv0 i; rw [hvde i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, hu₀]; exact mul_inv_cancel₀ (hv0 i)
  have hcoef : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, InSpan p K n F ((1 : ℕ) : ℝ) (diag (x l))) →
        ∀ m, InSpan p K n F ((1 : ℕ) : ℝ) ((g.map diag).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [hgN] at h
      rw [hm, h1, map_one]
      simpa using inSpan_int (K := K) (n := n) (x := F) spanLaws 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (hgN ▸ hm), map_zero]; exact inSpan_zero _
  have hdcoef : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, InSpan p K n F ((1 : ℕ) : ℝ) (diag (x l))) →
        ∀ m, InSpan p K n F ((1 : ℕ) : ℝ) (((derivative g).map diag).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : InSpan p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using inSpan_int (K := K) (n := n) (x := F) spanLaws 0 (m + 1)
    simpa using inSpan_mul spanLaws (hcoef F hF (m + 1)) h1
  have hĝN : (g.map (diag (N := N))).natDegree ≤ N := natDegree_map_le.trans hgN.le
  have hdN : ((derivative g).map (diag (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [hgN]; exact Nat.sub_le N 1))
  have hPin : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      InSpan p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, InSpan p K n F ((1 : ℕ) : ℝ) (diag (x l))) →
          InSpan p K n F ((N + 1) * 1 : ℕ) (((derivative g).map diag).eval (WittVector.teichmuller p e)) :=
    fun F he' hF => inSpan_eval spanLaws _ _ (hdcoef F hF) he' hdN
  have hPd : (((derivative g).map diag).eval (WittVector.teichmuller p e)).coeff 0 = d := funext fun i => by
    rw [coeff_apply, proj_eval]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact eval_coeff_zero _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map diag).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, hPd, WittVector.teichmuller_coeff_zero]
    funext i; exact (hvde i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => diag (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have g₁e : InSpan p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := inSpan_gen spanLaws none
  have g₁x : ∀ l, InSpan p K n F₁ ((1 : ℕ) : ℝ) (diag (x l)) := fun l => inSpan_gen spanLaws (some l)
  have g₂u : InSpan p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := inSpan_gen spanLaws none
  have g₂e : InSpan p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := inSpan_gen spanLaws (some none)
  have g₂x : ∀ l, InSpan p K n F₂ ((1 : ℕ) : ℝ) (diag (x l)) := fun l => inSpan_gen spanLaws (some (some l))
  have hv₁ : InSpan p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := inSpan_teichmuller (inSpan_mul spanLaws (hPin F₁ g₁e g₁x) g₁e)
    rw [hΛ] at h
    exact inSpan_mono_nat spanLaws h (by omega)
  set Iv := ((derivative g).map diag).eval (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with hIv
  have hI : InSpan p K n F₂ ((N + 2 : ℕ) : ℝ) Iv :=
    inSpan_mono_nat spanLaws (inSpan_mul spanLaws (hPin F₂ g₂e g₂x) g₂u) (by omega)
  have hI0 : Iv.coeff 0 = fun i => (e i)⁻¹ := by
    rw [hIv, WittVector.mul_coeff_zero, hPd, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, hu₀]
    rw [hvde i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hd0 i), one_mul]
  set εh : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with hεh
  have hε0 : εh.coeff 0 = e := by rw [hεh, WittVector.coeff_mk, he]
  have hεd : (((derivative g).map diag).eval εh).coeff 0 = d := funext fun i => by
    rw [coeff_apply, proj_eval, hεh, proj_mk, hd]
  have hεc : InSpan p K n F₂ c₂ εh := by
    refine hc₂ p K _ _ F₂ (g.map diag) εh (e * u₀) hĝN
      (fun m => inSpan_mono_nat spanLaws (hcoef F₂ g₂x m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine ext_proj fun i => ?_
      rw [proj_eval, hεh, proj_mk, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, hεd]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, hu₀]
      rw [hvde i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hd0 i)]
    · rw [hε0]; exact inSpan_mono_nat spanLaws g₂e (by norm_num)
    · rw [map_mul]; exact inSpan_mono_nat spanLaws (inSpan_mul spanLaws g₂e g₂u) (by norm_num)
  set Zh : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j with hZh
  have hZ0 : ∀ w, (∑ j : Fin (M + 1), diag (x (b w j)) * Iv ^ (j : ℕ)).coeff 0 = (Zh w).coeff 0 := fun w => by
    funext i
    rw [sum_coeff_zero_apply, hI0]
    simp only [hZh, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (hZ i w)
    simp only [map_mul, map_pow, map_sum, constantCoeff_eq] at hz
    exact solve_linear _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, InSpan p K n F₂ c₄ (Zh w) := fun w => by
    have hA : InSpan p K n F₂ (M * c₂ : ℕ) (εh ^ M) := inSpan_pow spanLaws hεc M
    have hB : InSpan p K n F₂ (1 + M * c₂ : ℕ) (-(∑ j : Fin (M + 1), diag (x (b w j)) * εh ^ (M - j))) :=
      inSpan_neg spanLaws (inSpan_sum spanLaws _ _ fun j _ => inSpan_mono_nat spanLaws
        (inSpan_mul spanLaws (g₂x _) (inSpan_pow spanLaws hεc (M - j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : InSpan p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), diag (x (b w j)) * Iv ^ (j : ℕ)) :=
      inSpan_sum spanLaws _ _ fun j _ => inSpan_mono_nat spanLaws
        (inSpan_mul spanLaws (g₂x _) (inSpan_pow spanLaws hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (εh ^ M) * X + C (-(∑ j : Fin (M + 1), diag (x (b w j)) * εh ^ (M - j))))
      (Zh w) ((Iv ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine inSpan_add spanLaws ?_ ?_
      · split_ifs
        · exact inSpan_mono_nat spanLaws hA ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _))
        · exact inSpan_zero _
      · split_ifs
        · exact inSpan_mono_nat spanLaws hB (Nat.le_add_right _ _)
        · exact inSpan_zero _
    · refine ext_proj fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, hεh, hZh, proj_mk, proj_diag]
      rw [hZ i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [pow_coeff_zero, pow_coeff_zero, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hZ0 w]
      exact inSpan_mono_nat spanLaws (inSpan_teichmuller hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact inSpan_mono_nat spanLaws (inSpan_teichmuller (inSpan_pow spanLaws hI M)) (Nat.le_add_left _ _)
  have hevZ : ev K (fun _ : ζ => n) Zh R = fun i => ev K _ (Z i) R := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ Zh R) = ev K _ (Z i) R
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun i => ev K _ (Z i) R : Fin N → Ω) ∈ jetSpan p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (spanLaws p K n _ _ F₂).2.2.2.2.2.2.2 ζ Zh c₄ k hZc (Submodule.mem_map_of_mem hRk)
    rw [AlgHom.toLinearMap_apply, hevZ] at h
    exact (spanLaws p K n _ _ F₂).1 (by push_cast; linarith) h
  have hcl := clearInverse p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _ hmem
  have hcoefP : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, constantCoeff_eq]
  have hfin := powerSums p K n N η Ω x e _ hn hcoefP _ hcl
  have key : ∑ i, (weight ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun i => ev K _ (Z i) R : Fin N → Ω) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul, pow_coeff_zero, hv]
  rw [key]
  exact hfin

end AbcNumberFields.V.Four
