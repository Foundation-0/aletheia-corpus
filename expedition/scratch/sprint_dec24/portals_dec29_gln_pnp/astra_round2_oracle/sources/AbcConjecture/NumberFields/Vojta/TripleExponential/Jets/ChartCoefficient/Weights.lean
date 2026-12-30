module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcFoundations.WittJets.WittPolynomials
open AbcNumberFields.SharpDiscriminant.Core (Eqn)
open AbcNumberFields.SharpDiscriminant.Rat (Jet)

section Above
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]

private lemma Above.mul {a b : ℕ} {P P' : O S fun _ : κ => m + 1} (hP : Above p m a P)
    (hP' : Above p m b P') : Above p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

private lemma Above.pow {a : ℕ} {P : O S fun _ : κ => m + 1} (hP : Above p m a P) (n : ℕ) :
    Above p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP

end Above

namespace ChartCoefficient

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]

def monoWeight (p : ℕ) (m : ℕ) {κ : Type} (a : Mon fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : Var fun _ : κ => m + 1 => levelWeight p m v.1.2) a

def highIdeal (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (O S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < monoWeight p m a})

lemma levelWeight_pos (v : Var fun _ : κ => m + 1) : 0 < levelWeight p m v.1.2 := by
  have hv := v.2
  unfold levelWeight
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at hv; omega)

lemma monoWeight_pos {a : Mon fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < monoWeight p m a := by
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.mp ha
  unfold monoWeight
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • levelWeight p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hv))
  exact Nat.mul_pos (Nat.pos_of_ne_zero hv) (levelWeight_pos v)

omit [Fact p.Prime] in
lemma mem_highIdeal {w : ℕ} {P : O S fun _ : κ => m + 1} :
    P ∈ highIdeal p m κ S w ↔ ∀ a ∈ P.support, w < monoWeight p m a := by
  unfold highIdeal
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine lt_of_lt_of_le hb ?_
  unfold monoWeight
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

omit [Fact p.Prime] in
lemma coeff_eq_zero_of_mem_highIdeal {w : ℕ} {P : O S fun _ : κ => m + 1}
    (hP : P ∈ highIdeal p m κ S w) {I : Mon fun _ : κ => m + 1} (hI : monoWeight p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (mem_highIdeal.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)

lemma above_one_of_constantCoeff {P : O S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    Above p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact monoWeight_pos this

lemma pow_mem_highIdeal {P : O S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ highIdeal p m κ S w := by
  rw [mem_highIdeal]
  intro a ha
  have := (above_one_of_constantCoeff (p := p) (m := m) hP).pow (w + 1) a ha
  unfold monoWeight
  omega

lemma coeff_mul_of_above {w : ℕ} {F : O S fun _ : κ => m + 1} (hF : Above p m w F)
    (c : O S fun _ : κ => m + 1) {I : Mon fun _ : κ => m + 1} (hI : monoWeight p m I = w) :
    (c * F).coeff I = constantCoeff c * F.coeff I := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, I)]
  · simp [constantCoeff_eq]
  · rintro ⟨α, β⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hα : α ≠ 0 := by
      rintro rfl
      exact hne (by simp at hab; simp [hab])
    have hβ : F.coeff β = 0 := by
      by_contra h
      have h1 := hF β (mem_support_iff.mpr h)
      have h2 := monoWeight_pos (p := p) (m := m) hα
      have h3 : monoWeight p m I = monoWeight p m α + monoWeight p m β := by
        rw [← hab]; unfold monoWeight; rw [map_add]
      unfold monoWeight at h1 h2 h3 hI
      omega
    rw [hβ, mul_zero]
  · intro h; exact absurd (by simp) h

end Weights

section Cancel
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ Ω : Type} [Field Ω]

lemma isUnit_mk_of_constantCoeff {w : ℕ} {b : O Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (highIdeal p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (highIdeal p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (highIdeal p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact pow_mem_highIdeal (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

lemma coeff_cancel {w : ℕ} {F G a b : O Ω fun _ : κ => m + 1} (hF : Above p m w F)
    (h : Ideal.Quotient.mk (highIdeal p m κ Ω w) (a * F) =
      Ideal.Quotient.mk (highIdeal p m κ Ω w) (b * G))
    (hb : constantCoeff b ≠ 0) {I : Mon fun _ : κ => m + 1} (hI : monoWeight p m I = w) :
    constantCoeff a * F.coeff I = constantCoeff b * G.coeff I := by
  set mk := Ideal.Quotient.mk (highIdeal p m κ Ω w)
  obtain ⟨b', hb'⟩ : ∃ b', mk (b * b') = 1 := by
    obtain ⟨v, hv⟩ := (isUnit_mk_of_constantCoeff (p := p) (w := w) hb).exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b', by rw [map_mul, hv]⟩
  have hG : mk G = mk ((b' * a) * F) := by
    calc mk G = mk (b * b') * mk G := by rw [hb', one_mul]
    _ = mk b' * mk (b * G) := by simp only [map_mul]; ring
    _ = mk b' * mk (a * F) := by rw [h]
    _ = mk ((b' * a) * F) := by simp only [map_mul]; ring
  have hcoeff : G.coeff I = ((b' * a) * F).coeff I := by
    have h1 := coeff_eq_zero_of_mem_highIdeal (Ideal.Quotient.eq.mp hG) (le_of_eq hI)
    rwa [coeff_sub, sub_eq_zero] at h1
  have hconst : constantCoeff b * constantCoeff b' = 1 := by
    have h1 : constantCoeff (b * b' - 1) = 0 := by
      rw [constantCoeff_eq]
      exact coeff_eq_zero_of_mem_highIdeal (Ideal.Quotient.eq.mp (hb'.trans (map_one mk).symm))
        (by simp [monoWeight])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    exact h1
  rw [hcoeff, coeff_mul_of_above hF _ hI, map_mul]
  linear_combination (-(constantCoeff a * F.coeff I)) * hconst

end Cancel

section Witt
variable {p : ℕ} [Fact p.Prime]

lemma eqn_iff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    Eqn n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] in
lemma ev_congr {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : Pt p ι S} (h : ∀ l, Eqn (m + 1) (x l) (x' l)) (Q : O K fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)

lemma ev_map {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : Pt p ι S) (Q : O K dep) :
    f (ev K dep x Q) = ev K dep (Pt.map f.toRingHom x) Q := by
  unfold ev Pt.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

def deform (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (O S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * uni p (fun _ : μ => m + 1) S k

def linZero (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    O S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := Var fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩

lemma constantCoeff_linZero (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (linZero m c) = 0 := by
  unfold linZero
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]

def truncInv (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    O S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-linZero m c) ^ i

lemma map_linZero (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (linZero m c) = linZero m (f ∘ c) := by
  simp only [linZero, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)

lemma map_truncInv (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (truncInv m w t c) = truncInv m w (f t) (f ∘ c) := by
  unfold truncInv
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, map_linZero]

variable (p) in
def chartArgs (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    Pt p (Option ι ⊕ ι) (O S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (deform m u (y none))
      fun l => deform m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (truncInv m w (t l) (y (some l)))

lemma map_uni {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (uni p dep S k) = uni p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [uni, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _

lemma map_deform (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (deform m a c) = deform m (WittVector.map f a) (f ∘ c) := by
  unfold deform
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, map_uni, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]

lemma map_chartArgs (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S)
    (y : Option ι → μ → S) :
    Pt.map (MvPolynomial.map f) (chartArgs p m w u u' t y) =
      chartArgs p m w (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t)
        (fun o a => f (y o a)) := by
  funext z
  rcases z with (_ | l) | l
  · simp [Pt.map, chartArgs, map_deform]; rfl
  · simp [Pt.map, chartArgs, map_deform, WittVector.map_coeff, Function.comp_def]
  · change WittVector.map _ (WittVector.teichmuller p _) = WittVector.teichmuller p _
    rw [WittVector.map_teichmuller, map_truncInv]
    rfl

lemma deform_congr (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : Eqn (m + 1) a a') (c : μ → S) : Eqn (m + 1) (deform m a c) (deform m a' c) := by
  have hC : Eqn (m + 1) (WittVector.map (C : S →+* O S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [eqn_iff] at hC ⊢
  unfold deform
  rw [map_add, map_add, hC]

lemma ev_chartArgs_congr {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
    [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : Eqn (m + 1) u v)
    (hu' : ∀ l, Eqn (m + 1) (u' l) (v' l)) (h0 : ∀ l, (u' l).coeff 0 = (v' l).coeff 0) (t : ι → S)
    (y : Option ι → μ → S) (R : O K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (chartArgs p m w u u' t y) R = ev K _ (chartArgs p m w v v' t y) R := by
  apply ev_congr
  rintro ((_ | l) | l)
  · exact deform_congr m hu _
  · simp only [chartArgs, Sum.elim_inl, Option.elim, h0]
    exact deform_congr m (hu' l) _
  · exact fun _ _ => rfl

lemma deform_coeff_zero (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (deform m a c).coeff 0 = C (a.coeff 0) + linZero m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : deform m a c = deform m a c)
  simp only [deform, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, uni, linZero]

end Witt

end ChartCoefficient

end AbcNumberFields.V.Four
