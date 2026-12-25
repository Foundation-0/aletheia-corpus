import Conjectures.RandomClusterRegular.TwoSpin
import Conjectures.RandomClusterRegular.Activities
import Mathlib.Analysis.Convex.Deriv

/-!
# The free energy of the two-spin model and the range `(x - 1)(y - 1) ≥ 2`
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset MeasureTheory
open scoped Classical Topology

namespace RandomClusterRegular

/-! ## The tree fixed point -/

noncomputable def lstar (K lam : ℝ) (d : ℕ) : ℝ := ⨆ R, itG K lam d 1 R

section Fixed

variable {K lam : ℝ} {d : ℕ}

lemma itG_le (hK : 1 ≤ K) (hl : 0 ≤ lam) {x0 : ℝ} (h0 : 0 ≤ x0) (h1 : x0 ≤ K) (R : ℕ) :
    itG K lam d x0 R ≤ K := by
  cases R with
  | zero => exact h1
  | succ R => exact Gm_le hK (mul_nonneg hl (pow_nonneg (itG_nonneg hK hl h0 _) _))

lemma itG_mono_start (hK : 1 ≤ K) (hl : 0 ≤ lam) {x y : ℝ} (x0 : 0 ≤ x) (h : x ≤ y) (R : ℕ) :
    itG K lam d x R ≤ itG K lam d y R := by
  induction R with
  | zero => exact h
  | succ R ih =>
    have := itG_nonneg (d := d) hK hl x0 R
    exact Gm_mono hK (mul_nonneg hl (pow_nonneg this _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this ih _) hl)

lemma one_le_itG (hK : 1 ≤ K) (hl : 1 ≤ lam) {x0 : ℝ} (h0 : 1 ≤ x0) (R : ℕ) :
    1 ≤ itG K lam d x0 R := by
  induction R with
  | zero => exact h0
  | succ R ih => exact one_le_Gm hK (one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ ih))

lemma itG_lo_mono (hK : 1 ≤ K) (hl : 1 ≤ lam) : Monotone (itG K lam d 1) := by
  have l0 : 0 ≤ lam := by linarith
  refine monotone_nat_of_le_succ fun R => ?_
  induction R with
  | zero => exact one_le_itG hK hl le_rfl 1
  | succ R ih =>
    have := itG_nonneg (d := d) hK l0 zero_le_one R
    exact Gm_mono hK (mul_nonneg l0 (pow_nonneg this _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this ih _) l0)

lemma itG_hi_anti (hK : 1 ≤ K) (hl : 1 ≤ lam) : Antitone (itG K lam d K) := by
  have l0 : 0 ≤ lam := by linarith
  have K0 : 0 ≤ K := by linarith
  refine antitone_nat_of_succ_le fun R => ?_
  induction R with
  | zero => exact itG_le hK l0 K0 le_rfl 1
  | succ R ih =>
    have := itG_nonneg (d := d) hK l0 K0 (R + 1)
    exact Gm_mono hK (mul_nonneg l0 (pow_nonneg this _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this ih _) l0)

/-- The fixed point of the tree recursion is unique when the field is positive. -/
lemma fixed_unique (hK : 1 < K) (hl : 1 < lam) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (fa : Gm K (lam * a ^ (d - 1)) = a) (fb : Gm K (lam * b ^ (d - 1)) = b) : a = b := by
  have K0 : (0 : ℝ) < K := by linarith
  have l0 : (0 : ℝ) < lam := by linarith
  set c : ℝ := ((d - 1 : ℕ) : ℝ) with hc
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  set r : ℝ → ℝ := fun u => Real.exp (Real.log lam + c * u) with hr
  set g : ℝ → ℝ := fun u => Real.log (1 + K * r u) - Real.log (K + r u) - u with hg
  set g' : ℝ → ℝ := fun u => c * ((K * r u) / (1 + K * r u) - r u / (K + r u)) - 1 with hg'
  have r0 : ∀ u, 0 < r u := fun u => Real.exp_pos _
  have der : ∀ u, HasDerivAt g (g' u) u := by
    intro u
    have h1 : HasDerivAt r (r u * c) u := by
      have := ((hasDerivAt_id u).const_mul c).const_add (Real.log lam)
      rw [mul_one] at this
      exact this.exp
    have h2 := ((h1.const_mul K).const_add 1).log (by have := r0 u; positivity)
    have h3 := (h1.const_add K).log (by have := r0 u; positivity)
    refine ((h2.sub h3).sub (hasDerivAt_id u)).congr_deriv ?_
    simp only [hg']
    ring
  have cont : ContinuousOn g (Set.Ici 0) := fun u _ => (der u).continuousAt.continuousWithinAt
  have r1 : ∀ u, 0 ≤ u → 1 ≤ r u := by
    intro u hu
    exact Real.one_le_exp (add_nonneg (Real.log_nonneg hl.le) (mul_nonneg c0 hu))
  have conc : ConcaveOn ℝ (Set.Ici 0) g := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) cont
      (fun u _ => (der u).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro u hu v hv huv
    rw [(der u).deriv, (der v).deriv]
    simp only [hg']
    have ru := r1 u (le_of_lt hu)
    have ruv : r u ≤ r v := Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left huv c0])
    have key : ∀ s : ℝ, 0 < s → (K * s) / (1 + K * s) - s / (K + s)
        = (K ^ 2 - 1) * s / ((1 + K * s) * (K + s)) := by
      intro s s0
      have : (1 : ℝ) + K * s ≠ 0 := by positivity
      have : K + s ≠ 0 := by positivity
      field_simp
      ring
    rw [key _ (r0 u), key _ (r0 v)]
    refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ c0) 1
    have su := r0 u
    have sv := r0 v
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ (r v - r u) * (r u * r v - 1) :=
      mul_nonneg (sub_nonneg.2 ruv) (by nlinarith)
    have h2 : 0 ≤ (K ^ 2 - 1) * K * ((r v - r u) * (r u * r v - 1)) :=
      mul_nonneg (mul_nonneg (by nlinarith) K0.le) h1
    nlinarith
  have g0 : 0 < g 0 := by
    have : r 0 = lam := by simp [hr, Real.exp_log l0]
    simp only [hg, this, sub_zero]
    refine sub_pos.2 (Real.log_lt_log (by positivity) ?_)
    nlinarith
  have zero : ∀ x, 1 ≤ x → Gm K (lam * x ^ (d - 1)) = x → g (Real.log x) = 0 := by
    intro x x1 fx
    have x0 : (0 : ℝ) < x := by linarith
    have rx : r (Real.log x) = lam * x ^ (d - 1) := by
      simp only [hr, hc]
      rw [Real.exp_add, Real.exp_log l0, Real.exp_nat_mul, Real.exp_log x0]
    have pos : (0 : ℝ) < lam * x ^ (d - 1) := mul_pos l0 (pow_pos x0 _)
    simp only [hg, rx]
    rw [← Real.log_div (by positivity) (by positivity)]
    rw [Gm] at fx
    rw [fx, sub_self]
  -- a concave function positive at `0` has at most one later zero
  have pos : ∀ x, 1 ≤ x → Gm K (lam * x ^ (d - 1)) = x → 0 < Real.log x := by
    intro x x1 fx
    refine lt_of_le_of_ne (Real.log_nonneg x1) fun h => ?_
    have := zero x x1 fx
    rw [← h] at this
    exact g0.ne' this
  have b1 : 1 ≤ b := ha.trans hab
  refine le_antisymm hab (not_lt.1 fun hlt => ?_)
  have la := pos a ha fa
  have lb := pos b b1 fb
  have llt : Real.log a < Real.log b := Real.log_lt_log (by linarith) hlt
  set s := Real.log a / Real.log b with hs
  have s0 : 0 < s := div_pos la lb
  have s1 : s < 1 := (div_lt_one lb).2 llt
  have := conc.2 Set.self_mem_Ici (Set.mem_Ici.2 lb.le)
    (show (0 : ℝ) ≤ 1 - s by linarith) s0.le (by ring)
  have e : (1 - s) • (0 : ℝ) + s • Real.log b = Real.log a := by
    rw [smul_zero, zero_add, smul_eq_mul, hs, div_mul_cancel₀ _ lb.ne']
  rw [e, zero a ha fa, zero b b1 fb, smul_zero, add_zero, smul_eq_mul] at this
  have := mul_pos (sub_pos.2 s1) g0
  linarith

lemma continuousOn_Gm_step (hK : 1 ≤ K) (hl : 0 ≤ lam) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt (fun t => Gm K (lam * t ^ (d - 1))) x := by
  have : K + lam * x ^ (d - 1) ≠ 0 := by
    have := mul_nonneg hl (pow_nonneg hx (d - 1))
    exact (by linarith : (0 : ℝ) < K + lam * x ^ (d - 1)).ne'
  unfold Gm
  exact ContinuousAt.div (by fun_prop) (by fun_prop) this

/-- The free and the maximal boundary conditions have the same limit. -/
lemma itG_tendsto (hK : 1 ≤ K) (hl : 1 < lam) :
    Tendsto (itG K lam d 1) atTop (𝓝 (lstar K lam d)) ∧
      Tendsto (itG K lam d K) atTop (𝓝 (lstar K lam d)) := by
  have l1 := hl.le
  have l0 : (0 : ℝ) ≤ lam := by linarith
  have K0 : (0 : ℝ) ≤ K := by linarith
  have bdd : BddAbove (Set.range (itG K lam d 1)) :=
    ⟨K, by rintro _ ⟨R, rfl⟩; exact itG_le hK l0 zero_le_one hK R⟩
  have lo : Tendsto (itG K lam d 1) atTop (𝓝 (lstar K lam d)) :=
    tendsto_atTop_ciSup (itG_lo_mono hK l1) bdd
  have bddb : BddBelow (Set.range (itG K lam d K)) :=
    ⟨0, by rintro _ ⟨R, rfl⟩; exact itG_nonneg hK l0 K0 R⟩
  set m := ⨅ R, itG K lam d K R with hm
  have hi : Tendsto (itG K lam d K) atTop (𝓝 m) := tendsto_atTop_ciInf (itG_hi_anti hK l1) bddb
  refine ⟨lo, ?_⟩
  suffices lstar K lam d = m by rwa [this]
  have fixed : ∀ (x0 z : ℝ), 1 ≤ x0 → Tendsto (itG K lam d x0) atTop (𝓝 z) →
      1 ≤ z ∧ Gm K (lam * z ^ (d - 1)) = z := by
    intro x0 z h0 h
    have z1 : 1 ≤ z := ge_of_tendsto' h fun R => one_le_itG hK l1 h0 R
    refine ⟨z1, tendsto_nhds_unique ?_ (h.comp (tendsto_add_atTop_nat 1))⟩
    exact (continuousOn_Gm_step hK l0 (by linarith)).tendsto.comp h
  obtain ⟨a1, fa⟩ := fixed 1 _ le_rfl lo
  obtain ⟨b1, fb⟩ := fixed K _ hK hi
  have le : lstar K lam d ≤ m := le_of_tendsto_of_tendsto' lo hi fun R =>
    itG_mono_start hK l0 zero_le_one hK R
  rcases hK.eq_or_lt with h | h
  · have one : ∀ t : ℝ, 0 ≤ t → Gm K t = 1 := by
      intro t t0
      rw [Gm, ← h, one_mul, div_self (by linarith : (1 : ℝ) + t ≠ 0)]
    rw [← fa, ← fb, one _ (mul_nonneg l0 (pow_nonneg (by linarith) _)),
      one _ (mul_nonneg l0 (pow_nonneg (by linarith) _))]
  · exact fixed_unique h hl a1 le fa fb

end Fixed

/-! ## The free energy -/

section Energy

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The average probability of an up spin, times the number of vertices. -/
noncomputable def mag (K : ℝ) (E : Finset (Sym2 V)) (t : ℝ) : ℝ :=
  ∑ v, I1 K E (fun _ => Real.exp t) v / Ising K E (fun _ => Real.exp t)

lemma W_const (K : ℝ) (E : Finset (Sym2 V)) (t : ℝ) (S : Finset V) :
    W K E (fun _ => Real.exp t) S = (∏ e ∈ E, Jf K S e) * Real.exp (S.card * t) := by
  unfold W
  rw [prod_const, ← Real.exp_nat_mul]

lemma hasDerivAt_logI {K : ℝ} (hK : 0 < K) (E : Finset (Sym2 V)) (t : ℝ) :
    HasDerivAt (fun t => Real.log (Ising K E (fun _ => Real.exp t))) (mag K E t) t := by
  have pos : 0 < Ising K E (fun _ => Real.exp t) := Ising_pos hK E fun _ => (Real.exp_pos _).le
  have d : HasDerivAt (fun t => Ising K E (fun _ => Real.exp t))
      (∑ S : Finset V, (S.card : ℝ) * W K E (fun _ => Real.exp t) S) t := by
    have e : (fun t => Ising K E (fun _ : V => Real.exp t))
        = fun t => ∑ S : Finset V, (∏ e ∈ E, Jf K S e) * Real.exp (S.card * t) := by
      funext u
      exact sum_congr rfl fun S _ => W_const K E u S
    rw [e]
    refine HasDerivAt.fun_sum fun S _ => ?_
    have := (((hasDerivAt_id t).const_mul (S.card : ℝ)).exp).const_mul (∏ e ∈ E, Jf K S e)
    simp only [id, mul_one] at this
    refine this.congr_deriv ?_
    rw [W_const]
    ring
  refine (d.log pos.ne').congr_deriv ?_
  rw [mag, ← sum_div]
  congr 1
  have : ∀ v, I1 K E (fun _ => Real.exp t) v
      = ∑ S : Finset V, if v ∈ S then W K E (fun _ => Real.exp t) S else 0 := by
    intro v
    have z : ∑ S ∈ (univ.erase v).powerset,
        (if v ∈ S then W K E (fun _ => Real.exp t) S else 0) = 0 :=
      sum_eq_zero fun S hS => ite_eq_right fun c => (mem_erase.1 (mem_powerset.1 hS c)).1 rfl
    rw [sum_split v, z, zero_add, I1]
    exact sum_congr rfl fun S _ => (ite_eq_left (mem_insert_self _ _)).symm
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

lemma continuous_mag {K : ℝ} (hK : 0 < K) (E : Finset (Sym2 V)) : Continuous (mag K E) := by
  unfold mag
  refine continuous_finsetSum _ fun v _ => Continuous.div ?_ ?_ fun t =>
    (Ising_pos hK E fun _ => (Real.exp_pos _).le).ne'
  · unfold I1 W
    fun_prop
  · unfold Ising W
    fun_prop

lemma I1_div_Ising {K : ℝ} (hK : 0 < K) (E : Finset (Sym2 V)) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x)
    (v : V) : I1 K E h v / Ising K E h = ratio K E h v / (1 + ratio K E h v) := by
  have h0 := I0_pos hK E hh v
  have h1 := I1_nonneg hK.le E hh v
  have : I0 K E h v + I1 K E h v ≠ 0 := by linarith
  rw [Ising_eq K E h v, ratio]
  field_simp

lemma div_one_add_mono {a b : ℝ} (a0 : 0 ≤ a) (h : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma ising_bounds {K : ℝ} (hK : 1 ≤ K) (E : Finset (Sym2 V)) (hloop : ∀ e ∈ E, ¬ e.IsDiag)
    (t : ℝ) :
    K ^ E.card * Real.exp (Fintype.card V * t) ≤ Ising K E (fun _ => Real.exp t) ∧
      Ising K E (fun _ => Real.exp t)
        ≤ K ^ E.card * Real.exp (Fintype.card V * t) * (1 + Real.exp (-t)) ^ Fintype.card V := by
  have K0 : (0 : ℝ) < K := by linarith
  constructor
  · have : W K E (fun _ => Real.exp t) univ = K ^ E.card * Real.exp (Fintype.card V * t) := by
      rw [W_const, card_univ, ← prod_const]
      congr 1
      refine prod_congr rfl fun e he => ?_
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := fun c => hloop _ he (Sym2.mk_isDiag_iff.2 c)
      rw [Jf_edge K _ hab]
      simp
    rw [← this]
    exact single_le_sum (f := fun S => W K E (fun _ => Real.exp t) S)
      (fun S _ => W_nonneg K0.le E (fun _ => (Real.exp_pos _).le) S) (mem_univ univ)
  · have e : ∑ S : Finset V, Real.exp (S.card * t)
        = Real.exp (Fintype.card V * t) * (1 + Real.exp (-t)) ^ Fintype.card V := by
      have h1 : ∑ S : Finset V, Real.exp (S.card * t) = (1 + Real.exp t) ^ Fintype.card V := by
        rw [← card_univ, ← prod_const, prod_one_add, powerset_univ]
        refine sum_congr rfl fun S _ => ?_
        rw [prod_const, Real.exp_nat_mul]
      rw [h1, Real.exp_nat_mul, ← mul_pow]
      congr 1
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    rw [mul_assoc, ← e, mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [W_const, ← prod_const]
    refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun e _ => ?_) fun e _ => ?_)
      (Real.exp_pos _).le
    · unfold Jf; split <;> linarith
    · unfold Jf; split <;> linarith

end Energy

/-! ## The limit -/

lemma mag_tendsto {d : ℕ} {K : ℝ} (hK : 1 ≤ K) {t : ℝ} (ht : 0 < t) {n : ℕ → ℕ}
    {G : (i : ℕ) → SimpleGraph (Fin (n i))} (hG : LargeGirthSeq d n G) :
    Tendsto (fun i => mag K (G i).edgeFinset t / n i) atTop
      (𝓝 (Real.exp t * lstar K (Real.exp t) d ^ d
        / (1 + Real.exp t * lstar K (Real.exp t) d ^ d))) := by
  set lam := Real.exp t with hlam
  have hl : 1 < lam := Real.one_lt_exp_iff.2 ht
  have l1 := hl.le
  have l0 : (0 : ℝ) ≤ lam := by linarith
  have K0 : (0 : ℝ) < K := by linarith
  have K00 : (0 : ℝ) ≤ K := K0.le
  set p : ℝ → ℝ := fun x => x / (1 + x) with hp
  set lo : ℕ → ℝ := fun R => p (lam * itG K lam d 1 R ^ d) with hlo
  set hi : ℕ → ℝ := fun R => p (lam * itG K lam d K R ^ d) with hhi
  set L := p (lam * lstar K lam d ^ d) with hL
  obtain ⟨t1, t2⟩ := itG_tendsto (d := d) hK hl
  have lnn : 0 ≤ lstar K lam d := ge_of_tendsto' t1 fun R => itG_nonneg hK l0 zero_le_one R
  have pc : ∀ (f : ℕ → ℝ), Tendsto f atTop (𝓝 (lstar K lam d)) →
      Tendsto (fun R => p (lam * f R ^ d)) atTop (𝓝 L) := by
    intro f hf
    have h := (hf.pow d).const_mul lam
    refine h.div (h.const_add 1) ?_
    have := mul_nonneg l0 (pow_nonneg lnn d)
    exact (by linarith : (0 : ℝ) < 1 + lam * lstar K lam d ^ d).ne'
  have gap : Tendsto (fun R => hi R - lo R) atTop (𝓝 0) := by
    have := (pc _ t2).sub (pc _ t1)
    rwa [sub_self] at this
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨R, hR⟩ := (gap.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))).exists
  set C : ℝ := (((d + 1) ^ (2 * R) : ℕ) : ℝ) with hC
  have hsf := (hG.short (2 * (2 * R) + 2)).const_mul C
  rw [mul_zero] at hsf
  filter_upwards [hsf.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)),
    hG.top.eventually_ge_atTop 1] with i hi' hn
  have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
  set E := (G i).edgeFinset with hE
  have hreg : ∀ u, (G i).degree u = d := hG.reg i
  have eloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he =>
    (G i).not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 he)
  -- the limit lies between the two tree values
  have pmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → p a ≤ p b := fun a0 h => div_one_add_mono a0 h
  have pw : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → p (lam * a ^ d) ≤ p (lam * b ^ d) := fun a0 h =>
    pmono (mul_nonneg l0 (pow_nonneg a0 _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 h _) l0)
  have Llo : lo R ≤ L := pw (itG_nonneg hK l0 zero_le_one _)
    ((itG_lo_mono hK l1).ge_of_tendsto t1 R)
  have Lhi : L ≤ hi R := pw lnn ((itG_hi_anti hK l1).le_of_tendsto t2 R)
  have p01 : ∀ x : ℝ, 0 ≤ x → 0 ≤ p x ∧ p x ≤ 1 := fun x x0 =>
    ⟨div_nonneg x0 (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have L01 := p01 _ (mul_nonneg l0 (pow_nonneg lnn d))
  set q : Fin (n i) → ℝ := fun v => I1 K E (fun _ => lam) v / Ising K E (fun _ => lam) with hq
  have qp : ∀ v, q v = p (ratio K E (fun _ => lam) v) := fun v =>
    I1_div_Ising K0 E (fun _ => l0) v
  have per : ∀ v, |q v - L| ≤ ε / 2 + (if v ∈ badSet (G i) (2 * R) then 1 else 0) := by
    intro v
    have rnn := ratio_nonneg K0 E (h := fun _ => lam) (fun _ => l0) v
    by_cases hb : v ∈ badSet (G i) (2 * R)
    · rw [ite_eq_left hb, qp]
      have := p01 _ rnn
      rw [abs_le]
      exact ⟨by linarith [L01.2], by linarith [L01.1]⟩
    rw [ite_eq_right hb, add_zero, qp]
    have hg := good_of_notMem hreg hb
    have low : lam * itG K lam d 1 R ^ d ≤ ratio K E (fun _ => lam) v :=
      (ratio_lower hK l1 R E univ v d hg).trans
        (ratio_mono_edges hK (ballE_subset E v R) eloop (fun _ => l1) v)
    have up : ratio K E (fun _ => lam) v ≤ lam * itG K lam d K R ^ d :=
      ratio_upper (G := G i) hK l0 R E univ ∅ v d (fun _ => lam) (hg.anti (by omega))
        (fun m hm => absurd hm (notMem_empty m)) (fun _ => l0) (fun _ _ => rfl)
    have a := pmono (mul_nonneg l0 (pow_nonneg (itG_nonneg hK l0 zero_le_one _) _)) low
    have b := pmono rnn up
    change lo R ≤ _ at a
    change _ ≤ hi R at b
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have tot : |mag K E t - n i * L|
      ≤ n i * (ε / 2) + ((badSet (G i) (2 * R)).card : ℝ) := by
    have e : mag K E t - n i * L = ∑ v, (q v - L) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => per v).trans_eq ?_)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have bad : ((badSet (G i) (2 * R)).card : ℝ) < n i * (ε / 2) := by
    have h1 : ((badSet (G i) (2 * R)).card : ℝ)
        ≤ ((shortSet (G i) (2 * (2 * R) + 2)).card : ℝ) * C := by
      rw [hC]
      exact_mod_cast card_badSet hreg (2 * R)
    have sf : shortFraction (G i) (2 * (2 * R) + 2)
        = (shortSet (G i) (2 * (2 * R) + 2)).card / (n i : ℝ) := rfl
    rw [sf] at hi'
    have h2 := mul_lt_mul_of_pos_left hi' hn'
    have e : (n i : ℝ) * (C * ((shortSet (G i) (2 * (2 * R) + 2)).card / (n i : ℝ)))
        = (shortSet (G i) (2 * (2 * R) + 2)).card * C := by
      field_simp
    rw [e] at h2
    exact h1.trans_lt h2
  have e : mag K E t / n i - L = (mag K E t - n i * L) / n i := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
  have e2 : ε * (n i : ℝ) = n i * (ε / 2) + n i * (ε / 2) := by ring
  linarith

/-- The free energy of the two-spin model converges when the field is at least `1`. -/
lemma ising_limit_pos {d : ℕ} {K : ℝ} (hK : 1 ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    ∃ L : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      Tendsto (fun i => Real.log (Ising K (G i).edgeFinset (fun _ => Real.exp t)) / n i)
        atTop (𝓝 L) := by
  have K0 : (0 : ℝ) < K := by linarith
  set ps : ℝ → ℝ := fun s => Real.exp s * lstar K (Real.exp s) d ^ d
    / (1 + Real.exp s * lstar K (Real.exp s) d ^ d) with hps
  set c : ℝ := d / 2 * Real.log K with hc
  set e : ℕ → ℝ := fun m => Real.log (1 + Real.exp (-(t + m))) with he
  set tm : ℕ → ℝ := fun m => (t + m) + c - ∫ s in t..(t + m), ps s with htm
  refine ⟨limUnder atTop tm, fun n G hG => ?_⟩
  set F : ℕ → ℝ → ℝ := fun i s =>
    Real.log (Ising K (G i).edgeFinset (fun _ => Real.exp s)) / n i with hF
  refine limit_of_approx (a := fun i => F i t)
    (b := fun m i => (t + m) + c - ∫ s in t..(t + m), mag K (G i).edgeFinset s / n i)
    (t := tm) (e := e) (fun m => ?_) ?_ (fun m => ?_)
  · filter_upwards [hG.top.eventually_ge_atTop 1] with i hn
    have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
    set E := (G i).edgeFinset with hE
    set T := t + (m : ℝ) with hT
    have eloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he =>
      (G i).not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 he)
    have ftc : ∫ s in t..T, mag K E s / n i = F i T - F i t := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hasDerivAt_logI K0 E s).div_const _) ?_
      exact ((continuous_mag K0 E).div_const _).intervalIntegrable _ _
    have key : |F i T - (T + c)| ≤ e m := by
      obtain ⟨lo, up⟩ := ising_bounds hK E eloop T
      rw [Fintype.card_fin] at lo up
      have p1 : 0 < K ^ E.card := pow_pos K0 _
      have p2 := Real.exp_pos (n i * T)
      have p3 : (0 : ℝ) < (1 + Real.exp (-T)) ^ n i :=
        pow_pos (by have := Real.exp_pos (-T); linarith) _
      have l1 := Real.log_le_log (mul_pos p1 p2) lo
      have l2 := Real.log_le_log (lt_of_lt_of_le (mul_pos p1 p2) lo) up
      rw [Real.log_mul p1.ne' p2.ne', Real.log_pow, Real.log_exp] at l1
      rw [Real.log_mul (mul_pos p1 p2).ne' p3.ne', Real.log_mul p1.ne' p2.ne', Real.log_pow,
        Real.log_pow, Real.log_exp] at l2
      have hm : (E.card : ℝ) = n i * d / 2 := by
        have : (2 : ℝ) * E.card = n i * d := by exact_mod_cast card_edges hG i
        linarith
      have mc : (E.card : ℝ) * Real.log K = n i * c := by
        rw [hm, hc]
        ring
      have a1 : T + c ≤ F i T := by
        show T + c ≤ Real.log (Ising K E (fun _ => Real.exp T)) / n i
        rw [le_div_iff₀ hn']
        linear_combination l1 - mc
      have a2 : F i T ≤ T + c + e m := by
        show Real.log (Ising K E (fun _ => Real.exp T)) / n i ≤ T + c + e m
        rw [div_le_iff₀ hn']
        have e' : e m = Real.log (1 + Real.exp (-T)) := rfl
        rw [e']
        linear_combination l2 + mc
      rw [abs_le]
      have : 0 ≤ e m := Real.log_nonneg (by have := Real.exp_pos (-(t + m)); linarith)
      exact ⟨by linarith, by linarith⟩
    rw [ftc]
    have eq : F i t - (T + c - (F i T - F i t)) = F i T - (T + c) := by ring
    rw [eq]
    exact key
  · have h1 : Tendsto (fun m : ℕ => -(t + (m : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left atTop t tendsto_natCast_atTop_atTop)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_add 1
    rw [add_zero] at h2
    have h3 := h2.log one_ne_zero
    rwa [Real.log_one] at h3
  · refine Tendsto.const_sub _ ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_)
      intervalIntegrable_const ?_
    · exact ((continuous_mag K0 _).div_const _).aestronglyMeasurable
    · refine ae_of_all _ fun s _ => ?_
      have l0 : (0 : ℝ) ≤ Real.exp s := (Real.exp_pos s).le
      set E := (G i).edgeFinset with hE
      have nn : ∀ v, 0 ≤ I1 K E (fun _ => Real.exp s) v / Ising K E (fun _ => Real.exp s) ∧
          I1 K E (fun _ => Real.exp s) v / Ising K E (fun _ => Real.exp s) ≤ 1 := by
        intro v
        rw [I1_div_Ising K0 E (fun _ => l0) v]
        have r := ratio_nonneg K0 E (h := fun _ => Real.exp s) (fun _ => l0) v
        exact ⟨div_nonneg r (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      have m0 : 0 ≤ mag K E s := sum_nonneg fun v _ => (nn v).1
      have m1 : mag K E s ≤ n i := by
        refine (sum_le_sum fun v _ => (nn v).2).trans ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg m0 (Nat.cast_nonneg _))]
      exact div_le_one_of_le₀ m1 (Nat.cast_nonneg _)
    · refine ae_of_all _ fun s hs => ?_
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [Set.uIoc_of_le (by linarith)] at hs
      exact mag_tendsto hK (lt_of_le_of_lt ht hs.1) hG

/-- Flipping all spins inverts the field. -/
lemma ising_flip {V : Type} [Fintype V] [DecidableEq V] (K : ℝ) (E : Finset (Sym2 V))
    (hloop : ∀ e ∈ E, ¬ e.IsDiag) (t : ℝ) :
    Ising K E (fun _ => Real.exp t)
      = Real.exp (Fintype.card V * t) * Ising K E (fun _ => Real.exp (-t)) := by
  unfold Ising
  rw [mul_sum]
  refine sum_nbij' compl compl (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun S _ => compl_compl S) (fun S _ => compl_compl S) fun S _ => ?_
  have J : ∏ e ∈ E, Jf K Sᶜ e = ∏ e ∈ E, Jf K S e := by
    refine prod_congr rfl fun e he => ?_
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := fun c => hloop _ he (Sym2.mk_isDiag_iff.2 c)
    rw [Jf_edge K _ hab, Jf_edge K _ hab]
    simp only [mem_compl, not_iff_not]
  rw [W_const, W_const, J, mul_left_comm, ← Real.exp_add]
  congr 2
  have h : (S.card : ℝ) + Sᶜ.card = Fintype.card V := by exact_mod_cast card_add_card_compl S
  rw [← h]
  ring

/-- The free energy of the two-spin model converges for every positive field. -/
lemma ising_limit {d : ℕ} {K lam : ℝ} (hK : 1 ≤ K) (hl : 0 < lam) :
    ∃ L : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      Tendsto (fun i => Real.log (Ising K (G i).edgeFinset (fun _ => lam)) / n i)
        atTop (𝓝 L) := by
  have K0 : (0 : ℝ) < K := by linarith
  set t := Real.log lam with ht
  have e : lam = Real.exp t := (Real.exp_log hl).symm
  rcases le_total 0 t with h | h
  · rw [e]
    exact ising_limit_pos hK h
  obtain ⟨L, hL⟩ := ising_limit_pos (d := d) hK (neg_nonneg.2 h)
  refine ⟨t + L, fun n G hG => ?_⟩
  refine ((hL n G hG).const_add t).congr' ?_
  filter_upwards [hG.top.eventually_ge_atTop 1] with i hn
  have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
  have eloop : ∀ e ∈ (G i).edgeFinset, ¬ e.IsDiag := fun e he =>
    (G i).not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 he)
  rw [e, ising_flip K _ eloop t, Fintype.card_fin,
    Real.log_mul (Real.exp_pos _).ne'
      (Ising_pos K0 _ fun _ => (Real.exp_pos _).le).ne', Real.log_exp]
  field_simp

end RandomClusterRegular
