import PCurvature.Frobenius.Overconvergent.BoundedSeries

noncomputable section
namespace PCurvatureTheory.Frob
open Polynomial IsUltrametricDist Filter
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime] {q P G : ℤ_[p][X]} {f g : ℤ_[p]⟦X⟧} {α : ℂ_[p]} {y z : ℂ_[p]⟦X⟧} {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure Expands (α : ℂ_[p]) (f : ℤ_[p]⟦X⟧) (z : ℂ_[p]⟦X⟧) : Prop where
  le : ‖α‖ ≤ 1
  approx (j : ℕ) : ∃ P G : ℤ_[p][X], ‖aeval α P‖ = 1 ∧ (p : ℤ_[p]⟦X⟧) ^ j ∣ P * f - G ∧ NormLe (‖(p : ℂ_[p])‖ ^ j) (around α P * z - around α G)

def expansion (α : ℂ_[p]) (f : ℤ_[p]⟦X⟧) : ℂ_[p]⟦X⟧ := Classical.epsilon (Expands α f)

theorem Inside.cancel {r : ℝ} (h : Inside q α) (l : NormLe r (around α q * y)) : NormLe r y :=
  (normLe_around h.le q).cancel (by rw [constantCoeff_around, h.norm]) l

theorem Inside.change {H : ℤ_[p][X]} (h : Inside q α) (c : (p : ℤ_[p]⟦X⟧) ^ j ∣ q * f - H) (d : (p : ℤ_[p]⟦X⟧) ^ j ∣ P * f - G)
    (l : NormLe (‖(p : ℂ_[p])‖ ^ j) (around α q * z - around α H)) : NormLe (‖(p : ℂ_[p])‖ ^ j) (around α P * z - around α G) := by
  have : (p : ℤ_[p]⟦X⟧) ^ j ∣ (P * H - q * G : ℤ_[p][X]) := by
    convert dvd_sub (d.mul_left q) (c.mul_left P) using 1; push_cast; ring
  refine h.cancel ?_
  convert ((normLe_around h.le P).mul' l).add (normLe_around_of_dvd h.le this) using 1
  simp only [map_sub, map_mul]; ring

namespace Expands

theorem spec (h : Expands α f z) (d : (p : ℤ_[p]⟦X⟧) ^ j ∣ P * f - G) : NormLe (‖(p : ℂ_[p])‖ ^ j) (around α P * z - around α G) :=
  let ⟨_, _, u, c, l⟩ := h.approx j; Inside.change ⟨h.le, u⟩ c d l

theorem of_dvd (h : Expands α f z) (d : (p : ℤ_[p]⟦X⟧) ^ j ∣ f) : NormLe (‖(p : ℂ_[p])‖ ^ j) z := by
  simpa using h.spec (P := 1) (G := 0) (j := j) (by simpa)

theorem normLe (h : Expands α f z) : NormLe 1 z := by simpa using h.of_dvd (j := 0) (by simp)

theorem unique (h : Expands α f y) (h' : Expands α f z) : y = z := by
  refine sub_eq_zero.1 (PowerSeries.ext fun k => eq_zero_of_norm_le_pow fun j => ?_)
  obtain ⟨P, G, u, d, l⟩ := h.approx j
  exact Inside.cancel ⟨h.le, u⟩ (by simpa [mul_sub] using l.sub (h'.spec d)) k

theorem eq (h : Expands α f z) : expansion α f = z := unique (Classical.epsilon_spec ⟨z, h⟩) h

theorem coe (h : ‖α‖ ≤ 1) (P : ℤ_[p][X]) : Expands α P (around α P) := ⟨h, fun j => ⟨1, P, by simp [NormLe]⟩⟩
theorem zero (h : ‖α‖ ≤ 1) : Expands α 0 0 := by simpa using coe h 0

theorem add (h : Expands α f y) (h' : Expands α g z) : Expands α (f + g) (y + z) := ⟨h.le, fun j => by
  obtain ⟨P, F, u, c, l⟩ := h.approx j
  obtain ⟨Q, G, v, d, m⟩ := h'.approx j
  refine ⟨P * Q, Q * F + P * G, by simp [u, v], ?_, ?_⟩
  · convert dvd_add (c.mul_left Q) (d.mul_left P) using 1; push_cast; ring
  · convert ((normLe_around h.le Q).mul' l).add ((normLe_around h.le P).mul' m) using 1; simp only [map_add, map_mul]; ring⟩

theorem mul (h : Expands α f y) (h' : Expands α g z) : Expands α (f * g) (y * z) := ⟨h.le, fun j => by
  obtain ⟨P, F, u, c, l⟩ := h.approx j
  obtain ⟨Q, G, v, d, m⟩ := h'.approx j
  refine ⟨P * Q, F * G, by simp [u, v], ?_, ?_⟩
  · convert dvd_add (c.mul_left (Q * g)) (d.mul_left F) using 1; push_cast; ring
  · convert (((normLe_around h.le Q).mul' h'.normLe).mul' l).add ((normLe_around h.le F).mul' m) using 1; simp only [map_mul]; ring⟩

theorem sub (h : Expands α f y) (h' : Expands α g z) : Expands α (f - g) (y - z) := by
  simpa [sub_eq_add_neg] using h.add ((coe h.le (-1)).mul h')

theorem sum {κ : Type*} {s : Finset κ} {f : κ → ℤ_[p]⟦X⟧} {y : κ → ℂ_[p]⟦X⟧} (l : ‖α‖ ≤ 1) (h : ∀ i, Expands α (f i) (y i)) :
    Expands α (∑ i ∈ s, f i) (∑ i ∈ s, y i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero l
  | cons i s m ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i).add ih

protected theorem derivative (h : Expands α f z) : Expands α (PowerSeries.derivative f) (PowerSeries.derivative z) := ⟨h.le, fun j => by
  obtain ⟨P, F, u, c, l⟩ := h.approx j
  have d : (p : ℤ_[p]⟦X⟧) ^ j ∣ PowerSeries.derivative (P * f - F) := by obtain ⟨c, e⟩ := c; rw [e]; simp
  refine ⟨P * P, P * derivative F - derivative P * F, by simp [u], ?_, ?_⟩
  · convert dvd_sub (d.mul_left P) (c.mul_left (derivative P : ℤ_[p][X])) using 1
    simp [PowerSeries.derivative_coe]; ring
  · convert ((normLe_around h.le P).mul' l.derivative).sub ((normLe_around h.le (derivative P)).mul' l) using 1
    simp [derivative_around]; ring⟩

protected theorem expand {Q : ℕ} (h : Expands (α ^ Q) f z) (l : ‖α‖ ≤ 1) (Q0 : Q ≠ 0) : Expands α (f.expand Q Q0) (powerPull α Q z) := ⟨l, fun j => by
  obtain ⟨P, F, u, c, m⟩ := h.approx j
  exact ⟨expand _ Q P, expand _ Q F, by simpa, by simpa [Fund.coe_expand _ Q0] using _root_.map_dvd (PowerSeries.expand Q Q0) c,
    by simpa [powerPull_around] using m.pull l Q⟩⟩

end Expands

namespace Inside
variable (h : Inside q α)
include h

theorem expands (hf : Overconvergent q f) : Expands α f (expansion α f) := by
  obtain ⟨_, hf⟩ := hf
  choose k G _ _ d using hf
  have u (j) : Inside (q ^ k j) α := ⟨h.le, by simp [h.norm]⟩
  simp only [← Polynomial.coe_pow] at d
  choose y e using fun j => (PowerSeries.isUnit_iff_constantCoeff (φ := around α (q ^ k j))).2
    (norm_ne_zero_iff.1 (by rw [constantCoeff_around, (u j).norm]; simp)).isUnit |>.dvd (a := around α (G j))
  have near (j l) (le : j ≤ l) : NormLe (‖(p : ℂ_[p])‖ ^ j) (y l - y j) := (u j).cancel <| by
    rw [mul_sub, ← e]
    exact (u l).change ((pow_dvd_pow _ le).trans (d l)) (d j) (by rw [e, sub_self]; exact .zero (by positivity))
  choose z lim using fun n => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun j => (y j).coeff n) _ 1 (norm_p_lt (p := p))
    fun j => by simpa [dist_eq_norm'] using near j (j + 1) (by omega) n)
  refine Classical.epsilon_spec ⟨.mk z, h.le, fun j => ⟨_, _, (u j).norm, d j, ?_⟩⟩
  rw [e, ← mul_sub]
  refine (normLe_around h.le _).mul' fun n => ?_
  rw [map_sub, PowerSeries.coeff_mk]
  exact le_of_tendsto ((lim n).sub_const _).norm (eventually_atTop.2 ⟨j, fun l le => by simpa using near j l le n⟩)

theorem constantCoeff_expansion (hf : Overconvergent q f) : (expansion α f).constantCoeff = value q α f := by
  let Spec (z : ℂ_[p]) := ∀ (j k : ℕ) (G : ℤ_[p][X]), (p : ℤ_[p]⟦X⟧) ^ j ∣ (q : ℤ_[p]⟦X⟧) ^ k * f - G →
    ‖aeval α q ^ k * z - aeval α G‖ ≤ ‖(p : ℂ_[p])‖ ^ j
  have a : Spec (expansion α f).constantCoeff := fun j k G d => by
    simpa [constantCoeff_around] using ((h.expands hf).spec (P := q ^ k) (by simpa using d)).const
  have b : Spec (value q α f) := Classical.epsilon_spec ⟨_, a⟩
  obtain ⟨_, hf⟩ := hf
  refine sub_eq_zero.1 (eq_zero_of_norm_le_pow fun j => ?_)
  obtain ⟨k, G, -, -, d⟩ := hf j
  simpa [← mul_sub, h.norm] using (norm_add_le_max _ _).trans (max_le (a j k G d) ((norm_neg _).trans_le (b j k G d)))

theorem expansion_spec (hf : Overconvergent q f) (d : (p : ℤ_[p]⟦X⟧) ^ j ∣ P * f - G) :
    NormLe (‖(p : ℂ_[p])‖ ^ j) (around α P * expansion α f - around α G) := (h.expands hf).spec d
theorem expansion_coe (P : ℤ_[p][X]) : expansion α P = around α P := (Expands.coe h.le P).eq
theorem expansion_add (hf : Overconvergent q f) (hg : Overconvergent q g) : expansion α (f + g) = expansion α f + expansion α g :=
  ((h.expands hf).add (h.expands hg)).eq
theorem expansion_mul (hf : Overconvergent q f) (hg : Overconvergent q g) : expansion α (f * g) = expansion α f * expansion α g :=
  ((h.expands hf).mul (h.expands hg)).eq
theorem expansion_sub (hf : Overconvergent q f) (hg : Overconvergent q g) : expansion α (f - g) = expansion α f - expansion α g :=
  ((h.expands hf).sub (h.expands hg)).eq

def expansionHom (h : Inside q α) : Overconvergent.subring q →+* ℂ_[p]⟦X⟧ where
  toFun f := expansion α f
  map_zero' := by simpa using h.expansion_coe 0
  map_one' := by simpa using h.expansion_coe 1
  map_add' f g := h.expansion_add f.2 g.2
  map_mul' f g := h.expansion_mul f.2 g.2

theorem map_expansion_mul {M N : Matrix ι ι ℤ_[p]⟦X⟧} (hM : ∀ a b, Overconvergent q (M a b)) (hN : ∀ a b, Overconvergent q (N a b)) :
    (M * N).map (expansion α) = M.map (expansion α) * N.map (expansion α) :=
  Matrix.ext fun a b => (Expands.sum h.le fun c => (h.expands (hM a c)).mul (h.expands (hN c b))).eq
theorem normLe_expansion (hf : Overconvergent q f) : NormLe 1 (expansion α f) := (h.expands hf).normLe
theorem normLe_of_dvd (hf : Overconvergent q f) (d : (p : ℤ_[p]⟦X⟧) ^ j ∣ f) : NormLe (‖(p : ℂ_[p])‖ ^ j) (expansion α f) := (h.expands hf).of_dvd d
theorem expansion_derivative (hf : Overconvergent q f) : expansion α (PowerSeries.derivative f) = PowerSeries.derivative (expansion α f) :=
  (h.expands hf).derivative.eq
theorem expansion_expand (hf : Overconvergent q f) :
    expansion α (f.expand p (NeZero.ne p)) = (expansion (α ^ p) f).subst ((.C α + .X) ^ p - .C (α ^ p) : ℂ_[p]⟦X⟧) :=
  ((h.frob.expands hf).expand h.le _).eq.trans (powerPull_apply _ _ _)

theorem value_spec (hf : Overconvergent q f) (d : (p : ℤ_[p]⟦X⟧) ^ j ∣ P * f - G) : ‖aeval α P * value q α f - aeval α G‖ ≤ ‖(p : ℂ_[p])‖ ^ j := by
  simpa [constantCoeff_around, h.constantCoeff_expansion hf] using (h.expansion_spec hf d).const
theorem value_coe (P : ℤ_[p][X]) : value q α P = aeval α P := by
  rw [← h.constantCoeff_expansion (.coe P), h.expansion_coe, constantCoeff_around]
theorem value_add (hf : Overconvergent q f) (hg : Overconvergent q g) : value q α (f + g) = value q α f + value q α g := by
  simp only [← h.constantCoeff_expansion, hf, hg, hf.add hg, h.expansion_add, map_add]
theorem value_mul (hf : Overconvergent q f) (hg : Overconvergent q g) : value q α (f * g) = value q α f * value q α g := by
  simp only [← h.constantCoeff_expansion, hf, hg, hf.mul hg, h.expansion_mul, map_mul]

def valueHom (h : Inside q α) : Overconvergent.subring q →+* ℂ_[p] where
  toFun f := value q α f
  map_zero' := by simpa using h.value_coe 0
  map_one' := by simpa using h.value_coe 1
  map_add' f g := h.value_add f.2 g.2
  map_mul' f g := h.value_mul f.2 g.2

theorem value_zero : value q α 0 = 0 := h.valueHom.map_zero
theorem value_one : value q α 1 = 1 := h.valueHom.map_one
theorem value_sub (hf : Overconvergent q f) (hg : Overconvergent q g) : value q α (f - g) = value q α f - value q α g :=
  h.valueHom.map_sub ⟨f, hf⟩ ⟨g, hg⟩
theorem value_pow (hf : Overconvergent q f) (n : ℕ) : value q α (f ^ n) = value q α f ^ n := h.valueHom.map_pow ⟨f, hf⟩ n
theorem value_det {M : Matrix ι ι ℤ_[p]⟦X⟧} (hM : ∀ a b, Overconvergent q (M a b)) : value q α M.det = (M.map (value q α)).det :=
  let N : Matrix ι ι (Overconvergent.subring q) := .of fun a b => ⟨M a b, hM a b⟩
  (congrArg (value q α) ((Overconvergent.subring q).subtype.map_det N)).symm.trans (h.valueHom.map_det N)
theorem map_value_mul {M N : Matrix ι ι ℤ_[p]⟦X⟧} (hM : ∀ a b, Overconvergent q (M a b)) (hN : ∀ a b, Overconvergent q (N a b)) :
    (M * N).map (value q α) = M.map (value q α) * N.map (value q α) := Matrix.ext fun a b => by
  have := congr(PowerSeries.constantCoeff ($(h.map_expansion_mul hM hN) a b))
  rw [Matrix.map_apply, h.constantCoeff_expansion (.matrix_mul hM hN a b)] at this
  simpa [Matrix.mul_apply, h.constantCoeff_expansion, hM, hN] using this
theorem norm_value_le (hf : Overconvergent q f) : ‖value q α f‖ ≤ 1 := h.constantCoeff_expansion hf ▸ (h.normLe_expansion hf).const
theorem norm_value_of_dvd (hf : Overconvergent q f) (d : (p : ℤ_[p]⟦X⟧) ^ j ∣ f) : ‖value q α f‖ ≤ ‖(p : ℂ_[p])‖ ^ j :=
  h.constantCoeff_expansion hf ▸ (h.normLe_of_dvd hf d).const
theorem value_expand (hf : Overconvergent q f) : value q α (f.expand p (NeZero.ne p)) = value q (α ^ p) f := by
  rw [← h.constantCoeff_expansion hf.expand, ((h.frob.expands hf).expand h.le _).eq, constantCoeff_powerPull, h.frob.constantCoeff_expansion hf]

end Inside

theorem expansion_at_zero (h : IsUnit (q.coeff 0)) (hf : Overconvergent q f) : expansion 0 f = f.map (algebraMap ℤ_[p] ℂ_[p]) := by
  obtain ⟨_, hf⟩ := hf
  refine Expands.eq ⟨by simp, fun j => ?_⟩
  obtain ⟨k, G, -, -, c, e⟩ := hf j
  refine ⟨q ^ k, G, by rw [map_pow, norm_pow, (inside_zero h).norm, one_pow], ⟨c, by simpa⟩, ?_⟩
  have : NormLe 1 (c.map (algebraMap ℤ_[p] ℂ_[p])) := fun n => by rw [PowerSeries.coeff_map, norm_algebraMap_int]; exact PadicInt.norm_le_one _
  convert this.mul' (.C (norm_pow (p : ℂ_[p]) j).le) using 1
  simpa [around_eq, mul_comm] using congr(PowerSeries.map (algebraMap ℤ_[p] ℂ_[p]) $e)

theorem value_at_zero (h : IsUnit (q.coeff 0)) (hf : Overconvergent q f) : value q 0 f = algebraMap ℤ_[p] ℂ_[p] f.constantCoeff := by
  rw [← (inside_zero h).constantCoeff_expansion hf, expansion_at_zero h hf]; rfl

end PCurvatureTheory.Frob
