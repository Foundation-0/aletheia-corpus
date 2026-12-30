import GaussianModel.Foundations.CodesAndCurves.Divisors.VisibleSets

noncomputable section
namespace GaussianFoundations.Parts
open Filter MeasureTheory Places Probe Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {α β γ : Type} {U V : L.Div}

def signed (V : L.Div) : L.Place → ℝ := order V⁺ - order V⁻

theorem signed_sub (p : 0 ≤ U) (q : 0 ≤ V) : ∀ᵐ v, signed (U - V) v = order U v - order V v := by
  filter_upwards [order_add (posPart_nonneg (U - V)) q, order_add p (negPart_nonneg (U - V))] with v a b
  rw [sub_eq_sub_iff_add_eq_add.1 (posPart_sub_negPart (U - V))] at a
  rw [signed, Pi.sub_apply]; linarith

theorem signed_add (U V : L.Div) : ∀ᵐ v, signed (U + V) v = signed U v + signed V v := by
  filter_upwards [signed_sub (add_nonneg (posPart_nonneg U) (posPart_nonneg V)) (add_nonneg (negPart_nonneg U) (negPart_nonneg V)),
    order_add (posPart_nonneg U) (posPart_nonneg V), order_add (negPart_nonneg U) (negPart_nonneg V)] with v e a b
  simpa only [a, b, add_sub_add_comm, posPart_sub_negPart, signed, Pi.sub_apply] using e

@[simp] theorem signed_neg (V : L.Div) : signed (-V) = -signed V := by simp [signed]

@[simp] theorem signed_zero : signed (0 : L.Div) = 0 := by simp [signed]

theorem signed_of_nonneg (p : 0 ≤ V) : ∀ᵐ v, signed V v = order V v := by
  filter_upwards [signed_sub p le_rfl, order_add p le_rfl] with v a b using by simp_all

theorem signed_smul (c : ℝ) (V : L.Div) : ∀ᵐ v, signed (c • V) v = c * signed V v := by
  wlog p : 0 ≤ c
  · simpa [show -c • V = -(c • V) from neg_smul c V] using this (L := L) (-c) V (by linarith)
  filter_upwards [signed_sub (smul_div_nonneg p (posPart_nonneg V)) (smul_div_nonneg p (negPart_nonneg V)),
    order_smul (posPart_nonneg V) p, order_smul (negPart_nonneg V) p] with v e a b
  rwa [a, b, ← smul_sub c V⁺ V⁻, ← mul_sub, posPart_sub_negPart] at e

theorem signed_inf (U V : L.Div) : ∀ᵐ v, signed (U ⊓ V) v = min (signed U v) (signed V v) := by
  have p : 0 ≤ U - U ⊓ V := by simp
  have q : 0 ≤ V - U ⊓ V := by simp
  filter_upwards [signed_add (U - U ⊓ V) (U ⊓ V), signed_add (V - U ⊓ V) (U ⊓ V), signed_of_nonneg p, signed_of_nonneg q, order_inf p q,
    signed_of_nonneg (le_refl (0 : L.Div))] with v a b c d e z
  rw [← inf_sub, sub_self] at e
  simp only [sub_add_cancel, signed_zero, Pi.zero_apply] at a b z; grind

theorem integral_signed (V : L.Div) : ∫ v, signed V v = ddeg V := by
  rw [signed, integral_sub' (integrable_order _) (integrable_order _), integral_order (posPart_nonneg V), integral_order (negPart_nonneg V),
    ← map_sub, posPart_sub_negPart]

structure Simple (D : L.Place → α) : Prop where
  fibre (a) : Visible (D ⁻¹' {a})
  finite : (range D).Finite

namespace Simple
variable {D : L.Place → α} {E : L.Place → β}

theorem of (D : @SimpleFunc _ (visible L) α) : Simple D := let _ := visible L; ⟨D.2, D.3⟩

theorem const (a : α) : Simple fun _ : L.Place => a := let _ := visible L; of (.const _ a)

theorem indicator {E : Set L.Place} (h : Visible E) (V : L.Div) : Simple (E.indicator fun _ => V) :=
  let _ := visible L; of (.piecewise E h (.const _ V) 0)

theorem map₂ (f : α → β → γ) (h : Simple D) (k : Simple E) : Simple fun v => f (D v) (E v) :=
  let _ := visible L; of ((SimpleFunc.pair ⟨D, h.1, h.2⟩ ⟨E, k.1, k.2⟩).map f.uncurry)

theorem ae (h : Simple D) {p : α → L.Place → Prop} (e : ∀ a, ∀ᵐ v, p a v) : ∀ᵐ v, p (D v) v :=
  (h.2.eventually_all.2 fun a _ => e a).mono fun v e => e _ ⟨v, rfl⟩

theorem good {D : L.Place → L.Div} (h : Simple D) : Good fun v => signed (D v) v := by
  classical
  refine (Finset.sum_induction (s := h.2.toFinset) _ Good (fun _ _ => .add) .zero
    fun V _ => ((h.1 V).good (posPart_nonneg V)).sub ((h.1 V).good (negPart_nonneg V))).congr (.of_forall fun v => ?_)
  simp [indicator_apply, signed]

end Simple

variable (L) in
def simples : Submodule ℝ (L.Place × (Degrees.divisors L).P → ℝ) where
  carrier := {g | ∃ D : L.Place → L.Div, Simple D ∧ (fun p => (D p.1).1 p.2) = g}
  zero_mem' := ⟨_, .const 0, rfl⟩
  add_mem' := by rintro _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, h.map₂ (· + ·) k, rfl⟩
  smul_mem' := by rintro c _ ⟨_, h, rfl⟩; exact ⟨_, .map₂ (· • ·) (.const c) h, rfl⟩

def Simple.div {D : L.Place → L.Div} (h : Simple D) : simples L := ⟨_, D, h, rfl⟩

def term (D : simples L) (v : L.Place) : L.Div := ⟨fun p => D.1 (v, p), by obtain ⟨_, D, -, rfl⟩ := D; exact (D v).2⟩

theorem simple_term (D : simples L) : Simple (term D) := by obtain ⟨_, D, h, rfl⟩ := D; exact h

def depth (D : simples L) (v : L.Place) : ℝ := signed (term D v) v

theorem good_depth (D : simples L) : Good (depth D) := (simple_term D).good

@[simp] theorem depth_zero : depth (0 : simples L) = 0 := signed_zero

@[simp] theorem depth_neg (D : simples L) : depth (-D) = -depth D := funext fun v => congrFun (signed_neg (term D v)) v

theorem depth_add (D E : simples L) : ∀ᵐ v, depth (D + E) v = depth D v + depth E v :=
  (simple_term D).ae fun U => (simple_term E).ae (signed_add U)

theorem depth_mono {D E : simples L} (l : D ≤ E) : depth D ≤ᵐ[volume] depth E :=
  ((simple_term D).ae fun U => (simple_term E).ae (signed_inf U)).mono fun v e => by
    rw [inf_eq_left.2 (Lin.Div.le_def.2 fun p => l (v, p))] at e; exact e.trans_le (min_le_right ..)

variable (L) in
def divisors : Divisors where
  P := _
  group := simples L
  sup_mem := by rintro _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, h.map₂ (· ⊔ ·) k, rfl⟩
  degree := ⟨⟨fun D => ∫ v, depth D v, fun D E => (integral_congr_ae (depth_add D E)).trans (integral_add (good_depth D).integrable (good_depth E).integrable)⟩,
    fun c D => (integral_congr_ae ((simple_term D).ae (signed_smul c))).trans (integral_const_mul c (depth D))⟩
  degree_nonneg D h := integral_nonneg_of_ae (depth_zero (L := L) ▸ depth_mono h)

theorem depth_inf (D E : (divisors L).group) : ∀ᵐ v, depth (D ⊓ E : (divisors L).group) v = min (depth D v) (depth E v) :=
  (simple_term D).ae fun U => (simple_term E).ae (signed_inf U)

end GaussianFoundations.Parts
