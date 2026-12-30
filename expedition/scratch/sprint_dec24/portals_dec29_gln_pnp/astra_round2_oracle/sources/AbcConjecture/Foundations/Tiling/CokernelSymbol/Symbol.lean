module

public import AbcConjecture.Foundations.Tiling.FiltrationPartyEnds
public import AbcConjecture.Foundations.Tiling.CokernelSymbol.Lemmas

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.CokernelSymbol
open Flat (V1)

variable (F : Flat) {A : Type} [Fintype A] (c u : End A) (n : ℕ) (l : ℝ) (q : E2)

def sym : WeightedPlacedTensor :=
  { raw 0 (cokernelSymbolEnd c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev idxLeg : (sym c u n l q).V := .inl (.inl false)

section letters
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def idx : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def dec (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def src (v : u.L) : u.X v := z (.inr v)

theorem sym_T : (sym c u n l q).T z =
    u.T (top z (idx z)) (src z) * ∏ p, c.T (top z ((idx z).succAbove p)) (dec z p) := by
  refine (raw_tensor_apply 0 _ u z).trans ((sum_congr rfl fun ω _ => ?_).trans ((sum_chi_mul' (top z (idx z)) fun ω =>
    (∏ p, c.T (top z ((idx z).succAbove p)) (dec z p)) * u.T ω (src z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (ite_eq_chi_mul _)).trans (mul_assoc ..)

theorem sym_tot : (sym c u n l q).tot z = u.tot (src z) + ∑ p, c.tot (dec z p) := by
  refine (tot_link 0 (cokernelSymbolEnd c n 0 0) u (fun β α => chi (β = α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n * c.w0) (Fintype.sum_sum_type
    fun v => (cokernelSymbolEnd c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁ : ∑ b : Bool, (cokernelSymbolEnd c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂ : ∑ p : Fin n × c.L, (cokernelSymbolEnd c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (dec z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [End.tot, sum_add_distrib]
end letters

variable {c u} in
theorem sym_ne (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', hω'⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hω'
  let z : ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0 : Fin (n + 1)) (Fin.cons ω' fun _ => ω : Fin (n + 1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (sym_T z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩

theorem raw_cokernelSymbolEnd (δ h : ℝ) : raw δ (cokernelSymbolEnd c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine at_congr (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (axis_add h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl

theorem raw_cokernelSymbolEnd_shift (δ h : ℝ) :
    (raw 0 (cokernelSymbolEnd c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  have h0 (p : E2) : p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [axis_zero, add_zero]
  refine at_congr (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((axis_add h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl

variable {c u} in
theorem rawValue_symbol_le_add_dist (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : E2) :
    (sym c u n l q').rv F ≤ (sym c u n l q).rv F + dist q q' * Real.log (n + 1) := by
  have h := rawValue_move_le F (sym c u n l q) (sym_ne n l q hc hu) (idxLeg c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) hv
    exacts [absurd rfl hv, rfl, rfl, rfl])
  have e : Fintype.card ((sym c u n l q).X (idxLeg c u n l q)) = n + 1 := Fintype.card_fin (n + 1)
  rw [e, Nat.cast_succ] at h
  exact h

theorem sym_top_img : (sym c u n l !₂[0, l]).Img ((raw l (End.plain A) u).mul (parallelPlainWires l c n)) := by
  refine img_of_pull (fun z => Sum.rec (plainTargetLettersWire l u (top z (idx z)) (src z))
    (wireLettersAt l c (fun p => top z ((idx z).succAbove p)) (dec z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂ : ∀ v, (sym c u n l !₂[0, l]).X v)
        (h : ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v) : top x₁ = top x₂ ∧ idx x₁ = idx x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr($((hloc x₁ x₂ h).1) $((hloc x₁ x₂ h).2))
    · exact h (.inr v) rfl
    · exact congr($((hloc x₁ x₂ h).1) (Fin.succAbove $((hloc x₁ x₂ h).2) p))
    · exact h (.inl (.inr (p, v))) rfl
  · exact (sym_T z).trans (congrArg₂ (· * ·) (raw_plain_tensor_wire l u ..) (wires_tensor_eq_prod l c n ..)).symm
  · exact ((sym_tot z).trans
      ((WeightedValue.tot_mul ..).trans (congrArg₂ (· + ·) (raw_plain_tot_wire l u ..) (wires_tot_eq_sum l c n ..))).symm).le

variable {c u} in
theorem rawValue_symbol_top_le (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).rv F ≤
    (raw l (End.plain A) u).rv F + n * (raw l (End.plain A) c).rv F := by
  have h := (sym_top_img c u n l).rv_le_of_img F (sym_ne n l _ hc hu)
  rwa [WeightedPlacedTensor.weightedValue_mul F (raw_plain_tensor_ne_zero l hu) (wires_tensor_ne_zero l n hc), rawValue_wires F l n hc] at h

abbrev toldSym : WeightedPlacedTensor := (sym c c n l 0).addLabelLegs (M := Fin (n + 1)) (idxLeg c c n l 0) (fun i => i) c.d

abbrev names : WeightedPlacedTensor := WeightedPlacedTensor.unit (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem toldSym_img : (toldSym c n l).Img ((names c n).mul (parallelPlainWires l c (n + 1))) := by
  let s (z : ∀ v, (toldSym c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z : ∀ v, (toldSym c n l).X v) (v : c.L) : Fin (n + 1) := z (.inr v)
  let w (z : ∀ v, (toldSym c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (src (s z) v) (fun p => dec (s z) p v) j
  have hw (z) (h : ∀ v, i z v = idx (s z)) :
      w z (idx (s z)) = src (s z) ∧ ∀ p, w z ((idx (s z)).succAbove p) = dec (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z) : (toldSym c n l).T z = chi (∀ v, i z v = idx (s z)) * (sym c c n l 0).T (s z) := ite_eq_chi_mul _
  refine img_of_pull (fun z => Sum.rec (Option.rec (idx (s z)) (i z)) (wireLettersAt l c (top (s z)) (w z)))
    ?_ (fun z => ?_) fun z hz => ?_
  · rintro ((_ | v) | ⟨j, _ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have h₁ : i x₁ v = i x₂ v := h (.inr v) rfl
      have h₂ : src (s x₁) v = src (s x₂) v := h (.inl (.inr v)) rfl
      have h₃ (p) : dec (s x₁) p v = dec (s x₂) p v := h (.inl (.inl (.inr (p, v)))) rfl
      change w x₁ j v = w x₂ j v
      simp only [w, h₁, h₂, h₃]
  · have hU : (names c n).T (Option.rec (idx (s z)) (i z)) = chi (∀ v, i z v = idx (s z)) := by
      refine (ite_eq_chi_mul 1).trans ((mul_one _).trans (congrArg chi (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (wires_tensor_eq_prod l c (n + 1) ..)).trans ?_))
    by_cases h : ∀ v, i z v = idx (s z)
    · rw [sym_T, Fin.prod_univ_succAbove _ (idx (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [chi_neg h, zero_mul, zero_mul]
  · have h : ∀ v, i z v = idx (s z) := chi_ne_zero.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x) : (names c n).tot x = 0 := (add_zero _).trans sum_const_zero
    refine (WeightedPlacedTensor.tot_addLabelLegs _ _ _ _ z).trans_le (ge_of_eq
      ((WeightedValue.tot_mul ..).trans ((congrArg₂ (· + ·) (hU _) (wires_tot_eq_sum l c (n + 1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (idx (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (sym_tot (s z)).symm

variable {c} in
theorem rawValue_symbol_zero_le (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.rad ≤ R) : (sym c c n l 0).rv F ≤
    (n + 1) * (raw l (End.plain A) c).rv F + Real.pi * R * Real.log (n + 1) := by
  have h := ((WeightedPlacedTensor.img_labelTransfer ..).trans (toldSym_img c n l)).rv_le_of_img F (sym_ne n l 0 hc hc)
  have h0 : 0 ≤ R := c.rad_nonneg.trans hR
  have hU : (names c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)),
    ((ite_eq_chi_mul 1).trans (mul_one _)).trans_ne (chi_ne_zero.2 fun _ _ => rfl)⟩
  have hV : V1 (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (V1_le_of_dist _ (fun _ => 0) h0 ?_).trans_eq (by rw [V1_const, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_le_rad v).trans hR)]
  rw [WeightedPlacedTensor.weightedValue_mul F hU (wires_tensor_ne_zero l _ hc), rawValue_wires F l _ hc, WeightedPlacedTensor.value_unit_eq_V1_mul_log_card, Fintype.card_fin, Nat.cast_succ] at h
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]

variable {c} in
theorem rawValue_symbol_convex (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.scale s) n l !₂[0, t * l]).rv F ≤
      s * (sym c c n l 0).rv F + t * (sym c (c.scale 0) n l !₂[0, l]).rv F := by
  let b := sym c (c.scale 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (WeightedPlacedTensor.rv F) (at_congr (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (rv_jointly_convex F (sym c c n l 0) (sym_ne n l 0 hc hc) _ b.y _ b.wt _ b.w0 hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t * l] = s • (0 : E2) + t • !₂[0, l]
      rw [smul_zero, zero_add, axis_smul]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · change n * c.w0 + s * c.w0 = s * (n * c.w0 + c.w0) + t * (n * c.w0 + 0 * c.w0)
    linear_combination -(n * c.w0) * hst

end AbcFoundations.Tiling.CokernelSymbol
