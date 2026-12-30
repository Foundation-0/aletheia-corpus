module

public import AbcConjecture.Foundations.Tiling.PatternTensors.PairValue
import AbcConjecture.Foundations.Tiling.PatternTensors.LabelTransfer
import AbcConjecture.Foundations.Tiling.SupportFunction.Shapes

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PatternTensors
open Flat (V1)

def lp (δ : ℝ) : E2 := !₂[-δ, 0]

def lefts (δ : ℝ) : Fin 2 → E2 := ![lp δ, lp δ + !₂[0, 1]]

def poles : Fin 2 → E2 := ![0, 0 + !₂[0, 1]]

private theorem poles_eq : poles = ![0, !₂[0, 1]] := by rw [poles, zero_add]

private theorem leftPlaces_eq (δ : ℝ) : lefts δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  simp only [lefts, lp]
  congr 2
  ext i
  fin_cases i <;> simp

private theorem V1_rectangle {δ : ℝ} (hδ : 0 ≤ δ) : V1 (Sum.elim poles (lefts δ)) - V1 poles = δ := by
  have h0 : (0 : E2) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hr : Set.range (Sum.elim poles (lefts δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0, 1]] := by
    rw [Set.Sum.elim_range, poles_eq, leftPlaces_eq, h0]
    ext p
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  rw [V1_congr_range _ _ hr, V1_trapezoid (by linarith) (by linarith) zero_le_one, poles_eq, V1_pair,
    dist_zero_left, SupportFunction.norm_eq_sqrt]
  simp
  ring

private theorem le_V1_lefts_sub {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → E2) {u v : V} (hu : y u = 0)
    (hv : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ V1 (Sum.elim y (lefts δ)) - V1 y := by
  have : Nonempty V := ⟨u⟩
  rw [zero_add] at hv
  conv_lhs => rw [← V1_rectangle hδ]
  simp only [V1_eq_halfPerimeter]
  refine SupportFunction.firstIntrinsicVolume_sub_le_sub_of_supportFunction (SupportFunction.isBounded_range _) (SupportFunction.isBounded_range _) (SupportFunction.isBounded_range _)
    (SupportFunction.isBounded_range _) fun θ => ?_
  have hmono : supp (Set.range y) θ ≤ supp (Set.range (Sum.elim y (lefts δ))) θ :=
    SupportFunction.supp_range_le fun w => SupportFunction.le_supp_range (Sum.elim y (lefts δ)) (.inl w) θ
  have hedge : supp (Set.range poles) θ = max (dirForm θ 0) (dirForm θ !₂[0, 1]) := by rw [poles_eq, SupportFunction.supp_pair]
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have : supp (Set.range (Sum.elim poles (lefts δ))) θ ≤ supp (Set.range poles) θ := by
      refine SupportFunction.supp_range_le ?_
      rintro (i | i)
      · exact SupportFunction.le_supp_range poles i θ
      · rw [hedge, leftPlaces_eq]
        have hneg := mul_nonneg hδ hc
        fin_cases i <;> exact SupportFunction.dirForm_le_edge (by simpa using hneg) (by simp) (by simp)
    linarith
  · have h1 : supp (Set.range y) θ ≤ supp (Set.range poles) θ := hedge ▸ SupportFunction.supp_range_le fun w =>
      SupportFunction.dirForm_le_edge (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2
    have h2 : supp (Set.range (Sum.elim poles (lefts δ))) θ ≤ supp (Set.range (Sum.elim y (lefts δ))) θ := by
      refine SupportFunction.supp_range_le ?_
      rintro (i | i)
      · rw [poles_eq]
        fin_cases i
        exacts [hu ▸ SupportFunction.le_supp_range (Sum.elim y (lefts δ)) (.inl u) θ,
          hv ▸ SupportFunction.le_supp_range (Sum.elim y (lefts δ)) (.inl v) θ]
      · exact SupportFunction.le_supp_range (Sum.elim y (lefts δ)) (.inr i) θ
    linarith

private theorem V1_step {δ : ℝ} (hδ : 0 ≤ δ) (t : E2) :
    V1 (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => lp δ + t) - V1 (fun _ : Unit => 0 + t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => lp δ + t) = Set.range ![0 + t, lp δ + t] := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
  rw [V1_congr_range _ _ hr, V1_pair, V1_const, dist_add_right, dist_zero_left, SupportFunction.norm_eq_sqrt]
  simp [lp, Real.sqrt_sq hδ]

private theorem zero_mem_hull {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : E2) ∈ segment ℝ (lp δ) !₂[x, 0] := by
  have hpos : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i
  fin_cases i
  · simp [lp]; ring
  · simp [lp]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def ax (x : Fin q → ℝ) (r : Fin q) : E2 := !₂[x r, 0]

abbrev generalPencil (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : E2) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : WeightedPlacedTensor :=
  pencil 1 (fun k => generalFrameEnd n p₀ (ax (z k)) (d k)) (fun i => generalFrameEnd n p₀ (ax (x i)) (c i)) m

abbrev generalPencilPattern (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : E2) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × Regs n → ∀ v, (generalPencil n m p₀ z d x c).X v :=
  pencilPattern 1 m (fun k => generalEndPattern p₀ (ax (z k)) (d k)) fun i => generalEndPattern p₀ (ax (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem isPatternTensor_generalPencil (p₀ : E2) : IsPatternTensor (generalPencil n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (generalPencilPattern n m p₀ z d x c) :=
  isPatternTensor_pencil 1 m (fun _ => isEndPattern_generalFrameEnd _ _ _) fun _ => isEndPattern_generalFrameEnd _ _ _

theorem tot_generalPencil (p₀ : E2) (σ) : (generalPencil n m p₀ z d x c).tot (generalPencilPattern n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (Regs n)) := by
  rw [tot_pencil, tot_generalFrameEnd, tot_generalFrameEnd]

private theorem blockPattern_congr {A : Type} {a : ι → End A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : blockPattern a ψ (i, ω) l = blockPattern a ψ (i', ω') l := by rw [hi, hω]

abbrev toldLeft (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : WeightedPlacedTensor :=
  ext (generalPencil n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (generalPencilPattern n m 0 z d x c) Prod.snd (lefts δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (Regs n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem le_ex_toldLeft {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ} (hG : 0 < G) :
    (generalPencil n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (Regs n)) / G) ≤
      (toldLeft n m δ z d x c).ex F G := by
  have hC := IsPatternTensor.le_ex_ext F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (μ := fun σ : κ × ι => m σ.1 σ.2)
    (isPatternTensor_generalPencil (n := n) m z d x c 0) ?_ ?_ (.inr none)
    ((knowsAt_col 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2)
    (lefts δ) hG
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (WeightedPlacedTensor.ex_nonneg F G _)) hC
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)) hG.le
    refine le_V1_lefts_sub hδ _ (u := .inr none) (v := .inl none) rfl rfl ?_
    have top : ∀ p : E2, 0 ≤ p 0 → p 1 = 0 → let p' : E2 := p + !₂[0, 1]; 0 ≤ p' 0 ∧ 0 ≤ p' 1 ∧ p' 1 ≤ 1 :=
      fun p h0 h1 => by simp [h0, h1]
    have low : ∀ p : E2, 0 ≤ p 0 → p 1 = 0 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun p h0 h1 => by simp [h0, h1]
    rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩)
    exacts [top 0 le_rfl rfl, top 0 le_rfl rfl, top _ (hz k r) rfl, low 0 le_rfl rfl, low 0 le_rfl rfl,
      low _ (hx i r) rfl]
  · have hg : ∀ (g : ∀ r, Equiv.Perm (Fin (n r))) (p : Fin q → E2) (c : ℝ) l (ω ω' : Regs n),
        generalEndPattern 0 p c ω l = generalEndPattern 0 p c ω' l → generalEndPattern 0 p c (g • ω) l = generalEndPattern 0 p c (g • ω') l := by
      rintro g p c (_ | r) ω ω' h
      exacts [congrArg (g • · : Regs n → Regs n) h, congrArg (g r) h]
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ σ' h
    · exact h
    · exact blockPattern_read (ψ := fun k ω => generalEndPattern (n := n) 0 (ax (z k)) (d k) (g • ω))
        (ψ' := fun k => generalEndPattern (n := n) 0 (ax (z k)) (d k)) (j := k) (s := (σ.1.1, σ.2)) (s' := (σ'.1.1, σ'.2))
        (hg g _ _ l) h
    · exact h
    · exact blockPattern_read (ψ := fun i ω => generalEndPattern (n := n) 0 (ax (x i)) (c i) (g • ω))
        (ψ' := fun i => generalEndPattern (n := n) 0 (ax (x i)) (c i)) (j := i) (s := (σ.1.2, σ.2)) (s' := (σ'.1.2, σ'.2))
        (hg g _ _ l) h
  · have hzero : ∀ {X : Type} (o o' : Option X), o.elim (0 : ℝ) (fun _ => 0) = o'.elim 0 fun _ => 0 := by
      rintro X (_ | _) (_ | _) <;> rfl
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ
    exacts [rfl, hzero _ _, rfl, hzero _ _]

theorem ex_toldLeft_le [Nonempty (Regs n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (toldLeft n m δ z d x c).ex F G ≤
      (generalPencil n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (Regs n)) / G) := by
  have h := (isPatternTensor_generalPencil (n := n) m z d x c 0).ex_ext_le F Prod.snd poles ?_ (lefts δ) hG
  · rwa [V1_rectangle hδ] at h
  · intro u
    fin_cases u
    · exact (knowsAt_col 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
    · exact (knowsAt_row 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev filled (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : End (Regs n) :=
  (generalFrameEnd n (lp δ) (ax x) c).tell (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev filledPattern (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : Regs n → ∀ l, (filled n δ x c).X l :=
  tellPattern (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (generalEndPattern (lp δ) (ax x) c)

theorem filled_hullOf [Nonempty (Regs n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r) (c : ℝ) :
    (filled n δ x c).HullOf (generalFrameEnd n (lp δ) (ax x) c) := by
  obtain ⟨ω₀⟩ := ‹Nonempty (Regs n)›
  refine ⟨Fin q, inferInstance, _, inferInstance, _, _, End.Img.refl _, fun r => ⟨{none, some r},
    Option.rec (fun ω => ω r) fun r' v => Function.update ω₀ r' v r, ?_, fun ω y hy => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (zero_mem_hull hδ (hx r))
    exacts [⟨none, .inl rfl, rfl⟩, ⟨some r, .inr rfl, rfl⟩]
  · obtain rfl := (isEndPattern_generalFrameEnd _ _ _).eq hy
    rintro _ (rfl | rfl)
    exacts [rfl, Function.update_self r _ ω₀]

theorem ex_toldLeft_le_generalPencil [Nonempty (Regs n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (toldLeft n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (generalPencil n m (lp δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let χ := fun k => filledPattern n δ (z k) (d k - e)
  let ψ := fun i => filledPattern n δ (x i) (c i - e)
  let χ₀ := fun k => generalEndPattern (n := n) 0 (ax (z k)) (d k)
  let ψ₀ := fun i => generalEndPattern (n := n) 0 (ax (x i)) (c i)
  have hM := isPatternTensor_pencil 1 m (χ := χ) (ψ := ψ) (fun _ => (isEndPattern_generalFrameEnd _ _ _).tell _ _ _)
    fun _ => (isEndPattern_generalFrameEnd _ _ _).tell _ _ _
  refine ((isPatternTensor_ext _ _).ex_le hM ?_ (fun σ => ?_) F hG).trans (mul_le_mul_of_nonneg_left
    (ex_pencil_hull F hG (fun k => filled_hullOf hδ (hz k) _) (fun i => filled_hullOf hδ (hx i) _) m)
    (Real.exp_nonneg _))
  · rintro (((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) | u)
    · exact fun _ _ h => h (.inl none) rfl
    · intro σ σ' h
      have hk : σ.1.1 = σ'.1.1 := h (.inl none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (blockPattern_eq (ψ := χ) (h (.inl (some ⟨σ.1.1, .inr r⟩)) rfl)).2
      exact blockPattern_congr χ₀ hk hω (some ⟨k, none⟩)
    · exact fun _ _ h => blockPattern_read (ψ := χ₀) (ψ' := χ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inl (some ⟨k, .inl (some r)⟩)) rfl)
    · exact fun _ _ h => h (.inr none) rfl
    · intro σ σ' h
      have hi : σ.1.2 = σ'.1.2 := h (.inr none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (blockPattern_eq (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inr r⟩)) rfl)).2
      exact blockPattern_congr ψ₀ hi hω (some ⟨i, none⟩)
    · exact fun _ _ h => blockPattern_read (ψ := ψ₀) (ψ' := ψ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inr (some ⟨i, .inl (some r)⟩)) rfl)
    · fin_cases u
      · exact fun σ _ h => (blockPattern_eq (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inl none⟩)) rfl)).2
      · exact fun σ _ h => (blockPattern_eq (ψ := χ) (h (.inl (some ⟨σ.1.1, .inl none⟩)) rfl)).2
  · rw [tot_ext, tot_generalPencil, tot_pencil, tot_tell, tot_tell, tot_generalFrameEnd, tot_generalFrameEnd]
    linarith

theorem ex_generalPencil_le_toldLeft {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (generalPencil n m (lp δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((toldLeft n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let χ₀ := fun k => generalEndPattern (n := n) 0 (ax (z k)) (d k)
  let ψ₀ := fun i => generalEndPattern (n := n) 0 (ax (x i)) (c i)
  let χ := fun k => generalEndPattern (n := n) (lp δ) (ax (z k)) (d k - e)
  let ψ := fun i => generalEndPattern (n := n) (lp δ) (ax (x i)) (c i - e)
  have h₁ := isPatternTensor_ext (μ := fun σ => m σ.1.1 σ.1.2) (φ := generalPencilPattern n m 0 z d x c) Prod.snd (lefts δ)
  have h₂ := isPatternTensor_ext (μ := fun σ => m σ.1.1 σ.1.2)
    (φ := extensionPattern _ (fun σ => m σ.1.1 σ.1.2) (generalPencilPattern n m 0 z d x c) Prod.snd (lefts δ))
    (fun σ => some σ.1.2) fun _ : Unit => lp δ + 0
  have t₂ := h₁.ex_ext_le F (fun σ => some σ.1.2) (fun _ : Unit => 0 + 0)
    (fun _ _ _ h => congrArg some (h (.inl (.inr none)) (add_zero 0).symm)) (fun _ : Unit => lp δ + 0) hG
  have t₃ := h₂.ex_ext_le F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
    (fun _ _ _ h => congrArg some (h (.inl (.inl (.inl none))) rfl)) (fun _ : Unit => lp δ + !₂[0, 1]) hG
  rw [V1_step hδ] at t₂ t₃
  refine ((isPatternTensor_generalPencil m z _ x _ _).ex_le (isPatternTensor_ext _ _) ?_ (fun σ => ?_) F hG).trans
    (mul_le_mul_of_nonneg_left (t₃.trans (mul_le_mul_of_nonneg_right t₂ (Real.exp_nonneg _))) (Real.exp_nonneg _))
  · rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) σ σ' h
    · exact h (.inl (.inl (.inl (.inl none)))) rfl
    · have hk : σ.1.1 = σ'.1.1 := Option.some.inj (h (.inr ()) rfl)
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 1))) rfl
      exact blockPattern_congr χ hk hω (some ⟨k, none⟩)
    · exact blockPattern_read (ψ := χ) (ψ' := χ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inl (some ⟨k, some r⟩))))) rfl)
    · exact h (.inl (.inl (.inl (.inr none)))) rfl
    · have hi : σ.1.2 = σ'.1.2 := Option.some.inj (h (.inl (.inr ())) (add_zero _))
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 0))) rfl
      exact blockPattern_congr ψ hi hω (some ⟨i, none⟩)
    · exact blockPattern_read (ψ := ψ) (ψ' := ψ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inr (some ⟨i, some r⟩))))) rfl)
  · rw [tot_ext, tot_ext, tot_ext, tot_generalPencil, tot_generalPencil]
    linarith

theorem ex_generalPencil_left [Nonempty (Regs n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (Regs n))
    let L := (generalPencil n m (lp δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (generalPencil n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card (Option κ))))) ≤ H := by
  intro e L H
  have he : δ * Real.log (Fintype.card (Regs n)) / 1 = 2 * e / 1 := by simp only [e]; ring
  have h1 := (le_ex_toldLeft F (n := n) m z d x c hδ.le hz hx one_pos).trans
    (ex_toldLeft_le_generalPencil F m z d x c hδ hz hx e one_pos)
  have h2 := ex_generalPencil_le_toldLeft F (n := n) m z d x c hδ.le e one_pos
  have h3 := ex_toldLeft_le F (n := n) m z d x c hδ.le one_pos
  rw [he] at h1 h3
  refine ⟨le_of_mul_le_mul_right (h1.trans_eq (mul_comm _ _)) (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end AbcFoundations.Tiling.PatternTensors
