module

public import AbcConjecture.Foundations.Tiling.WeightedTensor
public import AbcConjecture.Foundations.Tiling.HolderIncrement
import AbcConjecture.Foundations.Tiling.WeightedValues.DegenerationBoundKey
import AbcConjecture.Foundations.Tiling.WeightedTensors.AttachedFactor
import AbcConjecture.Foundations.Tiling.WeightedTensors.ChainRule

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling
open Flat (V1)

def IsMirror (F F' : Flat) : Prop := ∀ x : Placed E2, F'.val x = F.val { x with y := fun v => refl2 (x.y v) }

def WeightedPlacedTensor.Knows (a : WeightedPlacedTensor) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace WeightedPlacedTensor
variable (F : Flat) {G : ℝ} {a b c : WeightedPlacedTensor}

theorem ex_nonneg (G : ℝ) (a : WeightedPlacedTensor) : 0 ≤ a.ex F G := by
  unfold ex
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem ex_of_ne_zero (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.rv F / G) := ite_eq_right h
theorem ex_of_eq_zero (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

theorem ex_le_mul_exp (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.rv F ≤ b.rv F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases h0 : a.T = 0
  · exact (ex_of_eq_zero F G h0).trans_le (mul_nonneg (ex_nonneg F G b) (Real.exp_pos _).le)
  · rw [ex_of_ne_zero F G h0, ex_of_ne_zero F G (h h0).1, ← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h h0).2 hG.le)

theorem exp_le_of_weightedValue_le (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.rv F ≤ b.rv F) : a.ex F G ≤ b.ex F G := by
  simpa using ex_le_mul_exp F hG (s := 0) (by simpa using h)

theorem ex_pos (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := (Real.exp_pos _).trans_eq (ex_of_ne_zero F G h).symm
theorem ex_rpow (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : WeightedPlacedTensor) : a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases h0 : a.T = 0
  · rw [ex_of_eq_zero F G h0, ex_of_eq_zero F G' h0, Real.zero_rpow (div_pos hG hG').ne']
  · rw [ex_of_ne_zero F G h0, ex_of_ne_zero F G' h0, ← Real.exp_mul, div_mul_div_cancel₀ hG.ne']

theorem value_up_eq_add (a : WeightedPlacedTensor) (c : ℝ) : (a.up c).rv F = a.rv F + c := (add_assoc ..).symm
theorem ex_up (a : WeightedPlacedTensor) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [ex_of_eq_zero F G h0, ex_of_eq_zero F G (a := a.up c) h0, mul_zero]
  · rw [ex_of_ne_zero F G h0, ex_of_ne_zero F G (a := a.up c) h0, value_up_eq_add, add_div, Real.exp_add, mul_comm]

theorem Img.refl (a : WeightedPlacedTensor) : a.Img a := Relation.ReflTransGen.refl
theorem Img.trans (h : a.Img b) (h' : b.Img c) : a.Img c := Relation.ReflTransGen.trans h h'
theorem Step.img (h : a.Step b) : a.Img b := Relation.ReflTransGen.single h

theorem Img.of_reads (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.tot z ≤ b.tot fun v => r v (z (h v))) : a.Img b :=
  Step.img (WeightedValue.Step.of_reads h hy f r hT hw)
theorem Img.rv_le_of_img (h : a.Img b) (h0 : a.T ≠ 0) : a.rv F ≤ b.rv F := WeightedValue.WeightedImage.rv_le_of_weightedImage F h h0
theorem Img.ex_le (h : a.Img b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  exp_le_of_weightedValue_le F hG fun h0 => ⟨WeightedValue.WeightedImage.ne_zero h h0, WeightedValue.WeightedImage.rv_le_of_weightedImage F h h0⟩
theorem Deg.ex_le (h : a.Deg b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  exp_le_of_weightedValue_le F hG fun h0 => ⟨WeightedValue.WeightedDegeneration.ne_zero h h0, WeightedValue.WeightedDegeneration.rv_le_of_weightedDegeneration F h h0⟩

theorem weightedValue_mul (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).rv F = a.rv F + b.rv F := WeightedValue.weightedValue_mul₂ F ha hb
theorem ex_mul (a b : WeightedPlacedTensor) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_of_eq_zero F G ha, zero_mul]
    exact ex_of_eq_zero F G (funext fun _ => mul_eq_zero_of_left (congrFun ha _) _)
  by_cases hb : b.T = 0
  · rw [ex_of_eq_zero F G hb, mul_zero]
    exact ex_of_eq_zero F G (funext fun _ => mul_eq_zero_of_right _ (congrFun hb _))
  rw [ex_of_ne_zero F G ha, ex_of_ne_zero F G hb, ex_of_ne_zero F G (WeightedValue.mul_ne_zero ha hb), weightedValue_mul F ha hb, add_div,
    Real.exp_add]

theorem value_unit_eq_V1_mul_log_card {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → E2) :
    (unit M y).rv F = V1 y * Real.log (Fintype.card M) := by
  classical
  have hT : (unit M y).T = unitOn (A := M) univ := funext fun z : V → M => by
    by_cases h : ∀ u v, z u = z v
    · exact (ite_eq_left h).trans (ite_eq_left fun u _ v _ => h u v).symm
    · exact (ite_eq_right h).trans (ite_eq_right fun h' => h fun u v => h' u (mem_univ u) v (mem_univ v)).symm
  rw [← WeightedValue.g_eq_V1 F, ← F.unit, ← zfun_val_eq_val_at, ← IntegralFunctional.letterWeightedValue_zero _ (unitOn_ne_zero _)]
  exact (add_zero _).trans (congrArg (fun T => (toIntegralFunctional F.toPFun y).letterWeightedValue (X := fun _ => M) T 0) hT)

theorem ex_sum {ι : Type} [Fintype ι] (a : WeightedPlacedTensor) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G) (h : V1 a.y ≤ G) :
    (a.withTensor (∑ i, T i)).ex F G ≤ ∑ i, (a.withTensor (T i)).ex F G := by
  classical
  by_cases h0 : ∑ i, T i = 0
  · exact (ex_of_eq_zero F G (a := a.withTensor _) h0).trans_le (sum_nonneg fun _ _ => ex_nonneg ..)
  have h1 := mul_le_mul_of_nonneg_right
    ((toIntegralFunctional F.toPFun a.y).exp_weightedValue_sum_le_sum_exp T a.wt ((WeightedValue.g_eq_V1 F a.y).trans_le h) hG h0) (Real.exp_pos (a.w0 / G)).le
  rw [← Real.exp_add, ← add_div, sum_mul, sum_filter] at h1
  refine (ex_of_ne_zero F G (a := a.withTensor _) h0).trans_le (h1.trans_eq (sum_congr rfl fun i _ => ?_))
  split_ifs with hi
  · rw [← Real.exp_add, ← add_div]
    exact (ex_of_ne_zero F G (a := a.withTensor _) hi).symm
  · exact (ex_of_eq_zero F G (a := a.withTensor _) (not_not.1 hi)).symm

open Classical in
theorem ex_chain {M : Type} [Fintype M] (a : WeightedPlacedTensor) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.Knows S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ V1 fun v : S => a.y v) :
    ∑ m, (a.withTensor fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  set T : M → (∀ v, a.X v) → ℚ := fun m x => if c v₀ (x v₀) = m then a.T x else 0 with hT
  by_cases h0 : a.T = 0
  · refine (sum_eq_zero fun m _ => ex_of_eq_zero F G (funext fun x => ?_)).trans_le (ex_nonneg ..)
    exact (ite_congr rfl (fun _ => congrFun h0 x) fun _ => rfl).trans (ite_self _)
  rw [ex_of_ne_zero F G h0, ← Fintype.sum_subtype_add_sum_subtype (T · ≠ 0),
    sum_eq_zero (s := (univ : Finset {m // ¬T m ≠ 0})) fun m _ => ex_of_eq_zero F G (not_not.1 m.2), add_zero]
  exact (sum_congr rfl fun m _ => ex_of_ne_zero F G m.2).trans_le
    (WeightedValue.chain_slices F a S c hc h₀ hG h (fun m : {m // T m ≠ 0} => m.1) (fun m => m.2) Subtype.val_injective)

theorem ex_labelTransfer_le {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedPlacedTensor) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.Knows S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → E2) (hG : 0 < G) :
    (a.addLabelLegs v₀ (c v₀) q).ex F G ≤ a.ex F G *
      Real.exp ((V1 (Sum.elim (fun v : S => a.y v) q) - V1 fun v : S => a.y v) * Real.log (Fintype.card M) / G) :=
  ex_le_mul_exp F hG fun h => by
    classical
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    have h0 : a.T ≠ 0 := Function.ne_iff.2 ⟨_, (ite_ne_right_iff.1 hz).2⟩
    exact ⟨h0, WeightedValue.value_labelTransfer_le F a v₀ q c h0 S hc h₀⟩

theorem img_labelTransfer {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedPlacedTensor) (v₀ : a.V) (c : a.X v₀ → M)
    (q : Q → E2) : a.Img (a.addLabelLegs v₀ c q) := Step.img (WeightedValue.step_labelTransfer a v₀ c q)

theorem le_ex_labelTransfer {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M] [MulAction.IsPretransitive Γ M] [Fintype Q]
    [DecidableEq Q] (a : WeightedPlacedTensor) (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M) (hc : ∀ g x, c (ρ v₀ g x) = g • c x)
    (q : Q → E2) (hG : 0 < G) :
    a.ex F G * Real.exp ((V1 (Sum.elim a.y q) - V1 a.y) * Real.log (Fintype.card M) / G) ≤
      (a.addLabelLegs v₀ c q).ex F G := by
  rw [mul_comm, ← ex_up]
  refine exp_le_of_weightedValue_le F hG fun h0 => ⟨WeightedValue.Step.ne_zero (WeightedValue.step_labelTransfer ..) h0, ?_⟩
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨c', rfl⟩ : ∃ c' : ∀ v, a.X v → M, c' v₀ = c :=
    ⟨Function.update (fun _ _ => c (x v₀)) v₀ c, Function.update_self ..⟩
  exact (value_up_eq_add ..).trans_le (WeightedValue.le_value_labelTransfer F a v₀ q c' ρ h0 hT hw hc)

theorem le_ex_attach {M : Type} [Fintype M] (a : WeightedPlacedTensor) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → WeightedPlacedTensor)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.addWt v₀ fun x => (Y (c x)).rv F).ex F G ≤ (a.attach v₀ c Y).ex F G :=
  exp_le_of_weightedValue_le F hG fun h0 => ⟨WeightedValue.attach_ne_zero v₀ c h0 hY, WeightedValue.rv_addWt_le_rv_attach F v₀ c h0 hY⟩

open Classical in
theorem ex_attach_le {M : Type} [Fintype M] (a : WeightedPlacedTensor) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.Knows S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → WeightedPlacedTensor) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.attach v₀ (c v₀) Y).ex F G ≤ (a.addWt v₀ fun x => (Y (c v₀ x)).rv F).ex F G *
      Real.exp ((V1 (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) - V1 fun v : S => a.y v) *
        Real.log (Fintype.card M) / G) := by
  refine le_trans ?_ (ex_labelTransfer_le F (a.addWt v₀ fun x => (Y (c v₀ x)).rv F) S c hc h₀ _ hG)
  refine le_trans (exp_le_of_weightedValue_le F hG fun h => ?_) ((WeightedValue.step_addWt_labelTransfer_comm v₀ (c v₀) _ _).img.ex_le F hG)
  have h0 : a.T ≠ 0 := fun h0 => h (funext fun _ => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := WeightedValue.Step.ne_zero (WeightedValue.step_labelTransfer a v₀ (c v₀) fun p : Σ m, (Y m).V => (Y p.1).y p.2) h0
  exact ⟨h1, WeightedValue.value_attach_le F v₀ (c v₀) h0 hY⟩

theorem ex_convex (a : WeightedPlacedTensor) (y y' : a.V → E2) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hG : 0 < G) :
    (a.at_ ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.at_ y w c).ex F G ^ (1 - θ) * (a.at_ y' w' c').ex F G ^ θ := by
  by_cases h0 : a.T = 0
  · exact (ite_eq_left h0).trans_le
      (mul_nonneg (Real.rpow_nonneg (ex_nonneg ..) _) (Real.rpow_nonneg (ex_nonneg ..) _))
  have h := (convexOn_weightedValue_places_weights F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) (sub_nonneg.2 hθ.2) hθ.1
    (sub_add_cancel ..)
  have hex (y w c) : (a.at_ y w c).ex F G = Real.exp (((toIntegralFunctional F.toPFun y).letterWeightedValue a.T w + c) / G) := ite_eq_right h0
  rw [hex, hex, hex, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((add_le_add_left h _).trans_eq ?_) hG.le)
  simp only [smul_eq_mul]
  ring

theorem value_scale_eq_mul (hF : F.Homog) (a : WeightedPlacedTensor) {t : ℝ} (ht : 0 ≤ t) : (a.scale t).rv F = t * a.rv F :=
  (congrArg (· + t * a.w0) (weightedValue_homogeneous F hF a.y a.wt ht)).trans (mul_add ..).symm
theorem ex_scale (hF : F.Homog) (a : WeightedPlacedTensor) {t : ℝ} (ht : 0 < t) : (a.scale t).ex F (t * G) = a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [ex_of_eq_zero F G h0, ex_of_eq_zero F _ (a := a.scale t) h0]
  · rw [ex_of_ne_zero F G h0, ex_of_ne_zero F _ (a := a.scale t) h0, value_scale_eq_mul F hF a ht.le, mul_div_mul_left _ _ ht.ne']

theorem value_shift_eq (a : WeightedPlacedTensor) (h : a.T ≠ 0) (c : E2) : (a.shift c).rv F = a.rv F :=
  have _ := h
  congrArg (· + a.w0) (weightedValue_translate F a.y a.wt c)

theorem value_mirror_eq_value_flip {F F' : Flat} (h : IsMirror F F') (a : WeightedPlacedTensor) : a.rv F' = a.flip.rv F := by
  have h1 (n : ℕ) (R : (∀ v, Fin n → a.X v) → ℚ) : F'.val (at' R a.y) = F.val (at' R fun v => refl2 (a.y v)) := h _
  change _ = (toIntegralFunctional F.toPFun fun v => refl2 (a.y v)).letterWeightedValue a.T a.wt + a.w0
  simp only [rv, IntegralFunctional.letterWeightedValue, zfun_val_eq_val_at, h1]
end WeightedPlacedTensor

theorem exists_isMirror (F : Flat) (h : F.Homog) : ∃ F' : Flat, F'.Homog ∧ IsMirror F F' := exists_mirror F h
theorem IsMirror.symm {F F' : Flat} (h : IsMirror F F') : IsMirror F' F := fun x => by
  have h2 (p : E2) : refl2 (refl2 p) = p := by
    ext i
    fin_cases i <;> simp [refl2]
  simp only [h _, h2]

end AbcFoundations.Tiling
