/- Reading edition
Expresses tensor powers of the labelled growth model through filled segment vertices and
builds contraction data from tensor powers, relating its decorated embedding to the
original tensor power.
-/

module

public import P.Auxiliary.P.PlanarGrowthModelLabellingPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FiniteAction
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B]
  [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : PlanarGrowthData B}

theorem exists_restriction_of_pullback (t : Decoration D Z' W') {S : StructuralData B Z' W' V X'} {T : StructuralData B Z W V X}
    (e : Z' ≃ Z) (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : Decoration D Z W, (∀ b, t'.nodeEntropy b = t.nodeEntropy b) ∧ (∀ i, t'.componentEntropy i = t.componentEntropy i) ∧
      RatRestricts (t.weightedLabelSum S) (t'.weightedLabelSum T) := by
  classical
  refine ⟨⟨t.ExtendedLabel, t.Db, t.Dc, fun b l z => k (t.u b l (e.symm z)),
    fun b l z => t.θ b l (e.symm z), t.η⟩, fun _ => rfl, fun _ => rfl,
    RatRestricts.sub' (fun | .inl v => g v | .inr _ => id) fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg (_ * ·) ?_) rfl
  refine (Fintype.sum_equiv (.piCongrRight fun _ => e.symm) _ _ fun z => ?_).symm
  simp only [h, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.apply_symm_apply] <;> rfl

variable {ExtendedLabel Db : Type} {Dc : D.J → Type} [Fintype ExtendedLabel] [Nonempty ExtendedLabel] [Fintype Db] [Nonempty Db]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def fillSegmentVertices (l : B → Fin n → ExtendedLabel) (x : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) :
    ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i =>
    (l (D.segmentNode j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem growth_model_tensor_pow_apply (T : StructuralData B Z W V X) (z : B → Fin n → Z × ExtendedLabel) (w : B → Fin n → W)
    (x : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) : (extendGradedFamily D ExtendedLabel Db Dc T).scale2 n z w x =
      if x = fillSegmentVertices (fun b i => (z b i).2) x ∧
          ∀ a, D.indexOf a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.scale2 n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  classical
  simp only [StructuralData.scale2, extendGradedFamily]
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h => ⟨funext fun p => ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩
  rcases p with p | j
  exacts [rfl, funext fun i => (h i).2 j]

open Classical in
def contractionDataOfTensorPower (u : B → (Fin n → Z × ExtendedLabel) → Fin n → W) (θ : B → (Fin n → Z × ExtendedLabel) → ℚ)
    (φ : D.J → (∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) → ℚ)
    (x₀ : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) :
    Decoration D (Fin n → Z) (Fin n → W) where
  ExtendedLabel := Fin n → ExtendedLabel
  Db := Fin n → Db
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def contractionFiberMap (u : B → (Fin n → Z × ExtendedLabel) → Fin n → W) (θ : B → (Fin n → Z × ExtendedLabel) → ℚ)
    (φ : D.J → (∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) → ℚ)
    (x₀ : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) :
    ∀ p, (Fin n → growthModelFiber D ExtendedLabel Db Dc X (.inl p)) →
      sumFamily (fun v => Fin n → X v) (contractionDataOfTensorPower u θ φ x₀).auxFibers p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def labelAndValueEquiv : (B → Fin n → ExtendedLabel) × (B → Fin n → Z) ≃ (B → Fin n → Z × ExtendedLabel) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem contract_growth_model_tensor_pow {P₀ : Type} (T : StructuralData B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × ExtendedLabel) → Fin n → W) (θ : B → (Fin n → Z × ExtendedLabel) → ℚ)
    {φ : D.J → (∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) → ℚ} (hφ : DependsOnFibers (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) :
    contractFibers (Sum.map pl id) φ (((extendGradedFamily D ExtendedLabel Db Dc T).scale2 n).weightedContraction u θ) x =
      (contractionDataOfTensorPower u θ φ x₀).weightedLabelSum (T.scale2 n) fun p => contractionFiberMap u θ φ x₀ p (x (.inl p)) := by
  classical
  have hf : ∀ (l : B → Fin n → ExtendedLabel) (x' : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p),
      (∀ p, x' (.inl p) = x (.inl p)) → fillSegmentVertices l x' = fillSegmentVertices l x := fun l x' h =>
    funext fun p => by rcases p with p | j <;> simp [fillSegmentVertices, h]
  have hη : ∀ (l : B → Fin n → ExtendedLabel) j, (contractionDataOfTensorPower u θ φ x₀).η j (l (D.segmentNode j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) = φ j (fillSegmentVertices l x) := by
    refine fun l j => hφ j _ _ fun p hp => ?_
    rcases p with p | j'
    · simp at hp
    · simp at hp
      subst hp
      simp [fillSegmentVertices]
  simp only [contractFibers, StructuralData.weightedContraction, Decoration.weightedLabelSum, mul_sum, Finset.ite_sum_zero]
  rw [sum_comm]
  refine Eq.trans ?_ (Fintype.sum_prod_type' _)
  refine Fintype.sum_equiv labelAndValueEquiv.symm _ _ fun z => ?_
  have h1 : ∀ p, (Sum.map pl id p).isLeft → fillSegmentVertices (fun b i => (z b i).2) x p = x p := by
    rintro (p | j) hp
    exacts [rfl, by simp at hp]
  rw [sum_eq_single (fillSegmentVertices (fun b i => (z b i).2) x), ite_cond_eq_true _ _ (eq_true h1), growth_model_tensor_pow_apply]
  · by_cases hc : ∀ a, D.indexOf a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2
    · rw [ite_cond_eq_true, ite_cond_eq_true]
      · refine congrArg₂ (· * ·) (prod_congr rfl fun j _ => ?_) ?_
        · exact (hη (fun b i => (z b i).2) j).symm
        · rfl
      all_goals first | exact eq_true hc | (apply eq_true; exact ⟨(hf _ _ fun _ => rfl).symm, hc⟩)
    · rw [ite_cond_eq_false, ite_cond_eq_false, mul_zero, mul_zero]
      all_goals first | exact eq_false hc | (apply eq_false; exact fun h => hc h.2)
  · intro x' _ hx'
    by_cases hC : ∀ p, (Sum.map pl id p).isLeft → x' p = x p
    · rw [ite_cond_eq_true _ _ (eq_true hC), growth_model_tensor_pow_apply, ite_cond_eq_false, mul_zero, mul_zero]
      apply eq_false
      exact fun h => hx' (h.1.trans (hf _ _ fun p => hC (.inl p) rfl))
    · exact ite_cond_eq_false _ _ (eq_false hC)
  · simp

end AuxiliaryTheory.PlanarValuation.FiniteAction
