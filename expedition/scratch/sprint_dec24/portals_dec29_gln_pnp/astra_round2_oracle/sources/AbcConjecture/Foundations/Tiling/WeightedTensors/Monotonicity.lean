module

public import AbcConjecture.Foundations.Tiling.WeightedTensor

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.WeightedValue
open WeightedPlacedTensor
variable {a b : WeightedPlacedTensor}

theorem weightedValue_degeneration_le_add {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (F : Flat) (o : V) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → E2)
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (h : IsDegen A e S T) (h0 : S ≠ 0) (hT : T ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} {c : ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v) + c) :
    (toIntegralFunctional F.toPFun y).letterWeightedValue S ws ≤ (toIntegralFunctional F.toPFun y).letterWeightedValue T wt + c := by
  have hsum (z : ∀ v, Y v) : ∑ v, (wt v (z v) + if v = o then c else 0) = ∑ v, wt v (z v) + c := by
    simp [sum_add_distrib]
  refine (weightedValue_mono_rational_degeneration F.toPFun y A e h h0 (wt := fun v a => wt v a + if v = o then c else 0)
    fun x z hz hA => ?_).trans ((toIntegralFunctional F.toPFun y).weightedValue_le_add_of_support hT fun z _ => (hsum z).le)
  rw [hsum]
  exact hw x z hz hA

section sites
variable {K V V' : Type} {X : V → Type} {X' : V' → Type} {y : V → E2} {y' : V' → E2} (S : Sites K X X' y y')

open Classical in
def table [Zero K] [One K] (x₀ : ∀ v, X' v) (o : Option S.Z) (α : ∀ v, X v) (β : ∀ v, X' v) : K :=
  if ∀ v, some (S.p' v) ≠ o → β v = x₀ v then o.elim 1 fun z => S.A z α β else 0

open Classical in
def spread (x₀ x' : ∀ v, X' v) (o : Option S.Z) (v : V') : X' v := if some (S.p' v) = o then x' v else x₀ v

theorem spread_self (x₀ x' : ∀ v, X' v) (v : V') : spread S x₀ x' (some (S.p' v)) v = x' v := ite_eq_left rfl

theorem eq_spread [Zero K] [One K] {x₀ : ∀ v, X' v} {ζ : Option S.Z → ∀ v, X v} {η : Option S.Z → ∀ v, X' v}
    (h : ∀ o, table S x₀ o (ζ o) (η o) ≠ 0) : η = spread S x₀ fun v => η (some (S.p' v)) v := by
  classical
  funext o v
  unfold spread
  split_ifs with hv
  · rw [← hv]
  · exact (ite_ne_right_iff.1 (h o)).1 v hv

theorem table_spread [Zero K] [One K] (x₀ x' : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (o : Option S.Z) :
    table S x₀ o (ζ o) (spread S x₀ x' o) = o.elim 1 fun z => S.A z (fun v => ζ (some (S.p v)) v) x' := by
  have h : ∀ v, some (S.p' v) ≠ o → spread S x₀ x' o v = x₀ v := fun v hv => ite_eq_right hv
  rw [table, ite_eq_left h]
  rcases o with _ | z
  · rfl
  · exact S.loc z _ _ _ _ (fun v hv => by rw [hv]) fun v hv => by rw [← hv, spread_self]

theorem sum_table [CommSemiring K] [Fintype V'] [DecidableEq V'] [DecidableEq S.Z] [∀ v, Fintype (X' v)]
    (x₀ : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (t : (∀ v, X' v) → K) :
    ∑ η : Option S.Z → ∀ v, X' v, (∏ o, table S x₀ o (ζ o) (η o)) * t (fun v => η (some (S.p' v)) v) =
      ∑ x', (∏ z, S.A z (fun v => ζ (some (S.p v)) v) x') * t x' := by
  refine (Fintype.sum_of_injective (spread S x₀) (fun x₁ x₂ h => funext fun v => ?_) _ _ (fun η hη => ?_)
    fun x' => ?_).symm
  · rw [← spread_self S x₀ x₁, h, spread_self]
  · obtain ⟨o, ho⟩ := not_forall.1 fun h => hη ⟨_, (eq_spread S (ζ := ζ) h).symm⟩
    rw [prod_eq_zero (mem_univ o) (not_not.1 ho), zero_mul]
  · simp only [table_spread, spread_self, Fintype.prod_option, Option.elim, one_mul]
end sites

theorem WeightedDegeneration.ne_zero (h : a.Deg b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  obtain ⟨S, e, hT, -⟩ := h
  intro hb
  refine h0 (funext fun x => ?_)
  simpa [hb] using (hT x e le_rfl).symm

theorem WeightedDegeneration.rv_le_of_weightedDegeneration (F : Flat) (h : a.Deg b) (h0 : a.T ≠ 0) : a.rv F ≤ b.rv F := by
  classical
  have hb := WeightedDegeneration.ne_zero h h0
  obtain ⟨S, e, hT, hw⟩ := h
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hb
  let y : Option S.Z → E2 := fun o => o.elim 0 S.place
  have ha' := weightedValue_push_eq F.toPFun (fun v => some (S.p v)) h0 y a.wt
  have hb' := weightedValue_push_eq F.toPFun (fun v => some (S.p' v)) hb y b.wt
  rw [show (y ∘ fun v => some (S.p v)) = a.y from funext fun v => (S.hp v).symm] at ha'
  rw [show (y ∘ fun v => some (S.p' v)) = b.y from funext fun v => (S.hp' v).symm] at hb'
  have exists_place_above₆ {V : Type} [Fintype V] {X : V → Type} (p : V → Option S.Z) (w : ∀ v, X v → ℝ)
      (ζ : Option S.Z → ∀ v, X v) : ∑ o, ∑ v with p v = o, w v (ζ o v) = ∑ v, w v (ζ (p v) v) := by
    rw [← sum_fiberwise univ p]
    exact sum_congr rfl fun o _ => sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]
  have key := weightedValue_degeneration_le_add F none y (table S x₀) e
    (S := push (fun v => some (S.p v)) a.T) (T := push (fun v => some (S.p' v)) b.T)
    (fun ζ i hi => by
      have := hT (fun v => ζ (some (S.p v)) v) i hi
      rw [← sum_table S x₀ ζ fun x' => Polynomial.C (b.T x')] at this
      exact this)
    (push_ne_zero h0 _) (push_ne_zero hb _)
    (ws := fun o α => ∑ v with some (S.p v) = o, a.wt v (α v))
    (wt := fun o β => ∑ v with some (S.p' v) = o, b.wt v (β v)) (c := b.w0 - a.w0) fun ζ η hη hA => by
      have := hw (fun v => ζ (some (S.p v)) v) _ hη fun z => by
        have hz := hA (some z)
        rw [eq_spread S hA, table_spread] at hz
        exact hz
      rw [exists_place_above₆, exists_place_above₆]
      unfold tot at this
      linarith
  rw [ha', hb'] at key
  unfold rv
  linarith

theorem Step.deg (h : a.Step b) : a.Deg b := by
  obtain ⟨S, hT, hw⟩ := h
  refine ⟨{ S with
    A := fun z x x' => Polynomial.C (S.A z x x')
    loc := fun z _ _ _ _ h h' => congrArg _ (S.loc z _ _ _ _ h h') }, 0, fun x i hi => ?_,
    fun x x' hx' hA => hw x x' hx' fun z hz => hA z (by simp [hz])⟩
  obtain rfl := Nat.le_zero.1 hi
  simp only [← map_prod, ← map_mul, ← map_sum, Polynomial.coeff_C_zero, hT x, ite_true]

theorem WeightedImage.ne_zero (h : a.Img b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ h ih => exact WeightedDegeneration.ne_zero (Step.deg h) ih

theorem WeightedImage.rv_le_of_weightedImage (F : Flat) (h : a.Img b) (h0 : a.T ≠ 0) : a.rv F ≤ b.rv F := by
  induction h with
  | refl => exact le_rfl
  | tail h₁ h ih => exact ih.trans (WeightedDegeneration.rv_le_of_weightedDegeneration F (Step.deg h) (WeightedImage.ne_zero h₁ h0))

theorem Step.rv_le_of_step (F : Flat) (h : a.Step b) (h0 : a.T ≠ 0) : a.rv F ≤ b.rv F := WeightedDegeneration.rv_le_of_weightedDegeneration F (Step.deg h) h0

theorem Step.ne_zero (h : a.Step b) (h0 : a.T ≠ 0) : b.T ≠ 0 := WeightedDegeneration.ne_zero (Step.deg h) h0

theorem Step.of_rel (S : Sites Prop a.X b.X a.y b.y)
    (hT : ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x') → a.T x = b.T x' ∧ a.tot x ≤ b.tot x')
    (huniq : ∀ x x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → (∀ z, S.A z x x₁) → (∀ z, S.A z x x₂) → x₁ = x₂)
    (hex : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x') : a.Step b := by
  classical
  refine ⟨{ S with
    A := fun z x x' => if S.A z x x' then 1 else 0
    loc := fun z _ _ _ _ h h' => by rw [S.loc z _ _ _ _ h h'] }, fun x => ?_,
    fun x x' hx' hA => (hT x x' hx' fun z => (ite_ne_right_iff.1 (hA z)).1).2⟩
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  by_cases h : ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x'
  · obtain ⟨x', hx', hA⟩ := h
    rw [sum_eq_single x' (fun x₂ _ hne => ?_) (by simp), ite_eq_left hA, (hT x x' hx' hA).1]
    by_contra h2
    obtain ⟨h3, h4⟩ := ite_ne_right_iff.1 h2
    exact hne (huniq x _ _ h4 hx' h3 hA)
  · rw [not_not.1 fun hx => h (hex x hx)]
    exact (sum_eq_zero fun x' _ => not_not.1 fun h2 =>
      h ⟨x', (ite_ne_right_iff.1 h2).2, (ite_ne_right_iff.1 h2).1⟩).symm

theorem Step.of_reads (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.tot z ≤ b.tot fun v => r v (z (h v))) : a.Step b := by
  classical
  have hA (x : ∀ v, a.X v) (x' : ∀ v, b.X v) :
      ∏ u, (f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0) =
        if x' = fun v => r v (x (h v)) then ∏ u, f u (x u) else 0 := by
    rw [prod_mul_distrib, Fintype.prod_boole, mul_ite, mul_one, mul_zero]
    exact if_congr ⟨fun H => funext fun v => H _ v rfl, fun H _ v _ => congrFun H v⟩ rfl rfl
  refine ⟨⟨a.V, a.y, id, h, fun _ => rfl, hy,
    fun u x x' => f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0,
    fun u x₁ x₂ x₁' x₂' h₁ h₂ => ?_⟩, fun x => ?_, fun x x' hx' hne => ?_⟩
  · rw [h₁ u rfl]
    congr 1
    exact if_congr (forall₂_congr fun v hv => by rw [h₂ v hv, h₁ _ hv]) rfl rfl
  · simp only [hA, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hT x]
  · obtain ⟨rfl, h2⟩ := ite_ne_right_iff.1 (hA x x' ▸ prod_ne_zero_iff.2 fun u _ => hne u)
    exact hw x (hT x ▸ mul_ne_zero h2 hx')

theorem Step.of_cases (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (p : ∀ v, a.X v → Prop)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, (∀ v, p v (z v)) → a.T z = b.T fun v => r v (z (h v)))
    (h0 : ∀ z, a.T z ≠ 0 → ∀ v, p v (z v))
    (hw : ∀ z, a.T z ≠ 0 → a.tot z ≤ b.tot fun v => r v (z (h v))) : a.Step b := by
  classical
  refine Step.of_reads h hy (fun v x => if p v x then 1 else 0) r (fun z => ?_) hw
  rw [Fintype.prod_boole]
  split_ifs with hz
  · rw [one_mul, hT z hz]
  · rw [zero_mul]
    exact not_not.1 fun hx => hz (h0 z hx)

theorem tot_mul (a b : WeightedPlacedTensor) (z : ∀ v, (a.mul b).X v) :
    (a.mul b).tot z = a.tot (fun v => z (.inl v)) + b.tot fun v => z (.inr v) := by
  have : (a.mul b).tot z = ∑ v : a.V ⊕ b.V, (a.mul b).wt v (z v) + (a.w0 + b.w0) := rfl
  rw [this, Fintype.sum_sum_type]
  simp only [tot, mul]
  ring

end AbcFoundations.Tiling.WeightedValue
