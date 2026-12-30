module

public import AbcConjecture.Foundations.Tiling.StepTarget.PairValues

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.StepTarget

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : TwoSided C R) {ι μ : Type} [Fintype ι] [Fintype μ]

theorem ones_le_add (b : R) (a : μ ⊕ ι → C) :
    r.ones (fun _ : Unit => b) a ≤ r.ones (fun _ : Unit => b) (a ∘ .inl) + r.ones (fun _ : Unit => b) (a ∘ .inr) := by
  have diag := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr) (fun _ _ => 1)
    (fun _ _ => 1) 0).1
  have row := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b) a
    (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1) (Matrix.of fun _ _ => 1)
    fun _ k _ => by cases k <;> exact le_rfl
  have prod : (Matrix.of fun (_ : Unit) (_ : Unit ⊕ Unit) => (1 : ℚ)) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) = fun _ _ => 1 := by
    ext k i
    cases i <;> simp [Matrix.mul_apply, Matrix.fromBlocks]
  rw [Sum.elim_comp_inl_inr] at diag
  rw [prod, diag] at row
  exact_mod_cast row

theorem ones_split (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.ones (fun _ : Unit => b) a + ∑ m, r.one b (a (e m)) ≤
      r.ones (fun _ : Unit => b) (a ∘ e) + ∑ i, r.one b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have h1 : r.ones (fun _ : Unit => b) (a ∘ E) = r.ones (fun _ : Unit => b) a :=
    congrArg NNReal.toReal (r.reindex (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _))
  have h2 := ones_le_add r b (a ∘ E)
  have h3 := r.le_sum_one (fun _ : Unit => b) ((a ∘ E) ∘ .inr) fun _ _ => 1
  have h4 : ∑ i, r.one b (a i) = ∑ m, r.one b (a (e m)) + ∑ i, r.one b (((a ∘ E) ∘ .inr) i) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]
    rfl
  have h5 : (a ∘ E) ∘ .inl = a ∘ e := rfl
  rw [Fintype.sum_unique] at h3
  rw [h1, h5] at h2
  unfold TwoSided.ones at h2 ⊢
  linarith
end rank

theorem one_height {C R : Type} {r : HeightedRankFunction C R} (hr : r.Shifts) (b : Tag R) (c : C) (h : ℝ) :
    r.one b ⟨c, h⟩ = Real.exp h * r.one b ⟨c, 0⟩ := by
  have key := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [Function.comp_def, Tag.up, TwoSided.one] using key

def colsPencil {A : Type} [Fintype A] (l : ℝ) (c : End A) (n : ℕ) : WeightedPlacedTensor :=
  pencil l (fun _ : Unit => End.pi fun _ : Fin (n + 1) => End.plain A)
    (fun i : Fin (n + 1) => End.pi fun p => if p = i then End.plain A else c) fun _ _ => 1

def twoPencil {A : Type} [Fintype A] (l : ℝ) (c : End A) (β : ℝ) : WeightedPlacedTensor :=
  pencil l (fun _ : Unit => End.plain A) (fun o : Bool => if o then c.up β else End.plain A) fun _ _ => 1

def slots {A P : Type} [Fintype A] [Fintype P] (c : End A) (f : P → Bool) : End (P → A) :=
  End.pi fun p => if f p then c else End.plain A

theorem slots_up {A P : Type} [Fintype A] [Fintype P] (c : End A) (f : P → Bool) (l β : ℝ) :
    (slots c f).up (l * ∑ p, if f p then β else 0) =
      End.pi fun p => if f p then c.up (l * β) else End.plain A := by
  rw [slots, mul_sum, ← pi_up]
  congr 1
  funext p
  cases f p <;> simp [up_zero]

theorem rad_slots {A P : Type} [Fintype A] [Fintype P] (c : End A) (f : P → Bool) :
    (slots c f).rad ≤ Fintype.card P * c.rad := by
  refine (End.rad_pi _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [rad_plain] using c.rad_nonneg
  · simp

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, End (𝒜 σ)}

theorem tendsto_slots {ι : Type} [Fintype ι] [DecidableEq ι] (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ))
    (hl : 0 < l) (hP : Tendsto (fun σ => (pair l (End.plain _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (pair l (End.pi fun _ : ι => End.plain (𝒜 σ)) (slots (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [slots, ex_pair_pi]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · exact tendsto_const_nhds.congr' (hA.mono fun σ hσ => (ex_pair_plain F hl.le l).symm)
  · exact hP

theorem exists_cols (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).rad) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (pair l (End.plain _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (twoPencil l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (colsPencil l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤ Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have hslot := tendsto_slots F 𝒰 (ι := Fin (n + 1)) hA hl hP
  obtain ⟨r, hr, hshift⟩ := exists_isRk F 𝒰 hl (fun (f : Fin (n + 1) → Bool) σ => slots (c σ) f)
    (fun (_ : Unit) σ => End.pi fun _ : Fin (n + 1) => End.plain (𝒜 σ))
    (fun f => squeeze_zero (fun _ => End.rad_nonneg _) (fun σ => rad_slots _ f) (by simpa using hc.const_mul _))
    (fun _ => squeeze_zero (fun _ => End.rad_nonneg _) (fun σ => End.rad_pi _) (by simp [rad_plain]))
    fun f _ => ⟨_, (hslot f).eventually_le_const (lt_add_one _)⟩
  let a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool) := fun f => ⟨f, ∑ p, if f p then β else 0⟩
  let e : Fin (n + 1) → Fin (n + 1) → Bool := fun i p => !decide (p = i)
  have he : Function.Injective e := fun i i' h => by simpa [e] using congrFun h i
  have hone (f) : r.one ⟨(), 0⟩ (a f) = ∏ p, if f p then Real.exp β * P else 1 := by
    rw [one_height hshift, tendsto_nhds_unique (hr.one F f ()) (hslot f), Real.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by cases f p <;> simp
  have hall : ∑ f, r.one ⟨(), 0⟩ (a f) = (Real.exp β * P + 1) ^ (n + 1) := by
    simp only [hone]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ (o : Bool) => if o then Real.exp β * P else 1]
    simp
  have hsome : ∑ i, r.one ⟨(), 0⟩ (a (e i)) = (n + 1) * (Real.exp β * P) ^ n := by
    have h (i) : r.one ⟨(), 0⟩ (a (e i)) = (Real.exp β * P) ^ n := by
      rw [hone, Fin.prod_univ_succAbove _ i]
      simp [e]
    simp [h]
  have norms_le_uniformBound : T ^ (n + 1) ≤ r.ones (fun _ : Unit => ⟨(), 0⟩) a := by
    refine le_of_tendsto_of_tendsto' (hT.pow _) (hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1) fun σ => ?_
    have h := le_ex_pencil_pi F (P := Fin (n + 1)) l hl (End.plain (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else End.plain _
    simpa only [Fintype.card_fin, mul_zero, neg_zero, up_zero, a, slots_up, twoPencil] using h
  refine ⟨r.ones (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, ?_, ?_⟩
  · refine (hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1).congr fun σ => ?_
    simp [up_zero, colsPencil, slots, e]
  · have hup : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := by
      funext i
      simp only [Function.comp, a, Tag.up, Fin.sum_univ_succAbove _ i]
      simp [e]
    have hcol := hshift.col (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) (fun _ _ => 1) (n * β)
    have split := ones_split r ⟨(), 0⟩ a he
    rw [hall, hsome, hup] at split
    rw [Real.exp_nat_mul] at hcol
    unfold TwoSided.ones at split norms_le_uniformBound ⊢
    linarith

theorem le_of_expansion {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P) (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  set Q := E * P with hQ
  have hQ0 : 0 < Q := mul_pos hE hP
  set u := (n + 1 : ℝ) / Q with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hQ0).2 hn
  have huQ : u * Q = n + 1 := div_mul_cancel₀ _ hQ0.ne'
  have lower : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    simpa using pow_add_mul_le_add_pow (b := T - Q) hQ0.le (by linarith) (n + 1)
  have upper : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have h1 : 1 + 1 / Q ≤ Real.exp (1 / Q) := by linarith [Real.add_one_le_exp (1 / Q)]
    have h2 : Real.exp (1 / Q) ^ (n + 1) = Real.exp u := by
      rw [← Real.exp_nat_mul, hu]
      congr 1
      push_cast
      ring
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0]))).2
    calc (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ Q ^ (n + 1) * Real.exp (1 / Q) ^ (n + 1) := by gcongr
      _ ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
          rw [h2]
          gcongr
          linarith
  have expand : Q ^ (n + 1) * (1 + u + u ^ 2) = Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [← huQ]
    ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  have hpow : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q) - (n + 1) * Q ^ n * u := by
    rw [hQ, mul_pow]
    ring
  linarith

end AbcFoundations.Tiling.StepTarget
