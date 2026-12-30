module

public import AbcConjecture.Foundations.Tiling.PencilLaws.ListTensors

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem WeightedPlacedTensor.tot_up (a : WeightedPlacedTensor) (c : ℝ) (x) : (a.up c).tot x = a.tot x + c := (add_assoc _ _ _).symm

theorem WeightedPlacedTensor.Img.up {a b : WeightedPlacedTensor} (h : a.Img b) (c : ℝ) : (a.up c).Img (b.up c) :=
  Relation.ReflTransGen.lift (WeightedPlacedTensor.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.tot_up c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.tot_up c x').symm)⟩) _ _ h

theorem WeightedPlacedTensor.ex_at_of_tot (G : ℝ) (a : WeightedPlacedTensor) (wt : ∀ v, a.X v → ℝ) (w0 : ℝ) (h : ∀ x, (a.at_ a.y wt w0).tot x = a.tot x) :
    (a.at_ a.y wt w0).ex F G = a.ex F G :=
  WeightedPlacedTensor.ex_eq_of_img F G
    (WeightedPlacedTensor.Img.of_reads id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (WeightedPlacedTensor.Img.of_reads id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).ge)

theorem WeightedPlacedTensor.ex_shift (G : ℝ) (a : WeightedPlacedTensor) (c : E2) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r / G)) (a.value_shift_eq F h c)).trans
      (ite_eq_right h).symm)

theorem WeightedPlacedTensor.ex_flip {F F' : Flat} (h : IsMirror F F') (G : ℝ) (a : WeightedPlacedTensor) : a.ex F' G = a.flip.ex F G := by
  rw [WeightedPlacedTensor.ex, WeightedPlacedTensor.value_mirror_eq_value_flip h]
  rfl

theorem WeightedPlacedTensor.ex_of_zero (G : ℝ) {a : WeightedPlacedTensor} (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

def End.shift (e : End A) (p : E2) : End A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem End.Loc.shift {e e' : End A} (h : e.Loc e') (p : E2) : (e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, comp_mem_localKernelSubmonoid hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem tot_link (s : ℝ) (t : End B) (u : End A) (k : B → A → ℚ) (z) :
    (link s t u k).tot z = t.tot (fun l => z (.inl l)) + u.tot fun l => z (.inr l) := End.tot_mul t u z

private theorem link_T (s : ℝ) (t : End B) (u : End A) (k : B → A → ℚ) (z) :
    (link s t u k).T z = (((t.shift !₂[0, s]).mul u).lin fun _ : Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)

theorem link_step {s : ℝ} {t t' : End B} {u u' : End A} (h : t.Loc t') (h' : u.Loc u') (k : B → A → ℚ) :
    (link s t u k).Step (link s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').lin fun _ : Unit => Function.uncurry k
  exact WeightedPlacedTensor.step_of_ker hK (fun x => (link_T s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (link_T s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((link_T s t' u' k x').symm.trans_ne h₀)

theorem link_img {s : ℝ} {t t' : End B} {u u' : End A} (h : t.Img t') (h' : u.Img u') (k : B → A → ℚ) :
    (link s t u k).Img (link s t' u' k) :=
  WeightedPlacedTensor.Img.trans (Relation.ReflTransGen.lift (link s · u k)
      (fun _ _ h => link_step (End.step_iff.1 h).2 (End.Loc.refl u) k) _ _ h)
    (Relation.ReflTransGen.lift (link s t' · k)
      (fun _ _ h => link_step (End.Loc.refl t') (End.step_iff.1 h).2 k) _ _ h')

theorem link_comap (s : ℝ) (t : End B) (u : End A) (φ : B' → B) (ψ : A' → A) {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    link s (t.comap φ) (u.comap ψ) k' = link s t u k := by
  refine congrArg (link s t u k).withTensor (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem link_eq_lin (s : ℝ) (t : End B) (u : End A) (k : B → A → ℚ) :
    link s t u k = link s t (u.lin k) fun β β' => chi (β = β') := by
  refine congrArg (link s t u k).withTensor (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_chi_mul' β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm

theorem link_step_lin {s : ℝ} (t : End B) {u : End A} {u' : End A'} {k : B → A → ℚ} {k' : B → A' → ℚ}
    (h : (u.lin k).Loc (u'.lin k')) : (link s t u k).Step (link s t u' k') := by
  rw [link_eq_lin s t u, link_eq_lin s t u']
  exact link_step (End.Loc.refl t) h _

theorem link_up (s : ℝ) (t : End B) (u : End A) (k : B → A → ℚ) (c c' : ℝ) :
    link s (t.up c) (u.up c') k = (link s t u k).up (c + c') :=
  congrArg ((link s t u k).at_ (link s t u k).y (link s t u k).wt) (add_add_add_comm ..)

theorem link_smul_img (s : ℝ) (t : End B) (u : End A) (c : ℚ) (k : B → A → ℚ) :
    (link s t u fun β α => c * k β α).Img (link s t u k) := by
  refine (link_step_lin t (End.Loc.of_pull (e := u.lin fun β α => c * k β α) (e' := u.lin k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (const_mem_localKernelSubmonoid c) (fun β x => ?_) fun _ _ _ => le_rfl)).img
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α * u.T α x) c).symm

private theorem link_swap_img (s : ℝ) (t : End B) (u : End A) (k : B → A → ℚ) (p q : E2)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((link s t u k).shift p).Img ((link (-s) u t fun α β => k β α).shift q) := by
  refine WeightedPlacedTensor.Img.of_reads Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((tot_link s t u k z).trans (Eq.symm ((tot_link (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _

theorem ex_link_swap (G s : ℝ) (t : End B) (u : End A) (k : B → A → ℚ) :
    (link s t u k).ex F G = (link (-s) u t fun α β => k β α).ex F G := by
  have h : (!₂[0, s] : E2) + 0 = !₂[0, s] := add_zero _
  have h' : (0 : E2) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := link_swap_img (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← WeightedPlacedTensor.ex_shift F G _ 0, WeightedPlacedTensor.ex_eq_of_img F G (link_swap_img s t u k _ _ h h') h₂, WeightedPlacedTensor.ex_shift]

theorem link_flip (s : ℝ) (t : End B) (u : End A) (k : B → A → ℚ) :
    (link s t u k).flip = link (-s) t.flip u.flip k := by
  refine congrArg (fun y => (link s t u k).at_ y (link s t u k).wt (link s t u k).w0) (funext ?_)
  rintro (l | l)
  · change refl2 (t.d l + !₂[0, s]) = refl2 (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [refl2, add_comm]
  · rfl

end AbcFoundations.Tiling
