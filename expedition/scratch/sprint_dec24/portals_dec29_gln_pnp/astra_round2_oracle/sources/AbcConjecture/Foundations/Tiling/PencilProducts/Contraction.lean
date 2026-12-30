module

public import AbcConjecture.Foundations.Tiling.PencilProducts.LinkProducts

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PencilProducts
open End
variable {A B : Type} (F : Flat) {R : ℝ}

def toEnd (Y : WeightedPlacedTensor) : End Unit := { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, w0 := Y.w0 }

def beside (e : End A) (Y : WeightedPlacedTensor) : End A := (e.mul (toEnd Y)).comap (·, ())

theorem tot_beside (e : End A) (Y : WeightedPlacedTensor) (z) :
    (beside e Y).tot z = e.tot (fun l => z (.inl l)) + Y.tot fun v => z (.inr v) := tot_mul e (toEnd Y) z

theorem beside_up (e : End A) (Y : WeightedPlacedTensor) (c : ℝ) : (beside e Y).up c = beside (e.up c) Y :=
  congrArg (fun w => { beside e Y with w0 := w }) (add_right_comm ..)

variable [Fintype A] [Fintype B]

theorem beside_mul_img (e : End A) (Y : WeightedPlacedTensor) (f : End B) : ((beside e Y).mul f).Img (beside (e.mul f) Y) := by
  refine Img.of_reads (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro ((l | l) | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inr l, rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩]
  · rw [prod_const_one, one_mul]
    exact mul_right_comm ..
  · refine ((tot_mul ..).trans ((congrArg (· + _) (tot_beside ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((tot_beside ..).trans (congrArg (· + _) (tot_mul ..)))

theorem mul_beside_img (f : End B) (e : End A) (Y : WeightedPlacedTensor) : (f.mul (beside e Y)).Img (beside (f.mul e) Y) := by
  refine Img.of_reads (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro (l | l | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩, Or.inr ⟨.inr l, rfl⟩]
  · rw [prod_const_one, one_mul]
    exact (mul_assoc ..).symm
  · refine ((tot_mul ..).trans ((congrArg (_ + ·) (tot_beside ..)).trans ((add_assoc ..).symm.trans ?_))).le
    exact Eq.symm ((tot_beside ..).trans (congrArg (· + _) (tot_mul ..)))

theorem beside_img {e e' : End A} (h : e.Img e') (Y : WeightedPlacedTensor) : (beside e Y).Img (beside e' Y) :=
  (h.mul (Img.refl _)).comap _

theorem link_beside_img (s : ℝ) (t : End B) (Y : WeightedPlacedTensor) (u : End A) (k : B → A → ℚ) :
    (link s (beside t Y) u k).Img ((link s t u k).mul (Y.shift !₂[0, s])) := by
  refine WeightedPlacedTensor.Img.of_reads (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    exact (mul_right_comm ..).trans (congrArg (· * _) (mul_assoc ..))
  · refine ((tot_link ..).trans ((congrArg (· + _) (tot_beside ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((WeightedValue.tot_mul ..).trans (congrArg (· + _) (tot_link ..)))

theorem plain_T (ω : A) (z) : (plain A).T ω z = chi (z () = ω) := (ite_eq_chi_mul 1).trans (mul_one _)

theorem tot_plain (z) : (plain A).tot z = 0 := (add_zero _).trans sum_const_zero

theorem link_plain_T (s : ℝ) (τ : End A) (z) : (link s τ (plain A) fun β α => chi (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  refine (sum_congr rfl fun β _ => (sum_congr rfl fun α _ => mul_assoc ..).trans (sum_chi_mul' β _)).trans ?_
  exact (sum_congr rfl fun β _ => (congrArg _ (plain_T ..)).trans (mul_comm ..)).trans (sum_chi_mul' ..)

theorem loc_contract (s : ℝ) (τ : End A) :
    (τ.shift !₂[0, s]).Loc (beside (plain A) (link s τ (plain A) fun β α => chi (β = α))) := by
  refine Loc.of_basis (P := fun _ => A × ∀ l, τ.X l)
    (fun ω p => Sum.rec (fun _ => ω) (Sum.rec p.2 fun _ => p.1)) (fun _ p => τ.T p.1 p.2) (fun ω x => ?_)
    (K := fun x x' => chi ((x' (.inr (.inr ())) : A) = x' (.inl ())) * chi ((fun l => x' (.inr (.inl l))) = x))
    (mul_mem_localKernelSubmonoid (LocAt.mem (z := 0) fun _ _ _ _ _ h => by rw [h (.inr (.inr ())) rfl, h (.inl ()) rfl])
      (indicator_mem_localKernelSubmonoid (τ.shift !₂[0, s]).d (fun l x x' => x' (.inr (.inl l)) = x l)
        (fun l _ _ _ _ h h' => by simp only [h l rfl, h' (.inr (.inl l)) rfl]) fun _ _ => funext_iff))
    (fun ω x => ?_) fun ω x p _ h => ?_
  · refine (congrArg₂ (· * ·) (plain_T ω fun l => x (.inl l)) (link_plain_T s τ fun l => x (.inr l))).trans ?_
    refine (congrArg _ (sum_chi_mul (J := A × ∀ l, τ.X l) (x (.inr (.inr ())), fun l => x (.inr (.inl l)))
      fun p => τ.T p.1 p.2).symm).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((chi_and ..).symm.trans (congrArg chi (propext ⟨fun h => funext ?_, ?_⟩)))
    · obtain ⟨rfl, rfl⟩ := h
      rintro (l | l | l) <;> rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine (sum_chi_mul (J := A × ∀ l, τ.X l) (ω, x) fun p => τ.T p.1 p.2).symm.trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (· * _) ((congrArg chi (propext Prod.ext_iff)).trans (chi_and ..))
  · obtain rfl : p.2 = x := chi_ne_zero.1 (right_ne_zero_of_mul h)
    refine Eq.ge ((tot_beside ..).trans ((congrArg₂ (· + ·) (tot_plain _) (tot_link ..)).trans ?_))
    exact (zero_add _).trans ((congrArg _ (tot_plain _)).trans (add_zero _))

theorem pair_cut_mid (s s' : ℝ) (t u : End A) :
    (pair (s + s') t u).Img ((pair s (plain A) u).mul ((pair s' t (plain A)).shift !₂[0, s])) := by
  have h₁ (k) : link (s + s') t u k = link s (t.shift !₂[0, s']) u k := by
    refine congrArg (fun y => (link s t u k).at_ y (link s t u k).wt (link s t u k).w0) (funext ?_)
    rintro (l | l)
    · change t.d l + !₂[0, s + s'] = t.d l + !₂[0, s'] + !₂[0, s]
      ext i
      fin_cases i <;> simp [add_assoc, add_comm]
    · rfl
  have h₂ (a b : WeightedPlacedTensor) (c c' : ℝ) (p : E2) : (a.up c).mul ((b.up c').shift p) = (a.mul (b.shift p)).up (c + c') :=
    congrArg (fun w => { a.mul (b.shift p) with w0 := w }) (add_add_add_comm ..)
  rw [pair_eq, pair_eq, pair_eq, h₁, h₂, add_mul, neg_add]
  exact ((link_step (loc_contract s' t) (Loc.refl u) _).img.trans (link_beside_img ..)).up _

theorem exists_cut (τ : End A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) : ∃ Y : WeightedPlacedTensor, Y.T ≠ 0 ∧ Y.rv F = τ.gain F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.Img (beside (plain A) Y) := by
  have h0 : (!₂[0, 0] : E2) = 0 := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (link 0 τ (plain A) fun β α => chi (β = α)).T = 0
  ·
    have hτ0 (ω x) : τ.T ω x = 0 := (link_plain_T 0 τ (Sum.rec x fun _ => ω)).symm.trans (congrFun h _)
    refine ⟨(WeightedPlacedTensor.unit Unit τ.d).up (τ.gain F), Function.ne_iff.2 ⟨fun _ => (), ?_⟩, ?_, hτ,
      Loc.img ⟨_, const_mem_localKernelSubmonoid 0, fun ω x => ?_, fun _ _ _ _ h => absurd rfl h⟩ fun l => Or.inr ⟨.inr l, rfl⟩⟩
    · exact (ite_eq_left fun _ _ => rfl).trans_ne one_ne_zero
    · simp [WeightedPlacedTensor.value_up_eq_add, WeightedPlacedTensor.value_unit_eq_V1_mul_log_card]
    · simp [hτ0]
  · have e := loc_contract 0 τ
    rw [show τ.shift !₂[0, 0] = τ by simp only [End.shift, h0, add_zero]] at e
    refine ⟨_, h, ?_, ?_, e.img fun l => Or.inr ⟨.inr (.inl l), ?_⟩⟩
    · rw [End.gain, pair_eq, WeightedPlacedTensor.value_up_eq_add, zero_mul, neg_zero, add_zero]
    · rintro (l | l)
      · exact (congrArg norm ((congrArg _ h0).trans (add_zero _))).trans_le (hτ l)
      · exact norm_zero.trans_le hR
    · exact (congrArg _ h0).trans (add_zero _)

end AbcFoundations.Tiling.PencilProducts
