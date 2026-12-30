module

public import AbcConjecture.Foundations.Tiling.PencilProducts.SharedLegs
public import AbcConjecture.Foundations.Tiling.PencilProducts.Contraction

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PencilProducts
open End
open Flat (V1)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

theorem ex_attach_near (a : WeightedPlacedTensor) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → WeightedPlacedTensor) (hY : ∀ m, (Y m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.attach v₀ c Y).ex F G ≤
      (a.addWt v₀ fun x => (Y (c x)).rv F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  classical
  have h := WeightedPlacedTensor.ex_attach_le F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun x _ u hu v hv => by rw [mem_singleton.1 hu, mem_singleton.1 hv]) (mem_singleton_self v₀) Y hY hG
  rw [Function.update_self] at h
  have h₁ : V1 (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) ≤
      Real.pi * R := by
    refine (V1_le_of_dist _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [V1_const, zero_add])
    rintro (⟨v, hv⟩ | p)
    · simpa [mem_singleton.1 hv] using hR
    · exact hq p.1 p.2
  have h₂ := V1_nonneg fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := WeightedPlacedTensor.ex_nonneg F G (a.addWt v₀ fun x => (Y (c x)).rv F)
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

open Classical in
def hid (Y : M → WeightedPlacedTensor) : End M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := WeightedPlacedTensor.active (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  w0 := 0

def hiddenPattern (Y : M → WeightedPlacedTensor) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (hid Y).X p :=
  fun p => emb (fun m => toEnd (Y m)) m y (some p)

theorem hidden_tensor_eq_sum (Y : M → WeightedPlacedTensor) (m : M) (z) : (hid Y).T m z = ∑ y, chi (z = hiddenPattern Y m y) * (Y m).T y := by
  have h := blk_T (fun m => toEnd (Y m)) (m, ()) fun | none => m | some p => z p
  refine (Eq.symm (h.symm.trans (ite_eq_left rfl))).trans ?_
  refine sum_congr rfl fun y _ => congrArg (chi · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  exact funext fun o => by cases o <;> rfl

theorem tot_hiddenPattern (Y : M → WeightedPlacedTensor) (m : M) (y) : (Y m).w0 + (hid Y).tot (hiddenPattern Y m y) = (Y m).tot y := by
  refine Eq.trans ?_ (tot_emb (a := fun m => toEnd (Y m)) y)
  refine (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) (Eq.symm ?_))
  exact Fintype.sum_option fun o => (blk fun m => toEnd (Y m)).wt o (emb _ m y o)

theorem tot_blk_up (a : ι → End A) (g : ι → ℝ) (z) :
    (blk fun i => (a i).up (g i)).tot z = (blk a).tot z + g (z none) := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (blk fun i => (a i).up (g i)).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + g (z none)) ((add_zero _).trans (Fintype.sum_option fun o => (blk a).wt o (z o)))).trans ?_
  exact add_right_comm ..

variable (a : ι → End A) (c : ι → M) (Y : M → WeightedPlacedTensor)

def attachFactors : End (ι × A) := ((blk fun i => (a i).up (Y (c i)).w0).mul (hid Y)).comap fun ω => (ω, c ω.1)

theorem blk_beside_loc_attach (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (blk fun i => beside (a i) (Y (c i))).Loc (attachFactors a c Y) := by
  refine blk_loc_of_basis (e := attachFactors a c Y)
    (fun i y => Sum.rec (emb a i fun l => y (.inl l)) (hiddenPattern Y (c i) fun v => y (.inr v))) (fun ω x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i, l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (eq_emb_iff _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (blk_T a ω fun l => x (.inl l)) (hidden_tensor_eq_sum Y (c ω.1) fun l => x (.inr l))).trans
      ((sum_sum_pi (X := (beside (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((chi_and ..).symm.trans (congrArg chi (propext ?_))))
    refine ⟨fun h => funext ?_, ?_⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine Eq.ge ((tot_mul (blk fun i => (a i).up (Y (c i)).w0) (hid Y) _).trans ?_)
    refine (congrArg (· + _) (tot_blk_up a (fun i => (Y (c i)).w0) (emb a i fun l => y (.inl l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (tot_emb _) (tot_hiddenPattern ..)).trans (tot_beside ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [emb_ne _ hj l, emb_ne (a := fun m => toEnd (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [emb_self _ l, emb_self (a := fun m => toEnd (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem link_attach_img_link_blk_attach (t : End B) (k : B → ι × A → ℚ) :
    (link s t (attachFactors a c Y) k).Img ((link s t (blk a) k).attach (.inr none) c Y) := by
  refine WeightedPlacedTensor.Img.of_reads (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (hid Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := blk_T_of_ne (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine ((tot_link ..).trans (Eq.symm ((WeightedValue.tot_attach ..).trans ((congrArg (· + _) (tot_link ..)).trans ?_)))).le
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((tot_mul _ (hid Y) _).trans ?_)))
    refine (congrArg (· + _) (tot_blk_up a (fun i => (Y (c i)).w0) _)).trans ((add_assoc ..).trans ?_)
    exact congrArg _ (congrArg _ (add_zero _))

theorem ex_link_beside [Nonempty M] (t : End B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (link s t (blk fun i => beside (a i) (Y (c i))) k).ex F G ≤
      (link s t (blk fun i => (a i).up ((Y (c i)).rv F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  refine (((link_step (Loc.refl t) (blk_beside_loc_attach a c Y hc) k).img.trans (link_attach_img_link_blk_attach a c Y t k)).ex_le F hG).trans
    ((ex_attach_near F (link s t (blk a) k) (.inr none) c Y hY hR
      (fun m v => (dist_zero_right _).trans_le (hq m v)) hG).trans
      (mul_le_mul_of_nonneg_right (WeightedPlacedTensor.Img.ex_le F ?_ hG) (Real.exp_pos _).le))
  refine WeightedPlacedTensor.Img.of_reads id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ => ?_
  · rw [prod_const_one, one_mul]
    rfl
  · refine ((WeightedValue.tot_addWt ..).trans ((congrArg (· + _) (tot_link ..)).trans ((add_assoc ..).trans ?_))).le
    exact Eq.symm ((tot_link ..).trans (congrArg _ (tot_blk_up a (fun i => (Y (c i)).rv F) _)))

private def one : WeightedPlacedTensor := { WeightedPlacedTensor.unit Unit (Empty.elim : Empty → E2) with T := fun _ => 1 }

private theorem img_beside_one (e : End A) : e.Img (beside e one) := by
  refine Img.of_reads (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((tot_beside ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans (add_zero _)))

omit [Fintype A] in
private theorem up_up (e : End A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with w0 := w }) (add_assoc ..)

theorem ex_pencil_row_cut {r r' : End A} {Y : WeightedPlacedTensor} (h : r'.Img (beside r Y)) (hY : Y.T ≠ 0) (hR : 0 ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → End A) (a : ι → End A) (m : Matrix (Option κ) ι ℚ) :
    (pencil s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (pencil s (fun o => o.elim (r.up (w + Y.rv F)) b) a m).ex F G * Real.exp (Real.pi * R * Real.log 2 / G) := by
  have h1 : one.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : one.rv F = 0 := WeightedValue.value_eq_w0_of_isEmpty F ⟨Empty.elim⟩ h1
  have key := ex_link_beside F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ one Y) (blk a) (fun α β => chi (β.2 = α.2) * m β.1 α.1) ?_ ?_ hR ?_ hG
  · rw [← ex_link_swap, ← ex_link_swap, Fintype.card_bool, Nat.cast_ofNat] at key
    rw [pencil_eq, pencil_eq, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_up, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((link_img (blk_img ?_) (Img.refl _) _).ex_le F hG).trans (key.trans
      (mul_le_mul_of_nonneg_right ((link_img (blk_img ?_) (Img.refl _) _).ex_le F hG) (Real.exp_pos _).le)))
      (Real.exp_pos _).le
    · rintro (_ | k)
      exacts [beside_up r Y w ▸ h.up le_rfl, img_beside_one _]
    · rintro (_ | k)
      · exact up_up r w _ ▸ Img.refl _
      · simpa [End.up, h2] using Img.refl (b k)
  · rintro (_ | i) (_ | j) v hv
    exacts [rfl, v.elim, absurd hv Bool.false_ne_true, v.elim]
  · rintro (_ | _)
    exacts [hY, h1]
  · rintro (_ | _) v
    exacts [hq v, v.elim]

end AbcFoundations.Tiling.PencilProducts
