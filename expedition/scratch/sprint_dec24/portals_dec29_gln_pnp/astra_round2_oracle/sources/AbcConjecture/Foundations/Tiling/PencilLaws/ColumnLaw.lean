module

public import AbcConjecture.Foundations.Tiling.PencilLaws.Link

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling
open Flat (V1)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q] [DecidableEq Q]
  [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem WeightedPlacedTensor.ex_labelTransfer_le_mul_exp_radius (a : WeightedPlacedTensor) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → E2) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.addLabelLegs v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · rw [WeightedPlacedTensor.ex_of_zero F G (funext fun z => hM.elim (c (z (Sum.inl v₀))))]
    exact mul_nonneg (WeightedPlacedTensor.ex_nonneg F G a) (Real.exp_pos _).le
  have h := WeightedPlacedTensor.ex_labelTransfer_le F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => m₀) v₀ c)
    (fun x _ u hu v hv => by rw [mem_singleton.1 hu, mem_singleton.1 hv]) (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  have h₁ : V1 (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) ≤ Real.pi * R := by
    refine (V1_le_of_dist _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [V1_const, zero_add])
    rintro (⟨v, hv⟩ | p)
    · simpa [mem_singleton.1 hv] using hR
    · exact hq p
  have h₂ := V1_nonneg fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := WeightedPlacedTensor.ex_nonneg F G a
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

def End.lab (e : End A) (π : C → A) (c : C → M) (q : Q → E2) : End C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  finX := Sum.rec e.finX fun _ => inferInstance
  T γ z := chi (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  w0 := e.w0

omit [Fintype A] [Fintype C] in
theorem End.tot_label_eq (e : End A) (π : C → A) (c : C → M) (q : Q → E2) (z) :
    (e.lab π c q).tot z = e.tot fun l => z (.inl l) := by
  refine congrArg (· + e.w0) ((Fintype.sum_sum_type fun l => (e.lab π c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

theorem WeightedPlacedTensor.tot_addLabelLegs (a : WeightedPlacedTensor) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → E2) (z) :
    (a.addLabelLegs v₀ c q).tot z = a.tot fun v => z (.inl v) := by
  refine congrArg (· + a.w0) ((Fintype.sum_sum_type fun l => (a.addLabelLegs v₀ c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

omit [Fintype A] in
private theorem link_label_img_labelTransfer (s : ℝ) (t : End B) (e : End A) (π : C → A) (c : C → M) (q : Q → E2) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) : (link s t (e.lab π c q) k).Img
      ((link s t (e.lab π c fun _ : Unit => 0) k).addLabelLegs (M := M) (.inr (.inr ())) (fun x => x) q) := by
  refine WeightedPlacedTensor.Img.of_reads (Sum.elim (Sum.map id (Sum.map id fun _ => q₀)) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
    (fun | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id)
    (fun z => ?_) fun z _ => ?_
  · rintro ((l | l | l) | p)
    exacts [rfl, rfl, h₀.symm, rfl]
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((ite_eq_chi_mul _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
      (sum_congr rfl fun γ _ => (mul_left_comm ..).trans (congrArg _ ((mul_assoc ..).symm.trans ?_))))))
    refine congrArg (· * _) ((chi_and _ _).symm.trans (congrArg chi (propext ?_)))
    exact ⟨fun h p => (h.1 p).trans (h.2 ()), fun h => ⟨fun p => (h p).trans (h q₀).symm, fun _ => h q₀⟩⟩
  · refine ((tot_link ..).trans (Eq.symm ((WeightedPlacedTensor.tot_addLabelLegs ..).trans ((tot_link ..).trans ?_)))).le
    exact congrArg₂ (· + ·) rfl ((End.tot_label_eq ..).trans (End.tot_label_eq e π c q fun l => z (.inr l)).symm)

omit [Fintype A] in
theorem ex_link_label_le_mul_exp (s : ℝ) (t : End B) (e : End A) (π : C → A) (c : C → M) (q : Q → E2) {q₀ : Q} (h₀ : q q₀ = 0)
    (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) : (link s t (e.lab π c q) k).ex F G ≤
      (link s t (e.lab π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((link_label_img_labelTransfer s t e π c q h₀ k).ex_le F hG).trans
    (WeightedPlacedTensor.ex_labelTransfer_le_mul_exp_radius F (M := M) (link s t (e.lab π c fun _ : Unit => 0) k) (.inr (.inr ())) (fun x => x) q hR
      (fun p => (dist_zero_right _).trans_le (hq p)) hG)

omit [Fintype A] in
open Classical in
theorem End.blk_comp_loc_blk_label (a : ι → End A) (f : P → ι) :
    (blk fun p => a (f p)).Loc ((blk a).lab (Prod.map f id) Prod.fst (blk a).d) := by
  let n (p : P) (y : ∀ l, (a (f p)).X l) : ∀ l, ((blk a).lab (Prod.map f id) Prod.fst (blk a).d).X l :=
    Sum.rec (emb a (f p) y) fun _ => p
  let φ (x : ∀ l, ((blk a).lab (Prod.map f id) Prod.fst (blk a).d).X l) : ∀ o, (blk fun p => a (f p)).X o :=
    Option.rec (x (.inr none)) fun q =>
      if x (.inr (some ⟨f q.1, q.2⟩)) = q.1 then x (.inl (some ⟨f q.1, q.2⟩)) else none
  have hφ (p y) : φ (n p y) = emb (fun p => a (f p)) p y := (eq_emb_iff _).2
    ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (emb_self y l)⟩
  refine Loc.of_basis (fun ω => n ω.1) (fun ω => (a (f ω.1)).T ω.2) (fun ω x => ?_)
    (indicator_mem_localKernelSubmonoid (blk fun p => a (f p)).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, blk_T]) fun ω x y _ h => ?_
  · refine (congrArg _ (blk_T ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((chi_and _ _).symm.trans (congrArg chi (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | q
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (p : P) (c : Option _) => if p = q.1 then c else none)
          (h' (.inr (some ⟨f q.1, q.2⟩)) rfl) (h' (.inl (some ⟨f q.1, q.2⟩)) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (chi_ne_zero.1 h).trans (hφ _ _)
    exact ((tot_emb (a := fun p => a (f p)) y).trans ((tot_label_eq ..).trans (tot_emb y)).symm).le

omit [Fintype B] in
theorem End.label_lin_loc_blk_lin (a : ι → End A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((blk a).lab (Prod.map f id) Prod.fst fun _ : Unit => 0).lin fun β α => c α.1 * k β (Prod.map f id α)).Loc
      ((blk a).lin k) := by
  refine Loc.of_pull (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * chi (x (.inl none) = f (x (.inr ()))))
    (LocAt.mem (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, h (.inl none) rfl]) (fun β x => ?_)
    fun _ x _ => (tot_label_eq (blk a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  refine Eq.trans ?_ (congrArg _ (sum_blk a (k β) _).symm)
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single (α := P) (x (.inr ())) fun p hp => ?_).trans ?_)
  · exact sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left (chi_neg fun h => hp (h ()).symm) _)
  refine (sum_congr rfl fun ω _ => ?_).trans (mul_sum ..).symm
  refine (congrArg _ ((congrArg (· * _) (chi_pos fun _ => rfl)).trans (one_mul _))).trans ?_
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [chi_pos h, mul_one, mul_assoc, h]
    rfl
  · rw [chi_neg h, mul_zero, zero_mul]
    exact mul_eq_zero_of_right _ (blk_T_of_ne h)

theorem ex_link_duplicate_columns_le (s : ℝ) (t : End B) (a : ι → End A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (link s t (End.blk fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (link s t (End.blk a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  refine ((link_step (End.Loc.refl t) (End.blk_comp_loc_blk_label a f) _).img.ex_le F hG).trans
    ((ex_link_label_le_mul_exp F s t _ _ _ (End.blk a).d (q₀ := none) rfl _ hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((link_step_lin t (End.label_lin_loc_blk_lin a f c k)).img.ex_le F hG) (Real.exp_pos _).le))
  rintro (_ | ⟨i, l⟩)
  · exact norm_zero.trans_le hR
  · exact ha i l

theorem ex_link_col (s : ℝ) (t : End B) (a : ι → End A) (a' : ι' → End A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').Img (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R)
    (hG : 0 < G) : (link s t (End.blk a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (link s t (End.blk a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  let k' : B → P × A → ℚ := fun β α => q α.1.1.1 α.1.1.2 * k β (α.1.1.1, α.2)
  have e : (link s t (End.blk a') fun β α => ∑ i, k β (i, α.2) * q i α.1) =
      link s t ((End.blk a').comap (Prod.map (fun p : P => p.1.2) id)) k' := by
    refine (link_comap s t (End.blk a') id _ fun f => sum_congr rfl fun β _ => ?_).symm
    have hP (g : ι × ι' → ℚ) : ∑ p : P, q p.1.1 p.1.2 * g p.1 = ∑ p : ι × ι', q p.1 p.2 * g p := by
      rw [← sum_subtype (univ.filter fun p : ι × ι' => q p.1 p.2 ≠ 0) (by simp) fun p => q p.1 p.2 * g p]
      exact sum_filter_of_ne fun _ _ => left_ne_zero_of_mul
    calc _ = ∑ p : P, q p.1.1 p.1.2 * ∑ ω, k β (p.1.1, ω) * f β (p.1.2, ω) := by
          simp only [Fintype.sum_prod_type, mul_sum, k', mul_assoc, Prod.map, id]
      _ = _ := by
          rw [hP fun p => ∑ ω, k β (p.1, ω) * f β (p.2, ω), Fintype.sum_prod_type_right, Fintype.sum_prod_type]
          refine sum_congr rfl fun i' _ => ?_
          simp only [mul_sum, sum_mul]
          exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have h₁ := (link_step (s := s) (End.Loc.refl t) (End.blk_merge a' fun p : P => p.1.2) k').img
  have h₂ := link_img (s := s) (Relation.ReflTransGen.refl (a := t)) (End.blk_img fun p : P => h _ _ p.2) k'
  have h₃ := ex_link_duplicate_columns_le F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
  have h₄ : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 (Fintype.card_subtype_le _))
  have h₅ := WeightedPlacedTensor.ex_nonneg F G (link s t (End.blk a) k)
  rw [e]
  refine ((h₁.trans h₂).ex_le F hG).trans (h₃.trans ?_)
  gcongr

end AbcFoundations.Tiling
