module

public import AbcConjecture.Foundations.Tiling.CokernelSymbol.Symbol

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.CokernelSymbol

variable (F : Flat) {A B ι : Type}

open Classical in
theorem blk_const_loc [Fintype ι] (E : End B) :
    (End.blk fun _ : ι => E).Loc (E.lab Prod.snd Prod.fst fun o : Option E.L => o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.lab (Prod.snd : ι × B → B) Prod.fst
      fun o : Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x : ∀ v, (E.lab (Prod.snd : ι × B → B) Prod.fst fun o : Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (End.blk fun _ : ι => E).X o :=
    Option.rec (x (.inr none)) fun p => if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = End.emb (fun _ => E) i y := (End.eq_emb_iff _).2
    ⟨rfl, fun j v hj => ite_eq_right hj.symm, fun v => ite_eq_left rfl⟩
  refine End.Loc.of_basis (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x => ?_)
    (indicator_mem_localKernelSubmonoid (End.blk fun _ : ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, End.blk_T]) fun ω x y _ h => ?_
  · refine (congrArg _ (sum_chi_mul' _ (E.T ω.2)).symm).trans
      ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((chi_and _ _).symm.trans (congrArg chi (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (v | v)
      exacts [congrFun h.2 v, h.1 v]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | p
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (i : ι) (a : E.X p.2) => if i = p.1 then some a else none)
          (h' (.inr (some p.2)) rfl) (h' (.inl p.2) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (chi_ne_zero.1 h).trans (hφ _ _)
    exact ((End.tot_emb (a := fun _ => E) y).trans (End.tot_label_eq E Prod.snd Prod.fst _ (n ω.1 y)).symm).le

def split {n : ℕ} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) := (ω i, fun p => ω (i.succAbove p))

theorem pi_img_split {n : ℕ} (e : Fin (n + 1) → End A) (i : Fin (n + 1)) :
    (End.pi e).Img (((e i).mul (End.pi fun p => e (i.succAbove p))).comap (split i)) := by
  refine (End.Loc.of_pull (e := End.pi e) (e' := ((e i).mul (End.pi fun p => e (i.succAbove p))).comap (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1) (const_mem_localKernelSubmonoid 1)
    (fun ω z => ?_) fun _ z _ => ?_).img ?_
  · rintro (v | p) x₁ x₂ h
    exacts [h ⟨i, v⟩ rfl, h ⟨i.succAbove p.1, p.2⟩ rfl]
  · exact (Fin.prod_univ_succAbove _ i).trans (one_mul _).symm
  · refine ge_of_eq ((End.tot_mul (e i) (End.pi fun p => e (i.succAbove p)) _).trans ?_)
    exact (congrArg _ (End.tot_pi ..)).trans ((End.tot_pi e z).trans (Fin.sum_univ_succAbove _ i)).symm
  · rintro ⟨j, v⟩
    induction j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : End A) (n : ℕ) (l : ℝ)

open Classical in
abbrev col (i : Fin (n + 1)) : End (Fin (n + 1) → A) := End.pi fun p => if p = i then End.plain A else c

abbrev shared : End (A × (Fin n → A)) := (End.plain A).mul (End.pi fun _ : Fin n => c)

theorem col_img (i : Fin (n + 1)) : (col c n i).Img ((shared c n).comap (split i)) := by
  classical
  have h := pi_img_split (fun p => if p = i then End.plain A else c) i
  simpa only [ite_true, i.succAbove_ne, ite_false] using h

theorem col_ne [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (col c n i).T ω ≠ 0 := by
  classical
  have h (p : Fin (n + 1)) : ∃ ω x, (if p = i then End.plain A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact plain_ne.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2 ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩

abbrev row : WeightedPlacedTensor :=
  pencil l (fun _ : Unit => End.pi fun _ : Fin (n + 1) => End.plain A) (col c n) fun _ _ => 1

theorem row_ne [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h₁ : (pair l (End.plain _) (col c n 0)).T ≠ 0 := raw_plain_tensor_ne_zero l (col_ne c n hc 0)
  have h₂ := ((pair_img (End.plain_pi fun _ : Fin (n + 1) => A).2 (End.Img.refl _)).trans
    (img_pencil_single (fun _ : Unit => End.pi fun _ : Fin (n + 1) => End.plain A) (col c n) () 0)).ne_zero h₁
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₂
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul ((pencil_T _ _ _ _ z).symm.trans_ne hz)⟩

abbrev sharedCols : End (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((shared c n).lab Prod.snd Prod.fst fun o : Option (shared c n).L => o.elim 0 (shared c n).d).comap
    fun ω => (ω.1, split ω.1 ω.2)

abbrev sharedRow : WeightedPlacedTensor := link l (End.plain _) (sharedCols c n) fun β α => chi (β = α.2)

open Classical in
theorem link_blk_unit [Fintype ι] [Fintype B] (t : End B) (U : End (ι × B)) :
    (link l (End.blk fun _ : Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).Img
      (link l t U fun β α => chi (β = α.2)) := by
  rw [← link_comap l (End.blk fun _ : Unit => t) U (Prod.mk ()) id (k' := fun β α => chi (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (link_step (End.blk_slice_loc (fun _ : Unit => t) ()) (End.Loc.refl U) _).img

theorem row_img : (row c n l).Img
    ((sharedRow c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  have h : (End.blk fun i : Fin (n + 1) => (shared c n).comap (split i)).Loc (sharedCols c n) :=
    (blk_const_loc (shared c n)).comap fun ω : Fin (n + 1) × (Fin (n + 1) → A) => (ω.1, split ω.1 ω.2)
  exact (pencil_img (fun _ => (End.plain_pi fun _ : Fin (n + 1) => A).1) (col_img c n) _).trans
    (WeightedPlacedTensor.Img.up ((link_step (End.Loc.refl _) h _).img.trans (link_blk_unit l _ _)) _)

abbrev toldPlain : WeightedPlacedTensor := (sym c (End.plain A) n l 0).addLabelLegs (M := Fin (n + 1)) (idxLeg c (End.plain A) n l 0)
  (fun i => i) (shared c n).d

theorem sharedRow_img : (sharedRow c n l).Img (toldPlain c n l) := by
  let ψ (z : ∀ v, (sharedRow c n l).X v) : ∀ v, (sym c (End.plain A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine img_of_pull (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_) fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let i (o : Option (shared c n).L) : Fin (n + 1) := z (.inr (.inr o))
    let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (sharedCols c n).T α fun v => z (.inr v)
    calc _ = ∑ β, ∑ α, chi (β = α.2) * chi (top (ψ z) = β) * g α :=
          sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (plain_T ..)
      _ = ∑ j, g (j, top (ψ z)) := by
          rw [sum_comm, Fintype.sum_prod_type]
          simp only [mul_assoc, sum_chi_mul, sum_chi_mul']
      _ = g (i none, top (ψ z)) := Fintype.sum_eq_single _ fun j hj =>
          mul_eq_zero_of_left (chi_neg fun h => hj (h none).symm) _
      _ = _ := by
          refine Eq.symm ((ite_eq_chi_mul _).trans (congrArg₂ (· * ·) (congrArg chi (propext ?_)) (sym_T _)))
          exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((tot_link ..).trans ((congrArg₂ (· + ·) (plain_tot _) (End.tot_label_eq ..)).trans ((zero_add _).trans
      ((End.tot_mul ..).trans ((congrArg _ (End.tot_pi ..)).trans (Eq.symm ?_)))))).le
    exact (WeightedPlacedTensor.tot_addLabelLegs ..).trans (sym_tot _)

variable {c} in
theorem rawValue_row_le [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.rad ≤ R) :
    (row c n l).rv F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (End.plain A) n l 0).rv F + Real.pi * R * Real.log (n + 1) := by
  have h0 : 0 ≤ R := c.rad_nonneg.trans hR
  have h₁ := ((row_img c n l).trans ((sharedRow_img c n l).up _)).rv_le_of_img F (row_ne c n l hc)
  have h₂ := rawValue_told_le_add_pi_mul F (M := Fin (n + 1)) (sym c (End.plain A) n l 0) (sym_ne n l 0 hc plain_ne)
    (idxLeg c (End.plain A) n l 0) (fun i => i) (shared c n).d h0 (by
      rintro (v | ⟨p, v⟩)
      exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_le_rad v).trans hR)])
  rw [WeightedPlacedTensor.value_up_eq_add, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end AbcFoundations.Tiling.CokernelSymbol
