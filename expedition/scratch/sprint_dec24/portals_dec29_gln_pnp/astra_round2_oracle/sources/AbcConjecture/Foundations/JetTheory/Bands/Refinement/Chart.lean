module

public import AbcConjecture.Foundations.JetTheory.Bands.Refinement.LevelSetCuts
public import AbcConjecture.Foundations.JetTheory.Bands.MixedCells

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Refine
open HCone HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem stable_iff_mem_elements {S : M.Sub Unit} {u : Module.End K M.W} : S.Stable u ↔ ∀ w ∈ el S, u w ∈ el S :=
  ⟨fun h _ hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem stable_iff_mapEnd {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.toPP.defEnd} : S.Stable u.1 ↔ S.mapEnd u ≤ S :=
  ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h ⟨x, hx, rfl⟩⟩
theorem mem_compl_iff {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ el P ↔ q w = w)
    (hq : ∀ w, q w ∈ el P) (h : IsCompl P N) (hN : N.Stable q) (w : M.W) : w ∈ el N ↔ q w = 0 := by
  have zero : ∀ w ∈ el N, q w = 0 := fun w hw => mem_elements_bot.1 (h.inf_eq_bot ▸ ⟨hq w, stable_iff_mem_elements.1 hN w hw⟩)
  refine ⟨zero w, fun h0 => ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_elements_sup.1 (h.sup_eq_top ▸ mem_elements_top w)
  rw [map_add, zero v hv, (hP u).1 hu, add_zero] at h0
  rwa [h0, zero_add]
theorem commute_of_stable {P N : M.Sub Unit} {q u : M.toPP.defEnd} (hq : q * q = q)
    (hP : ∀ w, w ∈ el P ↔ q.1 w = w) (hN : ∀ w, w ∈ el N ↔ q.1 w = 0) (h : P.Stable u.1) (h' : N.Stable u.1) :
    Commute u q := by
  have idem : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h₁ := (hP _).1 (stable_iff_mem_elements.1 h _ ((hP _).2 (idem w)))
  have h₂ := (hN _).1 (stable_iff_mem_elements.1 h' (w - q.1 w) ((hN _).2 (by rw [map_sub, idem, sub_self])))
  rw [map_sub, map_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm
theorem isCompl_step (c : HarderNarasimhan.Cells M) (n : ℤ) : IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  have box := c.int.box_step c.int'
  rw [c.opp] at box
  constructor
  · have := box 1
    rw [Fil.zero_step, ite_eq_right (by norm_num)] at this
    refine disjoint_iff.2 (bot_unique (this ▸ le_iSup_of_le (n + 1) (le_of_eq ?_)))
    congr 3; ring
  · have := box 0
    rw [Fil.zero_step, ite_eq_left (by norm_num)] at this
    refine codisjoint_iff.2 (top_unique (this ▸ iSup_le fun a => ?_))
    rcases le_or_gt (n + 1) a with h | h
    · exact inf_le_left.trans ((c.z.anti (Int.cast_le.2 h)).trans le_sup_left)
    · exact inf_le_right.trans ((c.z'.anti (Int.cast_le.2 (by omega))).trans le_sup_right)

namespace Tiles
theorem rep_of_step (F : Tiles M I) {c : HarderNarasimhan.Cells M} {f : I → ℤ} (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).Stable (F.p A)) : F.Rep c f := fun a => by
  constructor
  · rw [c.int.1, hz]; simp only [Int.ceil_le]
  · rw [c.int'.1]
    have h := isCompl_step c (-⌈a⌉)
    rw [hz, neg_neg] at h
    have e := mem_compl_iff (fun _ => F.mem_E) (F.p_mem _) h (hz' _ _)
    have le : ∀ k, a ≤ -f k ↔ ⌈a⌉ ≤ -f k := fun k => by rw [Int.ceil_le, Int.cast_neg]
    simp only [le]
    exact le_antisymm (le_of_elements fun w hw => mem_E_of_p_eq_zero (F.mem_E.2 (F.p_univ w)) ((e w).1 hw) (by tiles))
      (le_of_elements fun w hw => (e w).2 (p_eq_zero hw (by tiles)))
theorem eq_E_of_pieces (F : Tiles M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.Kept m S) {A : ℤ → Set I}
    (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) : S = F.E {k | k ∈ A (m k)} := by
  refine le_antisymm (le_of_elements fun w hw => ?_) (F.E_le fun k hk => le_trans ?_ ((h k).ge.trans inf_le_left))
  · rw [← F.p_univ w, ← F.sum_p_fiber m]
    refine Submodule.sum_mem _ fun n hn => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
    rw [Set.univ_inter]
    have : F.p {l | m l = m k} w ∈ el (S ⊓ F.E {l | m l = m k}) := ⟨hS _ w hw, F.p_mem _ w⟩
    rw [h, ← E_inter] at this
    exact elements_mono₂ (E_mono fun l hl => by rw [Set.mem_ofPred_eq, show m l = m k from hl.2]; exact hl.1) this
  · exact le_inf (E_mono (Set.singleton_subset_iff.2 hk)) (E_mono (Set.singleton_subset_iff.2 rfl))
theorem stable_p (F : Tiles M I) {S : M.Sub Unit} (h : ∀ k, S.Stable (F.pr k).1) (A : Set I) : S.Stable (F.p A) := by
  refine stable_iff_mem_elements.2 fun w hw => ?_
  simp only [p, P, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  split_ifs
  exacts [stable_iff_mem_elements.1 (h k) w hw, Submodule.zero_mem _]
theorem P_singleton (F : Tiles M I) (k : I) : F.P {k} = F.pr k := by
  rw [P, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp), ite_eq_left (Set.mem_singleton k)]

def prod (F : Tiles M I) (G : Tiles M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) : Tiles M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  orth q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.orth _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.orth _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem prod_P_left (F : Tiles M I) (G : Tiles M J) (h) (A : Set I) : (F.prod G h).P {q | q.1 ∈ A} = F.P A := by
  simp only [P, prod, Fintype.sum_prod_type, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.mul_sum, G.sum]
theorem prod_P_right (F : Tiles M I) (G : Tiles M J) (h) (B : Set J) : (F.prod G h).P {q | q.2 ∈ B} = G.P B := by
  simp only [P, prod, Fintype.sum_prod_type_right, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.sum_mul, F.sum]

def ofChain (Q : ℕ → M.toPP.defEnd) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0) (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    Tiles M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  orth i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn, sub_zero]
theorem ofChain_P (Q : ℕ → M.toPP.defEnd) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (ofChain Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  simp only [P, ofChain, Set.mem_ofPred_eq, Fin.le_def]
  have := Fin.sum_univ_eq_sum_range (fun i => if (k : ℕ) ≤ i then Q i - Q (i + 1) else 0) n
  rw [← Finset.sum_filter (s := Finset.range n),
    show (Finset.range n).filter ((k : ℕ) ≤ ·) = Finset.Ico (k : ℕ) n by ext; simp [and_comm],
    Finset.sum_Ico_eq_sub _ k.2.le, Finset.sum_range_sub', Finset.sum_range_sub', hn] at this
  convert this using 1
  abel
end Tiles

theorem exists_cut (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Fil.Opp α α') (t : ℝ) :
    ∃ (q : M.toPP.defEnd) (y : M.F), q * q = q ∧ (∀ w, w ∈ el (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ el (y.step 0) ↔ q.1 w = 0) ∧ Fil.Keeps α α' y ∧
      (∀ u u', Fil.Opp u u' → Fil.Keeps u u' α → Fil.Keeps u u' α' → Fil.Keeps u u' y) ∧
      ∀ x, Fil.Keeps α α' x → ∀ b, (x.step b).Stable q.1 := by
  let c := cell₃ p h 0 (1 - t) 1
  obtain ⟨π, idem, -, -, im, -, -, keep⟩ := c.exists_idem
  have st : ∀ x, Fil.Keeps α α' x → ∀ b, (x.step b).Stable (π 1).1 := fun x hx b =>
    stable_iff_mapEnd.2 ((keep _).1 (cells_keeps h 0 (1 - t) 1 hx b) 1)
  have hR : c.R = 1 := (exists_cells h (mesh_ne p 0) (1 - t) (1 * p ^ 0)).choose_spec.1.trans (by simp)
  have z₁ : c.z.step (0 + 1 : ℤ) = α.step t := by
    rw [cells_z_eq_intPart, intPart, Fil.round_step, Fil.step_clip_eq_ite, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    simp
  have low := c.int'.2.1
  have hP : ∀ w, w ∈ el (α.step t) ↔ (π 1).1 w = w := fun w => by
    rw [← mem_elements_mapEnd_top (idem 1), im, ← z₁, show c.z'.step (-(1 : ℤ)) = ⊤ by simpa [hR] using low]
    simp
  have compl := isCompl_step c 0
  rw [z₁, neg_zero, Int.cast_zero] at compl
  exact ⟨π 1, c.z', idem 1, hP, mem_compl_iff hP (fun w => (hP _).2 (LinearMap.congr_fun
    (congrArg Subtype.val (idem 1)) w)) compl (st _ (keeps_cells_at_level h 0 (1 - t) 1).2 0), (keeps_cells_at_level h 0 (1 - t) 1).2,
    fun u u' hu h₁ h₂ => (keeps_cells_of_keeps h 0 (1 - t) 1 hu h₁ h₂).2, st⟩

structure Chart (e : HarderNarasimhan.Cells M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I] extends Tiles M I where
  m : I → ℤ
  a : I → ℝ
  m_le : ∀ k, |m k| ≤ e.R
  a_mem : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  piece_eq : ∀ k, toTiles.E {l | m l = m k} = piece e (m k)
  keeps : ∀ n S, Fil.KeepsSub e.z e.z' S → S.mapEnd (toTiles.P {l | m l = n}) ≤ S
  le : ∀ s, toTiles.E {k | s ≤ a k} ≤ (α.clip ϱ).step s
  good : ∀ t ∈ Γ, toTiles.E {k | t ≤ a k} = (α.clip ϱ).step t
  stable : ∀ x : M.F, Fil.Keeps e.z e.z' x → Fil.Keeps α α' x → ∀ t A, (x.step t).Stable (toTiles.p A)

theorem exists_tiles_piece (e : HarderNarasimhan.Cells M) : ∃ F : Tiles M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = piece e k) ∧ ∀ k S, Fil.KeepsSub e.z e.z' S → S.Stable (F.pr k).1 := by
  obtain ⟨π, idem, orth, sum, im, -, -, keep⟩ := e.exists_idem
  refine ⟨⟨fun k => π k, fun k => idem k, fun k l h => orth k l fun e => h (Subtype.ext e), ?_⟩, fun k => ?_,
    fun k S hS => stable_iff_mapEnd.2 ((keep S).1 hS k)⟩
  · rw [Finset.sum_coe_sort _ π, sum]
  · rw [Tiles.E, Tiles.P_singleton]; exact im k

theorem exists_cuts (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Fil.Opp α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.toPP.defEnd, (∀ t, PP.Sub.mapEnd (q t) ⊤ = (α.clip ϱ).step t) ∧ (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧ (∀ x, Fil.Keeps α α' x → ∀ t b, (x.step b).Stable (q t).1) ∧
      ∀ (e : HarderNarasimhan.Cells M) (u : M.toPP.defEnd), Fil.Keeps e.z e.z' α → Fil.Keeps e.z e.z' α' →
        (∀ S, Fil.KeepsSub e.z e.z' S → S.Stable u.1) → ∀ t, Commute u (q t) := by
  choose q y idem im ker hy hy' st using exists_cut p h
  have self : Fil.Keeps α α' α := (h.keeps_iff α).2 (par_self h)
  have comm : ∀ s t, Commute (q s) (q t) := fun s t =>
    commute_of_stable (idem t) (im t) (ker t) (st s α self t) (st s _ (hy t) 0)
  have mul : ∀ s t, s ≤ t → q s * q t = q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (im s _).1 (elements_mono₂ (α.anti hst) ((im t _).2 (LinearMap.congr_fun (congrArg Subtype.val (idem t)) w))))
  let q' : ℝ → M.toPP.defEnd := fun t => if t ≤ -ϱ then 1 else if t ≤ ϱ then q t else 0
  have cases : ∀ t, q' t = 1 ∨ q' t = q t ∨ q' t = 0 := fun t => by simp only [q']; split_ifs <;> simp
  have mul' : ∀ s t, s ≤ t → q' s * q' t = q' t ∧ q' t * q' s = q' t := fun s t hst => by
    simp only [q']
    split_ifs <;> first | (exfalso; linarith) | simp [mul s t hst, (comm t s).eq]
  refine ⟨q', fun t => ?_, fun t ht => ite_eq_left ht, fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩
  · have idem' := (mul' t t le_rfl).1
    refine PP.Sub.ext fun x => (mem_elements_mapEnd_top idem' (w := x ())).trans ?_
    simp only [q', Fil.step_clip_eq_ite, NNReal.coe_natCast]
    split_ifs
    · exact iff_of_true rfl trivial
    · exact (im t _).symm
    · exact eq_comm.trans mem_elements_bot.symm
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst, (mul' s t hst).1]
    · rw [max_eq_left hst, (mul' t s hst).2]
  · rcases cases t with e | e | e <;> rw [e]
    exacts [fun _ hw => hw, st t x hx b, fun _ _ => Submodule.zero_mem _]
  · rcases cases t with e' | e' | e' <;> rw [e']
    exacts [Commute.one_right u, commute_of_stable (idem t) (im t) (ker t) (hu _ (h₁ t))
      (hu _ (hy' t _ _ e.opp h₁ h₂ 0)), Commute.zero_right u]

theorem exists_tiles_cuts {q : ℝ → M.toPP.defEnd} {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : Tiles M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin T.card ↪o ℝ, Set.range t = T := ⟨_, T.range_orderEmbOfFin rfl⟩
  have mem : ∀ i, t i ∈ Set.Icc (-ϱ) ϱ := fun i => by
    have : t i ∈ insert (-ϱ) hΓ.toFinset := hT ▸ Finset.mem_coe.1 (ht ▸ Set.mem_range_self i)
    rcases Finset.mem_insert.1 this with e | e
    · rw [e]; exact Set.left_mem_Icc.2 (neg_le_self hϱ)
    · exact (hΓ.mem_toFinset.1 e).2
  have surj : ∀ s ∈ insert (-ϱ) hΓ.toFinset, ∃ i, t i = s := fun s hs =>
    show s ∈ Set.range t from ht ▸ Finset.mem_coe.2 (hT ▸ hs)
  obtain ⟨i₀, hi₀⟩ := surj _ (Finset.mem_insert_self _ _)
  let Q : ℕ → M.toPP.defEnd := fun i => if h : i < T.card then q (t ⟨i, h⟩) else 0
  have Qlt : ∀ i : Fin T.card, Q i = q (t i) := fun i => dite_eq_left i.2
  have Qge : ∀ i, ¬i < T.card → Q i = 0 := fun i hi => dite_eq_right hi
  have Q0 : Q 0 = 1 := (Qlt ⟨0, i₀.pos⟩).trans (one _ (hi₀ ▸ t.monotone (Nat.zero_le _)))
  have Qmul : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    by_cases hi : i < T.card
    · by_cases hj : j < T.card
      · rw [Qlt ⟨i, hi⟩, Qlt ⟨j, hj⟩, mul, ← t.monotone.map_max]; exact (Qlt _).symm
      · rw [Qge j hj, Qge (max i j) (by omega), mul_zero]
    · rw [Qge i hi, Qge (max i j) (by omega), zero_mul]
  refine ⟨_, Tiles.ofChain Q T.card Q0 (Qge _ (lt_irrefl _)) Qmul, t, mem,
    fun s hs => surj s (Finset.mem_insert_of_mem (hΓ.mem_toFinset.2 hs)), fun i => ?_, fun i => ?_⟩
  · simp only [t.le_iff_le]
    rw [Tiles.ofChain_P, Qlt]
  · by_cases hi : (i : ℕ) + 1 < T.card
    · exact ⟨_, _, .inl (congrArg₂ (· - ·) (Qlt i) (Qlt ⟨_, hi⟩))⟩
    · exact ⟨_, 0, .inr ((congrArg₂ (· - ·) (Qlt i) (Qge _ hi)).trans (sub_zero _))⟩

theorem exists_chart (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Fil.Opp α α') (ϱ : ℕ) (e : HarderNarasimhan.Cells M)
    (h₁ : Fil.Keeps e.z e.z' α) (h₂ : Fil.Keeps e.z e.z' α') {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Chart e α α' ϱ Γ I) := by
  obtain ⟨F, hF, hF'⟩ := exists_tiles_piece e
  obtain ⟨q, im, one, mul, st, comm⟩ := exists_cuts p h ϱ
  obtain ⟨n, G, t, mem, surj, hG, hG'⟩ := exists_tiles_cuts ϱ.cast_nonneg one mul hΓ
  have cFG : ∀ k i, Commute (F.pr k) (G.pr i) := fun k i => by
    have c := comm e _ h₁ h₂ (hF' k)
    obtain ⟨s, s', e' | e'⟩ := hG' i <;> rw [e']
    exacts [(c s).sub_right (c s'), c s]
  have left := F.prod_P_left G cFG
  have right := F.prod_P_right G cFG
  have pr : ∀ k, (F.prod G cFG).pr k = F.pr k.1 * G.pr k.2 := fun _ => rfl
  generalize F.prod G cFG = H at left right pr
  have cut : ∀ i, H.E {k | t i ≤ t k.2} = (α.clip ϱ).step (t i) := fun i => by
    rw [← im, ← hG, ← right]; rfl
  refine ⟨_, _, ⟨⟨H, fun k => k.1, fun k => t k.2, fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2), fun k => mem _,
    fun k => ?_, fun n S hS => ?_, fun s => ?_, fun s hs => ?_, fun x hx hx' b => H.stable_p fun k => ?_⟩⟩⟩
  · rw [← hF, Tiles.E, Tiles.E, ← left]
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
  · have := F.stable_p (fun k => hF' k S hS) {l | (l : ℤ) = n}
    rw [Tiles.p, ← left] at this
    exact stable_iff_mapEnd.1 this
  · refine H.E_le fun k hk => le_trans (Tiles.E_mono ?_) ((cut k.2).le.trans ((α.clip ϱ).anti hk))
    rintro l rfl
    exact le_refl (t l.2)
  · by_cases hs' : s ∈ Set.Icc (-ϱ : ℝ) ϱ
    · obtain ⟨i, rfl⟩ := surj s ⟨hs, hs'⟩
      exact cut i
    · rw [Fil.step_clip_eq_ite, NNReal.coe_natCast]
      rcases not_and_or.1 hs' with h' | h'
      · rw [ite_eq_left (not_le.1 h').le]
        exact H.E_eq_top fun k => (not_le.1 h').le.trans (mem _).1
      · rw [ite_eq_right fun h'' => h' (h''.trans (neg_le_self ϱ.cast_nonneg)), ite_eq_right h']
        exact H.E_eq_bot fun k hk => h' (le_trans hk (mem _).2)
  · have sq : ∀ s, ∀ w ∈ el (x.step b), (q s).1 w ∈ el (x.step b) := fun s => stable_iff_mem_elements.1 (st x hx' s b)
    refine stable_iff_mem_elements.2 fun w hw => pr k ▸ stable_iff_mem_elements.1 (hF' k.1 _ (hx b)) _ ?_
    obtain ⟨s, s', e' | e'⟩ := hG' k.2 <;> rw [e']
    exacts [Submodule.sub_mem _ (sq s w hw) (sq s' w hw), sq s w hw]
end AbcFoundations.JetTheory.Refine
