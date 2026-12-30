module

public import AbcConjecture.Foundations.Tiling.TensorNetwork.Factors
public import AbcConjecture.Foundations.Tiling.TensorNetwork.TelescopingCommunicationCost

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.NetworkSteps
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : CapData B} (t : Tables D Z W) (T : Fam B Z W V X) (T₀ : Fam B Z₀ W₀ V X₀)

def full : (∀ p, legs (fun v => X v × X₀ v) (fun _ : Q D => NodeLetters Z₀ W₀ t) p) → ℚ :=
  hs (wt t T T₀ fun _ => univ) (networkLocalFactor t (fun _ => True) (Acted univ) fun q z => z (nd D q))

def regroup : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × Ent t) × (Z₀ → Ent t) ≃
    Hid Z₀ W₀ X X₀ t × Ent t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem product_res :
    Res (kr (kr (copy T₀ fun _ => True) (act t T)) (tensorProdFamily (X := fun (_ : Z₀) _ => IdleEntryLetters t × Out t) fun _ => entry t V ∅))
      (kr (entry t V ∅) (full t T T₀)) := by
  simp only [copy, act, entry, full, kroneckerPi_hiddenSum, kronecker_hiddenSum]
  refine res_hs ((regroup t).trans (hiddenSwapEquiv t fun g b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, hiddenSwapEquiv, swp, regroup]
  rintro (v | q)
  · refine Loc.subst' (fun x => (Classical.arbitrary _, x.1.2, x.1.1)) fun h _ x => ?_
    simp [copiedLocalFactor, actF, entryLocalFactor, networkLocalFactor, hiddenSwapEquiv, regroup, ind_and, mul_comm]
  refine Loc.subst' (fun x : ((Z₀ × W₀) × IdleEntryLetters t × Out t) × (Z₀ → IdleEntryLetters t × Out t) => (x.2 x.1.1.1, x.1.1,
    Function.update (fun ι => (x.2 ι).1) x.1.1.1 x.1.2.1, x.1.2.2)) fun h _ x => ?_
  simp only [copiedLocalFactor, actF, entryLocalFactor, networkLocalFactor, gen, slots, Sum.elim_inr, Equiv.trans_apply, hiddenSwapEquiv, regroup,
    Equiv.coe_fn_mk, known_swap_fst, Option.elim_some, slot_neg t (not_acted_empty q), prod_ind, forall_true_left]
  by_cases e : x.1.1.1 = h.1.1.2.1 (nd D q)
  · have hk := known_swap_snd_of_some t (fun b => some (h.1.1.2.1 b)) (h.1.2.2, h.2) q rfl
    have hall : ind (∀ ι, (x.2 ι).1 = known t q (h.2 ι)) =
        ind ((x.2 x.1.1.1).1 = known t q (h.2 x.1.1.1)) *
          ind (∀ ι, ι ≠ x.1.1.1 → (x.2 ι).1 = known t q (h.2 ι)) := by
      rw [← ind_and]
      refine ind_congr ⟨fun k => ⟨k _, fun ι _ => k ι⟩, fun k ι => ?_⟩
      by_cases hι : ι = x.1.1.1
      exacts [hι ▸ k.1, k.2 ι hι]
    simp only [congrFun hk, ← e, Function.update_self, hall]
    rw [ind_update_update t (fun ι => (x.2 ι).1) fun ι => known t q (h.2 ι)]
    ring
  · simp [ind_neg e]

def nodeIndexOf {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, legs Y (fun _ : Q D => NodeLetters Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem full_eq (z₀ : B → Z₀) : full t T T₀ = hs (wt t T T₀ fun _ => univ) fun p h x =>
    networkLocalFactor t (Holds univ) (Acted univ) (fun q z => z (nd D q)) p h x *
      ind (∀ b, p ∈ atQ V (fun q => nd D q = b) → nodeIndexOf t (z₀ b) p x = h.1.2.1 b) := by
  rw [full]
  congr 1
  funext p h x
  rcases p with v | q
  · simp [networkLocalFactor]
  · by_cases e : x.1.1 = h.1.2.1 (nd D q) <;> simp [networkLocalFactor, gen, nodeIndexOf, e]

omit [Fintype B] [DecidableEq B] in
theorem holds_univ {a : D.A} (ha : D.Held a) : Holds univ (.inl a : Q D) :=
  ha.imp (fun h => let ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h; ⟨i, mem_univ i, hi⟩) fun h => ⟨rfl, h⟩

variable {ε γ₀ : ℝ} (hD : D.Good ε γ₀) (F : Flat) (y : V → E2)
include hD

omit [Fintype B] [DecidableEq V] in
theorem atQ_holds_node_nonempty (b : B) : (atQ V fun q : Q D => Holds univ q ∧ nd D q = b).Nonempty :=
  let ⟨a, ha, h⟩ := (hD.existsNodeHalfPerimeterLe b).1
  ⟨.inr (.inl a), inr_mem_atQ.2 ⟨holds_univ h, ha⟩⟩

theorem cost_intrinsicVolume_node_sub_holds_le (b : B) : HalfPerimeter (posQ D '' {q | nd D q = b}) - HalfPerimeter (posQ D '' {q | Holds univ q ∧ nd D q = b}) ≤ ε := by
  have h : HalfPerimeter (D.pos '' {a | D.node a = b ∧ D.Held a}) ≤ HalfPerimeter (posQ D '' {q | Holds univ q ∧ nd D q = b}) := by
    refine firstIntrinsicVolume_mono ?_ (isBounded_posQ _)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨holds_univ ha.2, ha.1⟩, rfl⟩
  linarith [(hD.existsNodeHalfPerimeterLe b).2, intrinsicVolume_node_le (r := fun q => nd D q = b) hD fun _ h => h]

theorem val_full (z₀ : B → Z₀) (h0 : full t T T₀ ≠ 0) : networkTensor t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (at' (full t T T₀) (D.actPlace y)) ≤ F.val (at' (networkTensor t T T₀ (fun _ => univ) univ) (D.actPlace y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hsub : ∀ b, (atQ V fun q : Q D => Holds univ q ∧ nd D q = b) ⊆ atQ V fun q => nd D q = b :=
    fun b => atQ_mono fun _ h => h.2
  have hread : ∀ b, ∀ u ∈ atQ V fun q : Q D => Holds univ q ∧ nd D q = b, ∀ (h : Hid Z₀ W₀ X X₀ t) x,
      networkLocalFactor t (Holds univ) (Acted univ) (fun q z => z (nd D q)) u h x ≠ 0 → nodeIndexOf t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_notMem_atQ v)
    · obtain ⟨hq, rfl⟩ := inr_mem_atQ.1 hu
      exact of_ind_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  have v1 := tell_hs F (D.actPlace y) (wt t T T₀ fun _ => univ) (fun b => nodeIndexOf t (z₀ b)) (fun b h => h.1.2.1 b)
    (atQ_holds_node_nonempty hD) hsub hread
  have v2 := mul_le_mul_of_nonneg_right (sum_le_card_nsmul univ _ ε fun b _ => cost_intrinsicVolume_node_sub_holds_le hD b)
    (Real.log_natCast_nonneg (Fintype.card Z₀))
  rw [← full_eq t T T₀ z₀, ← networkTensor] at v1
  simp only [actPlace_image_atQ] at v1
  rw [card_univ, nsmul_eq_mul] at v2
  exact ⟨hiddenSum_ne_zero_of_indicator (atQ_holds_node_nonempty hD) hsub hread (full_eq t T T₀ z₀ ▸ h0), by linarith⟩

theorem val_end (h0 : T₀ ≠ 0) (hact : t.active T ≠ 0) : networkTensor t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (at' (T₀.copied D.node) (Sum.elim y D.pos)) + F.val (at' (t.active T) (D.actPlace y)) ≤
      F.val (at' (networkTensor t T T₀ (fun _ => univ) univ) (D.actPlace y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) + (1 - Fintype.card Z₀) * ∑ b, t.idle b := by
  have hc := (push_copied_restriction T₀).ne_zero (push_ne_zero (copied_ne_zero_of_surjective T₀ hD.onto h0) _)
  have ha := (active_res t T).ne_zero hact
  have he := entry_empty_ne_zero (V := V) t
  have hp : tensorProdFamily (X := fun (_ : Z₀) _ => IdleEntryLetters t × Out t) (fun _ => entry t V ∅) ≠ 0 := kroneckerPi_ne_zero fun _ => he
  have hres := product_res t T T₀
  have hfull : full t T T₀ ≠ 0 := fun h => hres.ne_zero (kronecker_ne_zero₂ (kronecker_ne_zero₂ hc ha) hp)
    (by rw [h]; exact funext fun _ => mul_zero _)
  obtain ⟨hN, v1⟩ := val_full t T T₀ hD F y (Function.ne_iff.1 h0).choose hfull
  refine ⟨hN, ?_⟩
  have v2 := F.res hres (D.actPlace y)
  rw [F.mul _ _ _ (kronecker_ne_zero₂ hc ha) hp, F.mul _ _ _ hc ha, F.mul _ _ _ he hfull, F.val_kroneckerPi _ fun _ => he,
    le_antisymm (val_entry_empty_le t hD F y) (le_val_entry_empty t F y), sum_const, card_univ, nsmul_eq_mul] at v2
  have v3 := F.res (push_copied_restriction T₀) (D.actPlace y)
  rw [F.push', show D.actPlace y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl]
    at v3
  linarith [F.res (active_res t T) (D.actPlace y)]

end AbcFoundations.Tiling.NetworkSteps
