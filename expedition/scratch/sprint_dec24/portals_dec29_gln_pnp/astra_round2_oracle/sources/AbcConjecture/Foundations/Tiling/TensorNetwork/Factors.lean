module

public import AbcConjecture.Foundations.Tiling.TensorNetwork.EntryValues

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.NetworkSteps
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] {D : CapData B}

def copiedLocalFactor (hz : Q D → Prop) : ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → legs X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => ind (x = h.1 v)
  | .inr q, h, x => ind (q.isLeft → x.2 = h.2.2 (nd D q)) * ind (hz q → x.1 = h.2.1 (nd D q))

def copy (T₀ : Fam B Z₀ W₀ V X₀) (hz : Q D → Prop) : (∀ p, legs X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  hs (fun h => T₀ h.2.1 h.2.2 h.1) (copiedLocalFactor hz)

variable (T₀ : Fam B Z₀ W₀ V X₀)

theorem copy_isLeft (x : ∀ p, legs X₀ (fun _ : Q D => Z₀ × W₀) p) : copy T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, ind (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  rw [copy, hs, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type]
  · refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [Fintype.prod_sum_type (α₁ := V), copiedLocalFactor, ← ind_and, prod_ind, implies_true, true_and]
    rw [mul_comm]
    congr 1
    exact ind_congr ⟨fun k a => Prod.ext ((k (.inl a)).2 rfl) ((k (.inl a)).1 rfl), fun k => Sum.forall.2
      ⟨fun a => ⟨fun _ => congrArg Prod.snd (k a), fun _ => congrArg Prod.fst (k a)⟩,
        fun _ => ⟨nofun, nofun⟩⟩⟩
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (ind_neg hv.symm))

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem copied_eq_sum (x : ∀ p, legs X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.copied D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, ind (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [Fam.copied, ind, ite_mul, one_mul, zero_mul]

def spread {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, legs Y (fun _ => M) p') → legs Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.kv D.kv) q))

theorem push_copied_restriction : Res (push (Sum.map id Sum.inl) (T₀.copied D.node)) (copy (D := D) T₀ fun _ => True) := by
  refine Res.trans (T := copy T₀ fun q => q.isLeft)
    (Res.sub' spread fun z => by rw [copy_isLeft, push, copied_eq_sum]; rfl) ?_
  refine res_hs (Equiv.refl _) (fun _ => rfl) ?_
  rintro (v | a | j)
  · exact Loc.subst' id fun _ _ _ => rfl
  · exact Loc.subst' id fun _ _ _ => by simp [copiedLocalFactor]
  · exact Loc.sum (fun _ _ => 1) (fun (x : Z₀ × W₀) ι => (ι, x.2)) fun h _ x => by
      simpa [copiedLocalFactor] using (sum_ind_mul (h.2.1 (nd D (.inr j))) fun _ => 1).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem copied_ne_zero_of_surjective (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.copied D.node ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => match p with
    | .inl v => ξ v
    | .inr a => (z (D.node a), w (D.node a)), ?_⟩
  rw [copied_eq_sum, Fintype.sum_eq_single z fun z' hz' => ?_, Fintype.sum_eq_single w fun w' hw' => ?_]
  · simpa using hξ
  · exact mul_eq_zero_of_left (ind_neg fun k => hw' (funext (hD.forall.2 fun a => (congrArg Prod.snd (k a)).symm))) _
  · exact sum_eq_zero fun _ _ => mul_eq_zero_of_left
      (ind_neg fun k => hz' (funext (hD.forall.2 fun a => (congrArg Prod.fst (k a)).symm))) _

variable (t : Tables D Z W) (T : Fam B Z W V X)

def actF : ∀ p, (∀ v, X v) × Ent t → legs X (fun _ : Q D => IdleEntryLetters t × Out t) p → ℚ
  | .inl v, h, x => ind (x = h.1 v)
  | .inr q, h, x => slot t (Acted univ q) q (known t q h.2) x.1 x.2

def act : (∀ p, legs X (fun _ : Q D => IdleEntryLetters t × Out t) p) → ℚ := hs (fun h => closeBy t T h.2.1 h.1) (actF t)

def toSlot : ∀ p, legs X t.actLegs p → legs X (fun _ : Q D => IdleEntryLetters t × Out t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x => (Classical.arbitrary _, Function.update (Classical.arbitrary (Out t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem slot_vertex (a : D.A) (l l' : t.Lb) (m : t.Dm) (o : Out t) :
    slot t (Acted univ (.inl a)) (.inl a) (l, m) (l', m) o = ind (D.capOf a = none → l' = l) := by
  cases h : D.capOf a with
  | none => rw [slot_neg t (by simp [Acted, partyCap, h])]; simp
  | some i => rw [slot_pos t ⟨i, mem_univ i, h⟩]; simp [post]

theorem active_eq (x : ∀ p, legs X t.actLegs p) : t.active T x = act t T fun p => toSlot t p (x p) := by
  rw [act, hs, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type, Tables.active]
  · refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_eq_single (fun j => x (.inr (.inr (.inr j)))) fun m hm => ?_]
    · simp only [Fintype.prod_sum_type, actF, toSlot, slot_vertex, slot_pos t (acted_leg.2 (mem_univ _)),
        slot_neg t not_acted_end, prod_ind, post, known, Function.update_self, prod_const_one, ind_true, closeBy]
      split_ifs with hx
      · rw [ind_pos hx]
        ring
      · rw [ind_neg hx]
        ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inr (.inr (.inr j)))) ?_)
      exact (slot_neg t not_acted_end ..).trans (ind_neg fun k => hj (congrArg Prod.snd k).symm)
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (ind_neg hv.symm))

theorem active_res : Res (t.active T) (act t T) := Res.sub' (toSlot t) (active_eq t T)

end AbcFoundations.Tiling.NetworkSteps
