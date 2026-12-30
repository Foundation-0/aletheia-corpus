module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages.ControlNets

@[expose] public section

namespace AbcFoundations.Diagonal.ClosStages
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

structure Geo (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma geo_ex {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (Geo T η) := by
  refine ⟨⟨fun t => decide (T / 2 ≤ t), fun t => ⟨if T / 2 ≤ t then t - T / 2 else t, ?_⟩, fun t t' e e' => ?_⟩⟩
  · split_ifs <;> omega
  · simp only [decide_eq_decide, Fin.mk.injEq] at e e'
    apply Fin.ext
    split_ifs at e' <;> omega

abbrev CrossCopyItem (T η : ℕ) := Bits T × Bits η
abbrev CrossCopySlot (T η : ℕ) := Bits T × F × Bits η
def code {η : ℕ} (n : F × Bits η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma code_inj {η : ℕ} : Function.Injective (code (η := η)) := fun n n' e =>
  Prod.ext (congrFun e none) (funext fun t => congrFun e (some t))
lemma add_add_self {T : ℕ} (a b : Bits T) : a + b + b = a := by
  ext t
  simp [add_assoc, CharTwo.add_self_eq_zero]

namespace Geo
variable {T η : ℕ} {Kt : Type} (G : Geo T η)

def sh (s : Bool) (d : Bits η) : Bits T := fun t => if G.H t = s then d (G.φ t) else 0
def part (s : Bool) (g : Bits T) : Bits η := mv (G.H · = s) G.φ g
def nam (s : Bool) (m : CrossCopyItem T η → Bits η) (i : CrossCopyItem T η) : Bits η := m i + G.part s i.1
def mid (m : CrossCopyItem T η → Bits η) (i : CrossCopyItem T η) : Bits T := i.1 + G.sh false (G.nam false m i)
def src (m : Bool → CrossCopyItem T η → Bits η) (s : Bool) (i : CrossCopyItem T η) : Bits T := cond s (G.mid (m false) i) i.1
def dst (m : Bool → CrossCopyItem T η → Bits η) (s : Bool) (i : CrossCopyItem T η) : Bits T := G.src m s i + G.sh s (G.nam s (m s) i)
def slot (c : CrossCopyItem T η → Bool ⊕ Kt → F) (m : Bool → CrossCopyItem T η → Bits η) (s : Bool) (i : CrossCopyItem T η) : CrossCopySlot T η :=
  (G.src m s i, auxiliaryAssignment c i, G.nam s (m s) i)
def crossCopySlotControls (c : CrossCopyItem T η → Bool ⊕ Kt → F) (m : Bool → CrossCopyItem T η → Bits η) (s : Bool) : CrossCopySlot T η → Option (Bool × Fin η) → F :=
  mv (Act c) (G.slot c m s) fun i =>
    prependFlag (rcd (cond s (G.nam false (m false) i) i.2) (lead c (G.nam true (m true)) i))
def valueAfterStage {V : Type} (s : Bool) (u : CrossCopySlot T η → V) (g : Bits T) (n : F × Bits η) : V := u (g + G.sh s n.2, n)

variable {G} {c : CrossCopyItem T η → Bool ⊕ Kt → F} {m : Bool → CrossCopyItem T η → Bits η}

lemma part_at {s : Bool} {t : Fin T} (h : G.H t = s) (g : Bits T) : G.part s g (G.φ t) = g t :=
  mv_at (ac := (G.H · = s)) (fun a b ha hb => G.inj a b (ha.trans hb.symm)) h
lemma part_congr {s : Bool} {g g' : Bits T} (h : ∀ t, G.H t = s → g t = g' t) : G.part s g = G.part s g' := by
  funext r
  unfold part mv
  split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]
lemma mid_at (m : CrossCopyItem T η → Bits η) (i : CrossCopyItem T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, sh, nam, Pi.add_apply]
  split_ifs with h
  · rw [part_at h, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero _
lemma dst_true_apply (i : CrossCopyItem T η) (t : Fin T) : G.dst m true i t = m (G.H t) i (G.φ t) := by
  simp only [dst, src, Bool.cond_true, Pi.add_apply, mid_at, sh, nam]
  cases h : G.H t
  · simp
  · simp [part_at h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero]
lemma rcv_dst_eq_slot {V : Type} (s : Bool) (u : CrossCopySlot T η → V) (i : CrossCopyItem T η) :
    G.valueAfterStage s u (G.dst m s i) (auxiliaryAssignment c i, G.nam s (m s) i) = u (G.slot c m s i) := by
  rw [valueAfterStage, dst, add_add_self, slot]
lemma slot_eq (s : Bool) (i : CrossCopyItem T η) (g : Bits T) (n : F × Bits η) : G.slot c m s i = (g + G.sh s n.2, n) ↔
    G.dst m s i = g ∧ (auxiliaryAssignment c i, G.nam s (m s) i) = n := by
  rw [slot, Prod.mk.injEq]
  refine and_congr_left ?_
  rintro rfl
  exact ⟨fun e => by rw [dst, e, add_add_self], by rintro rfl; rw [dst, add_add_self]⟩

lemma names_mid_of_names_fst {m : CrossCopyItem T η → Bits η} (h : DeterminesActiveItem c Prod.fst m) : DeterminesActiveItem c (G.mid m) (G.nam false m) := by
  intro i j a b e r d
  rw [mid, mid, d, add_left_inj] at e
  rw [nam, nam, e, add_left_inj] at d
  exact h i j a b e r d

structure Ok (G : Geo T η) (c : CrossCopyItem T η → Bool ⊕ Kt → F) (m : Bool → CrossCopyItem T η → Bits η) : Prop where
  mate : ∀ s i, Act c i → m s (mt c i) = m s i
  names : ∀ s, DeterminesActiveItem c (G.src m s) (m s)

lemma Ok.slot_inj (h : G.Ok c m) (s : Bool) (i j : CrossCopyItem T η) (a : Act c i) (b : Act c j)
    (e : G.slot c m s i = G.slot c m s j) : i = j := by
  simp only [slot, Prod.mk.injEq] at e
  refine h.names s i j a b e.1 e.2.1 ?_
  have : G.part s i.1 = G.part s j.1 := part_congr fun t ht => by
    have := congrFun e.1 t
    cases s
    · exact this
    · simpa [src, mid_at, ht] using this
  simpa only [nam, this, add_left_inj] using e.2.2

lemma x_iff {V : Type} [Zero V] (h : IsValidPairControl c) (ok : G.Ok c m) (v : CrossCopyItem T η → V) (u : Bool → CrossCopySlot T η → V) :
    ((∀ s p, G.crossCopySlotControls c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, PrP (fun n => Sum.elim (fun n : F × Bits η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.crossCopySlotControls c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim code fun n => code (0, fun t => G.crossCopySlotControls c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, PrP (fun n => Sum.elim (fun n => G.valueAfterStage false (G.crossCopySlotControls c m false) g n none)
          (fun n => G.crossCopySlotControls c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim code fun n => code (n.1, fun t => G.crossCopySlotControls c m true (g, n) (some (false, t))))
        (Sum.elim (G.valueAfterStage false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, PrP (fun n : (F × Bits η) ⊕ F × Bits η =>
          Sum.elim (fun _ => 0) (fun n => G.valueAfterStage true (G.crossCopySlotControls c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim code fun n => code (0, fun t => G.valueAfterStage true (G.crossCopySlotControls c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.valueAfterStage true (u true) g))) ↔
    (∀ s, u s = mv (Act c) (G.slot c m s) v) ∧ ∀ i, Act c i → v i = v (mt c i) := by
  have fl : ∀ s p, G.crossCopySlotControls c m s p none = 1 ↔ ∃ i, Act c i ∧ G.slot c m s i = p :=
    fun s => mv_flag (r := none) fun _ => rfl
  have fr : ∀ s g n, G.valueAfterStage s (G.crossCopySlotControls c m s) g n none = 1 ↔
      ∃ i, Act c i ∧ G.dst m s i = g ∧ (auxiliaryAssignment c i, G.nam s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [slot_eq])
  have fs : ∀ s g n, G.crossCopySlotControls c m s (g, n) none = 1 ↔ ∃ i, Act c i ∧ G.src m s i = g ∧ (auxiliaryAssignment c i, G.nam s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [slot, Prod.mk.injEq])
  have at' : ∀ s i, Act c i → G.crossCopySlotControls c m s (G.slot c m s i) = _ := fun s i a => mv_at (ok.slot_inj s) a
  have nm : ∀ s i j, Act c i → Act c j → G.dst m s i = G.dst m s j →
      (auxiliaryAssignment c i, G.nam s (m s) i) = (auxiliaryAssignment c j, G.nam s (m s) j) → i = j := fun s i j a b e e' =>
    ok.slot_inj s i j a b (((slot_eq s i _ _).2 ⟨e, e'⟩).trans ((slot_eq s j _ _).2 ⟨rfl, rfl⟩).symm)
  rw [pairCheck_last_stage_iff h (G.dst m true) (G.nam true (m true)) (fun i => code (0, G.nam true (m true) i)) (fr true),
    pairCheck_hop_iff (ac := Act c) (G.dst m false) (fun i => (auxiliaryAssignment c i, G.nam false (m false) i))
      (fun i => (auxiliaryAssignment c i, G.nam true (m true) i)) (fr false) (fs true),
    pairCheck_hop_iff (ac := Act c) Prod.fst (fun i => (0, i.2)) (fun i => (auxiliaryAssignment c i, G.nam false (m false) i)) ?_ (fs false)]
  · simp only [ne_eq, fl, rcv_dst_eq_slot, eq_mv (ok.slot_inj _), forall_and]
    constructor
    · rintro ⟨z, e1, e2, e3⟩
      have k : ∀ i, Act c i → u true (G.slot c m true i) = v i := fun i a => ((e1 i a).trans (e2 i a)).symm
      refine ⟨⟨?_, z⟩, fun i a => (k i a).symm.trans ((e3 i a).trans (k _ (active_chosenMate h a)))⟩
      rintro (_ | _) i a
      exacts [(e1 i a).symm, k i a]
    · rintro ⟨⟨k, z⟩, e⟩
      exact ⟨z, fun i a => (k false i a).symm, fun i a => (k false i a).trans (k true i a).symm,
        fun i a => (k true i a).trans ((e i a).trans (k true _ (active_chosenMate h a)).symm)⟩
  · exact fun i a => congrArg (fun w => code (0, w)) (funext fun t => congrFun (at' false i a) (some (false, t)))
  · exact fun i j _ _ e e' => Prod.ext e (Prod.mk.inj (code_inj e')).2
  · rintro g ⟨ρ, n⟩
    refine ⟨fun a => ?_, by rintro ⟨i, a, rfl, ⟨⟩⟩; simpa using a⟩
    by_cases r : ρ = 0
    · exact ⟨(g, n), by simpa [r] using a, rfl, by rw [r]⟩
    · simp [r] at a
  · exact fun i a => congrArg (fun w => code (auxiliaryAssignment c i, w)) (funext fun t => congrFun (at' true i a) (some (false, t)))
  · exact fun i j a b e e' => nm false i j a b e (code_inj e')
  · exact fun i a => funext fun t => by rw [dst_true_apply, dst_true_apply, ok.mate _ i a]
  · intro i a
    rw [rcv_dst_eq_slot, at' true i a]
    simp only [lead, ite_eq_left a]
    rfl
  · exact fun i j a b e r d => nm true i j a b e (Prod.ext r (Prod.mk.inj (code_inj d)).2)

end Geo

end
end AbcFoundations.Diagonal.ClosStages
