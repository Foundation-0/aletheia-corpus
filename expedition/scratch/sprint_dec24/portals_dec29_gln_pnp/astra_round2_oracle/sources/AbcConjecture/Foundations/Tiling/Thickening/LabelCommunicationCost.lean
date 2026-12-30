module

public import AbcConjecture.Foundations.Tiling.Thickening.KernelDependence

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.Thickening
open Flat (V1)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ) (y : P → E2)
  {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem mk_out_eq {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out (s := s) x))

open Classical in
private theorem toldAt_hold {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    toldAt S q (fun _ a => Quotient.mk σ a.out) (hold w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x) then w x else 0 := by
  simp only [toldAt, hold]
  rw [← sum_const_zero (s := (univ : Finset Ω)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const_zero, ← ite_and]
  obtain ⟨o, ho⟩ := hS
  refine ite_iff ⟨fun hz p => ⟨hz.2 p, ?_⟩, fun hz => ⟨fun u hu => ?_, fun p => (hz p).1⟩⟩
  · rw [(hz u).1, (hz q).2 rfl, mk_out_eq (h u hu)]
  · rintro rfl
    rw [← hz.1 o ho, hz.2 o, mk_out_eq (h o ho)]

omit [Fintype P] in
theorem g_eq_vol {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = vol y S := by
  have := hS.coe_sort
  rw [G.g_eq_V1, V1_eq_vol]

private theorem setoidValue_learn_singleton_le_add_mul_bits {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    setoidFamilyValue G w y (learn κ {q} σ) ≤ setoidFamilyValue G w y κ + (vol y (insert q S) - vol y S) * bits σ := by
  classical
  have tell := G.party_val_label_extension_le (hold w fun p => Quotient.mk (κ p)) y S hS (fun _ a => Quotient.mk σ a.out)
    (fun z hz u hu v hv => by
      obtain ⟨x, hx⟩ := exists_of_hold_ne_zero hz
      rw [hx u, hx v, mk_out_eq (h u hu), mk_out_eq (h v hv)]) q
  rw [g_eq_vol G y hS, g_eq_vol G y (insert_nonempty q S), ← Nat.card_eq_fintype_card] at tell
  refine le_trans (G.res (Res.sub' (fun p (a : Quotient (learn κ {q} σ p)) =>
    (Quotient.mk (κ p) a.out, Quotient.mk σ a.out)) fun z => Eq.symm ?_) y) tell
  refine (toldAt_hold w hS h q _).trans (sum_congr rfl fun x _ => ite_iff (forall_congr' fun p => ?_))
  have hz : z p = Quotient.mk _ x ↔ learn κ {q} σ p (z p).out x := Quotient.eq_mk_iff_out
  dsimp only
  rw [hz, Quotient.eq, Quotient.eq]
  generalize (z p).out = x'
  by_cases hp : p = q
  · rw [learn_of_mem κ σ (mem_singleton.2 hp)]
    exact and_congr_right fun _ => imp_iff_right hp
  · rw [learn_of_notMem κ σ (notMem_singleton.2 hp)]
    simp [hp]

theorem setoidValue_learn_le_add_mul_bits {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    setoidFamilyValue G w y (learn κ N σ) ≤ setoidFamilyValue G w y κ + (vol y (N ∪ S) - vol y S) * bits σ := by
  induction N using Finset.induction_on with
  | empty => simp [learn_empty]
  | insert q N _ ih =>
    have step := setoidValue_learn_singleton_le_add_mul_bits G w y (κ := learn κ N σ) (σ := σ) (hS.mono (subset_union_right (s₁ := N)))
      (fun u hu => (mem_union.1 hu).elim (fun hN => by simp [learn, hN]) fun hu => (learn_le ..).trans (h u hu)) q
    rw [learn_insert, insert_union]
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def Invar (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def Trans (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem invar_top : Invar Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] in
theorem Invar.inf {s s' : Setoid Ω} (h : Invar Γ s) (h' : Invar Γ s') : Invar Γ (s ⊓ s') :=
  fun g x x' hx => ⟨h g x x' hx.1, h' g x x' hx.2⟩

omit [Fintype Ω] [Fintype P] in
theorem Invar.learn (h : ∀ p, Invar Γ (κ p)) (hσ : Invar Γ σ) (N : Finset P) (p : P) : Invar Γ (learn κ N σ p) := by
  unfold Thickening.learn
  split_ifs
  exacts [(h p).inf hσ, h p]

omit [Fintype Ω] in
theorem Trans.mono {s s' : Setoid Ω} (h : Trans Γ s) (hs : s ≤ s') : Trans Γ s' :=
  fun x x' => (h x x').imp fun _ hg => hs hg

@[reducible] def Invar.action {s : Setoid Ω} (h : Invar Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def Invar.perm {s : Setoid Ω} (h : Invar Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.action
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem Invar.perm_mk {s : Setoid Ω} (h : Invar Γ s) (g : Γ) (x : Ω) :
    h.perm g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem setoidFamilyValue_hold_one (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, Invar Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : Invar Γ σ) (hσ' : Trans Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (q : P) :
    setoidFamilyValue G w y κ + (vol y (insert q S) - vol y S) * bits σ ≤ setoidFamilyValue G w y (learn κ {q} σ) := by
  classical
  let := hσ.action
  have : MulAction.IsPretransitive Γ (Quotient σ) := ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
    (hσ' x x').imp fun _ hg => Quotient.sound hg⟩
  have key := holderGain G (I := Quotient σ) (fun p => (hκ p).perm) (hold w fun p => Quotient.mk (κ p))
    (hold_ne_zero h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g z => ?_) S (fun p hp z a => ?_)
    hu (fun _ a => Quotient.mk σ a.out) (fun g a => ?_) y q
  · rw [V1_eq_vol, V1_eq_vol, ← Nat.card_eq_fintype_card] at key
    refine key.trans (G.res (res_hold w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
      z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' hx hz => ?_) fun z => ?_) y)
    · have hx' := Quotient.exact hx
      refine ⟨hz.1.trans (Quotient.sound (learn_le κ {q} σ p hx')), fun hp => (hz.2 hp).trans (Quotient.sound ?_)⟩
      have hle : learn κ {q} σ p ≤ σ := by simp [learn, hp]
      exact hle hx'
    · rw [toldAt_hold w (singleton_nonempty u) (by simpa using h)]
      exact sum_congr rfl fun x _ => ite_iff Iff.rfl
  · rw [hold, hold, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulAction.toPerm_apply, hw]
    exact ite_iff (forall_congr' fun p => by rw [← (hκ p).perm_mk, Equiv.apply_eq_iff_eq])
  · congr 1
    refine Function.update_eq_self_iff.2 (Quotient.inductionOn₂ a (z p) fun x x' => Quotient.sound ?_)
    rw [hS p hp]
    trivial
  · induction a using Quotient.inductionOn
    rw [(hκ u).perm_mk, mk_out_eq h, mk_out_eq h]
    rfl

theorem add_mul_bits_le_setoidValue_learn (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, Invar Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : Invar Γ σ) (hσ' : Trans Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (N : Finset P) :
    setoidFamilyValue G w y κ + (vol y (N ∪ S) - vol y S) * bits σ ≤ setoidFamilyValue G w y (learn κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [learn_empty]
  | insert q N _ ih =>
    have step := setoidFamilyValue_hold_one G y (κ := learn κ N σ) hw h0 (Invar.learn hκ hσ N)
      (fun x x' hx => hsep x x' fun p => learn_le κ N σ p (hx p)) hσ hσ' (S := N ∪ S)
      (fun p hp => by rw [mem_union, not_or] at hp; simp [learn, hp.1, hS p hp.2])
      (mem_union_right _ hu) ((learn_le ..).trans h) q
    rw [learn_insert, insert_union]
    linarith

end AbcFoundations.Tiling.Thickening
