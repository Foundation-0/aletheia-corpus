import Conjectures.RandomClusterRegular.Interpolation

/-!
# The activity expansion, and the range `0 ≤ y ≤ 1`

`tut_eq_sum_bases` is Tutte's expansion over bases with internal and external activities, for a
rank function on finite sets. `ylow_limit` deduces that on locally tree-like regular graphs, for
`x > 0` and `0 ≤ y ≤ 1`, the normalised logarithm of the Tutte value has the same limit as at
`y = 1`.
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

/-! ## Rank functions -/

structure Rk (α : Type) [DecidableEq α] where
  r : Finset α → ℕ
  empty : r ∅ = 0
  mono : ∀ A e, r A ≤ r (insert e A)
  le : ∀ A e, r (insert e A) ≤ r A + 1
  submod : ∀ A e f, r (insert f (insert e A)) + r A ≤ r (insert e A) + r (insert f A)

namespace Rk

variable {α : Type} [DecidableEq α] (M : Rk α)

lemma union_mono (A B : Finset α) : M.r A ≤ M.r (A ∪ B) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert b B _ ih =>
    rw [union_insert]
    exact ih.trans (M.mono _ _)

lemma r_mono {A B : Finset α} (h : A ⊆ B) : M.r A ≤ M.r B := by
  have := M.union_mono A B
  rwa [union_eq_right.2 h] at this

lemma union_le (A B : Finset α) : M.r (A ∪ B) ≤ M.r A + B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert b B hb ih =>
    rw [union_insert, card_insert_of_notMem hb]
    have := M.le (A ∪ B) b
    omega

lemma r_le_card (A : Finset α) : M.r A ≤ A.card := by
  have := M.union_le ∅ A
  simpa [M.empty] using this

lemma indep_subset {A F : Finset α} (h : A ⊆ F) (hF : M.r F = F.card) : M.r A = A.card := by
  have h1 := M.union_le A (F \ A)
  rw [union_sdiff_of_subset h, card_sdiff_of_subset h] at h1
  have := M.r_le_card A
  have := card_le_card h
  omega

lemma dim {A B : Finset α} (h : A ⊆ B) (f : α) :
    M.r (insert f B) + M.r A ≤ M.r B + M.r (insert f A) := by
  have key : ∀ C : Finset α,
      M.r (insert f (A ∪ C)) + M.r A ≤ M.r (A ∪ C) + M.r (insert f A) := by
    intro C
    induction C using Finset.induction_on with
    | empty => rw [union_empty]; omega
    | insert g C _ ih =>
      rw [union_insert]
      have := M.submod (A ∪ C) g f
      omega
  have := key B
  rwa [union_eq_right.2 h] at this

lemma submod_set (X Y : Finset α) : M.r (X ∪ Y) + M.r (X ∩ Y) ≤ M.r X + M.r Y := by
  have key : ∀ C : Finset α, Disjoint C X →
      M.r (X ∪ C) + M.r (X ∩ Y) ≤ M.r X + M.r ((X ∩ Y) ∪ C) := by
    intro C
    induction C using Finset.induction_on with
    | empty => intro _; simp
    | insert g C _ ih =>
      intro hd
      rw [disjoint_insert_left] at hd
      rw [union_insert, union_insert]
      have h1 := M.dim (A := (X ∩ Y) ∪ C) (B := X ∪ C)
        (union_subset_union inter_subset_left Subset.rfl) g
      have h2 := ih hd.2
      omega
  have h := key (Y \ X) sdiff_disjoint
  rw [union_sdiff_self_eq_union] at h
  have e : (X ∩ Y) ∪ (Y \ X) = Y := by
    ext a
    simp only [mem_union, mem_inter, Finset.mem_sdiff]
    tauto
  rwa [e] at h

lemma closure_union {A B : Finset α} (h : ∀ f ∈ B, M.r (insert f A) = M.r A) :
    M.r (A ∪ B) = M.r A := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert b B _ ih =>
    rw [union_insert]
    have h1 := ih fun f hf => h f (mem_insert_of_mem hf)
    have h2 := M.dim (A := A) (B := A ∪ B) subset_union_left b
    have h3 := h b (mem_insert_self _ _)
    have h4 := M.mono (A ∪ B) b
    omega

/-- Basis exchange: a non-loop outside a basis can replace one of its elements. -/
lemma exchange {E F : Finset α} {e : α} (hFE : F ⊆ E) (heE : e ∈ E) (hF : M.r F = F.card)
    (hFr : F.card = M.r E) (he : M.r {e} = 1) :
    ∃ f ∈ F, M.r (insert e (F.erase f)) = M.r E := by
  by_contra h
  push Not at h
  have h1 : ∀ f ∈ F, M.r (insert e (F.erase f)) = M.r (F.erase f) := by
    intro f hf
    have a := h f hf
    have b : M.r (F.erase f) = (F.erase f).card := M.indep_subset (erase_subset _ _) hF
    have c := M.mono (F.erase f) e
    have d := M.le (F.erase f) e
    have e' : M.r (insert e (F.erase f)) ≤ M.r E :=
      M.r_mono (insert_subset heE ((erase_subset _ _).trans hFE))
    rw [card_erase_of_mem hf] at b
    have := card_pos.2 ⟨f, hf⟩
    omega
  have key : ∀ D : Finset α, D ⊆ F → M.r (insert e (F \ D)) = M.r (F \ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      rw [sdiff_empty]
      have a : M.r (insert e F) ≤ M.r E := M.r_mono (insert_subset heE hFE)
      have b := M.mono F e
      omega
    | insert f D hfD ih =>
      intro hsub
      have hfF : f ∈ F := hsub (mem_insert_self _ _)
      have A := ih ((subset_insert _ _).trans hsub)
      have B := h1 f hfF
      have hu : (F \ D) ∪ (F.erase f) ⊆ F := union_subset sdiff_subset (erase_subset _ _)
      have hi : (F \ D) ∩ (F.erase f) = F \ insert f D := by
        ext a
        simp only [mem_inter, Finset.mem_sdiff, mem_erase, mem_insert]
        tauto
      have S := M.submod_set (insert e (F \ D)) (insert e (F.erase f))
      have u : insert e (F \ D) ∪ insert e (F.erase f) = insert e ((F \ D) ∪ (F.erase f)) := by
        rw [insert_union_distrib]
      have i : insert e (F \ D) ∩ insert e (F.erase f) = insert e (F \ insert f D) := by
        rw [← insert_inter_distrib, hi]
      rw [u, i, A, B] at S
      have r1 := M.indep_subset (A := F \ D) sdiff_subset hF
      have r2 := M.indep_subset (A := F.erase f) (erase_subset _ _) hF
      have r3 := M.indep_subset hu hF
      have r4 := M.indep_subset (A := F \ insert f D) sdiff_subset hF
      have r5 := M.indep_subset (A := (F \ D) ∩ (F.erase f)) (inter_subset_left.trans sdiff_subset) hF
      rw [hi] at r5
      have c := card_union_add_card_inter (F \ D) (F.erase f)
      rw [hi] at c
      have m1 := M.mono ((F \ D) ∪ (F.erase f)) e
      have m2 := M.mono (F \ insert f D) e
      omega
  have := key F Subset.rfl
  rw [sdiff_self, bot_eq_empty, M.empty] at this
  rw [insert_empty_eq] at this
  omega

/-- Contraction of a non-loop. -/
def contract (e : α) (he : M.r {e} = 1) : Rk α where
  r A := M.r (insert e A) - 1
  empty := by
    show M.r (insert e ∅) - 1 = 0
    rw [insert_empty_eq, he]
  mono A f := by
    have := M.mono (insert e A) f
    rw [Finset.insert_comm]
    exact Nat.sub_le_sub_right this 1
  le A f := by
    have h1 := M.le (insert e A) f
    have h2 : M.r {e} ≤ M.r (insert e A) := M.r_mono (by simp)
    rw [Finset.insert_comm]
    omega
  submod A f g := by
    have h1 := M.submod (insert e A) f g
    have h2 : M.r {e} ≤ M.r (insert e A) := M.r_mono (by simp)
    have h3 := M.mono (insert e A) f
    have h4 := M.mono (insert e A) g
    have h5 := M.mono (insert f (insert e A)) g
    have e1 : insert e (insert g (insert f A)) = insert g (insert f (insert e A)) := by
      rw [Finset.insert_comm e g, Finset.insert_comm e f]
    have e2 : insert e (insert f A) = insert f (insert e A) := Finset.insert_comm _ _ _
    have e3 : insert e (insert g A) = insert g (insert e A) := Finset.insert_comm _ _ _
    rw [e1, e2, e3]
    omega

/-! ## Activities -/

noncomputable def tut (E : Finset α) (x y : ℝ) : ℝ :=
  ∑ A ∈ E.powerset, (x - 1) ^ (M.r E - M.r A) * (y - 1) ^ (A.card - M.r A)

noncomputable def bases (E : Finset α) : Finset (Finset α) :=
  E.powerset.filter fun F => M.r F = F.card ∧ F.card = M.r E

/-- Internally active elements: least in their fundamental cocircuit. -/
noncomputable def IA (key : α → ℕ) (E F : Finset α) : Finset α :=
  F.filter fun e => ∀ f ∈ E \ F, M.r (insert f (F.erase e)) = M.r E → key e ≤ key f

/-- Externally active elements: least in their fundamental circuit. -/
noncomputable def EA (key : α → ℕ) (E F : Finset α) : Finset α :=
  (E \ F).filter fun e => ∀ f ∈ F, M.r (insert e (F.erase f)) = M.r E → key e ≤ key f

noncomputable def act (key : α → ℕ) (x y : ℝ) (E F : Finset α) : ℝ :=
  x ^ (M.IA key E F).card * y ^ (M.EA key E F).card

lemma mem_bases {E F : Finset α} :
    F ∈ M.bases E ↔ F ⊆ E ∧ M.r F = F.card ∧ F.card = M.r E := by
  simp [bases]

lemma mem_IA {key : α → ℕ} {E F : Finset α} {e : α} : e ∈ M.IA key E F ↔
    e ∈ F ∧ ∀ f ∈ E \ F, M.r (insert f (F.erase e)) = M.r E → key e ≤ key f := by
  unfold IA
  exact mem_filter

lemma mem_EA {key : α → ℕ} {E F : Finset α} {e : α} : e ∈ M.EA key E F ↔
    e ∈ E \ F ∧ ∀ f ∈ F, M.r (insert e (F.erase f)) = M.r E → key e ≤ key f := by
  unfold EA
  exact mem_filter

/-- Tutte's activity expansion, for every ordering. -/
theorem tut_eq_sum_bases (key : α → ℕ) (x y : ℝ) (E : Finset α) (hkey : Set.InjOn key E) :
    M.tut E x y = ∑ F ∈ M.bases E, M.act key x y E F := by
  induction E using Finset.induction_on_max_value key generalizing M with
  | empty =>
    have : M.bases ∅ = {∅} := by
      ext F
      simp only [mem_bases, subset_empty, mem_singleton]
      exact ⟨fun h => h.1, fun h => by subst h; simp [M.empty]⟩
    simp [tut, this, act, IA, EA, M.empty]
  | insert e E heE hmax ih =>
    have hk' : Set.InjOn key E := hkey.mono (by simp)
    have hlt : ∀ f ∈ E, ¬ key e ≤ key f := by
      intro f hf h
      have : e = f := hkey (by simp) (by simp [hf]) (le_antisymm h (hmax f hf))
      exact heE (this ▸ hf)
    have hsplit : M.tut (insert e E) x y
        = ∑ A ∈ E.powerset, ((x - 1) ^ (M.r (insert e E) - M.r A) * (y - 1) ^ (A.card - M.r A)
          + (x - 1) ^ (M.r (insert e E) - M.r (insert e A))
            * (y - 1) ^ (A.card + 1 - M.r (insert e A))) := by
      rw [tut, sum_powerset_insert heE, ← sum_add_distrib]
      refine sum_congr rfl fun A hA => ?_
      rw [card_insert_of_notMem (fun h => heE (mem_powerset.1 hA h))]
    have hs1 : M.r {e} ≤ 1 := by simpa using M.r_le_card {e}
    have hins : ∀ A : Finset α, M.r (insert e A) ≤ M.r A + M.r {e} := by
      intro A
      have h1 := M.dim (A := ∅) (B := A) (empty_subset _) e
      rw [M.empty, insert_empty_eq] at h1
      omega
    rcases Nat.lt_or_ge (M.r {e}) 1 with hloop | hnl
    · -- `e` is a loop
      have h0 : ∀ A : Finset α, M.r (insert e A) = M.r A := by
        intro A
        have := hins A
        have := M.mono A e
        omega
      have hrE := h0 E
      have hb : M.bases (insert e E) = M.bases E := by
        ext F
        simp only [mem_bases, hrE]
        refine ⟨fun ⟨h1, h2, h3⟩ => ⟨?_, h2, h3⟩, fun ⟨h1, h2, h3⟩ =>
          ⟨h1.trans (subset_insert _ _), h2, h3⟩⟩
        refine (subset_insert_iff_of_notMem fun heF => ?_).1 h1
        have a := h0 (F.erase e)
        rw [insert_erase heF] at a
        have := M.r_le_card (F.erase e)
        rw [card_erase_of_mem heF] at this
        have := card_pos.2 ⟨e, heF⟩
        omega
      have hact : ∀ F ∈ M.bases E, M.act key x y (insert e E) F = y * M.act key x y E F := by
        intro F hF
        rw [mem_bases] at hF
        obtain ⟨hFE, hFi, hFr⟩ := hF
        have heF : e ∉ F := fun h => heE (hFE h)
        have noF : ∀ f ∈ F, M.r (insert e (F.erase f)) ≠ M.r E := by
          intro f hf h
          rw [h0] at h
          have := M.r_le_card (F.erase f)
          rw [card_erase_of_mem hf] at this
          have := card_pos.2 ⟨f, hf⟩
          omega
        have h1 : M.IA key (insert e E) F = M.IA key E F := by
          refine filter_congr fun a ha => ?_
          rw [hrE, insert_sdiff_of_notMem _ heF, forall_mem_insert]
          refine and_iff_right fun h => ?_
          exact absurd h (noF a ha)
        have h2 : M.EA key (insert e E) F = insert e (M.EA key E F) := by
          unfold EA
          rw [hrE, insert_sdiff_of_notMem _ heF, filter_insert, ite_eq_left]
          exact fun f hf h => absurd h (noF f hf)
        have h3 : e ∉ M.EA key E F := fun h =>
          heE (Finset.mem_sdiff.1 (mem_filter.1 h).1).1
        rw [act, act, h1, h2, card_insert_of_notMem h3, pow_succ']
        ring
      rw [hb, sum_congr rfl hact, ← mul_sum, ← ih M hk', hsplit, tut, mul_sum]
      refine sum_congr rfl fun A hA => ?_
      have hc := M.r_le_card A
      rw [hrE, h0 A, show A.card + 1 - M.r A = (A.card - M.r A) + 1 by omega, pow_succ]
      ring
    have he1 : M.r {e} = 1 := le_antisymm hs1 hnl
    rcases Nat.lt_or_ge (M.r E) (M.r (insert e E)) with hco | hord
    · -- `e` is a coloop
      have hrE : M.r (insert e E) = M.r E + 1 := by
        have := M.le E e
        omega
      have h1 : ∀ A ⊆ E, M.r (insert e A) = M.r A + 1 := by
        intro A hA
        have := M.dim hA e
        have := M.le A e
        omega
      have hb : M.bases (insert e E) = (M.bases E).image (insert e) := by
        ext F
        simp only [mem_image, mem_bases, hrE]
        constructor
        · rintro ⟨h2, h3, h4⟩
          have heF : e ∈ F := by
            by_contra h
            have := M.r_mono ((subset_insert_iff_of_notMem h).1 h2)
            omega
          have hsub : F.erase e ⊆ E := by
            intro a ha
            rw [mem_erase] at ha
            exact (mem_insert.1 (h2 ha.2)).resolve_left ha.1
          have h5 := M.indep_subset (erase_subset e F) h3
          have h6 := card_erase_add_one heF
          exact ⟨F.erase e, ⟨hsub, h5, by omega⟩, insert_erase heF⟩
        · rintro ⟨F', ⟨h2, h3, h4⟩, rfl⟩
          have heF : e ∉ F' := fun h => heE (h2 h)
          rw [h1 F' h2, card_insert_of_notMem heF]
          exact ⟨insert_subset_insert _ h2, by omega, by omega⟩
      have hact : ∀ F ∈ M.bases E,
          M.act key x y (insert e E) (insert e F) = x * M.act key x y E F := by
        intro F hF
        rw [mem_bases] at hF
        obtain ⟨hFE, hFi, hFr⟩ := hF
        have heF : e ∉ F := fun h => heE (hFE h)
        have hsd : insert e E \ insert e F = E \ F := by
          ext a
          have : a = e → a ∉ E := fun h => h ▸ heE
          simp only [Finset.mem_sdiff, mem_insert]
          tauto
        have hIA : M.IA key (insert e E) (insert e F) = insert e (M.IA key E F) := by
          unfold IA
          rw [hsd, filter_insert, ite_eq_left]
          swap
          · intro f hf h
            rw [erase_insert heF] at h
            have := M.r_mono (insert_subset (Finset.mem_sdiff.1 hf).1 hFE)
            omega
          congr 1
          refine filter_congr fun a ha => forall₂_congr fun f hf => ?_
          have hae : a ≠ e := fun h => heF (h ▸ ha)
          have e1 : insert f ((insert e F).erase a) = insert e (insert f (F.erase a)) := by
            rw [erase_insert_of_ne hae.symm, Finset.insert_comm]
          have e2 := h1 (insert f (F.erase a))
            (insert_subset (Finset.mem_sdiff.1 hf).1 ((erase_subset _ _).trans hFE))
          rw [e1, e2, hrE, Nat.add_right_cancel_iff]
        have hEA : M.EA key (insert e E) (insert e F) = M.EA key E F := by
          unfold EA
          rw [hsd]
          refine filter_congr fun a ha => ?_
          rw [forall_mem_insert, erase_insert heF]
          rw [Finset.mem_sdiff] at ha
          have hae : a ≠ e := fun h => heE (h ▸ ha.1)
          have first : M.r (insert a F) = M.r (insert e E) → key a ≤ key e :=
            fun _ => hmax a ha.1
          rw [and_iff_right first]
          refine forall₂_congr fun f hf => ?_
          have hfe : e ≠ f := fun h => heF (h ▸ hf)
          have e1 : insert a ((insert e F).erase f) = insert e (insert a (F.erase f)) := by
            rw [erase_insert_of_ne hfe, Finset.insert_comm]
          have e2 := h1 (insert a (F.erase f))
            (insert_subset ha.1 ((erase_subset _ _).trans hFE))
          rw [e1, e2, hrE, Nat.add_right_cancel_iff]
        have h3 : e ∉ M.IA key E F := fun h => heF (mem_filter.1 h).1
        rw [act, act, hIA, hEA, card_insert_of_notMem h3, pow_succ']
        ring
      have hinj : Set.InjOn (insert e) (M.bases E : Set (Finset α)) := by
        intro a ha b hb' h
        rw [mem_coe, mem_bases] at ha hb'
        have h1' : e ∉ a := fun h => heE (ha.1 h)
        have h2' : e ∉ b := fun h => heE (hb'.1 h)
        rw [← erase_insert h1', h, erase_insert h2']
      rw [hb, sum_image hinj, sum_congr rfl hact, ← mul_sum, ← ih M hk', hsplit, tut, mul_sum]
      refine sum_congr rfl fun A hA => ?_
      rw [mem_powerset] at hA
      have := M.r_mono hA
      rw [hrE, h1 A hA, show M.r E + 1 - M.r A = (M.r E - M.r A) + 1 by omega,
        Nat.add_sub_add_right, Nat.add_sub_add_right, pow_succ]
      ring
    -- `e` is neither a loop nor a coloop
    have hrE : M.r (insert e E) = M.r E := by
      have := M.mono E e
      omega
    set N := M.contract e he1 with hN
    have hNr : ∀ A, N.r A = M.r (insert e A) - 1 := fun A => rfl
    have hpos : ∀ A : Finset α, 1 ≤ M.r (insert e A) := fun A => by
      rw [← he1]; exact M.r_mono (by simp)
    have hNE : N.r E + 1 = M.r E := by
      rw [hNr, hrE]
      have := hpos E
      omega
    have hb : M.bases (insert e E) = M.bases E ∪ (N.bases E).image (insert e) := by
      ext F
      simp only [mem_union, mem_image, mem_bases, hrE]
      constructor
      · rintro ⟨h2, h3, h4⟩
        by_cases heF : e ∈ F
        · have hsub : F.erase e ⊆ E := by
            intro a ha
            rw [mem_erase] at ha
            exact (mem_insert.1 (h2 ha.2)).resolve_left ha.1
          have h6 := card_erase_add_one heF
          refine Or.inr ⟨F.erase e, ⟨hsub, ?_, by omega⟩, insert_erase heF⟩
          rw [hNr, insert_erase heF]
          omega
        · exact Or.inl ⟨(subset_insert_iff_of_notMem heF).1 h2, h3, h4⟩
      · rintro (⟨h2, h3, h4⟩ | ⟨F', ⟨h2, h3, h4⟩, rfl⟩)
        · exact ⟨h2.trans (subset_insert _ _), h3, h4⟩
        have heF : e ∉ F' := fun h => heE (h2 h)
        rw [hNr] at h3
        have := hpos F'
        rw [card_insert_of_notMem heF]
        exact ⟨insert_subset_insert _ h2, by omega, by omega⟩
    have hdisj : Disjoint (M.bases E) ((N.bases E).image (insert e)) := by
      refine Finset.disjoint_left.2 fun F hF h => ?_
      obtain ⟨F', _, rfl⟩ := mem_image.1 h
      exact heE ((M.mem_bases.1 hF).1 (mem_insert_self _ _))
    have hdel : ∀ F ∈ M.bases E, M.act key x y (insert e E) F = M.act key x y E F := by
      intro F hF
      rw [mem_bases] at hF
      obtain ⟨hFE, hFi, hFr⟩ := hF
      have heF : e ∉ F := fun h => heE (hFE h)
      have h1 : M.IA key (insert e E) F = M.IA key E F := by
        refine filter_congr fun a ha => ?_
        rw [hrE, insert_sdiff_of_notMem _ heF, forall_mem_insert]
        exact and_iff_right fun _ => hmax a (hFE ha)
      have h2 : M.EA key (insert e E) F = M.EA key E F := by
        unfold EA
        rw [hrE, insert_sdiff_of_notMem _ heF, filter_insert, ite_eq_right]
        intro h
        obtain ⟨f, hf, hr⟩ := M.exchange (e := e) (hFE.trans (subset_insert _ _))
          (mem_insert_self _ _) hFi (hFr.trans hrE.symm) he1
        rw [hrE] at hr
        exact hlt f (hFE hf) (h f hf hr)
      rw [act, act, h1, h2]
    have hcon : ∀ F ∈ N.bases E, M.act key x y (insert e E) (insert e F)
        = N.act key x y E F := by
      intro F hF
      rw [mem_bases] at hF
      obtain ⟨hFE, hFi, hFr⟩ := hF
      have heF : e ∉ F := fun h => heE (hFE h)
      have hsd : insert e E \ insert e F = E \ F := by
        ext a
        have : a = e → a ∉ E := fun h => h ▸ heE
        simp only [Finset.mem_sdiff, mem_insert]
        tauto
      have tr : ∀ B : Finset α, M.r (insert e B) = M.r E ↔ N.r B = N.r E := by
        intro B
        rw [hNr]
        have := hpos B
        omega
      have hIA : M.IA key (insert e E) (insert e F) = N.IA key E F := by
        unfold IA
        rw [hsd, filter_insert, ite_eq_right]
        swap
        · intro h
          have hFr1 : M.r (insert e F) = M.r E := (tr F).2 (by omega)
          have hFM : M.r F + 1 = M.r E := by
            have a := M.le F e
            have b := M.r_le_card F
            have c : N.r F = M.r (insert e F) - 1 := rfl
            have d := hpos F
            omega
          have : ∃ f ∈ E, M.r (insert f F) = M.r E := by
            by_contra hc
            push Not at hc
            have hcl : M.r (F ∪ E) = M.r F := by
              refine M.closure_union fun f hf => ?_
              have a := hc f hf
              have b := M.mono F f
              have c := M.le F f
              have d : M.r (insert f F) ≤ M.r E := M.r_mono (insert_subset hf hFE)
              omega
            rw [union_eq_right.2 hFE] at hcl
            omega
          obtain ⟨f, hf, hfr⟩ := this
          have hfF : f ∉ F := by
            intro hfF
            rw [insert_eq_of_mem hfF] at hfr
            omega
          exact hlt f hf (h f (Finset.mem_sdiff.2 ⟨hf, hfF⟩)
            (by rw [erase_insert heF, hrE]; exact hfr))
        refine filter_congr fun a ha => forall₂_congr fun f hf => ?_
        have hae : e ≠ a := fun h => heF (h ▸ ha)
        have e1 : insert f ((insert e F).erase a) = insert e (insert f (F.erase a)) := by
          rw [erase_insert_of_ne hae, Finset.insert_comm]
        rw [e1, hrE, tr]
      have hEA : M.EA key (insert e E) (insert e F) = N.EA key E F := by
        unfold EA
        rw [hsd]
        refine filter_congr fun a ha => ?_
        rw [forall_mem_insert]
        rw [Finset.mem_sdiff] at ha
        rw [and_iff_right fun _ => hmax a ha.1]
        refine forall₂_congr fun f hf => ?_
        have hfe : e ≠ f := fun h => heF (h ▸ hf)
        have e1 : insert a ((insert e F).erase f) = insert e (insert a (F.erase f)) := by
          rw [erase_insert_of_ne hfe, Finset.insert_comm]
        rw [e1, hrE, tr]
      rw [act, act, hIA, hEA]
    have hinj : Set.InjOn (insert e) (N.bases E : Set (Finset α)) := by
      intro a ha b hb' h
      rw [mem_coe, mem_bases] at ha hb'
      have h1' : e ∉ a := fun h => heE (ha.1 h)
      have h2' : e ∉ b := fun h => heE (hb'.1 h)
      rw [← erase_insert h1', h, erase_insert h2']
    rw [hb, sum_union hdisj, sum_image hinj, sum_congr rfl hdel, sum_congr rfl hcon,
      ← ih M hk', ← ih N hk', hsplit, sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun A _ => by rw [hrE]
    · refine sum_congr rfl fun A hA => ?_
      rw [mem_powerset] at hA
      have h1 := hpos A
      have h2 := M.r_le_card A
      have h3 := M.le A e
      have h4 : N.r A = M.r (insert e A) - 1 := rfl
      rw [hrE, show M.r E - M.r (insert e A) = N.r E - N.r A by omega,
        show A.card + 1 - M.r (insert e A) = A.card - N.r A by omega]

end Rk

/-! ## Orderings -/

section Orders

variable {β : Type} [Fintype β] [DecidableEq β]

/-- The ordering given by an injective key. -/
noncomputable def ordOf {m : ℕ} (hm : Fintype.card β = m) (κ : β → ℕ) (hκ : Function.Injective κ) :
    β ≃ Fin m :=
  Equiv.ofBijective (fun x => ⟨(univ.filter fun y => κ y < κ x).card, by
      rw [← hm, ← card_univ]
      exact card_lt_card ⟨filter_subset _ _, fun h => by
        have := (mem_filter.1 (h (mem_univ x))).2
        omega⟩⟩) (by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin]
    refine ⟨fun a b h => hκ ?_, hm⟩
    have mono : ∀ a b : β, κ a < κ b →
        (univ.filter fun y => κ y < κ a).card < (univ.filter fun y => κ y < κ b).card := by
      intro a b hab
      refine card_lt_card ⟨fun y hy => ?_, fun h' => ?_⟩
      · rw [mem_filter] at hy ⊢
        exact ⟨hy.1, hy.2.trans hab⟩
      · have := (mem_filter.1 (h' (mem_filter.2 ⟨mem_univ a, hab⟩))).2
        omega
    have h' := congrArg Fin.val h
    simp only at h'
    rcases lt_trichotomy (κ a) (κ b) with hlt | heq | hgt
    · have := mono _ _ hlt; omega
    · exact heq
    · have := mono _ _ hgt; omega)

lemma ordOf_lt {m : ℕ} (hm : Fintype.card β = m) (κ : β → ℕ) (hκ : Function.Injective κ) (a b : β) :
    ordOf hm κ hκ a < ordOf hm κ hκ b ↔ κ a < κ b := by
  have mono : ∀ a b : β, κ a < κ b → ordOf hm κ hκ a < ordOf hm κ hκ b := by
    intro a b hab
    show (univ.filter fun y => κ y < κ a).card < (univ.filter fun y => κ y < κ b).card
    refine card_lt_card ⟨fun y hy => ?_, fun h' => ?_⟩
    · rw [mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans hab⟩
    · have := (mem_filter.1 (h' (mem_filter.2 ⟨mem_univ a, hab⟩))).2
      omega
  refine ⟨fun h => ?_, mono a b⟩
  rcases lt_trichotomy (κ a) (κ b) with hlt | heq | hgt
  · exact hlt
  · rw [hκ heq] at h; exact absurd h (lt_irrefl _)
  · exact absurd h (lt_asymm (mono _ _ hgt))

variable {m : ℕ}

/-- The key that puts the elements of `H` first. -/
def frontKey (H : Finset β) (σ : β ≃ Fin m) (x : β) : ℕ := if x ∈ H then σ x else m + σ x

lemma frontKey_inj (H : Finset β) (σ : β ≃ Fin m) : Function.Injective (frontKey H σ) := by
  intro a b h
  unfold frontKey at h
  have ha := (σ a).isLt
  have hb := (σ b).isLt
  apply σ.injective
  apply Fin.ext
  split_ifs at h <;> omega

noncomputable def front (hm : Fintype.card β = m) (H : Finset β) (σ : β ≃ Fin m) : β ≃ Fin m :=
  ordOf hm (frontKey H σ) (frontKey_inj H σ)

/-- Two injections into the same finite set that induce the same order agree. -/
lemma eq_of_same_order {S : Finset (Fin m)} {P : Finset β} (f g : β → Fin m)
    (hf : P.image f = S) (hg : P.image g = S) (hfi : Function.Injective f)
    (hgi : Function.Injective g) (h : ∀ a ∈ P, ∀ b ∈ P, (f a < f b ↔ g a < g b)) :
    ∀ x ∈ P, f x = g x := by
  intro x hx
  have rank : ∀ e : β → Fin m, Function.Injective e → P.image e = S →
      (S.filter (· < e x)).card = (P.filter fun y => e y < e x).card := by
    intro e he hS
    rw [← hS, filter_image, card_image_of_injective _ he]
  have e1 : (S.filter (· < f x)).card = (S.filter (· < g x)).card := by
    rw [rank f hfi hf, rank g hgi hg]
    exact congrArg card (filter_congr fun y hy => h y hy x hx)
  have mono : ∀ a b : Fin m, a ∈ S → a < b → (S.filter (· < a)).card < (S.filter (· < b)).card := by
    intro a b ha hab
    refine card_lt_card ⟨fun y hy => ?_, fun h' => ?_⟩
    · rw [mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans hab⟩
    · exact lt_irrefl _ (mem_filter.1 (h' (mem_filter.2 ⟨ha, hab⟩))).2
  have fx : f x ∈ S := hf ▸ mem_image_of_mem _ hx
  have gx : g x ∈ S := hg ▸ mem_image_of_mem _ hx
  rcases lt_trichotomy (f x) (g x) with hlt | heq | hgt
  · have := mono _ _ fx hlt; omega
  · exact heq
  · have := mono _ _ gx hgt; omega

/-- Moving `H` to the front multiplies the number of orderings by at most `choose m |H|`. -/
lemma sum_front_le (hm : Fintype.card β = m) (H : Finset β) (g : (β ≃ Fin m) → ℝ)
    (hg : ∀ τ, 0 ≤ g τ) :
    ∑ σ, g (front hm H σ) ≤ (m.choose H.card : ℝ) * ∑ τ, g τ := by
  have hrhs : (m.choose H.card : ℝ) * ∑ τ, g τ
      = ∑ P ∈ (univ : Finset (β ≃ Fin m)) ×ˢ (univ : Finset (Fin m)).powersetCard H.card,
          g P.1 := by
    rw [sum_product, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    dsimp only
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hrhs]
  refine sum_le_sum_of_injOn (fun σ => (front hm H σ, H.image σ)) ?_ ?_ (fun _ _ => le_rfl)
    (fun P _ _ => hg _)
  swap
  · intro P hP
    obtain ⟨σ, _, rfl⟩ := mem_image.1 hP
    exact mem_product.2 ⟨mem_univ _, mem_powersetCard.2
      ⟨subset_univ _, card_image_of_injective _ σ.injective⟩⟩
  intro σ _ τ _ h
  rw [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have within : ∀ (ρ : β ≃ Fin m) (a b : β), (a ∈ H ↔ b ∈ H) →
      (ρ a < ρ b ↔ front hm H ρ a < front hm H ρ b) := by
    intro ρ a b hab
    rw [front, ordOf_lt]
    unfold frontKey
    rw [Fin.lt_def]
    by_cases ha : a ∈ H
    · rw [ite_eq_left ha, ite_eq_left (hab.1 ha)]
    · rw [ite_eq_right ha, ite_eq_right (mt hab.2 ha)]; omega
  have same : ∀ a b : β, (a ∈ H ↔ b ∈ H) → (σ a < σ b ↔ τ a < τ b) := by
    intro a b hab
    rw [within σ a b hab, within τ a b hab, h1]
  have compl : ∀ ρ : β ≃ Fin m, (univ \ H).image ρ = univ \ H.image ρ := by
    intro ρ
    rw [image_sdiff _ _ ρ.injective, image_univ_equiv]
  refine Equiv.ext fun x => ?_
  by_cases hx : x ∈ H
  · exact eq_of_same_order (S := H.image σ) σ τ rfl h2.symm σ.injective τ.injective
      (fun a ha b hb => same a b (iff_of_true ha hb)) x hx
  · exact eq_of_same_order (S := univ \ H.image σ) (P := univ \ H) σ τ (compl σ)
      (by rw [compl τ, h2]) σ.injective τ.injective
      (fun a ha b hb => same a b (iff_of_false (Finset.mem_sdiff.1 ha).2 (Finset.mem_sdiff.1 hb).2))
      x (Finset.mem_sdiff.2 ⟨mem_univ _, hx⟩)

end Orders

/-! ## The graphic rank function -/

section Graph

variable {n : ℕ}

lemma kc_le_n (A : Finset (Sym2 (Fin n))) : kc A ≤ n := by
  have := kc_anti (empty_subset A)
  rwa [kc_empty] at this

noncomputable def graphic (n : ℕ) : Rk (Sym2 (Fin n)) where
  r A := n - kc A
  empty := by show n - kc ∅ = 0; rw [kc_empty, Nat.sub_self]
  mono A e := Nat.sub_le_sub_left (kc_anti (subset_insert _ _)) n
  le A e := by
    induction e using Sym2.ind with | _ a b =>
    have := kc_le_insert A a b
    omega
  submod A e f := by
    induction e using Sym2.ind with | _ a b =>
    induction f using Sym2.ind with | _ c d =>
    have h1 := kc_le_insert (insert s(a, b) A) c d
    have h2 := kc_anti (subset_insert s(c, d) (insert s(a, b) A))
    have h3 := kc_anti (subset_insert s(a, b) A)
    have h4 := kc_anti (subset_insert s(c, d) A)
    have := kc_le_n A
    have := kc_le_n (insert s(a, b) A)
    have := kc_le_n (insert s(c, d) A)
    have := kc_le_n (insert s(c, d) (insert s(a, b) A))
    by_cases hr : (gr A).Reachable c d
    · have e1 := kc_insert_reach hr
      have e2 := kc_insert_reach (reach_mono (subset_insert s(a, b) A) hr)
      omega
    · have e1 := kc_insert_lt hr
      omega

lemma T_eq_tut (E : Finset (Sym2 (Fin n))) (x y : ℝ) : T E x y = (graphic n).tut E x y := by
  refine sum_congr rfl fun A hA => ?_
  rw [mem_powerset] at hA
  have h1 := kc_anti hA
  have h2 := kc_le_n A
  have h3 := kc_le_n E
  have e1 : (graphic n).r E - (graphic n).r A = kc A - kc E := by
    show (n - kc E) - (n - kc A) = kc A - kc E
    omega
  have e2 : A.card - (graphic n).r A = A.card + kc A - n := by
    show A.card - (n - kc A) = A.card + kc A - n
    omega
  rw [term, e1, e2]

end Graph

/-! ## Hitting long paths in a forest -/

section Hit

variable {n : ℕ}

/-- No edge of `F` has its ends connected by the other edges. -/
def Forest (F : Finset (Sym2 (Fin n))) : Prop :=
  ∀ a b : Fin n, s(a, b) ∈ F → a ≠ b → ¬ (gr (F.erase s(a, b))).Reachable a b

lemma Forest.acyclic {F : Finset (Sym2 (Fin n))} (hF : Forest F) : (gr F).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rw [fromEdgeSet_adj] at hab
  rw [isBridge_iff]
  have : (gr F).deleteEdges {s(a, b)} = gr (F.erase s(a, b)) := by
    rw [deleteEdges, gr, gr, coe_erase]
    exact fromEdgeSet_sdiff _ _ |>.symm
  rw [this]
  exact hF a b (mem_coe.1 hab.1) hab.2

lemma Forest.subset {F F' : Finset (Sym2 (Fin n))} (hF : Forest F) (h : F' ⊆ F) : Forest F' :=
  fun a b hab hne hr => hF a b (h hab) hne (reach_mono (erase_subset_erase _ h) hr)

lemma sum_comps_split {F : Finset (Sym2 (Fin n))} {u v : Fin n} (huv : ¬ (gr F).Reachable u v)
    (s : ℕ) (hu : s ≤ (comp F u).card) (hv : s ≤ (comp F v).card) :
    ∑ X ∈ comps F univ, (X.card - s) + s
      ≤ ∑ X ∈ comps (insert s(u, v) F) univ, (X.card - s) := by
  set F1 := insert s(u, v) F with hF1
  have hne : u ≠ v := fun h => huv (h ▸ Reachable.refl _)
  have huv1 : (gr F1).Reachable u v :=
    Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 (mem_insert_self _ _), hne⟩)
  have sub : F ⊆ F1 := subset_insert _ _
  set C := comp F u with hC
  set D := comp F v with hD
  have hCD : Disjoint C D := Finset.disjoint_left.2 fun x h1 h2 =>
    huv ((mem_comp.1 h1).trans (mem_comp.1 h2).symm)
  have hCne : C ≠ D := fun h => huv (comp_eq_iff.1 h)
  have hcu : comp F1 u = C ∪ D := by
    ext x
    rw [mem_union, hC, hD, mem_comp, mem_comp, mem_comp]
    constructor
    · intro h
      rcases reach_insert h with h | ⟨_, h | h⟩
      · exact Or.inl h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact reach_mono sub h
      · exact huv1.trans (reach_mono sub h)
  have other : ∀ x, x ∉ C ∪ D → comp F1 x = comp F x := by
    intro x hx
    rw [mem_union, hC, hD, mem_comp, mem_comp] at hx
    ext y
    rw [mem_comp, mem_comp]
    refine ⟨fun h => ?_, reach_mono sub⟩
    rcases reach_insert h with h | ⟨h | h, _⟩
    · exact h
    · exact absurd h.symm fun c => hx (Or.inl c)
    · exact absurd h.symm fun c => hx (Or.inr c)
  have hCm : C ∈ comps F univ := mem_image_of_mem _ (mem_univ u)
  have hDm : D ∈ comps F univ := mem_image_of_mem _ (mem_univ v)
  set K := ((comps F univ).erase C).erase D with hK
  have h1 : comps F univ = insert C (insert D K) := by
    rw [hK, insert_erase (mem_erase.2 ⟨hCne.symm, hDm⟩), insert_erase hCm]
  have h2 : comps F1 univ = insert (C ∪ D) K := by
    ext X
    rw [mem_insert, hK, mem_erase, mem_erase]
    constructor
    · intro hX
      obtain ⟨x, _, rfl⟩ := mem_image.1 hX
      by_cases hx : x ∈ C ∪ D
      · rw [← hcu] at hx ⊢
        exact Or.inl (comp_eq_iff.2 (mem_comp.1 hx).symm)
      · rw [other x hx]
        rw [mem_union, not_or] at hx
        refine Or.inr ⟨fun h => hx.2 (h ▸ self_mem_comp _ _),
          fun h => hx.1 (h ▸ self_mem_comp _ _), mem_image_of_mem _ (mem_univ x)⟩
    · rintro (rfl | ⟨hXD, hXC, hX⟩)
      · exact mem_image.2 ⟨u, mem_univ _, hcu⟩
      obtain ⟨x, _, rfl⟩ := mem_image.1 hX
      have hx : x ∉ C ∪ D := by
        rw [mem_union, not_or]
        exact ⟨fun h => hXC (comp_eq_iff.2 (mem_comp.1 h).symm),
          fun h => hXD (comp_eq_iff.2 (mem_comp.1 h).symm)⟩
      exact mem_image.2 ⟨x, mem_univ _, other x hx⟩
  have hCK : C ∉ insert D K := by
    rw [mem_insert, not_or, hK]
    exact ⟨hCne, fun h => (mem_erase.1 (mem_erase.1 h).2).1 rfl⟩
  have hDK : D ∉ K := by
    rw [hK]
    exact fun h => (mem_erase.1 h).1 rfl
  have hUK : C ∪ D ∉ K := by
    intro h
    rw [hK, mem_erase, mem_erase] at h
    have : C ∪ D = C := comp_of_mem_comps h.2.2 (mem_union_left _ (self_mem_comp F u))
    have hvC : v ∈ C := this ▸ mem_union_right _ (self_mem_comp F v)
    exact huv (mem_comp.1 hvC)
  rw [h1, h2, sum_insert hCK, sum_insert hDK, sum_insert hUK, card_union_of_disjoint hCD]
  omega

lemma hit_long (s : ℕ) (F : Finset (Sym2 (Fin n))) (hF : Forest F) :
    ∃ H ⊆ F, s * H.card ≤ ∑ X ∈ comps F univ, (X.card - s) ∧
      ∀ a b, (gr (F \ H)).Reachable a b → ∃ q : (gr (F \ H)).Walk a b, q.length ≤ 2 * s := by
  induction F using Finset.strongInduction with
  | _ F ih =>
    by_cases hshort : ∀ a b, (gr F).Reachable a b → ∃ q : (gr F).Walk a b, q.length ≤ 2 * s
    · exact ⟨∅, empty_subset _, by simp, by rwa [sdiff_empty]⟩
    push Not at hshort
    obtain ⟨a, b, hab, hlong⟩ := hshort
    obtain ⟨p, hp⟩ := hab.exists_isPath
    have hlen : 2 * s < p.length := hlong p
    set u := p.getVert s with hu
    set v := p.getVert (s + 1) with hv
    have hadj : (gr F).Adj u v := p.adj_getVert_succ (by omega)
    rw [fromEdgeSet_adj] at hadj
    obtain ⟨heF, hne⟩ := hadj
    rw [mem_coe] at heF
    set F' := F.erase s(u, v) with hF'
    have hF'F : F' ⊂ F := erase_ssubset heF
    have huv : ¬ (gr F').Reachable u v := hF u v heF hne
    have hF'i : insert s(u, v) F' = F := insert_erase heF
    -- both sides of the removed edge contain at least `s` vertices
    have nodup := hp.support_nodup
    have inj : ∀ i j, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j :=
      fun i j hi hj h => hp.getVert_injOn hi hj h
    have step : ∀ i, i < p.length → i ≠ s → (gr F').Adj (p.getVert i) (p.getVert (i + 1)) := by
      intro i hi his
      have h := p.adj_getVert_succ hi
      rw [fromEdgeSet_adj] at h ⊢
      refine ⟨mem_coe.2 (mem_erase.2 ⟨fun e => ?_, mem_coe.1 h.1⟩), h.2⟩
      rcases Sym2.eq_iff.1 e with ⟨e1, _⟩ | ⟨e1, e2⟩
      · exact his (inj _ _ hi.le (by omega) e1)
      · have i1 := inj _ _ hi.le (by omega) e1
        have i2 := inj _ _ (by omega : i + 1 ≤ p.length) (by omega) e2
        omega
    have left : ∀ i ≤ s, (gr F').Reachable (p.getVert i) u := by
      intro i hi
      induction hk : s - i generalizing i with
      | zero =>
        have : i = s := by omega
        rw [this]
      | succ k ih' =>
        exact (step i (by omega) (by omega)).reachable.trans (ih' (i + 1) (by omega) (by omega))
    have right : ∀ k, s + 1 + k ≤ p.length → (gr F').Reachable v (p.getVert (s + 1 + k)) := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ih' =>
        intro hk
        exact (ih' (by omega)).trans (step (s + 1 + k) (by omega) (by omega)).reachable
    have cu : s ≤ (comp F' u).card := by
      have : (range (s + 1)).image p.getVert ⊆ comp F' u := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        rw [mem_range] at hi
        exact mem_comp.2 (left i (by omega)).symm
      have c := card_le_card this
      rw [card_image_of_injOn, card_range] at c
      · omega
      · intro i hi j hj h
        rw [coe_range, Set.mem_Iio] at hi hj
        exact inj i j (by omega) (by omega) h
    have cv : s ≤ (comp F' v).card := by
      have : (range s).image (fun k => p.getVert (s + 1 + k)) ⊆ comp F' v := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
        rw [mem_range] at hk
        exact mem_comp.2 (right k (by omega))
      have c := card_le_card this
      rw [card_image_of_injOn, card_range] at c
      · exact c
      · intro i hi j hj h
        rw [coe_range, Set.mem_Iio] at hi hj
        have := inj (s + 1 + i) (s + 1 + j) (by omega) (by omega) h
        omega
    have split := sum_comps_split huv s cu cv
    rw [hF'i] at split
    obtain ⟨H, hH, hc, hd⟩ := ih F' hF'F (hF.subset (erase_subset _ _))
    have e : F \ insert s(u, v) H = F' \ H := by
      ext x
      simp only [hF', Finset.mem_sdiff, mem_insert, mem_erase]
      tauto
    refine ⟨insert s(u, v) H, insert_subset heF (hH.trans (erase_subset _ _)), ?_, ?_⟩
    · have : s * (insert s(u, v) H).card ≤ s * H.card + s := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (card_insert_le _ _)
      omega
    · rw [e]
      exact hd

/-- A small set of forest edges meeting every fundamental circuit. -/
lemma hit (G : SimpleGraph (Fin n)) {d s : ℕ} (hreg : ∀ v, G.degree v = d)
    {F : Finset (Sym2 (Fin n))} (hFE : F ⊆ G.edgeFinset) (hF : Forest F)
    (hsp : kc F = kc G.edgeFinset) :
    ∃ H ⊆ F, s * H.card ≤ n + s * (d * (shortSet G (2 * s + 1)).card) ∧
      ∀ g ∈ G.edgeFinset \ F, ∃ f ∈ H, ∀ a b, g = s(a, b) → ¬ (gr (F.erase f)).Reachable a b := by
  obtain ⟨H0, hH0, hc, hdiam⟩ := hit_long s F hF
  have hΦ : ∑ X ∈ comps F univ, (X.card - s) ≤ n := by
    refine (sum_le_sum fun X _ => Nat.sub_le _ _).trans ?_
    have h := sum_comps_card F (fun _ => (1 : ℝ))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h.symm.le
  have sameReach : ∀ a b, (gr G.edgeFinset).Reachable a b → (gr F).Reachable a b := by
    intro a b h
    have : comps F univ = comps F univ := rfl
    by_contra hn
    have hlt : kc G.edgeFinset < kc F := by
      have h1 := kc_insert_lt hn
      have h2 : kc G.edgeFinset ≤ kc (insert s(a, b) F) := by
        refine kc_le_of fun x y e => ?_
        have e' := comp_eq_iff.1 e
        rw [comp_eq_iff]
        rcases reach_insert e' with e' | ⟨hx, hy⟩
        · exact reach_mono hFE e'
        have hx' : (gr G.edgeFinset).Reachable x a :=
          hx.elim (reach_mono hFE) fun hx => (reach_mono hFE hx).trans h.symm
        have hy' : (gr G.edgeFinset).Reachable y a :=
          hy.elim (reach_mono hFE) fun hy => (reach_mono hFE hy).trans h.symm
        exact hx'.trans hy'.symm
      omega
    omega
  have path : ∀ a b, s(a, b) ∈ G.edgeFinset \ F → a ≠ b ∧
      ∃ p : (gr F).Walk a b, p.IsPath := by
    intro a b hg
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet] at hg
    refine ⟨hg.1.ne, (sameReach a b ?_).exists_isPath⟩
    exact Adj.reachable ((fromEdgeSet_adj _).2
      ⟨mem_coe.2 (mem_edgeFinset.2 hg.1), hg.1.ne⟩)
  have cut : ∀ (a b : Fin n) (p : (gr F).Walk a b), p.IsPath → ∀ f ∈ p.edges,
      ¬ (gr (F.erase f)).Reachable a b := by
    intro a b p hp f hf h
    obtain ⟨q, hq⟩ := h.exists_isPath
    have hle : gr (F.erase f) ≤ gr F := fromEdgeSet_mono (by exact_mod_cast erase_subset _ _)
    have := (hF.acyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q.mapLe hle, (Walk.isPath_mapLe hle).2 hq⟩
    have e : p = q.mapLe hle := congrArg Subtype.val this
    rw [e, Walk.edges_mapLe_eq_edges] at hf
    have := q.edges_subset_edgeSet hf
    rw [edgeSet_fromEdgeSet] at this
    exact (mem_erase.1 (mem_coe.1 this.1)).1 rfl
  have inF : ∀ (a b : Fin n) (p : (gr F).Walk a b) (f), f ∈ p.edges → f ∈ F := by
    intro a b p f hf
    have := p.edges_subset_edgeSet hf
    rw [edgeSet_fromEdgeSet] at this
    exact mem_coe.1 this.1
  -- the edges outside `F` whose fundamental path is short
  set S := (G.edgeFinset \ F).filter (fun g => ∃ a b, g = s(a, b) ∧
    ∃ p : (gr F).Walk a b, p.IsPath ∧ p.length ≤ 2 * s) with hS
  have hScard : S.card ≤ d * (shortSet G (2 * s + 1)).card := by
    have : S ⊆ (shortSet G (2 * s + 1)).biUnion fun a => G.incidenceFinset a := by
      intro g hg
      rw [hS, mem_filter] at hg
      obtain ⟨hg1, a, b, rfl, p, hp, hl⟩ := hg
      have hGab : G.Adj a b := by
        rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet] at hg1
        exact hg1.1
      have hle : gr F ≤ G := by
        intro x y h
        rw [fromEdgeSet_adj] at h
        exact mem_edgeFinset.1 (hFE (mem_coe.1 h.1))
      have hp' : (p.mapLe hle).IsPath := (Walk.isPath_mapLe hle).2 hp
      have hcyc : (Walk.cons hGab.symm (p.mapLe hle)).IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨hp', fun h => ?_⟩
        rw [Walk.edges_mapLe_eq_edges] at h
        have := inF a b p _ h
        rw [Sym2.eq_swap] at this
        exact (Finset.mem_sdiff.1 hg1).2 this
      refine mem_biUnion.2 ⟨b, mem_filter.2 ⟨mem_univ _, _, hcyc, ?_⟩, ?_⟩
      · rw [Walk.length_cons]
        have : (p.mapLe hle).length = p.length := Walk.length_map _ _
        omega
      · rw [mem_incidenceFinset]
        exact ⟨hGab, Sym2.mem_mk_right _ _⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    rw [mul_comm d]
    exact sum_le_card_nsmul _ _ _ fun u _ => by rw [card_incidenceFinset_eq_degree, hreg]
  have pick : ∀ g ∈ S, ∃ f ∈ F, ∀ a b, g = s(a, b) → ¬ (gr (F.erase f)).Reachable a b := by
    intro g hg
    rw [hS, mem_filter] at hg
    obtain ⟨hg1, a, b, rfl, p, hp, _⟩ := hg
    have hne := (path a b hg1).1
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ c _ hadj q =>
      have hf : s(a, c) ∈ (Walk.cons hadj q).edges := by simp
      refine ⟨s(a, c), inF _ _ _ _ hf, fun a' b' e h => ?_⟩
      have := cut _ _ _ hp _ hf
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact this h
      · exact this h.symm
  choose! φ hφ1 hφ2 using pick
  refine ⟨H0 ∪ S.image φ, union_subset hH0 (image_subset_iff.2 hφ1), ?_, fun g hg => ?_⟩
  · have h1 := card_union_le H0 (S.image φ)
    have h2 : (S.image φ).card ≤ d * (shortSet G (2 * s + 1)).card := card_image_le.trans hScard
    have h3 := Nat.mul_le_mul_left s (h1.trans (Nat.add_le_add_left h2 _))
    rw [Nat.mul_add] at h3
    omega
  by_cases hgS : g ∈ S
  · exact ⟨φ g, mem_union_right _ (mem_image_of_mem _ hgS), hφ2 g hgS⟩
  induction g using Sym2.ind with | _ a b =>
  obtain ⟨hne, p, hp⟩ := path a b hg
  have hlong : 2 * s < p.length := by
    by_contra h
    exact hgS (mem_filter.2 ⟨hg, a, b, rfl, p, hp, not_lt.1 h⟩)
  have : ∃ f ∈ p.edges, f ∈ H0 := by
    by_contra h
    push Not at h
    have hsub : ∀ e ∈ p.edges, e ∈ (gr (F \ H0)).edgeSet := by
      intro e he
      have h1 := p.edges_subset_edgeSet he
      rw [edgeSet_fromEdgeSet] at h1 ⊢
      exact ⟨mem_coe.2 (Finset.mem_sdiff.2 ⟨mem_coe.1 h1.1, h e he⟩), h1.2⟩
    set p' := p.transfer (gr (F \ H0)) hsub with hp'
    have hp'p : p'.IsPath := hp.transfer hsub
    obtain ⟨q, hq⟩ := hdiam a b p'.reachable
    have hle : gr (F \ H0) ≤ gr F := fromEdgeSet_mono (by exact_mod_cast sdiff_subset)
    have hql : (q.bypass.mapLe hle).IsPath := (Walk.isPath_mapLe hle).2 q.bypass_isPath
    have := (hF.acyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q.bypass.mapLe hle, hql⟩
    have e : p = q.bypass.mapLe hle := congrArg Subtype.val this
    have l1 : (q.bypass.mapLe hle).length = q.bypass.length := Walk.length_map _ _
    have l2 := q.length_bypass_le_length
    have l3 := congrArg Walk.length e
    omega
  obtain ⟨f, hf, hfH⟩ := this
  refine ⟨f, mem_union_left _ hfH, fun a' b' e h => ?_⟩
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cut _ _ _ hp _ hf h
  · exact cut _ _ _ hp _ hf h.symm

end Hit

/-! ## The comparison of `y = 0` with `y = 1` -/

section Compare

variable {n : ℕ}

noncomputable def keyOf (E : Finset (Sym2 (Fin n))) {m : ℕ} (σ : {e // e ∈ E} ≃ Fin m)
    (e : Sym2 (Fin n)) : ℕ := if h : e ∈ E then σ ⟨e, h⟩ else 0

lemma keyOf_inj (E : Finset (Sym2 (Fin n))) {m : ℕ} (σ : {e // e ∈ E} ≃ Fin m) :
    Set.InjOn (keyOf E σ) E := by
  intro a ha b hb h
  rw [mem_coe] at ha hb
  unfold keyOf at h
  rw [dite_eq_left ha, dite_eq_left hb] at h
  exact congrArg Subtype.val (σ.injective (Fin.ext h))

/-- The average of the activity expansion over all orderings. -/
lemma tut_average (E : Finset (Sym2 (Fin n))) (x y : ℝ) :
    (Fintype.card ({e // e ∈ E} ≃ Fin E.card) : ℝ) * T E x y
      = ∑ F ∈ (graphic n).bases E,
          ∑ σ : {e // e ∈ E} ≃ Fin E.card, (graphic n).act (keyOf E σ) x y E F := by
  rw [sum_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun σ _ => ?_
  rw [T_eq_tut]
  exact (graphic n).tut_eq_sum_bases (keyOf E σ) x y E (keyOf_inj E σ)

lemma orders_nonempty (E : Finset (Sym2 (Fin n))) :
    0 < Fintype.card ({e // e ∈ E} ≃ Fin E.card) :=
  Fintype.card_pos_iff.2 ⟨Fintype.equivFinOfCardEq (Fintype.card_coe E)⟩

lemma T_mono_y (E : Finset (Sym2 (Fin n))) {x y y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ y') :
    T E x y ≤ T E x y' := by
  have hc : (0 : ℝ) < Fintype.card ({e // e ∈ E} ≃ Fin E.card) := by
    exact_mod_cast orders_nonempty E
  refine le_of_mul_le_mul_left ?_ hc
  rw [tut_average, tut_average]
  refine sum_le_sum fun F _ => sum_le_sum fun σ _ => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h _) (pow_nonneg hx _)

lemma bases_nonempty (E : Finset (Sym2 (Fin n))) : ((graphic n).bases E).Nonempty := by
  obtain ⟨R, hR, h1, h2⟩ := exists_remove E
  refine ⟨E \ R, (graphic n).mem_bases.2 ⟨sdiff_subset, ?_, ?_⟩⟩
  · show n - kc (E \ R) = (E \ R).card
    rw [h2, card_sdiff_of_subset hR]
    have := card_le_card hR
    omega
  · show (E \ R).card = n - kc E
    rw [card_sdiff_of_subset hR]
    have := card_le_card hR
    omega

lemma T_one_pos (E : Finset (Sym2 (Fin n))) {x : ℝ} (hx : 0 < x) : 0 < T E x 1 := by
  have hc : (0 : ℝ) < Fintype.card ({e // e ∈ E} ≃ Fin E.card) := by
    exact_mod_cast orders_nonempty E
  refine pos_of_mul_pos_right (a := (Fintype.card ({e // e ∈ E} ≃ Fin E.card) : ℝ)) ?_ hc.le
  rw [tut_average]
  refine sum_pos (fun F _ => ?_) (bases_nonempty E)
  have : Nonempty ({e // e ∈ E} ≃ Fin E.card) := Fintype.card_pos_iff.1 (orders_nonempty E)
  exact sum_pos (fun σ _ => mul_pos (pow_pos hx _) (pow_pos one_pos _)) univ_nonempty

lemma T_one_le_zero (G : SimpleGraph (Fin n)) {d h : ℕ} {x t : ℝ} (hx : 0 < x) (t0 : 0 < t)
    (t1 : t ≤ 1)
    (hH : ∀ F, F ⊆ G.edgeFinset → Forest F → kc F = kc G.edgeFinset →
      ∃ H ⊆ F, H.card ≤ h ∧ ∀ g ∈ G.edgeFinset \ F, ∃ f ∈ H,
        ∀ a b, g = s(a, b) → ¬ (gr (F.erase f)).Reachable a b)
    (_hreg : ∀ v, G.degree v = d) :
    T G.edgeFinset x 1
      ≤ (max 1 x⁻¹ / t) ^ h * (1 + t) ^ G.edgeFinset.card * T G.edgeFinset x 0 := by
  set E := G.edgeFinset with hE
  have hc : (0 : ℝ) < Fintype.card ({e // e ∈ E} ≃ Fin E.card) := by
    exact_mod_cast orders_nonempty E
  refine le_of_mul_le_mul_left ?_ hc
  rw [mul_left_comm, tut_average, tut_average, mul_sum]
  refine sum_le_sum fun F hF => ?_
  rw [(graphic n).mem_bases] at hF
  obtain ⟨hFE, hFi, hFr⟩ := hF
  change n - kc F = F.card at hFi
  change F.card = n - kc E at hFr
  have hkF := kc_le_n F
  have hkE := kc_le_n E
  have hsp : kc F = kc E := by omega
  have hforest : Forest F := by
    intro a b hab _ hr
    have h1 := (graphic n).indep_subset (erase_subset s(a, b) F) hFi
    change n - kc (F.erase s(a, b)) = (F.erase s(a, b)).card at h1
    have h2 := kc_insert_reach hr
    rw [insert_erase hab] at h2
    have h3 := card_erase_add_one hab
    omega
  obtain ⟨H, hHF, hHc, hHit⟩ := hH F hFE hforest hsp
  have circuit : ∀ g ∈ E \ F, ∃ f ∈ H, (graphic n).r (insert g (F.erase f)) = (graphic n).r E := by
    intro g hg
    obtain ⟨f, hf, hcut⟩ := hHit g hg
    refine ⟨f, hf, ?_⟩
    have h1 := (graphic n).indep_subset (erase_subset f F) hFi
    change n - kc (F.erase f) = (F.erase f).card at h1
    have h3 := card_erase_add_one (hHF hf)
    induction g using Sym2.ind with | _ a b =>
    have h2 := kc_insert_lt (hcut a b rfl)
    show n - kc (insert s(a, b) (F.erase f)) = n - kc E
    have := kc_le_n (F.erase f)
    omega
  set H' : Finset {e // e ∈ E} := univ.filter fun e => e.1 ∈ H with hH'
  have hH'c : H'.card = H.card := by
    refine card_bij (fun e _ => e.1) (fun e he => (mem_filter.1 he).2)
      (fun a _ b _ h => Subtype.ext h) fun e he => ?_
    exact ⟨⟨e, hFE (hHF he)⟩, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩
  have hm : Fintype.card {e // e ∈ E} = E.card := Fintype.card_coe E
  set M := max 1 x⁻¹ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have cmp : ∀ σ : {e // e ∈ E} ≃ Fin E.card,
      (graphic n).act (keyOf E σ) x 1 E F
        ≤ M ^ H.card * (graphic n).act (keyOf E (front hm H' σ)) x 0 E F := by
    intro σ
    set τ := front hm H' σ with hτ
    have key : ∀ (a b : Sym2 (Fin n)) (ha : a ∈ E) (hb : b ∈ E),
        (keyOf E τ a < keyOf E τ b
          ↔ frontKey H' σ ⟨a, ha⟩ < frontKey H' σ ⟨b, hb⟩) := by
      intro a b ha hb
      simp only [keyOf, dite_eq_left ha, dite_eq_left hb]
      rw [← Fin.lt_def, hτ, front, ordOf_lt]
    have mem' : ∀ (a : Sym2 (Fin n)) (ha : a ∈ E), ((⟨a, ha⟩ : {e // e ∈ E}) ∈ H' ↔ a ∈ H) := by
      intro a ha
      simp [hH']
    have first : ∀ a b : Sym2 (Fin n), a ∈ E → b ∈ E → a ∈ H → b ∉ H →
        keyOf E τ a < keyOf E τ b := by
      intro a b ha hb haH hbH
      rw [key a b ha hb, frontKey, frontKey, ite_eq_left ((mem' a ha).2 haH),
        ite_eq_right (mt (mem' b hb).1 hbH)]
      exact lt_of_lt_of_le (σ _).isLt (Nat.le_add_right _ _)
    have rest : ∀ a b : Sym2 (Fin n), a ∈ E → b ∈ E → a ∉ H → b ∉ H →
        (keyOf E τ a ≤ keyOf E τ b ↔ keyOf E σ a ≤ keyOf E σ b) := by
      intro a b ha hb haH hbH
      rw [← not_lt, ← not_lt, key b a hb ha, frontKey, frontKey,
        ite_eq_right (mt (mem' a ha).1 haH), ite_eq_right (mt (mem' b hb).1 hbH)]
      simp only [keyOf, dite_eq_left ha, dite_eq_left hb]
      omega
    have notH : ∀ g ∈ E \ F, g ∉ H := fun g hg h => (Finset.mem_sdiff.1 hg).2 (hHF h)
    have hEA : (graphic n).EA (keyOf E τ) E F = ∅ := by
      refine eq_empty_of_forall_notMem fun g hg' => ?_
      obtain ⟨hg, h⟩ := (graphic n).mem_EA.1 hg'
      obtain ⟨f, hf, hr⟩ := circuit g hg
      have := h f (hHF hf) hr
      have := first f g (hFE (hHF hf)) (Finset.mem_sdiff.1 hg).1 hf (notH g hg)
      omega
    have hIA : (graphic n).IA (keyOf E τ) E F = (graphic n).IA (keyOf E σ) E F ∪ H := by
      ext a
      rw [mem_union, Rk.mem_IA, Rk.mem_IA]
      by_cases haH : a ∈ H
      · refine iff_of_true ⟨hHF haH, fun f hf _ => ?_⟩ (Or.inr haH)
        exact (first a f (hFE (hHF haH)) (Finset.mem_sdiff.1 hf).1 haH (notH f hf)).le
      · rw [or_iff_left haH]
        refine and_congr_right fun haF => forall₂_congr fun f hf => ?_
        rw [rest a f (hFE haF) (Finset.mem_sdiff.1 hf).1 haH (notH f hf)]
    have l1 : ((graphic n).IA (keyOf E σ) E F).card ≤ ((graphic n).IA (keyOf E τ) E F).card := by
      rw [hIA]; exact card_le_card subset_union_left
    have l2 : ((graphic n).IA (keyOf E τ) E F).card
        ≤ ((graphic n).IA (keyOf E σ) E F).card + H.card := by
      rw [hIA]; exact card_union_le _ _
    unfold Rk.act
    rw [hEA, card_empty, pow_zero, mul_one, one_pow, mul_one]
    set i := ((graphic n).IA (keyOf E σ) E F).card
    set j := ((graphic n).IA (keyOf E τ) E F).card
    have hxM : 1 ≤ M * x := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 x⁻¹) hx.le
      rwa [inv_mul_cancel₀ hx.ne'] at this
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le l1
    have hkH : k ≤ H.card := by omega
    calc x ^ i = x ^ i * 1 := (mul_one _).symm
      _ ≤ x ^ i * (M * x) ^ k :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hxM) (pow_nonneg hx.le _)
      _ = M ^ k * x ^ j := by rw [hk, pow_add, mul_pow]; ring
      _ ≤ M ^ H.card * x ^ j :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hkH) (pow_nonneg hx.le _)
  have act0 : ∀ τ : {e // e ∈ E} ≃ Fin E.card, 0 ≤ (graphic n).act (keyOf E τ) x 0 E F :=
    fun τ => mul_nonneg (pow_nonneg hx.le _) (pow_nonneg le_rfl _)
  have h1 := (sum_le_sum (s := univ) fun σ _ => cmp σ)
  rw [← mul_sum] at h1
  have h2 := sum_front_le hm H' (fun τ => (graphic n).act (keyOf E τ) x 0 E F) act0
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _))
  rw [hH'c, ← mul_assoc] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun τ _ => act0 τ))
  have hch : (E.card.choose H.card : ℝ) * t ^ H.card ≤ (1 + t) ^ E.card := by
    have e := sum_pow_mul_eq_add_pow t 1 E
    simp only [one_pow, mul_one] at e
    rw [add_comm, ← e]
    have : (E.card.choose H.card : ℝ) * t ^ H.card
        = ∑ A ∈ E.powersetCard H.card, t ^ A.card := by
      rw [sum_congr rfl (g := fun _ => t ^ H.card) fun A hA => by
        rw [(mem_powersetCard.1 hA).2], sum_const, card_powersetCard, nsmul_eq_mul]
    rw [this]
    refine sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun _ _ _ => pow_nonneg t0.le _
    exact mem_powerset.2 (mem_powersetCard.1 hA).1
  have hth : t ^ h ≤ t ^ H.card := pow_le_pow_of_le_one t0.le t1 hHc
  have hch' : (E.card.choose H.card : ℝ) ≤ (1 + t) ^ E.card / t ^ h := by
    rw [le_div_iff₀ (pow_pos t0 _)]
    exact (mul_le_mul_of_nonneg_left hth (Nat.cast_nonneg _)).trans hch
  calc M ^ H.card * (E.card.choose H.card : ℝ) ≤ M ^ h * ((1 + t) ^ E.card / t ^ h) :=
        mul_le_mul (pow_le_pow_right₀ hM1 hHc) hch' (Nat.cast_nonneg _)
          (pow_nonneg (by linarith) _)
    _ = (M / t) ^ h * (1 + t) ^ E.card := by rw [div_pow]; ring

end Compare

/-- For `x > 0` and `0 ≤ y ≤ 1` the normalised logarithm has the same limit as at `y = 1`. -/
theorem ylow_limit {d : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hy1 : y ≤ 1) {n : ℕ → ℕ}
    {G : (i : ℕ) → SimpleGraph (Fin (n i))} (hG : LargeGirthSeq d n G) {L : ℝ}
    (hL : Tendsto (fun i => Real.log (T (G i).edgeFinset x 1) / n i) atTop (𝓝 L)) :
    (∀ i, 0 < T (G i).edgeFinset x y) ∧
      Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i) atTop (𝓝 L) := by
  set M := max 1 x⁻¹ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have main : ∀ (i s : ℕ) (t : ℝ), 0 < s → 0 < t → t ≤ 1 → ∃ h : ℕ,
      (h : ℝ) ≤ n i / s + d * (shortSet (G i) (2 * s + 1)).card ∧
      T (G i).edgeFinset x 1
        ≤ (M / t) ^ h * (1 + t) ^ (G i).edgeFinset.card * T (G i).edgeFinset x y := by
    intro i s t s0 t0 t1
    set S := (shortSet (G i) (2 * s + 1)).card with hS
    refine ⟨n i / s + d * S, ?_, ?_⟩
    · push_cast
      exact add_le_add Nat.cast_div_le le_rfl
    have h := T_one_le_zero (G i) (d := d) (h := n i / s + d * S) hx t0 t1
      (fun F hFE hF hsp => by
        obtain ⟨H, hH, hc, hit⟩ := hit (G i) (s := s) (fun v => hG.reg i v) hFE hF hsp
        refine ⟨H, hH, ?_, hit⟩
        rw [← hS] at hc
        have : H.card ≤ (n i + s * (d * S)) / s := by
          rw [Nat.le_div_iff_mul_le s0, mul_comm]; exact hc
        rwa [Nat.add_mul_div_left _ _ s0] at this)
      (fun v => hG.reg i v)
    refine h.trans (mul_le_mul_of_nonneg_left (T_mono_y _ hx.le le_rfl hy) ?_)
    exact mul_nonneg (pow_nonneg (div_nonneg (by linarith) t0.le) _)
      (pow_nonneg (by linarith) _)
  have pos1 : ∀ i, 0 < T (G i).edgeFinset x 1 := fun i => T_one_pos _ hx
  have pos : ∀ i, 0 < T (G i).edgeFinset x y := by
    intro i
    obtain ⟨h, _, hle⟩ := main i 1 1 one_pos one_pos le_rfl
    refine pos_of_mul_pos_right ((pos1 i).trans_le hle) ?_
    exact mul_nonneg (pow_nonneg (div_nonneg (by linarith) zero_le_one) _) (pow_nonneg (by norm_num) _)
  refine ⟨pos, ?_⟩
  have diff : Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i
      - Real.log (T (G i).edgeFinset x 1) / n i) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    set t := min 1 (ε / (d + 1)) with ht
    have t0 : 0 < t := lt_min one_pos (div_pos hε (by positivity))
    have t1 : t ≤ 1 := min_le_left _ _
    have ht2 : (d : ℝ) / 2 * t ≤ ε / 2 := by
      have h1 : t * (d + 1) ≤ ε := by
        rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
      linarith [show t * (d + 1) = d * t + t by ring]
    set K := Real.log (M / t) with hK
    have hMt : 1 ≤ M / t := by
      rw [le_div_iff₀ t0, one_mul]; exact t1.trans hM1
    have hK0 : 0 ≤ K := Real.log_nonneg hMt
    obtain ⟨s, hs⟩ := exists_nat_gt (max 1 (4 * K / ε))
    have s1 : (1 : ℝ) < s := lt_of_le_of_lt (le_max_left _ _) hs
    have s0 : 0 < s := by
      have : (0 : ℝ) < s := by linarith
      exact_mod_cast this
    have s0' : (0 : ℝ) < s := by exact_mod_cast s0
    have hKs : K / s < ε / 4 := by
      have h1 : 4 * K / ε < s := lt_of_le_of_lt (le_max_right _ _) hs
      rw [div_lt_iff₀ hε] at h1
      rw [div_lt_iff₀ s0']
      linarith
    have hsf := (hG.short (2 * s + 1)).const_mul (K * d)
    rw [mul_zero] at hsf
    filter_upwards [hsf.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by linarith)),
      hG.top.eventually_ge_atTop 1] with i hi hn
    have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
    obtain ⟨h, hh, hle⟩ := main i s t s0 t0 t1
    have low := Real.log_le_log (pos i) (T_mono_y (G i).edgeFinset hx.le hy hy1)
    have up := Real.log_le_log (pos1 i) hle
    have p1 : 0 < (M / t) ^ h := pow_pos (lt_of_lt_of_le one_pos hMt) _
    have p2 : (0 : ℝ) < (1 + t) ^ (G i).edgeFinset.card := pow_pos (by linarith) _
    rw [Real.log_mul (mul_pos p1 p2).ne' (pos i).ne', Real.log_mul p1.ne' p2.ne',
      Real.log_pow, Real.log_pow, ← hK] at up
    have hm : ((G i).edgeFinset.card : ℝ) = n i * d / 2 := by
      have : (2 : ℝ) * (G i).edgeFinset.card = n i * d := by exact_mod_cast card_edges hG i
      linarith
    have hlt : Real.log (1 + t) ≤ t := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
      linarith
    have sf : shortFraction (G i) (2 * s + 1)
        = (shortSet (G i) (2 * s + 1)).card / (n i : ℝ) := rfl
    rw [sf] at hi
    set S := ((shortSet (G i) (2 * s + 1)).card : ℝ) with hS
    have hm2 : ((G i).edgeFinset.card : ℝ) * Real.log (1 + t) ≤ n i * (ε / 2) := by
      refine (mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg _)).trans ?_
      rw [hm]
      have := mul_le_mul_of_nonneg_left ht2 hn'.le
      linear_combination this
    have hm1 : (h : ℝ) * K < n i * (ε / 2) := by
      refine (mul_le_mul_of_nonneg_right hh hK0).trans_lt ?_
      have a := mul_le_mul_of_nonneg_left hKs.le hn'.le
      have b := mul_lt_mul_of_pos_left hi hn'
      have e1 : (n i : ℝ) * (K * d * (S / n i)) = d * S * K := by
        field_simp
      have e2 : (n i : ℝ) / s * K = n i * (K / s) := by ring
      rw [e1] at b
      rw [add_mul, e2]
      linarith
    have tot : Real.log (T (G i).edgeFinset x 1) - Real.log (T (G i).edgeFinset x y)
        < n i * ε := by linarith
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos hn', div_lt_iff₀ hn', abs_sub_comm,
      abs_of_nonneg (by linarith), mul_comm ε]
    exact tot
  have := diff.add hL
  rw [zero_add] at this
  exact this.congr fun i => by ring

end RandomClusterRegular
