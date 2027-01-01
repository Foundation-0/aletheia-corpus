import Erdos1183.TerminalBinary
import Mathlib.Data.Fintype.EquivFin

/-! A maximal dissociated transversal controls every entry of each
unused summand by a difference of two subset sums. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]
variable {X Y U V J : Finset α} {wt v : α → ℕ} {A : α → Finset ℕ} {x : α}
variable {b p : ℕ} {S : Finset ℕ}

def Dissociated (wt : α → ℕ) (X : Finset α) : Prop :=
  ∀ U ⊆ X, ∀ V ⊆ X, weight wt U = weight wt V → U = V

def CubeFree (S : Finset ℕ) (p : ℕ) : Prop :=
  ∀ (w : Fin p → ℕ) (a : ℕ), (∀ Y, a+weight w Y ∈ S) → ¬Dissociated w univ

omit [DecidableEq α] in
theorem Dissociated.congr (hd : Dissociated wt X) (hv : ∀ y ∈ X, v y = wt y) :
    Dissociated v X := by
  intro U hu V hV heq
  have hw : ∀ Z ⊆ X, weight v Z = weight wt Z :=
    fun _ hz => sum_congr rfl (fun i hi => hv i (hz hi))
  rw [hw U hu, hw V hV] at heq
  exact hd _ hu _ hV heq

omit [DecidableEq α] in
theorem CubeFree.bound (hf : CubeFree S p) (hd : Dissociated wt X)
    (hs : ∀ Z ⊆ X, b+weight wt Z ∈ S) : X.card < p := by
  by_contra! hge
  obtain ⟨Y,hy,hcard⟩ := exists_subset_card_eq hge
  let e := (Fintype.equivFinOfCardEq (α := ↥Y) (by simpa using hcard : Fintype.card ↥Y = p)).symm
  let f : Fin p ↪ α := ⟨fun j => (e j).1,fun _ _ h => e.injective (Subtype.ext h)⟩
  have hsub : ∀ U : Finset (Fin p), U.map f ⊆ X := by
    intro U i hi
    obtain ⟨j,-,rfl⟩ := mem_map.mp hi
    exact hy (e j).2
  have hsum : ∀ U : Finset (Fin p), weight wt (U.map f) = weight (fun j => wt (f j)) U :=
    fun _ => sum_map _ _ _
  apply hf (fun j => wt (f j)) b
  · intro U
    rw [← hsum]
    exact hs _ (hsub U)
  · intro U _ V _ heq
    rw [← hsum,← hsum] at heq
    exact map_injective f (hd _ (hsub U) _ (hsub V) heq)

theorem Dissociated.adjoin (hd : Dissociated wt J)
    (hn : ∀ U ⊆ J, ∀ V ⊆ J, wt x + weight wt U ≠ weight wt V) :
    Dissociated wt (insert x J) := by
  intro U hu V hv h
  have hw : ∀ Z : Finset α, x ∈ Z → weight wt Z = wt x + weight wt (Z.erase x) := by
    intro Z hz
    exact (add_sum_erase _ _ hz).symm
  by_cases hxU : x ∈ U
  · rw [hw _ hxU] at h
    have hu' := subset_insert_iff.mp hu
    by_cases hxV : x ∈ V
    · rw [hw _ hxV] at h
      have heq := hd _ hu' _ (subset_insert_iff.mp hv) (Nat.add_left_cancel h)
      exact (insert_erase hxU).symm.trans ((congrArg (insert x) heq).trans (insert_erase hxV))
    · exact (hn _ hu' _ ((subset_insert_iff_of_notMem hxV).mp hv) h).elim
  · have hu' := (subset_insert_iff_of_notMem hxU).mp hu
    by_cases hxV : x ∈ V
    · rw [hw _ hxV] at h
      exact (hn _ (subset_insert_iff.mp hv) _ hu' h.symm).elim
    · exact hd _ hu' _ ((subset_insert_iff_of_notMem hxV).mp hv) h

def Represented (A : α → Finset ℕ) (wt : α → ℕ) (J Y : Finset α) : Prop :=
  ∀ x ∈ Y, ∀ u ∈ A x, ∃ U ⊆ J, ∃ V ⊆ J, u+weight wt U = weight wt V

theorem transversal (A : α → Finset ℕ) (X : Finset α) :
    ∃ J ⊆ X, ∃ wt : α → ℕ, (∀ x ∈ J, wt x ∈ A x) ∧ Dissociated wt J ∧
      Represented A wt J (X \ J) := by
  let admissible := fun J : Finset α =>
    ∃ wt : α → ℕ, (∀ x ∈ J, wt x ∈ A x) ∧ Dissociated wt J
  let R := X.powerset.filter admissible
  have hn : R.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => 0,by simp,?_⟩⟩
    intro U hu V hv _
    exact (subset_empty.mp hu).trans (subset_empty.mp hv).symm
  obtain ⟨J,hj,hmax⟩ := exists_max_image R Finset.card hn
  obtain ⟨hj,wt,hw,hd⟩ := mem_filter.mp hj
  have hjx := mem_powerset.mp hj
  refine ⟨J,hjx,wt,hw,hd,?_⟩
  intro x hx u hu
  obtain ⟨hxX,hxJ⟩ := mem_sdiff.mp hx
  by_contra! hno
  let v := fun y => if y = x then u else wt y
  have hxv : v x = u := ite_eq_left rfl
  have hv : ∀ y ∈ J, v y = wt y :=
    fun y hy => ite_eq_right fun (he : y = x) => hxJ (he ▸ hy)
  have hvw : ∀ U ⊆ J, weight v U = weight wt U :=
    fun _ h => sum_congr rfl (fun y hy => hv y (h hy))
  have hd' : Dissociated v (insert x J) := by
    refine (hd.congr hv).adjoin ?_
    intro U hU V hV
    rw [hxv,hvw _ hU,hvw _ hV]
    exact hno _ hU _ hV
  have hmem : insert x J ∈ R := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxX hjx),v,?_,hd'⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · rwa [hxv]
    · rw [hv _ h]
      exact hw _ h
  have hbad := hmax _ hmem
  rw [card_insert_of_notMem hxJ] at hbad
  omega

theorem small_transversal (h : Normalized A X)
    (hc : CubeFree S p) (hs : ∀ z ∈ sums A X, b+z ∈ S) :
    ∃ J ⊆ X, ∃ wt : α → ℕ, J.card < p ∧ Represented A wt J (X \ J) := by
  obtain ⟨J,hj,wt,hw,hd,hr⟩ := transversal A X
  refine ⟨J,hj,wt,hc.bound (b := b) hd ?_,hr⟩
  intro U hu
  exact hs _ (binary_to_sums (hu.trans hj) (fun x hx => (h x hx).1)
    (fun x hx => hw _ (hu hx)))

end Erdos1183.Terminal
