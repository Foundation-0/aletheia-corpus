import Erdos1183.TerminalDimension

/-! A finite code for subset sums can distinguish physical differences
except for nonzero vector witnesses. Witnesses from independent
blocks are perpendicular. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {r D K : ℕ}
variable {wt : α → ℕ} {Y X Z : Finset α} {code : Finset α → β}
variable {vec : Finset α → Fin r → ℚ}

structure CodeTests (wt : α → ℕ) (Y : Finset α) (code : Finset α → β)
    (vec : Finset α → Fin r → ℚ) (D : ℕ) : Prop where
  bits : (Y.powerset.image code).card ≤ 2^D
  recover : ∀ U ⊆ Y, ∀ V ⊆ Y, code U = code V → vec U = vec V → weight wt U = weight wt V
  orth : ∀ U ⊆ Y, ∀ V ⊆ Y, ∀ U' ⊆ Y, ∀ V' ⊆ Y,
    Disjoint (U ∪ V) (U' ∪ V') → code U = code V → code U' = code V' →
      (vec U - vec V) ⬝ᵥ (vec U' - vec V') = 0

def VectorWitness (code : Finset α → β) (vec : Finset α → Fin r → ℚ)
    (X : Finset α) (v : Fin r → ℚ) : Prop :=
  ∃ U ⊆ X, ∃ V ⊆ X, code U = code V ∧ v = vec U - vec V

omit [DecidableEq α] [DecidableEq β] in
theorem VectorWitness.sub {v : Fin r → ℚ} (h : VectorWitness code vec X v)
    (hx : X ⊆ Y) : VectorWitness code vec Y v := by
  obtain ⟨U,hu,V,hv,he,hv'⟩ := h
  exact ⟨U,hu.trans hx,V,hv.trans hx,he,hv'⟩

theorem CodeTests.perp (ht : CodeTests wt Y code vec D) {u v : Fin r → ℚ}
    (hx : X ⊆ Y) (hz : Z ⊆ Y) (hd : Disjoint X Z)
    (hu : VectorWitness code vec X u) (hv : VectorWitness code vec Z v) :
    u ⬝ᵥ v = 0 := by
  obtain ⟨U,hU,V,hV,he,rfl⟩ := hu
  obtain ⟨P,hP,Q,hQ,he',rfl⟩ := hv
  exact ht.orth U (hU.trans hx) V (hV.trans hx) P (hP.trans hz) Q (hQ.trans hz)
    (hd.mono (union_subset hU hV) (union_subset hP hQ)) he he'

theorem CodeTests.witness (ht : CodeTests wt Y code vec D) (hx : X ⊆ Y)
    (hbig : 2^D < (sums (binary wt) X).card) :
    ∃ v, v ≠ 0 ∧ VectorWitness code vec X v := by
  by_contra! hn
  have hrep : ∀ z ∈ sums (binary wt) X, ∃ U ⊆ X, weight wt U = z :=
    fun _ h => binary_sums.mp h
  choose! rep hsub hwt using hrep
  have hsize : (sums (binary wt) X).card ≤ (Y.powerset.image code).card := by
    apply card_le_card_of_injOn (fun z => code (rep z))
    · exact fun _ hz => mem_image_of_mem _ (mem_powerset.mpr ((hsub _ hz).trans hx))
    · intro z hz w hw he
      have hv : vec (rep z) = vec (rep w) := by
        by_contra hne
        exact hn _ (sub_ne_zero.mpr hne)
          ⟨_,hsub z hz,_,hsub w hw,he,rfl⟩
      exact (hwt _ hz).symm.trans ((ht.recover _ ((hsub _ hz).trans hx)
        _ ((hsub _ hw).trans hx) he hv).trans (hwt _ hw))
  exact Nat.not_le_of_gt hbig (hsize.trans ht.bits)

theorem CodeTests.nonzero (ht : CodeTests wt Y code vec D) (hx : X ⊆ Y)
    (hk : 0 < K) (hsize : blockSize D K ≤ X.card)
    (hn : ∀ x ∈ X, ∀ a, ¬row a (wt x) K ⊆ sums (binary wt) X) :
    ∃ v, v ≠ 0 ∧ VectorWitness code vec X v := by
  apply ht.witness hx
  by_contra! h
  obtain ⟨x,hm,a,hr⟩ := (binary_shifts wt X).ap hk hsize h
  exact hn x hm a hr

theorem CodeTests.blocks (ht : CodeTests wt Y code vec D) (l : ℕ) (hx : X ⊆ Y)
    (hk : 0 < K) (hsize : l*blockSize D K ≤ X.card)
    (hn : ∀ x ∈ X, ∀ a, ¬row a (wt x) K ⊆ sums (binary wt) X) :
    ∃ F : Finset (Fin r → ℚ), F.card = l ∧
      (∀ v ∈ F, v ≠ 0 ∧ VectorWitness code vec X v) ∧
      (∀ u ∈ F, ∀ v ∈ F, u ≠ v → u ⬝ᵥ v = 0) := by
  induction l generalizing X with
  | zero => exact ⟨∅,by simp⟩
  | succ l ih =>
    rw [Nat.succ_mul] at hsize
    obtain ⟨Z,hz,hcard⟩ := exists_subset_card_eq (show blockSize D K ≤ X.card by omega)
    have hsub : ∀ U ⊆ X, ∀ x ∈ U, ∀ a, ¬row a (wt x) K ⊆ sums (binary wt) U := by
      intro U hu x hm a hr
      exact hn _ (hu hm) _ (hr.trans ((binary_shifts wt X).mono hu (Subset.refl _)))
    have hzy := hz.trans hx
    obtain ⟨v,hv,hvw⟩ := ht.nonzero hzy hk hcard.ge (hsub _ hz)
    have hrest := card_sdiff_add_card_eq_card hz
    have hs : X \ Z ⊆ X := sdiff_subset
    have hsy := hs.trans hx
    obtain ⟨F,hf,hfmem,hfo⟩ := ih hsy (by omega) (hsub _ hs)
    have horth : ∀ u ∈ F, v ⬝ᵥ u = 0 :=
      fun _ hu => ht.perp hzy hsy disjoint_sdiff hvw (hfmem _ hu).2
    have hvf : v ∉ F := fun hm => hv (dotProduct_self_eq_zero.mp (horth v hm))
    refine ⟨insert v F,by rw [card_insert_of_notMem hvf,hf],?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hm
      · exact ⟨hv,hvw.sub hz⟩
      · exact ⟨(hfmem _ hm).1,(hfmem _ hm).2.sub hs⟩
    · intro u hu w hw hne
      rcases mem_insert.mp hu with rfl | hU <;> rcases mem_insert.mp hw with rfl | hW
      · exact (hne rfl).elim
      · exact horth _ hW
      · rw [dotProduct_comm]
        exact horth _ hU
      · exact hfo _ hU _ hW hne

def bundleSize (r D K : ℕ) := (r+1)*blockSize D K

theorem CodeTests.ap (ht : CodeTests wt Y code vec D) (hx : X ⊆ Y)
    (hk : 0 < K) (hsize : bundleSize r D K ≤ X.card) :
    ∃ x ∈ X, ∃ a, row a (wt x) K ⊆ sums (binary wt) X := by
  by_contra! hn
  obtain ⟨F,hf,hnz,ho⟩ := ht.blocks (r+1) hx hk hsize hn
  have := orthogonal_card F (fun _ hm => (hnz _ hm).1) ho
  omega

end Erdos1183.Terminal
