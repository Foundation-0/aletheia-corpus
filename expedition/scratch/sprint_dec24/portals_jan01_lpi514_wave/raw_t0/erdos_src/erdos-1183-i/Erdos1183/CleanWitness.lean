import Erdos1183.CleanSample

/-!
Take the image of a literal failure under the observation of the
reached history. Every supported lift is allowed. Thus the posterior
comparison needs to expose only the part of the history used to
authenticate a witness, even when the failure predicate reads more.
-/
namespace Erdos1183.Near.Schedule.Machine
open Finset Law
open scoped Classical
noncomputable section

variable {ι α β γ τ Ξ Y : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype α]
  [∀ t h, Fintype (κ t h)] [DecidableEq γ]
  {M : Machine α τ κ U} {μ : Law (Store α κ U)} {g : Slot} {k : κ g.1 g.2}
  {π : Store α κ U → β} {c : ℝ} {q : List τ → τ → Price} {h : List τ}

def failures (M : Machine α τ κ U) (g : Slot) (k : κ g.1 g.2) (h : List τ)
    (x : Store α κ U) :=
  Near.simultaneous (fun j => ((M.test g j x).atKey k).bad) h

def liftSet (M : Machine α τ κ U) (μ : Law (Store α κ U)) (π : Store α κ U → β)
    (g : Slot) (k : κ g.1 g.2) (h : List τ) (x : Store α κ U) :=
  {v | ∃ w, 0 < μ.mass w ∧ π w = π x ∧ v ∈ M.failures g k h w}

structure Witness (M : Machine α τ κ U) (μ : Law (Store α κ U)) (π : Store α κ U → β)
    (g : Slot) (k : κ g.1 g.2) (q : List τ → τ → Price) (h : List τ)
    (A : Source α Ξ Y ι) (γ : Type*) [DecidableEq γ] where
  sheets : Ξ → Sheet κ (Full ι κ U g h.length) γ Y q h
  old : ∀ ξ, (sheets ξ).old = A.old ξ
  bank : ∀ ξ y, (sheets ξ).bank y = M.whole (A.bank ξ y) g h.length
  cover : ∀ ξ y (x : Full ι κ U g h.length → Bool) w,
    0 < μ.mass w → π w = π (A.read ξ y x) →
    Full.copies x ∈ M.failures g k h w →
    Along (fun l j => x ∈ (sheets ξ).events y l j) h

theorem Witness.upper {A : Source α Ξ Y ι}
    (W : Witness M μ π g k q h A γ)
    (hd : Dominates μ (M.independent A.law) Set.univ π c) (hc : 0 ≤ c) :
    μ.E (replicas (M.rate g).2 (fun j x => (M.test g j x).atKey k) h) ≤
      c * ledger (listPrice q) h := by
  let ν := many (toss (κ g.1 g.2) (M.rate g).2) h.length
  let G := M.liftSet μ π g k h
  have hr : Sees π (fun x => ν.P (G x)) := by
    intro x y hxy
    simp only [G,liftSet,hxy]
  refine (compare_support hd ?_ hr (fun x => ν.P_nn (G x))).trans ?_
  · intro x hx
    exact ν.P_mono (fun _ hv => ⟨x,hx,rfl,hv⟩)
  apply mul_le_mul_of_nonneg_left _ hc
  simp only [ν,P]
  rw [A.reference M g h.length (fun x => ind (G x))]
  refine le_trans ?_ ((A.outside.E_mono (fun ξ => (W.sheets ξ).price)).trans_eq
    (A.outside.E_const _))
  apply A.outside.E_mono
  intro ξ
  rw [Sheet.value,W.old]
  apply (A.old ξ).E_mono
  intro y
  rw [W.bank]
  apply Law.E_mono
  intro x
  by_cases hv : Full.copies x ∈ G (A.read ξ y x)
  · rw [ind_of_mem hv]
    obtain ⟨w,hw,hπ,he⟩ := hv
    exact (literal_full (W.cover ξ y x w hw hπ he)).symm.le
  rw [ind_of_notMem hv]
  exact literal_nn _ _ _

end
end Erdos1183.Near.Schedule.Machine
