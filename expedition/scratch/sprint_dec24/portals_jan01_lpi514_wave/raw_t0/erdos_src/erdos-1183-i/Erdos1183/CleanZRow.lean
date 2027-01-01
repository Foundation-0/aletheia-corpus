import Erdos1183.CleanZFresh
import Erdos1183.CleanMarginal

/-!
An original supermask test for one fixed earlier history. The part keys
enumerate just the parts meeting this row. The actual variables are
entire first-conditioned slabs and individual final thinning coins.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

structure ZRow (ι : Type*) (κ : ι → Type*) where
  length : ℕ
  parts : ℕ
  key : Fin length → Fin parts
  onto : Function.Surjective key
  double : Double key
  q : Fin parts → Finset ι
  mask : (∀ i, κ i) → Sites length
  read : ∀ i, Reads (q (key i)) (fun x => i ∈ mask x)
  sep : Separate univ q
  word : Word length
  target : Word length
  threshold : ℕ
  large : ℕ
  eligible : Prop

namespace ZRow

variable {ι : Type*} {κ : ι → Type*} (r : ZRow ι κ)

def bad : Set (∀ i, κ i) := {x | r.eligible ∧ (r.mask x).card < r.threshold ∧
    (errors r.word r.target \ r.mask x).card ≤ r.large}

def surrogate := coarse r.key r.word r.target r.threshold r.large

theorem passes {x : ∀ i, κ i} (he : r.eligible) (h : x ∉ r.bad) :
    r.threshold ≤ (r.mask x).card ∨ r.large < (errors r.word r.target \ r.mask x).card := by
  exact or_iff_not_imp_left.mpr fun h' =>
    lt_of_not_ge fun hh => h ⟨he,lt_of_not_ge h',hh⟩

variable [DecidableEq ι]

def scope := univ.biUnion r.q

theorem observed : Reads r.scope r.mask := by
  intro x y he
  ext i
  exact Iff.of_eq (r.read i x y (fun k hk => he k
    (mem_biUnion.mpr ⟨_,mem_univ _,hk⟩)))

theorem reads_bad : Reads r.scope (fun x => x ∈ r.bad) := by
  intro x y he
  simp only [bad,Set.mem_ofPred_eq,r.observed x y he]

variable [Fintype ι] [∀ i, Fintype (κ i)] {z : ℝ} {p : ∀ i, Law (κ i)}

def Marginals (p : ∀ i, Law (κ i)) (z : ℝ) :=
  ∀ i, z/2 ≤ (product p).P {x | i ∈ r.mask x} ∧
    (product p).P {x | i ∈ r.mask x} ≤ 2*z

theorem replace (h : r.Marginals p z) (hz : z/2 ∈ Set.Icc (0:ℝ) 1) :
    (product p).P r.bad ≤ 8^r.threshold * (toss (Fin r.parts) hz).P r.surrogate :=
  supermask hz r.onto r.double r.read r.sep (fun i => (h i).1) (fun i => (h i).2)
    (fun _ hx => hx.2)

theorem repeat_price (h : r.Marginals p z) (hz : z/2 ∈ Set.Icc (0:ℝ) 1)
    (hb : 80*(r.threshold:ℝ) ≤ z*r.length) :
    (product p).P r.bad ≤ Real.exp (-z*r.length/32) :=
  supermask_repeated hz r.onto r.double r.read r.sep (fun i => (h i).1) (fun i => (h i).2)
    (fun _ hx => hx.2.1) hb

theorem marginals_of_groups {α : Type*} {I : Finset α}
    {A : Fin r.length → α → Set (∀ i, κ i)}
    {u : Fin r.length → α → Finset ι} {nom ε : α → ℝ}
    (heq : ∀ i x, i ∈ r.mask x ↔ ∀ a ∈ I, x ∈ A i a)
    (hr : ∀ i, ∀ a ∈ I, Reads (u i a) (fun x => x ∈ A i a))
    (hd : ∀ i, Separate I (u i))
    (hn : ∀ a ∈ I, 0 ≤ nom a)
    (hp : ∀ i, ∀ a ∈ I, Relative (product p) (A i a) (nom a) (ε a))
    (he : ∀ a ∈ I, 0 ≤ ε a) (hs : ∑ a ∈ I, ε a ≤ 1/2)
    (hz : z = ∏ a ∈ I, nom a) : r.Marginals p z := by
  intro i
  have hm : {x | i ∈ r.mask x} = {x | ∀ a ∈ I, x ∈ A i a} := by
    ext x
    exact heq i x
  rw [hm,hz]
  exact marginal p (hr i) (hd i) hn (hp i) he hs

end ZRow
end
end Erdos1183.Near
