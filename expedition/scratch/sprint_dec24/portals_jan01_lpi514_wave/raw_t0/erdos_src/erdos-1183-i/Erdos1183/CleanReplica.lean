import Erdos1183.CleanCopies
import Erdos1183.CleanChain

/-!
An entire independent copy of the current table lives in a tagged
part of the prior comparison bank. This identity allows any of the
current-copy test estimates to be used after resampling its tag.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

theorem projection_E {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (μ : Law Ω) (ν : Law Ψ) (π : Ω → Ψ) (h : ∀ y, μ.P {x | π x = y} = ν.mass y)
    (f : Ψ → ℝ) : μ.E (fun x => f (π x)) = ν.E f := by
  have he : (fun x => f (π x)) = fun x => ∑ y, f y * ind {z | π z = y} x := by
    funext x
    rw [sum_eq_single (π x)]
    · simp [ind,cut]
    · intro y _ hy
      simp [ind,cut,Ne.symm hy]
    · simp
  rw [he,μ.E_sum univ (fun y x => f y * ind {z | π z = y} x)]
  change _ = ∑ y, ν.mass y * f y
  apply sum_congr rfl
  intro y _
  rw [μ.E_mul,← P,h,mul_comm]

namespace Bank

variable {ι K : Type*} [DecidableEq ι] [DecidableEq K] [Fintype ι] [Fintype K]
    {p : Bank ι} {r u : ℝ} {tag : K → ι}

theorem replica_E (hr : r ∈ Set.Icc (0:ℝ) 1) (ht : Function.Injective tag)
    (hp : ∀ k, (p (tag k)).1 = r) (f : (K → Bool) → ℝ) :
    p.law.E (fun x => f (x ∘ tag)) = (toss K hr).E f := by
  refine projection_E p.law (toss K hr) (fun x => x ∘ tag) ?_ f
  intro y
  let A := fun k => ask (tag k) (y k)
  have hread : ∀ k ∈ univ, Reads (κ := fun _ : ι => Bool) {tag k} (ind (A k)) :=
    fun _ _ => ask_read _ _
  have hd : Separate univ (fun k => ({tag k} : Finset ι)) := by
    intro i _ j _ h
    simp [ht.ne h]
  have he : {x : ι → Bool | x ∘ tag = y} = {x | ∀ i ∈ univ, x ∈ A i} := by
    ext x
    simp [A,ask,funext_iff]
  have hh := funext (ind_all univ A)
  rw [he,P,← hh,law,factors p.trial hread hd]
  change (∏ k, p.law.P (A k)) = ∏ k, (coin r hr).mass (y k)
  refine prod_congr rfl fun k _ => ?_
  unfold A
  rw [p.asks,hp]
  rfl

theorem replica_P (hr : r ∈ Set.Icc (0:ℝ) 1) (ht : Function.Injective tag)
    (hp : ∀ k, (p (tag k)).1 = r) (A : Set (K → Bool)) :
    p.law.P {x | x ∘ tag ∈ A} = (toss K hr).P A := by
  rw [P,P,← replica_E hr ht hp]
  exact p.law.E_congr (fun x => by by_cases h : x ∘ tag ∈ A <;> simp [ind,cut,h])

variable {old : Finset ι} {f : (ι → Bool) → ℝ} {B : Set (ι → Bool)}

theorem current (hr : r ∈ Set.Icc (0:ℝ) 1) (ht : Function.Injective tag)
    (hp : ∀ k, (p (tag k)).1 = r)
    (hf : Reads old f) (hn : ∀ x, 0 ≤ f x) (ha : Disjoint old (univ.image tag))
    (hu : 0 ≤ u)
    (trigger : ∀ x, 0 < f x → (sectionAt B (univ.image tag) x).Nonempty →
      ∃ t : Test K, t.demand hr ≤ u ∧
        ∀ y ∈ sectionAt B (univ.image tag) x, y ∘ tag ∈ t.bad) :
    p.law.E (fun x => f x * ind B x) ≤ u * p.law.E f := by
  refine slice_flat p.trial hf ha hn ?_
  intro x hx
  by_cases he : (sectionAt B (univ.image tag) x).Nonempty
  · obtain ⟨t,hd,hb⟩ := trigger x hx he
    change p.law.P _ ≤ u
    rw [Test.demand,← replica_P hr ht hp] at hd
    exact (p.law.P_mono (fun y hy => hb y hy)).trans hd
  · rw [Set.not_nonempty_iff_eq_empty.mp he,empty_mass]
    exact hu

theorem current_test {ext : Finset ι} {test : (ι → Bool) → Test K}
    (hr : r ∈ Set.Icc (0:ℝ) 1) (ht : Function.Injective tag)
    (hp : ∀ k, (p (tag k)).1 = r)
    (hf : Reads old f) (hn : ∀ x, 0 ≤ f x) (ha : Disjoint old (univ.image tag))
    (htest : Reads ext test) (hd : Disjoint ext (univ.image tag)) (hu : 0 ≤ u)
    (hb : ∀ x ∈ B, (test x).demand hr ≤ u ∧ x ∘ tag ∈ (test x).bad) :
    p.law.E (fun x => f x * ind B x) ≤ u * p.law.E f := by
  refine current hr ht hp hf hn ha hu ?_
  intro x _ he
  obtain ⟨y,hy⟩ := he
  have h₀ := (hb (renew _ x y) hy).1
  rw [fixed htest hd] at h₀
  refine ⟨test x,h₀,?_⟩
  intro v hv
  have h₁ := (hb (renew _ x v) hv).2
  have heq : renew (univ.image tag) x v ∘ tag = v ∘ tag :=
    funext fun k => renew_inside (mem_image_of_mem tag (mem_univ k)) x v
  rwa [heq,fixed htest hd] at h₁

end Bank
end
end Erdos1183.Near
