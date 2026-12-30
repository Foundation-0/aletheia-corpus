import PCurvature.Units.Defs
import Mathlib.Data.Finsupp.Weight

namespace PCurvatureTheory.Diag
variable {X Y Z ι κ : Type} [Index X] [Index Y] [Index Z] [Fintype ι] [Fintype κ]

theorem lin_iff {φ : X → Y} : Lin φ ↔ ∀ t, Lin fun x => Index.e (φ x) t := ⟨fun h t _ => h t, fun h t => h t ()⟩

class AddIndex (Y : Type) [Index Y] [AddCommMonoid Y] : Prop where
  e_add (a b : Y) (t) : Index.e (a + b) t = Index.e a t + Index.e b t

instance : AddIndex ℕ := ⟨fun _ _ _ => rfl⟩
instance : AddIndex (ι →₀ ℕ) := ⟨fun _ _ _ => rfl⟩
instance [AddCommMonoid Y] [AddIndex Y] : AddIndex (ι → Y) := ⟨fun a b t => AddIndex.e_add (a t.1) (b t.1) t.2⟩
instance [AddCommMonoid Y] [AddIndex Y] [AddCommMonoid Z] [AddIndex Z] : AddIndex (Y × Z) :=
  ⟨fun a b => Sum.rec (AddIndex.e_add a.1 b.1) (AddIndex.e_add a.2 b.2)⟩

namespace Lin

theorem induction {P : (X → ℕ) → Prop} (const : ∀ c, P fun _ => c) (coord : ∀ s, P fun x => Index.e x s)
    (add : ∀ f g, P f → P g → P fun x => f x + g x) {f : X → ℕ} (hf : Lin f) : P f := by
  obtain ⟨c, a, h⟩ := hf ()
  let S : AddSubmonoid (X → ℕ) := ⟨⟨{f | P f}, add _ _⟩, const 0⟩
  have : f = (fun _ => c) + ∑ s, a s • fun x => Index.e x s := funext fun x => (h x).trans (by simp)
  rw [this]
  exact S.add_mem (const c) (S.sum_mem fun s _ => S.nsmul_mem (coord s) _)

@[fun_prop] theorem const (c : Y) : Lin fun _ : X => c := fun t => ⟨Index.e c t, 0, by simp⟩

@[fun_prop] theorem id : Lin fun x : X => x := fun t => by
  classical exact ⟨0, fun s => if s = t then 1 else 0, by simp⟩

@[fun_prop] theorem add [AddCommMonoid Y] [AddIndex Y] {f g : X → Y} (hf : Lin f) (hg : Lin g) : Lin fun x => f x + g x := fun t => by
  obtain ⟨c, a, h⟩ := hf t
  obtain ⟨d, b, k⟩ := hg t
  exact ⟨c + d, a + b, fun x => by simp only [AddIndex.e_add, h, k, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring⟩

@[fun_prop] theorem comp {f : Y → Z} {g : X → Y} (hf : Lin f) (hg : Lin g) : Lin fun x => f (g x) :=
  lin_iff.2 fun t => (lin_iff.1 hf t).induction (P := fun f => Lin fun x => f (g x)) const (lin_iff.1 hg) fun _ _ => add

@[fun_prop] theorem prodMk {f : X → Y} {g : X → Z} (hf : Lin f) (hg : Lin g) : Lin fun x => (f x, g x) := Sum.rec hf hg
@[fun_prop] theorem fst {f : X → Y × Z} (hf : Lin f) : Lin fun x => (f x).1 := fun t => hf (.inl t)
@[fun_prop] theorem snd {f : X → Y × Z} (hf : Lin f) : Lin fun x => (f x).2 := fun t => hf (.inr t)
@[fun_prop] theorem pi {f : X → ι → Y} (hf : ∀ i, Lin fun x => f x i) : Lin fun x i => f x i := fun t => hf t.1 t.2
theorem eval {f : X → ι → Y} (hf : Lin f) (i : ι) : Lin fun x => f x i := fun t => hf (i, t)
@[fun_prop] theorem apply (i : ι) : Lin fun x : ι → Y => x i := id.eval i
theorem finsupp {f : X → ι →₀ ℕ} (hf : ∀ i, Lin fun x => f x i) : Lin f := lin_iff.2 hf
@[fun_prop] theorem finsupp_apply {f : X → ι →₀ ℕ} (hf : Lin f) (i : ι) : Lin fun x => f x i := lin_iff.1 hf i

@[fun_prop] theorem toFinsupp {f : X → ι → ℕ} (hf : Lin f) : Lin fun x => Finsupp.equivFunOnFinite.symm (f x) := finsupp hf.eval

@[fun_prop] theorem ite (P : Prop) [Decidable P] {f g : X → Y} (hf : Lin f) (hg : Lin g) : Lin fun x => if P then f x else g x := by
  split_ifs <;> assumption

@[fun_prop] theorem sum [AddCommMonoid Y] [AddIndex Y] {J : Type*} (s : Finset J) {f : J → X → Y} (hf : ∀ i, Lin (f i)) :
    Lin fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons i s hi h => simpa only [Finset.sum_cons] using (hf i).add h

@[fun_prop] theorem nsmul [AddCommMonoid Y] [AddIndex Y] {f : X → Y} (hf : Lin f) (c : ℕ) : Lin fun x => c • f x := by
  simpa using sum (Finset.range c) fun _ => hf

@[fun_prop] theorem const_mul {f : X → ℕ} (hf : Lin f) (c : ℕ) : Lin fun x => c * f x := hf.nsmul c
@[fun_prop] theorem mul_const {f : X → ℕ} (hf : Lin f) (c : ℕ) : Lin fun x => f x * c := by simpa only [mul_comm] using hf.const_mul c

@[fun_prop] theorem single {f : X → ℕ} (hf : Lin f) (i : ι) : Lin fun x => Finsupp.single i (f x) := finsupp fun j => by
  classical simpa only [Finsupp.single_apply] using ite (i = j) hf (const 0)

@[fun_prop] theorem mapDomain {f : X → ι →₀ ℕ} (hf : Lin f) (r : ι → κ) : Lin fun x => (f x).mapDomain r := by
  simpa [Finsupp.mapDomain, Finsupp.sum_fintype] using sum .univ fun i => (hf.finsupp_apply i).single (r i)

@[fun_prop] theorem sumElim {f : X → ι →₀ ℕ} {g : X → κ →₀ ℕ} (hf : Lin f) (hg : Lin g) : Lin fun x => (f x).sumElim (g x) :=
  finsupp <| Sum.rec hf.finsupp_apply hg.finsupp_apply

@[fun_prop] theorem degree {f : X → ι →₀ ℕ} (hf : Lin f) : Lin fun x => (f x).degree := by
  simpa only [Finsupp.degree_eq_sum] using sum .univ hf.finsupp_apply

end Lin
end PCurvatureTheory.Diag
