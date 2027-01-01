import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace TriangularHierarchyFormal

abbrev F := ZMod 2

variable {V : Type*} [AddCommGroup V]

def affine {W : Type*} [AddCommGroup W] (f : V → W) : Prop :=
  ∀ x y, f (x+y)=f x+f y-f 0

def diff (a : V) (f : V → F) : V → F := fun x => f (x+a)+f x

theorem bit_self_add (x : F) : x+x=0 := by fin_cases x <;> decide

theorem bit_sub_eq_add (x y : F) : x-y=x+y := by
  have h := bit_self_add y
  linear_combination -h

theorem diff_affine (a : V) (f : V → F) (hf : affine f) :
    diff a f = fun _ => f a-f 0 := by
  funext x
  unfold diff
  rw [hf]
  have h := bit_self_add (f x)
  linear_combination h

theorem affine_comp {W Y : Type*} [AddCommGroup W] [AddCommGroup Y]
    (f : W → Y) (g : V → W) (hf : affine f) (hg : affine g) :
    affine (f ∘ g) := by
  intro x y
  change f (g (x+y))=f (g x)+f (g y)-f (g 0)
  rw [hg]
  have h := hf (g x+g y-g 0) (g 0)
  rw [sub_add_cancel] at h
  calc
    f (g x+g y-g 0) = f (g x+g y)-f (g 0)+f 0 := by rw [h]; abel
    _ = _ := by rw [hf]; abel

theorem affine_shift (a : V) : affine (fun x : V => x+a) := by
  intro x y
  simp
  abel

inductive Degree : ℕ → (V → F) → Prop
  | constant (d : ℕ) (c : F) : Degree d (fun _ => c)
  | add {d : ℕ} {f g : V → F} : Degree d f → Degree d g → Degree d (fun x => f x+g x)
  | mulAffine {d : ℕ} {f g : V → F} : affine f → Degree d g →
      Degree (d+1) (fun x => f x*g x)

theorem degree_succ {d : ℕ} {f : V → F} (h : Degree d f) : Degree (d+1) f := by
  induction h with
  | constant d c => exact Degree.constant _ _
  | add hf hg ihf ihg => exact Degree.add ihf ihg
  | mulAffine haf hg ih => exact Degree.mulAffine haf ih

theorem degree_mono {d e : ℕ} {f : V → F} (h : Degree d f) (hle : d≤e) :
    Degree e f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simpa using h
  | succ k ih => exact degree_succ (ih (by omega))

theorem affine_degree_one (f : V → F) (h : affine f) : Degree 1 f := by
  have hf := Degree.mulAffine (d:=0) h (Degree.constant 0 1)
  simpa using hf

theorem degree_comp {W : Type*} [AddCommGroup W] (g : V → W) (hg : affine g)
    {d : ℕ} {f : W → F} (hf : Degree d f) : Degree d (f ∘ g) := by
  induction hf with
  | constant d c => exact Degree.constant _ _
  | add hf hf' ih ih' => exact Degree.add ih ih'
  | mulAffine hA hD ih => exact Degree.mulAffine (affine_comp _ _ hA hg) ih

theorem degree_zero_constant {f : V → F} (h : Degree 0 f) : ∃ c : F, f=fun _=>c := by
  generalize hd : (0:ℕ)=d at h
  induction h with
  | constant d c => exact ⟨c,rfl⟩
  | add hf hg ihf ihg =>
    obtain ⟨c,hc⟩ := ihf hd
    obtain ⟨b,hb⟩ := ihg hd
    exact ⟨c+b,by rw [hc,hb]⟩
  | mulAffine hA hD ih => omega

theorem degree_zero_diff {f : V → F} (h : Degree 0 f) (a : V) :
    diff a f = fun _=>0 := by
  obtain ⟨c,rfl⟩ := degree_zero_constant h
  funext x
  exact bit_self_add c

theorem diff_add_eq (a : V) (f g : V → F) :
    diff a (fun x => f x+g x) = fun x => diff a f x+diff a g x := by
  funext x
  unfold diff
  ring

theorem diff_mul_eq (a : V) (f g : V → F) :
    diff a (fun x => f x*g x) =
      fun x => diff a f x*g (x+a)+f x*diff a g x := by
  funext x
  unfold diff
  have h := bit_self_add (f x*g (x+a))
  linear_combination -h

theorem affine_const (c : F) : affine (fun _ : V => c) := by
  intro x y
  simp


theorem degree_scale {d : ℕ} {f : V → F} (hf : Degree d f) (c : F) :
    Degree d (fun x => c*f x) := by
  induction hf with
  | constant d v => exact Degree.constant _ _
  | @add d f g hf hg ihf ihg =>
    simpa only [mul_add] using Degree.add ihf ihg
  | @mulAffine d f g ha hg ih =>
    have hh := Degree.mulAffine ha ih
    simpa only [←mul_assoc,mul_left_comm c] using hh

theorem degree_diff {d : ℕ} {f : V → F} (hf : Degree d f) (a : V) :
    Degree (d-1) (diff a f) := by
  induction hf with
  | constant d c =>
    have he : diff a (fun _=>c) = fun _=>0 := by funext x; exact bit_self_add c
    rw [he]
    exact Degree.constant _ _
  | add hf hg ihf ihg =>
    rw [diff_add_eq]
    exact Degree.add ihf ihg
  | @mulAffine d f g hA hD ih =>
    rw [diff_mul_eq,diff_affine a f hA]
    have hshift : Degree d (fun x => g (x+a)) := degree_comp _ (affine_shift a) hD
    have hleft : Degree d (fun x => (f a-f 0)*g (x+a)) := degree_scale hshift _
    cases d with
    | zero =>
      rw [degree_zero_diff hD a]
      simp only [mul_zero,add_zero]
      exact hleft
    | succ d =>
      have hr := Degree.mulAffine hA ih
      exact Degree.add hleft hr


section TruthTable
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Cube (I : Type*) := I → F

def eqBit (y : Cube I) (i : I) (x : Cube I) : F := 1+x i+y i

omit [Fintype I] [DecidableEq I] in
theorem eqBit_affine (y : Cube I) (i : I) : affine (eqBit y i) := by
  intro x z
  unfold eqBit
  simp only [Pi.add_apply,Pi.zero_apply]
  ring

omit [Fintype I] in
theorem degree_product (S : Finset I) (a : I → Cube I → F)
    (h : ∀ i ∈ S, affine (a i)) :
    Degree S.card (fun x => ∏ i ∈ S, a i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Degree.constant (V:=Cube I) 0 1)
  | @insert i S hi ih =>
    have hD := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hA := h i (Finset.mem_insert_self _ _)
    simpa [Finset.card_insert_of_notMem hi,Finset.prod_insert hi] using Degree.mulAffine hA hD

def deltaCube (y x : Cube I) : F := ∏ i, eqBit y i x

omit [Fintype I] [DecidableEq I] in
theorem eqBit_same (y : Cube I) (i : I) : eqBit y i y=1 := by
  unfold eqBit
  rw [add_assoc,bit_self_add,add_zero]

omit [Fintype I] [DecidableEq I] in
theorem eqBit_zero_of_ne (y x : Cube I) (i : I) (h : x i≠y i) :
    eqBit y i x=0 := by
  have hh : ∀ a b : F, a≠b → 1+a+b=0 := by decide
  exact hh _ _ h

omit [DecidableEq I] in
theorem deltaCube_exact (y x : Cube I) :
    deltaCube y x=if x=y then 1 else 0 := by
  classical
  by_cases h : x=y
  · subst x
    simp [deltaCube,eqBit_same]
  · have hne : ∃ i, x i≠y i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i,hi⟩ := hne
    have hz : ∏ j : I, eqBit y j x=0 := Finset.prod_eq_zero (Finset.mem_univ i) (eqBit_zero_of_ne y x i hi)
    rw [if_neg h,deltaCube]
    exact hz

theorem degree_sum {J : Type*} (S : Finset J) (d : ℕ) (f : J → V → F)
    (h : ∀ j ∈ S, Degree d (f j)) :
    Degree d (fun x => ∑ j ∈ S,f j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Degree.constant (V:=V) d 0)
  | @insert i S hi ih =>
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using Degree.add h1 h2

theorem every_boolean_degree (f : Cube I → F) : Degree (Fintype.card I) f := by
  classical
  have h : Degree (Fintype.card I) (fun x => ∑ y : Cube I,f y*deltaCube y x) := by
    apply degree_sum
    intro y hy
    apply degree_scale
    exact degree_product Finset.univ (eqBit y) (fun i _ => eqBit_affine y i)
  have he : (fun x => ∑ y : Cube I,f y*deltaCube y x)=f := by
    funext x
    simp only [deltaCube_exact]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y hy hne
      simp [Ne.symm hne]
    · simp
  rwa [he] at h

end TruthTable


theorem affine_add {W : Type*} [AddCommGroup W] (f g : V → W)
    (hf : affine f) (hg : affine g) : affine (fun x => f x+g x) := by
  intro x y
  dsimp
  rw [hf,hg]
  abel

theorem affine_scale (c : F) (f : V → F) (hf : affine f) :
    affine (fun x => c*f x) := by
  intro x y
  dsimp
  rw [hf]
  ring

theorem degree_le_one_affine {d : ℕ} {f : V → F} (h : Degree d f) (hd : d≤1) :
    affine f := by
  induction h with
  | constant d c => exact affine_const c
  | add hf hg ihf ihg => exact affine_add _ _ (ihf hd) (ihg hd)
  | @mulAffine d f g ha hg ih =>
    have he : d=0 := by omega
    subst d
    obtain ⟨c,rfl⟩ := degree_zero_constant hg
    simpa only [mul_comm] using affine_scale c f ha

theorem affine_sub {W : Type*} [AddCommGroup W] (f : V → W) (hf : affine f)
    (x y : V) : f (x-y)=f x-f y+f 0 := by
  have hh := hf (x-y) y
  rw [sub_add_cancel] at hh
  rw [hh]
  abel

theorem affine_inverse (g : Equiv.Perm V) (hg : affine g) : affine g.symm := by
  intro x y
  apply g.injective
  rw [g.apply_symm_apply,affine_sub _ hg, hg]
  simp

section Commutators

variable (h2 : ∀ x : V, x+x=0)

def permComm (g : Equiv.Perm V) (a x : V) := g (g.symm (x+a)+a)

include h2 in
theorem comm_at (g : Equiv.Perm V) (a y : V) :
    permComm g a (g y+a)=g (y+a) := by
  unfold permComm
  rw [add_assoc,h2,add_zero,g.symm_apply_apply]

include h2 in
theorem translation_centralizer (g : Equiv.Perm V)
    (h : ∀ a x, permComm g a x=x) :
    ∀ x, g x=x+g 0 := by
  intro x
  have hh := h x (g 0+x)
  rw [comm_at h2,zero_add] at hh
  simpa [add_comm] using hh

include h2 in
theorem affine_normalizer (g : Equiv.Perm V)
    (h : ∀ a, ∃ b, ∀ x, permComm g a x=x+b) : affine g := by
  intro x a
  obtain ⟨b,hb⟩ := h a
  have h1 := hb (g x+a)
  have h0 := hb (g 0+a)
  rw [comm_at h2] at h1 h0
  rw [zero_add] at h0
  rw [h1,h0]
  abel

theorem affine_comm_translation (g : Equiv.Perm V) (hg : affine g) (a x : V) :
    permComm g a x=x+(a+g a-g 0) := by
  unfold permComm
  rw [hg,g.apply_symm_apply]
  abel

def signedApply (g : Equiv.Perm V) (f : V → F) (x : V×F) : V×F :=
  (g x.1,x.2+f x.1)

def signedInverse (g : Equiv.Perm V) (f : V → F) (x : V×F) : V×F :=
  (g.symm x.1,x.2+f (g.symm x.1))

def pauli (a : V) (ell : V→F) (x : V×F) : V×F := (x.1+a,x.2+ell x.1)
def pauliInverse (a : V) (ell : V→F) (x : V×F) : V×F := (x.1+a,x.2+ell (x.1+a))

def phaseComm (g : Equiv.Perm V) (f : V→F) (a : V) (ell : V→F) (x : V) : F :=
  let y:=g.symm (x+a)
  diff a f y+ell (g y+y)

theorem signed_comm_formula (g : Equiv.Perm V) (f : V→F) (a : V) (ell : V→F)
    (hell : ∀ x y, ell (x+y)=ell x+ell y) (x : V×F) :
    signedApply g f (pauli a ell (signedInverse g f (pauliInverse a ell x))) =
      (permComm g a x.1,x.2+phaseComm g f a ell x.1) := by
  unfold signedApply pauli signedInverse pauliInverse permComm phaseComm diff
  dsimp
  simp only [hell,g.apply_symm_apply]
  congr 1
  ring

theorem phase_degree_affine (g : Equiv.Perm V) (hg : affine g)
    (f : V→F) (d : ℕ) (hf : Degree d f) (a : V) (ell : V→F) (hell : affine ell) :
    Degree (max (d-1) 1) (phaseComm g f a ell) := by
  let Y := fun x : V => g.symm (x+a)
  have hy : affine Y := affine_comp _ _ (affine_inverse g hg) (affine_shift a)
  have hdiff := degree_comp Y hy (degree_diff hf a)
  have h1 : Degree (max (d-1) 1) (fun x => diff a f (Y x)) :=
    degree_mono hdiff (le_max_left _ _)
  have hgY : affine (fun x => g (Y x)) := affine_comp _ _ hg hy
  have hA : affine (fun x => ell (g (Y x)+Y x)) :=
    affine_comp _ _ hell (affine_add _ _ hgY hy)
  have hD := affine_degree_one _ hA
  have h2' := degree_mono hD (le_max_right (d-1) 1)
  exact Degree.add h1 h2'

end Commutators


section Prefix
variable {W : Type*} [AddCommGroup W]

theorem inverse_projection (p : V →+ W) (g : Equiv.Perm V) (gp : Equiv.Perm W)
    (hp : ∀ x, p (g x)=gp (p x)) (x : V) :
    p (g.symm x)=gp.symm (p x) := by
  apply gp.injective
  rw [←hp,g.apply_symm_apply,gp.apply_symm_apply]

theorem comm_projection (p : V →+ W) (g : Equiv.Perm V) (gp : Equiv.Perm W)
    (hp : ∀ x, p (g x)=gp (p x)) (a x : V) :
    p (permComm g a x)=permComm gp (p a) (p x) := by
  unfold permComm
  rw [hp]
  apply congrArg gp
  rw [map_add p,inverse_projection p g gp hp,map_add p]

theorem comm_coordinate (p : V →+ W) (c : V →+ F)
    (g : Equiv.Perm V) (gp : Equiv.Perm W) (f : W→F)
    (hp : ∀ x, p (g x)=gp (p x))
    (hc : ∀ x, c (g x)=c x+f (p x)) (a x : V) :
    c (permComm g a x)=c x+diff (p a) f (gp.symm (p x+p a)) := by
  let y := g.symm (x+a)
  have hy : g y=x+a := g.apply_symm_apply _
  have hpY : p y=gp.symm (p x+p a) := by
    dsimp [y]
    rw [inverse_projection p g gp hp,map_add]
  change c (g (y+a))=c x+diff (p a) f _
  have hcy : c y+f (p y)=c x+c a := by rw [←hc,hy,map_add]
  rw [hc,map_add,map_add,diff,←hpY]
  have hbit := bit_self_add (c a)
  have hfbit := bit_self_add (f (p y))
  linear_combination hcy + hbit - hfbit

theorem affine_prefix_degree_drop (gp : Equiv.Perm W) (hgp : affine gp)
    (f : W→F) (a : W) (d : ℕ) (hf : Degree d f) :
    Degree (d-1) (fun x => diff a f (gp.symm (x+a))) :=
  degree_comp _ (affine_comp _ _ (affine_inverse gp hgp) (affine_shift a)) (degree_diff hf a)

theorem pure_phase_prefix (p : V →+ W) (g : Equiv.Perm V) (gp : Equiv.Perm W)
    (hp : ∀ x, p (g x)=gp (p x)) (f : W→F) (displ : W→V)
    (hd : ∀ x, g x+x=displ (p x)) (a : V) (ell : V→F) (x : V) :
    phaseComm g (f ∘ p) a ell x =
      diff (p a) f (gp.symm (p x+p a))+ell (displ (gp.symm (p x+p a))) := by
  unfold phaseComm diff
  dsimp
  rw [map_add,hd,inverse_projection p g gp hp,map_add]

end Prefix

#print axioms inverse_projection
#print axioms comm_projection
#print axioms comm_coordinate
#print axioms affine_prefix_degree_drop
#print axioms pure_phase_prefix
#print axioms degree_le_one_affine
#print axioms affine_inverse
#print axioms comm_at
#print axioms translation_centralizer
#print axioms affine_normalizer
#print axioms affine_comm_translation
#print axioms signed_comm_formula
#print axioms phase_degree_affine
#print axioms every_boolean_degree
#print axioms degree_product
#print axioms degree_sum
#print axioms deltaCube_exact
#print axioms degree_scale
#print axioms bit_self_add
#print axioms bit_sub_eq_add
#print axioms diff_affine
#print axioms affine_comp
#print axioms affine_shift
#print axioms degree_succ
#print axioms degree_mono
#print axioms affine_degree_one
#print axioms degree_comp
#print axioms degree_zero_constant
#print axioms degree_zero_diff
#print axioms diff_add_eq
#print axioms diff_mul_eq
#print axioms degree_diff
end TriangularHierarchyFormal
