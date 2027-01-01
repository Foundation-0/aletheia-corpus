import Continuum.ParameterReplacement
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0

theorem ord_mem (m : ModelsZF M) (a : x ∈ M) (o : x.IsOrdinal) : x ∈ hereditary M T := by
  refine (member m).mpr ⟨insert x x,m.adjoin a a,mem_insert _ _,?_⟩
  intro y k
  rcases mem_insert_iff.mp k with rfl|h
  · exact ⟨fun _ i => mem_insert_of_mem _ i,complete m (parameter a (.inl o))⟩
  exact ⟨fun _ i => mem_insert_of_mem _ (o.isTransitive _ h i),
    complete m (parameter (m.trans _ a h) (.inl (o.mem h)))⟩

theorem union_def (m : ModelsZF M) (a : Def M π A) : Def M π (⋃₀ A) := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ x ∈ v (some 0), v none ∈ x) := by firstOrder
  exact Def.by_members m (m.union _ a.1) e (fun _ => A) (fun _ => a)
    (fun _ _ => mem_sUnion.symm)

variable (m : ModelsZF M) (d : Def M (Params T) T)
local notation "D₀" => hereditary M T
include m d

theorem separates : Separates D₀ := by
  intro n φ v w A a
  have j := definable m a
  have e := (Definition.relativize sub (description m d) φ).constants
    (f := v) (fun i => definable m (w i))
  have b : Class M (Params T) (A.sep fun x => Holds D₀ φ (bindVar x v)) :=
    (Pred.conj j.members e).change (fun _ _ => by rw [mem_sep])
  exact introduce m d.1 (b.capture m j.1 sep_subset)
    (fun _ h => trans m _ a (mem_sep.mp h).1)

theorem replaces : Replaces D₀ := by
  intro n φ v w A a u
  let R := fun x y => y ∈ D₀ ∧ Holds D₀ φ (bindVar y (bindVar x v))
  have l := description m d
  have h : Pred M (Params T) (fun r : Env (Option Unit) => R (r none) (r (some ()))) :=
    (Pred.inClass l (some ())).conj
      (substitute (Definition.relativize sub l φ) (v := v) (fun i => definable m (w i)))
  have t (x) (k : x ∈ A) : ∃! y, y ∈ M ∧ R x y := by
    obtain ⟨y,b,q⟩ := u x k
    exact ⟨y,⟨sub b.1,b⟩,fun z s => q z s.2⟩
  obtain ⟨B,b,e⟩ := image m (definable m a) h t
  have q (y : Z) : y ∈ B ↔ y ∈ D₀ ∧ ∃ x ∈ A, Holds D₀ φ (bindVar y (bindVar x v)) := by
    rw [e]
    exact ⟨fun ⟨_,x,i,j,p⟩ => ⟨j,x,i,p⟩,fun ⟨j,x,i,p⟩ => ⟨sub j,x,i,j,p⟩⟩
  exact ⟨B,introduce m d.1 b (fun _ i => ((q _).mp i).1),q⟩

theorem model : ModelsZF D₀ := by
  refine ⟨trans m,ord_mem m m.empty (by simp),?_,?_,?_,?_,separates m d,replaces m d⟩
  · intro x i y j
    exact introduce m d.1 (unordered_def m (definable m i) (definable m j))
      (fun _ h => (mem_pair.mp h).elim (fun e => e.symm ▸ i) (fun e => e.symm ▸ j))
  · intro a i
    apply introduce m d.1 (union_def m (definable m i))
    intro z h
    obtain ⟨x,j,k⟩ := mem_sUnion.mp h
    exact trans m _ (trans m _ i j) k
  · intro a i
    have t := (definable m i).power m
    have p : Class M (Params T) (a.powerset ∩ D₀) := by
      apply (Pred.conj t.members (description m d)).change
      intro v h
      unfold space
      rw [mem_inter,mem_inter,and_iff_left (h ())]
    exact introduce m d.1 (p.capture m t.1 (fun _ h =>
      mem_inter.mpr ⟨(mem_inter.mp h).1,sub (mem_inter.mp h).2⟩)) (fun _ h => (mem_inter.mp h).2)
  exact ord_mem m m.infinity (by rw [← omegaZ_eq]; exact isOrdinal_toZFSet Ω₀)

end
end CanonicalContinuum.Parameters
