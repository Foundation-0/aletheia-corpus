import Foundations.BandLadder

/-! Restrict a full shift to a chosen source cut and a chosen host
cut. Intersecting a representative with the appropriate product
suffices, since generation only uses partial functions. -/
namespace UniversalDet.Foundations.Band
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

theorem Deep.power (d : Deep M K) (m : ModelsZF M) (k : K ∈ M) (i : I ∈ K) :
    ambient K I = ambient M I := by
  ext z
  constructor
  · intro h
    obtain ⟨s,u⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨s,m.trans _ k u⟩
  intro h
  obtain ⟨s,u⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨s,d.rich.subsets _ i _ u (mem_powerset.mp s)⟩

theorem restrict_gen (q : ModelsZF Q) (d : D.IsTransitive)
    (a : A ∈ Q) (u : Deep Q A) (i : I ∈ A)
    (e : Elementary (fun _ => False) Q D j)
    (g : Copy.Generates Q D (j I) j) : Copy.Generates A (j A) (j I) j := by
  intro x h
  obtain ⟨F,f,v,b,p,r⟩ := g _ (d _ (e.maps a) h)
  let G := F ∩ prod I A
  have l := q.trans _ a i
  have w : G ∈ Q := q.intersection f (q.product l a)
  have t : UniqueValues G := fun {_ _ _} h k => v (mem_inter.mp h).1 (mem_inter.mp k).1
  have s := u.functions _ i _ w t (fun _ z => mem_prod.mp (mem_inter.mp z).2)
  have c : Expressible (fun _ (v : Fin 4 → Z) =>
    ∀ b ∈ v 0, ∀ x ∈ v 1, pair b x ∈ v 2 → pair b x ∈ v 3) := by firstOrder
  exact ⟨_,s,t,_,p,((c.transfer e q.trans d ![I,A,F,G]
    (by intro i; fin_cases i; exact l; exact a; exact f; exact w)).mp
      (fun _ o _ y t => mem_inter.mpr ⟨t,pair_mem_prod.mpr ⟨o,y⟩⟩)) _ p _ h r⟩

theorem trim (h : Copy.Shift Q R D I J j) (a : A ∈ Q) (u : Deep Q A)
    (b : B ∈ R) (v : Deep R B) (i : I ∈ A) (l : J ∈ B) :
    Copy.Shift A B (j A) I J j := by
  have y := h.host.1
  have ir := v.model.1.trans _ l h.mid
  have x := u.power h.source.1 a i
  have p := v.power y b ir
  have t := v.power y b l
  have g : ambient Q I ∈ B := by rw [h.same,← p]; exact v.model.1.power _ ir
  have e : ambient R J ∈ B := by rw [← t]; exact v.model.1.power _ l
  refine ⟨u.model,v.model,Copy.up_inner h.elem h.source.1.trans h.target.1.trans a u.model,
    i,h.mid,l,h.dom,?_,x.trans (h.same.trans p.symm),
    restriction h.elem h.source.1.trans h.target.1.trans a,?_,?_,h.fixed,h.support,?_⟩
  · have s : B ⊆ R := fun _ z => y.trans _ b z
    exact ⟨h.cod.level,fun _ w => h.cod.closed _ (s w),
      fun _ k _ w => h.cod.subsets _ k _ (s w)⟩
  · rw [x,t]
    exact h.act
  · rw [x]
    apply v.rich.subsets _ (v.model.1.product g e) _ h.graph
    exact (Copy.encode h.act).1.1
  rw [← h.support]
  exact restrict_gen h.source.1 h.target.1.trans a u i h.elem (h.support.symm ▸ h.gen)

end
end UniversalDet.Foundations.Band
