import V3Invariant.DegreeOrder
namespace V3Invariant.Degrees
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Definition CanonicalContinuum.Rebuild
open UniversalDet.Boundary
noncomputable section
variable {M V W I R F J L B X Y Q A K C D U p q z x y i j k b r t G H T : Z}
variable {κ β α : UniversalDet.Ord}
local notation "Λ" => κ.toZFSet
local notation "P₀" => poset M I R κ.toZFSet I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G
variable {E : Z} {π : Z → Prop}

theorem presentation (d : Setting M I R κ) (g : Generic M P₀ S₀ G) :
    ∃ Q ∈ V₀, ∃ E ∈ V₀, E ⊆ prod Q Q ∧ Presents (ClassOf M V₀ Λ) (Ordered M V₀) Q E := by
  obtain ⟨L,l,_,Q,q,h,f,y,_,a,s⟩ := quotient d g
  have m := (base_ground d.toArena g).zfc.1
  let T := (prod Q Q).sep fun z=>∃ x ∈ Q, ∃ y ∈ Q, z = pair x y ∧ ∃ F ∈ L, ∃ H ∈ L,
    pair F x ∈ graphOn L f ∧ pair H y ∈ graphOn L f ∧ ∀ x ∈ H, x ∈ F
  have t : T ∈ V₀ := Boundary.Rel.sep m (m.product q q) (by model)
  refine ⟨Q,q,_,t,sep_subset,h,?_⟩
  intro x i z j
  obtain ⟨F,⟨v,rfl⟩,_⟩ := a x i
  obtain ⟨H,⟨w,rfl⟩,_⟩ := a z j
  rw [s _ v _ w]
  unfold relates T
  rw [mem_sep,and_iff_right (pair_mem_prod.mpr ⟨i,j⟩)]
  constructor
  · rintro ⟨x,_,z,_,l,U,u,W,c,e,r,k⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    obtain ⟨p,_,a⟩ := mem_graphOn.mp e
    obtain ⟨q,_,b⟩ := mem_graphOn.mp r
    obtain ⟨rfl,y⟩ := pair_inj.mp a
    obtain ⟨rfl,t⟩ := pair_inj.mp b
    exact (s _ v _ w).mp (by rw [y,t]; exact (s _ u _ c).mpr (fun _ v=>k _ v))
  exact fun r=>⟨_,i,_,j,rfl,_,v,_,w,mem_graphOn.mpr ⟨_,v,rfl⟩,mem_graphOn.mpr ⟨_,w,rfl⟩,fun _ j=>r j⟩

def converse (Q E : Z) := filterPairs (prod Q Q) (fun x y=>pair y x ∈ E)

theorem converse_def (m : ModelsZF V) (q : Def V π Q) (e : Def V π E) :
    Def V π (converse Q E) := by
  have h : Expressible (fun _ (v : Env (Option (Fin 2)))=>
    ∃ x ∈ v (some 0), ∃ y ∈ v (some 0), v none = pair x y ∧ pair y x ∈ v (some 1)) := by
    firstOrder
  have r : converse Q E ⊆ prod Q Q := by unfold converse filterPairs; exact sep_subset
  apply Def.subsets m (q.product q m) r h ![Q,E] (by intro i; fin_cases i; exact q; exact e)
  intro z _
  apply Definition.pairs r
  intro x i y j
  rw [converse,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨i,j⟩)]
  rfl

/-- No ground or original I as a defining parameter. The quotient and its
actual forward order suffice. -/
theorem intrinsic (d : Setting M I R κ) (g : Generic M P₀ S₀ G)
    (q : Def V₀ π Q) (e : Def V₀ π E) (a : Presents (ClassOf M V₀ Λ) (Ordered M V₀) Q E) :
    ∃ X Y, Def V₀ π X ∧ Def V₀ π Y ∧
      (∀ p, p ∈ X ↔ Point V₀ (ClassOf M V₀ Λ) (fun U W=>Ordered M V₀ W U) p) ∧
      ∃ f, graphOn I f ∈ V₀ ∧ (∀ i ∈ I, f i ∈ X) ∧
        (∀ p ∈ X, ∃! i, i ∈ I ∧ p = f i) ∧
        ∀ i ∈ I, ∀ j ∈ I, pair i j ∈ R ↔ pair (f i) (f j) ∈ Y := by
  have v := base_ground d.toArena g
  have m := v.zfc.1
  have b : Presents (Degree M V₀ Λ) (RevOrder M V₀) Q (converse Q E) := by
    refine ⟨fun _=>(a.points _).trans (class_iff v),?_⟩
    intro x i y j
    unfold relates converse
    rw [pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨i,j⟩)]
    exact (a.order _ j _ i).trans (order_iff v)
  obtain ⟨C,c,k⟩ := b.compacts m q (converse_def m q e)
  obtain ⟨X,_,h,_,u⟩ := Data.reconstruct d g
  obtain ⟨l,r⟩ := Definition.point_graph m c (converse_def m q e) k h
  have z : ClassOf M V₀ Λ = Degree M V₀ Λ := funext fun _=>propext (class_iff v)
  have w : (fun U W=>Ordered M V₀ W U) = RevOrder M V₀ :=
    funext fun _=>funext fun _=>propext (order_iff v)
  rw [z,w]
  exact ⟨_,_,l,r,h,u⟩

end
end V3Invariant.Degrees
