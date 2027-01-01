import Continuum.CommonCover
namespace CanonicalContinuum.Width
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {Φ : Query}

structure Full (M V : Z) : Prop where
  base : ModelsZF M
  outer : ModelsZF V
  sub : M ⊆ V
  closed : ∀ ⦃X Y⦄, X ∈ M → Y ∈ V → Y ⊆ X → Y ∈ M

theorem full_rank (v : ModelsZF V) (m : ModelsZF (rankIn V θ)) : Full (rankIn V θ) V :=
  ⟨m,v,Preserve.low,fun _ _ i h s => rankIn_iff.mpr
    ⟨h,(rank_mono s).trans_lt (rankIn_iff.mp i).2⟩⟩

namespace Full
variable (u : Full M V)
include u

theorem power (k : K ∈ M) : space M K = space V K := by
  ext x
  rw [in_space,in_space]
  exact ⟨fun p => ⟨p.1,u.sub p.2⟩,fun p => ⟨p.1,u.closed k p.2 p.1⟩⟩

theorem graph (i' : I ∈ M) (b' : B ∈ M) (h : F ∈ V) (w : IsFunc I B F) :
    F ∈ M := u.closed (u.base.product i' b') h w.1

theorem small (k : Λ ∈ M) (a' : A ∈ M) (j : Short V κ A) : Short M κ A := by
  obtain ⟨α,t,f,h,r⟩ := j
  exact ⟨α,t,f,u.graph (low u.base k t) a' h r.1,r⟩

theorem list_eq (k : K ∈ M) (i' : I ∈ M) : listed M K I = listed V K I := by
  ext x
  rw [listed,listed,mem_sep,mem_sep,← u.power k]
  apply and_congr_right
  intro j
  exact ⟨fun ⟨f,h,r⟩ => ⟨f,u.sub h,r⟩,fun ⟨f,h,r⟩ =>
    ⟨f,u.graph i' (in_space.mp j).2 h r.1,r⟩⟩

theorem cofinal_eq (k : K ∈ M) (i' : I ∈ M) :
    CofinalFamily M K I C ↔ CofinalFamily V K I C := by
  rw [CofinalFamily,CofinalFamily,← u.list_eq k i']
  exact ⟨fun r => ⟨u.sub r.1,r.2⟩,
    fun r => ⟨u.closed (listed_mem u.base k i') r.1 r.2.1,r.2⟩⟩

theorem stable_eq (k : K ∈ M) (i' : Λ ∈ M) :
    Stable M K Λ C ↔ Stable V K Λ C := by
  rw [Stable,Stable,u.cofinal_eq k i',u.list_eq k i']
  apply and_congr_right
  intro c
  constructor
  · intro t X x' r
    exact t X x' (fun _ h s => r _ (u.sub h) (small_iff.mpr (small_up u.sub (small_iff.mp s))))
  intro t X x' r
  apply t X x'
  intro A a' s
  have h := u.closed k (u.outer.intersection a' (u.sub k)) (fun _ j => (mem_inter.mp j).2)
  obtain ⟨Y,j,w⟩ := r _ h (small_iff.mpr
    (u.small i' h (narrow u.outer a' (u.sub k) (small_iff.mp s))))
  have p := (in_space.mp (mem_sep.mp x').1).1
  have q := (in_space.mp (mem_sep.mp (c.2.1 j)).1).1
  exact ⟨Y,j,fun _ a => ⟨fun x => (w _ (mem_inter.mpr ⟨a,p x⟩)).mp x,
    fun y => (w _ (mem_inter.mpr ⟨a,q y⟩)).mpr y⟩⟩

theorem test_eq (k : K ∈ M) (i' : Λ ∈ M) (d : D ∈ M) :
    Test M K Λ D U R ↔ Test V K Λ D U R := by
  constructor
  · rintro ⟨C,h,t',p⟩
    refine ⟨C,u.sub h,(u.stable_eq k i').mp t',?_⟩
    intro I i J j F f' G g' w z
    exact p _ i _ j F (u.graph (u.base.trans _ h i) d f' w.1) G
      (u.graph (u.base.trans _ h j) d g' z.1) w z
  rintro ⟨C,_,t',p⟩
  have y := (u.stable_eq k i').mpr t'
  exact ⟨C,y.1.1,y,fun _ i _ j _ f' _ g' => p _ i _ j _ (u.sub f') _ (u.sub g')⟩

end Full
end
end CanonicalContinuum.Width
