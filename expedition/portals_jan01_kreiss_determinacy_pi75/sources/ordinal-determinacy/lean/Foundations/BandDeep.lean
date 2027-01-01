import Foundations.CopyRecorded

/-! Initial segments used as measures of descent must include the
small partial functions into themselves. This property is visible
over their internal power sets. -/
namespace UniversalDet.Foundations.Band
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

def Functions (M K : Z) := ∀ X ∈ K, ∀ F ∈ M, UniqueValues F →
  (∀ z ∈ F, ∃ x ∈ X, ∃ y ∈ K, z = pair x y) → F ∈ K

structure Deep (M K : Z) : Prop where
  model : ModelsZFC K
  rich : Lift.Rich M K
  functions : Functions M K

theorem functions_code (i : ι) : Expressible (fun W v => Functions W (v i)) := by
  unfold Functions
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (Copy.unique_code _)
  firstOrder

theorem functions_iff (k : Level omegaZ K) :
    Functions M K ↔ Functions (ambient M K) K := by
  constructor
  · intro h X i F f
    exact h _ i _ (mem_inter.mp f).2
  intro h X i F f u p
  apply h _ i _ (small_mem f ?_) u p
  intro z q
  obtain ⟨_,a,_,b,rfl⟩ := p _ q
  exact k.2.2 _ (k.trans _ i a) _ b

theorem deep_cut (m : ModelsZFC M) (sc : SupercompactIn M δ) : Deep M (rankIn M δ) := by
  refine ⟨Magidor.zfc m sc,Lift.rich_cut m.1 sc,?_⟩
  intro X i F f u p
  have b := values_mem m.1 (Preserve.low i) (m.1.rank_mem sc.2.1.1) f
  have y := Magidor.bounded_image m.1 sc i f u b (fun _ h => mem_sep.mp h)
  apply Cross.subset_in ((Magidor.cut m.1 sc).product i y) f
  intro z q
  obtain ⟨_,a,_,b,rfl⟩ := p _ q
  exact pair_mem_prod.mpr ⟨a,mem_sep.mpr ⟨b,_,a,q⟩⟩

namespace Deep
variable (d : Deep M K)
include d

theorem down (m : ModelsZF M) (i : I ∈ M) (k : K ∈ M)
    (l : Level omegaZ I) (a : A ∈ M) (b : B ∈ M)
    (h : Stretch.Maps M omegaZ I A K B) : Deep M I := by
  have t := d.rich.level
  obtain ⟨j,_,e,_,r,_⟩ := Stretch.full m i a k b l.trans t.trans h
  have x := Lift.small_trans m i l.trans
  have y := Lift.small_trans m k t.trans
  have z : I ∈ ambient M I := small_mem i (fun _ h => h)
  have v := restriction e x y z
  rw [r] at v
  have p : Functions (ambient M I) I ↔ Functions (ambient M K) (j I) :=
    (functions_code (0 : Fin 1)).transfer e x y (fun _ => I) (fun _ => z)
  rw [r] at p
  exact ⟨Copy.down v l.trans d.model,(Lift.rich_maps m i a k b l t h).mpr d.rich,
    (functions_iff l).mpr (p.mpr ((functions_iff t).mp d.functions))⟩

theorem restrict (s : Q ⊆ M) : Deep Q K :=
  ⟨d.model,⟨d.rich.level,fun _ h => d.rich.closed _ (s h),
    fun _ i _ h => d.rich.subsets _ i _ (s h)⟩,fun _ i _ h => d.functions _ i _ (s h)⟩

theorem up (m : ModelsZF M) (q : Q.IsTransitive)
    (e : Elementary (fun _ => False) M Q j) (k : K ∈ M) : Deep Q (j K) :=
  ⟨Copy.up_inner e m.trans q k d.model,(Copy.rich e m q k).mp d.rich,
    ((functions_code (0 : Fin 1)).transfer e m.trans q
      (fun _ => K) (fun _ => k)).mp d.functions⟩

end Deep
end
end UniversalDet.Foundations.Band
