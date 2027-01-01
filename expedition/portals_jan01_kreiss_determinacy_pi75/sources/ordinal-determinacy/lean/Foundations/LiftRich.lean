import Foundations.LiftMarks

/-! The closure properties of a support are expressible over its
internal power set. They pass both ways through a challenge map. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

structure Rich (R I : Z) : Prop where
  level : Level omegaZ I
  closed : Lift.Closed R I
  subsets : ∀ x ∈ I, ∀ y ∈ R, y ⊆ x → y ∈ I

def Local (W ω I : Z) :=
  (∀ p ∈ W, IsFunc ω I p → p ∈ I) ∧
  ∀ x ∈ I, ∀ y ∈ W, (∀ z ∈ y, z ∈ x) → y ∈ I

theorem local_code :
    Expressible (fun W (v : Fin 2 → Z) => Local W (v 0) (v 1)) := by
  unfold Local
  firstOrder

theorem rich_iff (l : Level omegaZ I) :
    Rich R I ↔ Local (ambient R I) omegaZ I := by
  constructor
  · rintro ⟨_,h,s⟩
    refine ⟨?_,fun x i y g t => s _ i _ (mem_inter.mp g).2 (fun _ z => t _ z)⟩
    intro p a k
    obtain ⟨f,rfl⟩ := isFunc_iff_play.mp k
    exact h _ (mem_inter.mp a).2 (fun n => (f n).property)
  rintro ⟨h,s⟩
  refine ⟨l,?_,?_⟩
  · intro f a k
    have p : seqZ f ⊆ I := by
      intro z e
      obtain ⟨n,rfl⟩ := mem_range.mp e
      exact l.2.2 _ (l.trans _ l.1 (natZ_in_omega n)) _ (k n)
    exact h _ (small_mem a p) (play_isFunc (fun n => ⟨_,k n⟩))
  intro x i y g t
  exact s _ i _ (small_mem g (fun _ z => l.trans _ i (t z))) (fun _ z => t z)

theorem rich_maps (m : ModelsZF R) (i : I ∈ R) (a : A ∈ R) (k : K ∈ R) (b : B ∈ R)
    (t : Level omegaZ I) (u : Level omegaZ K) (h : Stretch.Maps R omegaZ I A K B) :
    Rich R I ↔ Rich R K := by
  obtain ⟨j,_,e,f,q,_⟩ := Stretch.full m i a k b t.trans u.trans h
  have x := small_trans m i t.trans
  have y := small_trans m k u.trans
  have p : I ∈ ambient R I := small_mem i (fun _ r => r)
  have v : Local (ambient R I) omegaZ I ↔ Local (ambient R K) (j omegaZ) (j I) :=
    local_code.transfer e x y ![omegaZ,I] (by intro n; fin_cases n; exact x _ p t.1; exact p)
  rwa [f _ t.1,q,← rich_iff t,← rich_iff u] at v

theorem rich_cut (m : ModelsZF M) (sc : SupercompactIn M δ) : Rich M (rankIn M δ) := by
  have d := Magidor.cut m sc
  refine ⟨level d,?_,fun _ t _ g h => Cross.subset_in t g h⟩
  intro f h p
  exact book_inside m sc d.omega_mem
    (book_iff.mpr ⟨h,play_isFunc (fun n => ⟨_,p n⟩)⟩)

theorem Rich.compose (h : Rich R I) (d : I ∈ R)
    (r : ModelsZF R) (k : Lift.Closed M R) : Lift.Closed M I := by
  intro f e p
  exact h.closed f (k f e (fun n => r.trans _ d (p n))) p

end
end UniversalDet.Foundations.Lift
