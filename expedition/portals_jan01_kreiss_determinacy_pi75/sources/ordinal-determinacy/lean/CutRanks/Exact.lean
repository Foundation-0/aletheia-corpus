import CutRanks.Uniform
import Exclusion.Exact

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

open Exclusion
/-- The coding argument of Exclusion.pack with second coordinate in B.
No map from B into K is assumed. -/
theorem wider_pack (m : ModelsZF D) (o : K.IsOrdinal)
    (u : IsMeasure D K U)
    (hr : r ∈ D) (t : ∀ i ∈ K, Injects (measures D i) B (ev r i))
    (k : Ketonen D K U V) :
    ∃ G ∈ powers D (prod K B), unpack D K r V G = U := by
  obtain ⟨F,old,f,law⟩ := k
  let S := K.sep fun i => i ∈ ev F i
  have a := dom u
  have hs : S ∈ D := Rel.sep m a (by model)
  let code (i : Z) := ev (ev r i) (shrinkTo D i (ev F i))
  have b : Fn D code := by unfold code shrinkTo push; zf
  let G := graphOn S code
  have all (i : Z) (d : i ∈ K) := measures_iff.mp (value f d)
  have good : IsFunc S B G := by
    apply graph_fn
    intro i e
    obtain ⟨d,q⟩ := mem_sep.mp e
    exact (t _ d).1 _ (restrict_mem m (all i d) q)
  have ig : G ∈ powers D (prod K B) := by
    refine mem_powers.mpr ⟨graph_mem m hs b,?_⟩
    intro z y
    obtain ⟨i,d,j,e,rfl⟩ := mem_prod.mp (good.1 y)
    exact pair_mem_prod.mpr ⟨(mem_sep.mp d).1,e⟩
  refine ⟨G,ig,?_⟩
  ext A
  rw [Exclusion.unpack,mem_sep]
  by_cases l : A ∈ powers D K
  · rw [and_iff_right l,law _ l]
    apply iff_of_eq
    apply congrArg (fun X => X ∈ V)
    ext i
    rw [mem_sep]
    by_cases c : i ∈ K
    · rw [and_iff_right c,test_iff f (entry f c)]
      constructor
      · rintro ⟨H,d,q,j⟩
        obtain ⟨e,r⟩ := pair_graphOn.mp q
        have z := (mem_sep.mp e).2
        have eq := (t _ c).2 H d _ (restrict_mem m (all i c) z) r
        rw [eq] at j
        exact (restrict_test m (all i c) z l).mp j
      intro e
      have y := all i c
      have z := y.upward _ e _ (mem_powers.mpr ⟨m.trans _ a c,o.subset_of_mem c⟩)
        (fun _ j => (mem_inter.mp j).2)
      exact ⟨_,restrict_mem m y z,pair_graphOn.mpr ⟨mem_sep.mpr ⟨c,z⟩,rfl⟩,
        (restrict_test m y z l).mpr e⟩
    exact iff_of_false (fun h => c h.1) (fun h => c (mem_sep.mp h).1)
  exact iff_of_false (fun q => l q.1) (fun q => l (u.onAlgebra q))

theorem wider_upper (m : ModelsZF D) (ad : AD D) (t : Theta D T) (k : K ∈ T)
    (c : Initial D K) (b' : B ∈ T) (s : LowerCharts D K B) (hr : r ∈ D)
    (i : TA.Index (measures D K) I r) (onto : ∀ j ∈ I, ∃ N ∈ measures D K, ev r N = j)
    (less : ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
      (Ketonen D K P Q ↔ ev r P ∈ ev r Q)) : I ⊆ T := by
  apply (t.2.1.notMem_iff_subset i.ord).mp
  intro bad
  obtain ⟨V,hv,et⟩ := onto _ bad
  have v := measures_iff.mp hv
  have h := dom v
  obtain ⟨R,a,q⟩ := table m h (m.trans _ t.1 b') (t.2.1.mem b') s
  obtain ⟨P,b,_,p⟩ := box m t ad k b' c.1
  have emb : Emb D T T :=
    emb_of_fn m t.1 (q := fun x => x) (by model) (fun _ x => x) fun _ _ _ _ j => j
  obtain ⟨J,d,z⟩ := emb
  have read := unpack_fn m h a v.internal
  have fn : Fn D (fun x => ev r (unpack D K R V (ev P x))) := by
    generalize unpack D K R V = g at read ⊢
    model
  apply Coding.no_cover m t d z fn
  intro x y
  obtain ⟨U,hu,e⟩ := onto _ (i.ord.mem_trans (z.1 x y) bad)
  have u := measures_iff.mp hu
  have l := (less U V u v).mpr (by rw [et,e]; exact z.1 x y)
  obtain ⟨G,w,l⟩ := wider_pack m (t.2.1.mem k) u a q l
  obtain ⟨g,b,f⟩ := p G w
  exact ⟨_,b,by rwa [f,l]⟩

/-- Exact length at K uses the small cut games, not a bound by K on the
smaller order types. The regressive compression issue remains separate. -/
theorem exact_rank (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (k : K ∈ T) (c : Initial D K) (g : Games D K)
    (tall : ∀ L ∈ T, ∃ N J B, OrdinalPower D K N J B ∧ L ∈ J)
    (d : Trichotomy D K) :
    ∃ r ∈ D, TA.Index (measures D K) T r ∧
      (∀ j ∈ T, ∃ N ∈ measures D K, ev r N = j) ∧
      ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
        (Ketonen D K P Q ↔ ev r P ∈ ev r Q) := by
  have m := lr.1.1
  have dc := ComparisonStep.dependent w lr (Support.covers lr)
  obtain ⟨B,b,s⟩ := uniform_lr w lr t k d g
  obtain ⟨I,_,r,h,i,a,l⟩ := Exclusion.index m dc (m.trans _ t.1 k) (t.2.1.mem k) d
  have eq : I = T := ZFSet.ext fun x =>
    ⟨fun y => wider_upper m ad t k c b s h i a l y,
      fun y => lower m ad t k c tall h i y⟩
  subst I
  exact ⟨_,h,i,a,l⟩

end
end VerificationMaster.CutRanks
