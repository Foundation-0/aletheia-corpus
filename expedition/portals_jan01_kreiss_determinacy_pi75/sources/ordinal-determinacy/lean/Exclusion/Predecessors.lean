import Exclusion.Compress
import Exclusion.Result

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r : Z}
set_option maxHeartbeats 1900000

/-- A Ketonen witness only needs a code for its restrictions to the
initial segments on which it really concentrates. -/
def shrinkTo (D i H : Z) := push D i H fun x => x

theorem restrict_mem (m : ModelsZF D) (h : IsMeasure D K H) (a : i ∈ H) :
    shrinkTo D i H ∈ measures D i :=
  measures_iff.mpr (push_measure m h (h.parts a).1 (by model) (AE.of_mem a))

theorem restrict_test (m : ModelsZF D) (h : IsMeasure D K H) (a : i ∈ H)
    (b : A ∈ powers D K) :
    A ∩ i ∈ shrinkTo D i H ↔ A ∩ i ∈ H := by
  have c := m.intersection (mem_powers.mp b).1 (h.parts a).1
  have l : A ∩ i ∈ powers D i := mem_powers.mpr ⟨c,fun _ y => (mem_inter.mp y).2⟩
  have d : A ∩ i ∈ powers D K := mem_powers.mpr
    ⟨c,fun _ y => (mem_powers.mp b).2 (mem_inter.mp y).1⟩
  rw [shrinkTo,push_iff l]
  exact ⟨fun y => y.to_mem h d,AE.of_mem⟩

def unpack (D K r V G : Z) :=
  (powers D K).sep fun A => (K.sep fun i =>
    ∃ H ∈ measures D i, pair i (ev (ev r i) H) ∈ G ∧ A ∩ i ∈ H) ∈ V

theorem unpack_fn (m : ModelsZF D) (h : K ∈ D) (u : r ∈ D) (z : V ∈ D) :
    Fn D (unpack D K r V) := by
  have p := measures_fn m
  unfold unpack
  generalize measures D = v at p ⊢
  zf

theorem pack (m : ModelsZF D) (o : K.IsOrdinal)
    (u : IsMeasure D K U)
    (hr : r ∈ D) (t : ∀ i ∈ K, Injects (measures D i) K (ev r i))
    (k : Ketonen D K U V) :
    ∃ G ∈ powers D (prod K K), unpack D K r V G = U := by
  obtain ⟨F,old,f,law⟩ := k
  let S := K.sep fun i => i ∈ ev F i
  have a := dom u
  have hs : S ∈ D := Rel.sep m a (by model)
  let code (i : Z) := ev (ev r i) (shrinkTo D i (ev F i))
  have b : Fn D code := by unfold code shrinkTo push; zf
  let G := graphOn S code
  have all (i : Z) (d : i ∈ K) := measures_iff.mp (value f d)
  have good : IsFunc S K G := by
    apply graph_fn
    intro i e
    obtain ⟨d,q⟩ := mem_sep.mp e
    exact (t _ d).1 _ (restrict_mem m (all i d) q)
  have ig : G ∈ powers D (prod K K) := by
    refine mem_powers.mpr ⟨graph_mem m hs b,?_⟩
    intro z y
    obtain ⟨i,d,j,e,rfl⟩ := mem_prod.mp (good.1 y)
    exact pair_mem_prod.mpr ⟨(mem_sep.mp d).1,e⟩
  refine ⟨G,ig,?_⟩
  ext A
  rw [unpack,mem_sep]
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

theorem upper (m : ModelsZF D) (ad : AD D) (t : Theta D T) (k : K ∈ T)
    (c : Initial D K) (s : SmallOrders D K) (hr : r ∈ D)
    (i : TA.Index (measures D K) I r) (onto : ∀ j ∈ I, ∃ N ∈ measures D K, ev r N = j)
    (less : ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
      (Ketonen D K P Q ↔ ev r P ∈ ev r Q)) : I ⊆ T := by
  apply (t.2.1.notMem_iff_subset i.ord).mp
  intro bad
  obtain ⟨V,hv,et⟩ := onto _ bad
  have v := measures_iff.mp hv
  have h := dom v
  obtain ⟨R,a,q⟩ := tables m h (t.2.1.mem k) s
  obtain ⟨P,b,_,p⟩ := box m t ad k k c.1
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
  obtain ⟨G,w,l⟩ := pack m (t.2.1.mem k) u a q l
  obtain ⟨g,b,f⟩ := p G w
  exact ⟨_,b,by rwa [f,l]⟩

end
end VerificationMaster.Exclusion
