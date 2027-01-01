import Foundations.RaceTree

/-! Work in a rank large enough to compute all maps on the relevant
parameters. Both response selection and decoding then hold in that rank. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary

structure Window (M Q K : Z) : Prop where
  outer : ModelsZF M
  inner : ModelsZF Q
  small : ModelsZF K
  lo : Q ⊆ M
  top : K ∈ Q
  wide : ambient M K ⊆ Q
  abs : ∀ I ∈ K, ∀ A ∈ K, ∀ B ∈ ambient M K,
    Stretch.Maps M omegaZ I A K B ↔ Stretch.Maps Q omegaZ I A K B

theorem window (m : ModelsZF M) (q : ModelsZF (rankIn M η)) (s : ModelsZF K)
    (h : Band.Bounds M E C) (e : E ∈ rankIn M η) (c : C ∈ rankIn M η)
    (i : K ∈ E) (r : ambient M K ⊆ E) : Window M (rankIn M η) K := by
  have l := Tower.lower m (Preserve.low (q.trans _ e i)) s.trans
  exact ⟨m,q,s,Preserve.low,q.trans _ e i,fun _ a => q.trans _ e (r a),fun _ x _ y _ z =>
    Band.absolute m q h e c (r (l x)) (r (l y)) i (r z)⟩

namespace Window
variable (d : Window M Q K)
include d

theorem codes (b : B ∈ ambient M K) : Codes M omegaZ K u B ↔ Codes Q omegaZ K u B := by
  constructor
  · rintro ⟨_,i,_,a,r,t,y⟩
    exact ⟨_,i,_,a,r,t,(d.abs _ i _ a _ b).mp y⟩
  rintro ⟨_,i,_,a,r,t,y⟩
  exact ⟨_,i,_,a,r,t,(d.abs _ i _ a _ b).mpr y⟩

theorem node (h : Stretch.System M K T E F) (i : t ∈ T) :
    AtNode Q omegaZ K (derived M K T E) t u ↔ Codes M omegaZ K u (upper M K T E t) := by
  have a := small_mem (h.up i) (show upper M K T E t ⊆ K from sep_subset)
  constructor
  · rintro ⟨_,_,r,b⟩
    obtain rfl := row_iff.mp r
    exact (d.codes a).mpr b
  exact fun b => ⟨_,d.wide a,row_iff.mpr rfl,(d.codes a).mp b⟩

theorem readable (h : Stretch.System M K T E F) (g : T ∈ Q)
    (a : A ⊆ lowerLabel M K T E t) : Decodes Q omegaZ K T E (derived M K T E) t A := by
  intro x i u _ r
  obtain ⟨s,j,⟨_,_,rfl,y⟩,l⟩ := Stretch.decode (a r)
  exact ⟨s,j,⟨_,d.inner.ordered (d.inner.trans _ d.top i) (d.inner.trans _ g j),rfl,y⟩,
    (d.node h j).mpr l⟩

end Window

theorem live (d : Window M Q (rankIn M δ)) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) (h : Stretch.System M (rankIn M δ) T E F) (g : T ∈ Q) :
    Live Q omegaZ (rankIn M δ) T E (derived M (rankIn M δ) T E) (moves (rankIn M δ)) := by
  intro t i u y f H b
  have m := d.outer
  have v := h.down i
  have s : lowerLabel M (rankIn M δ) T E t ⊆ rankIn M δ := sep_subset
  obtain ⟨I,l,p,A,a,c⟩ := many m unb sc v s
    ((sc.2.1.limit m sc.1.le).succ_lt (rankIn_iff.mp b).2)
  have r := d.small.ordered l a
  have z := Stretch.realize m unb sc (h.up i) ((d.node h i).mp f) (h.stable i c)
  refine ⟨_,l,_,a,_,r,l,a,r,rfl,p (rankIn_iff.mpr ⟨Preserve.low b,lt_succ _⟩),
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨y,r⟩,z⟩,⟨_,d.wide (small_mem v s),
    (d.codes (small_mem v s)).mp c⟩,d.readable h g ?_⟩
  obtain ⟨_,_,_,_,e,t',f'⟩ := c
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  rw [Stretch.trace m (Preserve.low l) (Preserve.low a) h.large v t'.trans d.small.trans f']
  exact fun _ x => (mem_inter.mp x).1

end
end UniversalDet.Foundations.Race
