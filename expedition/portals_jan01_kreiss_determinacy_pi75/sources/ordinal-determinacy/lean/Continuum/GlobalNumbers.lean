import Continuum.Sufficiency91
namespace CanonicalContinuum.Diagram
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q w l m₁ b₁ p₁ : Z}

open UniversalDet.Search.Code.Listing

theorem inside (o : K.IsOrdinal) (t : x ∈ K) (p : Le y x) : y ∈ K :=
  p.elim (fun l => o.mem_trans l t) (fun e => e.symm ▸ t)

theorem least (o : K.IsOrdinal) (s : K ⊆ L) (r : ∀ a ∈ K, ∀ b ∈ K, pair a b ∈ A ↔ pair a b ∈ B)
    (h : Best K A x) (k : Best L B y) : x = y := by
  obtain ⟨t,ht,lt,a,ha,la,b,hb,rfl,ab,at',bt,lb⟩ := h
  obtain ⟨u,hu,lu,c,hc,lc,d,hd,rfl,cd,cu,du,ld⟩ := k
  have z := lu _ (s ht) ⟨a,s ha,b,s hb,(r _ ha _ hb).mp ab,at',bt⟩
  have p := inside o ht z
  have j := inside o p cu
  have v := inside o p du
  have e := (r _ j _ v).mpr cd
  obtain rfl := (lt _ p ⟨c,j,d,v,e,cu,du⟩).anti z
  obtain rfl := (la _ j ⟨d,v,e,cu,du⟩).anti (lc _ (s ha) ⟨b,s hb,(r _ ha _ hb).mp ab,at',bt⟩)
  exact pair_inj.mpr ⟨rfl,(lb _ v e du).anti (ld _ (s hb) ((r _ ha _ hb).mp ab) bt)⟩

theorem common_prefix (o : K.IsOrdinal) (w : K ⊆ L)
    (p : Recovery.ListSquare M K D F) (q : Recovery.ListSquare N L E G)
    (h : i ∈ D) (k : i ∈ E) (r : pair i x ∈ F) (s : pair i y ∈ G) : x = y := by
  induction i using ZFSet.inductionOn generalizing x y with
  | _ i ih =>
    obtain ⟨A,_,a,_,b⟩ := p.1.have h r
    obtain ⟨B,_,c,_,d⟩ := q.1.have k s
    refine least o w ?_ (pair_filterPairs.mp b).2 (pair_filterPairs.mp d).2
    intro u l v t
    rw [a.2 _ (pair_mem_prod.mpr ⟨l,t⟩),c.2 _ (pair_mem_prod.mpr ⟨w l,w t⟩)]
    have eq (j) (z : j ∈ i) : pair j (pair u v) ∈ F ↔ pair j (pair u v) ∈ G := by
      have f := (Listing.ordinal_iff.mp p.1.1).mem_trans z h
      have m := (Listing.ordinal_iff.mp q.1.1).mem_trans z k
      obtain ⟨x,x',_⟩ := p.1.2.1.2 _ f
      obtain ⟨y,y',_⟩ := q.1.2.1.2 _ m
      exact ⟨fun e => (ih _ z f m e y').symm ▸ y',fun e => (ih _ z f m x' e) ▸ x'⟩
    exact ⟨fun e j g a => e j g ((eq _ g).mpr a),fun e j g a => e j g ((eq _ g).mp a)⟩

theorem global_unique (m : ModelsZF M) (n : ModelsZF N)
    (l : K ∈ M) (o : K.IsOrdinal) (a : Chart M K F)
    (t : L ∈ N) (z : L.IsOrdinal) (b : Chart N L G)
    (r : Number F i x y) (s : Number G i u v) : x = u ∧ y = v := by
  obtain ⟨_,_,_,p⟩ := (chart_iff m l).mp a
  obtain ⟨_,_,_,q⟩ := (chart_iff n t).mp b
  have j := (pair_mem_prod.mp (p.1.2.1.1 r)).1
  have h := (pair_mem_prod.mp (q.1.2.1.1 s)).1
  apply pair_inj.mp
  rcases o.mem_trichotomous z with e|e|e
  · exact common_prefix o (z.isTransitive _ e) p q j h r s
  · subst L
    exact common_prefix o (fun _ w => w) p q j h r s
  exact (common_prefix z (o.isTransitive _ e) q p h j s r).symm

end
end CanonicalContinuum.Diagram
