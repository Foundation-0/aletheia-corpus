import Intrinsic.ReadPoint

/-! Synchronize two internal plays at the same trace. We take the
two actual rank bounds, and only then realize the higher hull. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

namespace Reverse
variable {L Z₀ p d M W K T f a r : Z}


theorem nonempty_base (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (wo : Wellorderable D I) (hy : Y ∈ D) (ne : Y.Nonempty)
    (u : IsMeasure D (prod I (CountableIn D Y)) H)
    (snd : Second D I (CountableIn D Y) H (quasi D Y))
    (diag : JointDiag D I (CountableIn D Y) H Y) :
    ∃ P, Columns D I (CountableIn D Y) (quasi D Y) H P := by
  let J := CountableIn D Y
  let A := powers D (prod I J)
  have hj : J ∈ D := countable_in m hy
  have ha : A ∈ D := m.power _ (dom u)
  have v := quasi_ultra m dc ta hy
  obtain ⟨L,hl,o,p,hp,proj,onto⟩ := wo
  have lne : L.Nonempty := by
    obtain ⟨z,h⟩ := u.domain
    obtain ⟨i,k,_⟩ := mem_prod.mp h
    obtain ⟨a,g,_⟩ := onto i k
    exact ⟨a,g⟩
  have q := point_measure m hl (zero_mem o lne)
  have ll := measures_internal m hl
  obtain ⟨G,hg,d,hd,idx,_⟩ := measure_index m dc ta hl o
  have gne : G.Nonempty := ⟨_,value idx.fn (measures_iff.mpr q)⟩
  have box : powers D (prod J (measures D L)) ∈ D := m.power _ (m.product hj ll)
  have ht := sections_in m hj hl hp ha
  have data := m.ordered hd (m.ordered ht (m.ordered ha hj))
  obtain ⟨_,_,θ,hθ,all⟩ := Heights.first m dc ta hl lne o data
  obtain ⟨K,s,_⟩ := all θ le_rfl hθ
  have dx := fst_in s.trans s.code
  have rest := snd_in s.trans s.code
  have tx := fst_in s.trans rest
  have ax := fst_in s.trans (snd_in s.trans rest)
  have jx := snd_in s.trans (snd_in s.trans rest)
  have left := first_decisions m dc ta hi hy ne u snd diag
  have right := second_play_fixed m dc ta hy ne s.internal s.trans (s.trans _ jx)
    s.constants v hg idx.ord (zero_mem idx.ord gne)
  have check := prepare_tests m dc hj hl hp ha box u.internal v.measure.internal
  have names := Prepare.both m dc (Prepare.named m hj)
    (Prepare.both m dc (Prepare.named m ll) (Prepare.both m dc (Prepare.named m hg)
    (Prepare.both m dc (Prepare.named m hd) (Prepare.both m dc (Prepare.named m q.internal)
    (Prepare.both m dc (Prepare.named m box) (Prepare.named m ht))))))
  have prep := Prepare.both m dc names (Prepare.both m dc check (Prepare.both m dc left right))
  obtain ⟨Λ,hΛ,bound⟩ := Heights.ranks m dc s.internal prep
  obtain ⟨_,_,_,⟨M,hm,seed,w⟩,ready⟩ := bound Λ le_rfl hΛ
  obtain ⟨⟨jm,lm,gm,dm,qm,bm,tm⟩,reflect,⟨i,ii,hit⟩,B,small,k,b,inc,tb,ctl,tests⟩ :=
    ready M hm seed w
  obtain ⟨a,al,rfl⟩ := onto _ ii
  have tj := trace_small m hy hm
  obtain ⟨T,t,meas,cap⟩ := s.capture small k b al
  obtain ⟨F,f,fam,atT⟩ := read_point m (m.rank_mem hΛ) w jm lm gm dm qm q bm idx
    b (inc (mem_inter.mpr ⟨dm,dx⟩)) t meas ctl tj
  obtain ⟨inside,lift⟩ := reflect w F f (mem_powers.mpr ⟨fam.1,fam.2.1⟩)
  apply reindex m hi hl hp proj v.measure fam
  exact lift (local_test b (inc (mem_inter.mpr ⟨tm,tx⟩)) ax inc tj tb hit tests cap atT inside)

end Reverse

end
end UniversalDet.Intrinsic
