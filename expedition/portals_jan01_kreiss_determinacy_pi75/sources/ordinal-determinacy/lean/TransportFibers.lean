import SieveInventory
import TransportPatterns

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

open Forcing Cutoffs Limit.Packing
variable {α β γ δ ν κ τ : Ord}
local notation "C" => CountableIn

open Expanded MitchellChoice MitchellChoice.Descent Iteration
variable {D K : Z} {Ω : Cardinal.{0}}

theorem trace_iff (t : T ∈ D) :
    Sieve.trace (Sieve.inside D) I U T ↔ U ∩ powers D I = T := by
  have e (x : Z) : x ∈ U ∩ powers D I ↔ x ∈ U ∧ Sieve.inside D x ∧ Sieve.sub x I := by
    rw [mem_inter,mem_powers]
    exact ⟨fun ⟨h,b,p⟩ => ⟨h,b,fun _ a => p a⟩,fun ⟨h,b,p⟩ => ⟨h,b,fun _ => p _⟩⟩
  exact ⟨fun h => ZFSet.ext fun x => (e x).trans (h.2 x).symm,
    fun h => ⟨t,fun x => by rw [←h]; exact e x⟩⟩

theorem table (w : ModelsZFC W) (hi : I ∈ W) (o : I.IsOrdinal) :
    ∃ R, Sieve.rankTable (Sieve.inside W) I R ∧
      ∀ U, OrdNormal W I U → ∀ b, Sieve.atGraph R U b ↔ AtRank W I U b := by
  obtain ⟨Y,hy,R,hr,oy,g,_,k⟩ := Expanded.ranks w hi o
  have m := w.1
  have n : Sieve.normal (Sieve.inside W) I = Sieve.inside (normals W I) := by
    funext U
    exact propext ((normal_iff m o).trans (normal_member m hi).symm)
  have normal {U b : Z} (e : Sieve.atGraph R U b) : OrdNormal W I U :=
    (normal_member m hi).mp (pair_mem_prod.mp (g.1 (at_iff.mp e))).1
  refine ⟨R,⟨?_,?_⟩,fun U u b => at_iff.trans (k U u b).1⟩
  · rw [n]
    exact ((maps_iff (M := Sieve.inside W)).mpr ⟨hr,g⟩).1
  · intro U b e
    have a := at_iff.mp e
    have u := normal e
    have l := (pair_mem_prod.mp (g.1 a)).2
    refine ⟨ord_iff.mpr ⟨m.trans _ hy l,oy.mem l⟩,fun x => (((k U u b).2 a).1 x).trans ?_⟩
    constructor
    · rintro ⟨V,v,p,c,h,r⟩
      exact ⟨V,c,at_iff.mpr h,(mitchell_iff m v.toIsMeasure u.toIsMeasure).mpr p,r⟩
    · rintro ⟨V,c,h,p,r⟩
      have v := normal h
      exact ⟨V,v,(mitchell_iff m v.toIsMeasure u.toIsMeasure).mp p,c,at_iff.mp h,r⟩

theorem many {a : Actual D W G} (j : Integration.Joint Ω D K W) (h : Outside a) :
    Sieve.many (Sieve.inside W) (Sieve.inside D) := by
  intro I t
  obtain ⟨κ,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp (ord_iff.mp t.1.1.1).2
  have m := j.zfc.1
  have c := (measurable_iff m).mp t
  have o := isOrdinal_toZFSet κ
  have hi := c.2.1.1
  obtain ⟨R,r,b⟩ := table j.zfc hi o
  have old := (h.each κ c).2.2.1
  refine ⟨(orders j.zf j.dc j.ta).1.2 _ (card old.2.1),
    R,_,r,power_iff.mpr ⟨m.power _ hi,rfl⟩,?_⟩
  intro U u
  have w := (normal_iff m o).mp u
  obtain ⟨_,_,_,A,_,_,x,_,e,z⟩ := h.normal κ c.2.1 U w
  obtain ⟨⟨hd,d,p,q⟩,_,_,name,_,mem,no,⟨_,s,hs,f,inj,_⟩,_⟩ := z
  have filter := (ultra_iff j.zf).mp ((measure_iff j.zf).mpr d.toIsMeasure).1
  refine ⟨_,x,_,(trace_iff hd).mpr rfl,(normal_iff j.zf o).mpr d,
    (nonprincipal_iff filter).mpr q,(complete_iff j.zf filter).mpr p,
    (b U w x).mpr e,name.1,?_,⟨s,maps_iff.mpr ⟨hs,f⟩,(injection_iff f).mpr inj⟩,?_⟩
  · intro V
    simp only [mem,normal_iff m o,trace_iff hd]
    exact and_congr_right fun v => and_congr Iff.rfl (b V v x).symm
  · intro V X hv hx ne
    have v := ((mem V).mp hv).1.toIsMeasure
    have y := ((mem X).mp hx).1.toIsMeasure
    have k := no V hv X hx
    exact ⟨fun t => k.1 ((mitchell_iff m v y).mp t),fun t => k.2 ne ((compare_iff m v y).mp t)⟩


end
end SieveTransport
