import Continuum.RestoredComparison
import Foundations.NamedTest
import Foundations.OneInput
import Foundations.FusionGeneric
import Transfer.Result
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

abbrev J (M : Z) := (Berkeley.N M).carrier

def Truth (M : Z) (φ : Form (Fin 0)) := Form.sat (J M) (N M).predicate φ Fin.elim0

private theorem truth_iff (m : ModelsZF M) (φ : Form (Fin 0)) :
    Truth M φ ↔ Holds M (language.restrict φ) Fin.elim0 :=
  (Language.holds_restrict (describes m) φ Fin.elim0 (fun i => Fin.elim0 i)).symm

theorem compare (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (u : UnboundedSupercompacts M) (k : SupercompactIn M κ)
    (f : FullCollapse M κ H) (φ : Form (Fin 0)) : Truth M φ ↔ Truth H φ := by
  obtain ⟨s,d⟩ := towers m cnt u Concrete.tower_theorem _ k
  obtain ⟨g,a,_⟩ := s.base.through cnt s.top.1
  obtain ⟨i,_⟩ := s.all g a
  obtain ⟨Y,y,_,e⟩ := d.common i
  have w := expanded_map (i := s.images i) (describes m.1) (d.target i)
  have h := w.2 0 φ Fin.elim0 (fun i => Fin.elim0 i)
  have q : ((s.images i).map ∘ (Fin.elim0 : Fin 0 → Z)) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [q,d.same i,e] at h
  have b (V : Z) (l : FullCollapse M κ V) :
      Truth V φ ↔ Forcing.top M (levy κ) (reverse (levy κ)) ∅ (language.restrict φ) Fin.elim0 :=
    (truth_iff (full_collapse_zf m.1 k.2.1.1 l) φ).trans
      (Extender.top_test m.1 k.2.1.1 l _ _ (fun i => Fin.elim0 i)).symm
  exact h.trans ((b Y y).trans (b H f).symm)

private theorem zero_band : band 0 κ = levy κ := by
  ext x
  rw [band,mem_sep]
  refine ⟨And.left,fun h => ⟨h,fun z _ u => ?_⟩⟩
  obtain ⟨_,_,a,k,_⟩ := mem_prod.mp u
  simp at k

def SmallAt (M P R : Z) (κ : UniversalDet.Ord) :=
  max P.rank R.rank < κ ∧ (openSets M P R).rank < κ

theorem bound (m : ModelsZFC M) (b : Forcing.Base M P R)
    (u : UnboundedSupercompacts M) :
    ∃ κ, SupercompactIn M κ ∧ SmallAt M P R κ := by
  have hm {α β : UniversalDet.Ord} (h : α.toZFSet ∈ M) (i : β.toZFSet ∈ M) :
      (max α β).toZFSet ∈ M := by
    rcases le_total α β with e|e
    · rwa [max_eq_right e]
    rwa [max_eq_left e]
  obtain ⟨κ,l,k⟩ := u _ (hm (hm (m.1.rankOrdinal b.order.conditions) (m.1.rankOrdinal b.order.order))
    (m.1.rankOrdinal (openSets_in m.1 b.order.conditions b.order.order)))
  exact ⟨_,k,max_lt_iff.mp l⟩

theorem absorb (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (u : UnboundedSupercompacts M) (k : SupercompactIn M κ)
    (b : Forcing.Base M P R) (s : SmallAt M P R κ)
    (f : FullCollapse M κ H) (hp : p ∈ P) :
    ∃ G ∈ H, Generic M P R G ∧ p ∈ G ∧ SupercompactIn (extension M G) κ ∧
       FullCollapse (extension M G) κ H := by
  obtain ⟨L,gl,_,ev⟩ := f.2
  have g : RevGen M (levy κ) L := reverse_generic (fun _ => levy_mem) gl
  have q : RevGen M (band 0 κ) L := by rwa [zero_band]
  have l := count_old m (.inr k) (Ordinal.omega0_pos.trans k.1) m.1 (fun _ h => h) q
    (openSets_in m.1 b.order.conditions b.order.order) s.2
  have z := (levy_order m.1 k.2.1.1).zfc g m.2
  have e := Small.extension_eq (raw_valuation ev m.1.trans).universe_eq
  rw [← e] at z l
  obtain ⟨G,h,a,r⟩ := Fusion.produce z f.1 b l hp
  obtain ⟨β,w,y,hy,on⟩ := Magidor.small_rank m k (max_lt_iff.mp s.1).1
  have sm : HereditarilySmall H κ G :=
    ⟨rankIn M P.rank,f.1 (m.1.rank_mem (m.1.rankOrdinal b.order.conditions)),
    rankIn_trans m.1.trans _,fun _ x => rankIn_iff.mpr ⟨b.point (a.cond _ x),rank_lt_of_mem (a.cond _ x)⟩,
    β,w,y,f.1 hy,on⟩
  exact ⟨G,h,a,r,supercompact_preserved b a u k s.1,
    solovay_supercompact m cnt k H f G h sm P R b.order a⟩

theorem agreement (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (u : UnboundedSupercompacts M) (b : Forcing.Base M P R) (g : Generic M P R G)
    (φ : Form (Fin 0)) : Truth M φ ↔ Truth (extension M G) φ := by
  obtain ⟨κ,k,s⟩ := bound m b u
  obtain ⟨d,w⟩ := towers m cnt u Concrete.tower_theorem _ k
  obtain ⟨_,j,_⟩ := d.base.through cnt d.top.1
  obtain ⟨i,_⟩ := d.all _ j
  obtain ⟨H,f,_⟩ := w.common i
  have aux (q : Form (Fin 0)) (a : Truth (extension M G) q) : Truth M q := by
    have e {g : Z} : (val g ∘ (Fin.elim0 : Fin 0 → Z)) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    have t := (truth_iff (b.zf g) q).mp a
    rw [← e (g := G)] at t
    obtain ⟨p,h,forced⟩ := (b.truth g _ _ (fun i => Fin.elim0 i)).mp t
    obtain ⟨F,_,gen,r,sc,y⟩ := absorb m cnt u k b s f (g.cond _ h)
    have h' := b.sound gen r _ _ (fun i => Fin.elim0 i) forced
    rw [e] at h'
    exact (compare m cnt u k f q).mpr
      ((compare (b.zfc gen m.2) (extension_countable cnt F) (unbounded_preserved b gen u) sc y q).mp
        ((truth_iff (b.zf gen) q).mpr h'))
  refine ⟨?_,aux φ⟩
  intro t
  by_contra n
  exact aux (.neg φ) n t

end
end V3Invariant
