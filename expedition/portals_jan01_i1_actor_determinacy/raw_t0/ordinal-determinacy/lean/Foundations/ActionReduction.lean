import Foundations.TowerAction

/-! Conditional consequence of the action calculation. The calculation
only compares two transitive universes, one closed under subsets from
the other, at a single common supercompact. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}

def Actions :=
  ∀ D V : Z, ModelsZFC D → ModelsZFC V → (V : Set Z).Countable →
    UnboundedSupercompacts D → UnboundedSupercompacts V →
    D ⊆ V → Agreement.ClosedUnderSubsets D V →
    ∀ κ, SupercompactIn D κ → SupercompactIn V κ → rankIn V κ ∈ D →
    ∀ i : Z → Z, Elementary (fun _ => False) D V i → SmallColumns D V (rankIn V κ) i →
    ∀ s : OrdinaryTower V κ, InvarianceAt s →
    ∀ C ∈ D, graphOn C i ∈ V → ∀ η : Ord, η.toZFSet ∈ D →
    (∀ x ∈ C, x ⊆ η.toZFSet) → ActionAt D s i C

theorem restricted (h : TowerTheorem) (a : Actions) : RestrictedGraphs := by
  intro M m cnt large δ ext smaller θ dt et ζ _ i hg e mov η he
  obtain ⟨κ,kd,ek⟩ := smaller
  let D := rankIn M θ
  let V := rankIn M ζ
  have kt := kd.trans dt
  have sc := supercompact_of_extendible m.1 ek
  have unb := unbounded_supercompacts m.1 large
  have st := supercompact_of_extendible m.1 et
  have d := Magidor.zfc m st
  have ds := CardinalCode.many_below m.1 unb et
  have cd : (D : Set Z).Countable := cnt.mono (fun _ k => low k)
  let u : Image D := ⟨V,rankIn_trans m.1.trans ζ,i,e,
    fun n => mov.1 _ ((Ordinal.natCast_lt_omega0 n).trans ext.1),mov.1 _ ext.1⟩
  have v : ModelsZFC V := target_model d u
  have vs := (CardinalCode.unbounded d.1 v.1 e).mp ds
  have cv : (V : Set Z).Countable := cnt.mono (fun _ k => low k)
  have high : θ < (i δ.toZFSet).rank :=
    (Ordinal.rank_toZFSet θ).symm.trans_lt (rank_lt_of_mem mov.2)
  have tz : θ < ζ := high.trans (rankIn_iff.mp (e.maps (Magidor.ranked ext.2.1.1 dt))).2
  have sub : D ⊆ V := Magidor.rise tz.le
  have cor := Agreement.cut h m cnt unb d ds sc kt
  have cov := Agreement.cut h m cnt unb v vs sc (kt.trans tz)
  have eq := cor.between cov sub
  have sd := CardinalCode.below m.1 unb sc d.1 kt
  have sv := CardinalCode.below m.1 unb sc v.1 (kt.trans tz)
  have tag := tagged m.1 d.1 v.1 et.2.1.1 (st.2.1.limit m.1 st.1.le) ext.1 dt e mov
  have hk : rankIn V κ ∈ D := rankIn_iff.mpr
    ⟨low (v.1.rank_mem sv.2.1.1),(rankIn_le _ _).trans_lt kt⟩
  have sm : SmallColumns D V (rankIn V κ) i := by
    unfold V
    rw [level_eq (kt.trans tz)]
    exact columns_small tag kd
  let C := sets D η.toZFSet
  have hc := sets_mem d.1 he
  have hd := Berkeley.sub D hc
  have gr : graphOn C i ∈ V := restriction_mem m.1 d.1 v.1 tz u hg rfl hd
  have supply := h _ v cv vs
  obtain ⟨s,r⟩ := supply κ sv
  have act := a D V d v cv ds vs sub eq.full κ sd sv hk i e sm s r C hd gr η he
    (fun _ t => (mem_sets.mp t).1.1)
  choose H hw using r.comparison
  have cmp : Compares s H := hw
  have name := names_inner v cv vs supply.hereditary sv r.1.reps r.2.1 cmp (eq.inner hc)
  have g := action_name m.1 d.1 v.1 sv tz kd e tag hg cmp name act
  have j := canonical_of_supply d cd ds (h _ d cd ds)
  have b := canonical_of_supply v cv vs supply
  have image : i C ∈ (N V).carrier :=
    (Transfer.innerImage d.1 v.1 u rfl j.zf b.zf).elem.maps hc
  exact of_named h tag v cv vs low sv r.1.reps r.2.1 cmp (sub he) (eq.alphabet he)
    (rankIn_iff.mp hd).2 image gr g

theorem approximation (h : TowerTheorem) (a : Actions) : Approximation :=
  approximation_of_graphs h (restricted h a)

end
end UniversalDet.Foundations.Extender
