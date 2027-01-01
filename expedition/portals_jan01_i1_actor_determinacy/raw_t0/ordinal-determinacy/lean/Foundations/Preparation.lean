import Foundations.Enumeration
import UniversalDet.SuccessorSwap
import UniversalDet.ForcingZFC

/-!
Factor the actual extension in SmallAbsorption over the intermediate
world. Take the untouched columns first. In that extension both the
missing initial collapse and the residual forcing are countable and
atomless. No equivalence theorem about countable orders is used here.
-/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Forcing Iteration Limit.Packing
variable {M V A B G H K P R g : Z} {α δ : Ord}

theorem exchange (m : ModelsZF M) (ha : A ∈ M) (hb : B ∈ M)
    (a : RevGen M A G) (b : RevGen M B K)
    (k : RevGen (extension M G) B K) (l : RevGen (extension M K) A G) :
    extension (extension M G) K = extension (extension M K) G := by
  have p := revBase m ha
  have q := revBase m hb
  have r := revBase (p.zf a) (p.ground a hb)
  have s := revBase (q.zf b) (q.ground b ha)
  have u : M ⊆ extension (extension M G) K := fun _ h => r.ground k (p.ground a h)
  have v : M ⊆ extension (extension M K) G := fun _ h => s.ground l (q.ground b h)
  have h := extension_inside (s.zf l) (extension_inside (s.zf l) v (s.generic_mem l))
    (s.ground l (q.generic_mem b))
  have i := extension_inside (r.zf k) (extension_inside (r.zf k) u (r.generic_mem k))
    (r.ground k (p.generic_mem a))
  exact ZFSet.ext fun _ => ⟨fun z => h z,fun z => i z⟩

/-- The untouched generic K is over M[g]. The two small orders are in
M[g][K], and forcing there with the suborder gives the original H. -/
theorem prepare_local (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (large : ExtendibleIn M δ ∨ SupercompactIn M δ) (hG : LevyGeneric M δ G)
    (lt : α < δ) (big : Ordinal.omega0 < α)
    (o : GroundOrder M P R) (gen : Generic M P R g) (inA : g ∈ extension M (G ∩ levy α)) :
    ∃ β < δ, ∃ K, RevGen (extension M g) (band β δ) K ∧
      Atomless (levy β) ∧ Lists (extension (extension M g) K) omegaZ (levy β) ∧
      ∃ A ∈ extension M g, A ⊆ levy β ∧ Atomless A ∧
        ∃ J, RevGen (extension (extension M g) K) A J ∧ extension M G = extension (extension (extension M g) K) J := by
  let β := Order.succ α
  have ab : α < β := Order.lt_succ _
  have bd : β < δ := ((cardinal_of_either large).2.limit m.1 (cardinal_of_either large).1.le).succ_lt lt
  have hd := (cardinal_of_either large).2.1
  have ha := levy_in m.1 (low m.1 hd lt)
  have hb := low m.1 hd bd
  have hq := levy_in m.1 hb
  have ht := band_mem m.1 hd hb
  have split := band_split bd.le
  have early := band_split ab.le
  have atom := band_atomless big ab
  let J := G ∩ levy β
  let K := G ∩ band β δ
  have j : RevGen M (levy β) J := split.first m.1 (levy_in m.1 hd) hG
  have k : RevGen (extension M J) (band β δ) K :=
    split.second m.1 (levy_in m.1 hd) hq ht hG
  have nested : J ∩ levy α = G ∩ levy α := by
    ext p
    simp only [J,mem_inter]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,levy_mono ab.le t.2⟩,t.2⟩⟩
  rw [← nested] at inA
  obtain ⟨C,hc,sub,ac,j',same⟩ := early.free_quotient m.1 hq ha o j gen inA atom
  have b : Base M P R := ⟨m.1,o⟩
  have v := b.zf gen
  have d := revBase v hc
  have t := revBase v (b.ground gen ht)
  have k' : RevGen (extension (extension M g) J) (band β δ) K := same.symm ▸ k
  have kg := Successor.generic_restrict (d.ground j') k'
  have jj := Successor.swap d t (band_top _ _) (extension_countable cnt g) j' k'
  have list := count_old m large bd v (b.ground gen) kg hq (earlier_small large m.1 bd)
  refine ⟨β,bd,K,kg,early.atomless atom,list,C,hc,sub,ac,J,jj,?_⟩
  calc
    extension M G = extension (extension M J) K :=
      split.factor m.1 (levy_in m.1 hd) hq ht hG
    _ = extension (extension (extension M g) J) K := by rw [same]
    _ = _ := exchange v hc (b.ground gen ht) j' kg k' jj

theorem prepare (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (large : ExtendibleIn M δ) (full : FullCollapse M δ H) (inside : g ∈ H)
    (o : GroundOrder M P R) (small : P.rank < δ) (gen : Generic M P R g) :
    ∃ β < δ, ∃ K, RevGen (extension M g) (band β δ) K ∧
      Atomless (levy β) ∧ Lists (extension (extension M g) K) omegaZ (levy β) ∧
      ∃ A ∈ extension M g, A ⊆ levy β ∧ Atomless A ∧
        ∃ J, RevGen (extension (extension M g) K) A J ∧ H = extension (extension (extension M g) K) J := by
  obtain ⟨G,hG,rfl,α,lt,big,_,inA⟩ := local_filter m.1 large full inside o small gen
  exact prepare_local m cnt (.inl large) hG lt big o gen inA

/-- Replacing the small final factor with the initial collapse gives
the exact FullCollapse predicate, with the same final universe. -/
theorem finish (m : ModelsZF V) (hd : δ.toZFSet ∈ V) (lt : α < δ)
    (k : RevGen V (band α δ) K) (j : LevyGeneric (extension V K) α G)
    (same : H = extension (extension V K) G) : FullCollapse V δ H := by
  have s := (band_split lt.le).swap
  have ha := low m hd lt
  have ht := band_mem m hd ha
  have hq := levy_in m ha
  rw [same,← s.merge_world m (levy_in m hd) ht hq k j]
  exact make_full m hd (s.combine m ht hq k j)

end
end UniversalDet.Foundations
