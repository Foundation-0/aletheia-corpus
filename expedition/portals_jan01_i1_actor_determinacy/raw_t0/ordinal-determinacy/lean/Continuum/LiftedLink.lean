import Continuum.WholeTransport

/- Strengthen the read-only lifting calculation at a reflecting cut.
   Keep the full graph before restricting to an arbitrary lower rank. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

def Reflects (W : Z) (b : Ord) :=
  b.toZFSet ∈ W ∧ ModelsZF (rankIn W b) ∧ Elementary (fun _ => False) (rankIn W b) W id

theorem reflected (v : Presented s U D G P R) (u : CutOrder s D P R b A S t)
    (k : Estimates D G A b) : Reflects V₁ b := by
  have f := v.result u k
  exact ⟨v.sub u.high,by rw [← f.2.1]; exact k.cut.1,f.2.2.1⟩

theorem make (w : ModelsZF W) (left : Reflects W b) (right : Reflects W d)
    (hδ : δ < b) (hbc : b < jmp)
    (graph : graphOn (rankIn W b) j ∈ W)
    (e : Elementary (fun _ => False) (rankIn W b) (rankIn W d) j)
    (fix : ∀ a < δ, j a.toZFSet = a.toZFSet)
    (move : j δ.toZFSet = jmp.toZFSet) :
    Seed.Link W (rankIn W b) (rankIn W d) δ jmp j := by
  have k := rankIn_iff.mpr ⟨UniversalDet.Limit.Packing.low w left.1 hδ,(Ordinal.rank_toZFSet _).trans_lt hδ⟩
  exact ⟨w,w.rank_mem left.1,w.rank_mem right.1,left.2.2,right.2.2,
    ⟨left.2.1,right.2.1,e,k,fix,by rw [move]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hδ.trans hbc)⟩,move,fun _ h => (rankIn_iff.mp h).2.trans hbc,graph⟩

theorem full_link (v : Presented s U D G P R) (cuts : CofinalCuts s D G P R)
    (kd : B δ) (kb : B b)
    (hd : δ < b) (hbc : b < jmp) (hc : jmp < d)
    (l : Seed.Link D (rankIn D b) (rankIn D d) δ jmp j)
    (u : CutOrder s D P R b A S t) (h : CutOrder s D P R d X Y z)
    (k : Estimates D G A b) (y : Estimates D G X d) (large : Realization D X Y d B)
    (given : ∀ H, Generic D X Y H →
      CutSemantics s.code.uniform D H (extension D H) d) :
    ∃ q, Seed.Link V₁ (rankIn V₁ b) (rankIn V₁ d) δ jmp q ∧
      ∀ α < b, q α.toZFSet = j α.toZFSet := by
  have res := v.result u k
  have big := v.result h y
  have gen := v.prefix_generic h
  have e : Base D X Y := ⟨v.union.model,h.base⟩
  have lg (H : Z) (gH : Generic D X Y H) :
      ∃ U, PrefixExtension D H U ∧ CutSemantics s.code.uniform D H U d :=
    ⟨_,e.prefixExtension gH,given H gH⟩
  obtain ⟨Q,inst,T,C,a,worlds,γ,⟨r⟩,rfl,rfl,rfl⟩ := large
  have hb := hbc.trans hc
  have eq := r.earlier_eq gen kb hb l.prepared.inclusion u.union h.union u.base
  have eq' : (G ∩ C.poset) ∩ a.earlier b = G ∩ A := by
    rw [← eq]
    ext x
    rw [mem_inter,mem_inter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_sep.mp h.2).1⟩,h.2⟩⟩
  obtain ⟨φ,mon,jump,link⟩ := r.action gen kd kb hd hb l u.union h.union
  have hom := Iteration.Frame.relative_homogeneous r.pres r.model r.realized r.tokens r.size hc r.tail
  obtain ⟨q,t',f,o⟩ := whole r.pres r.model a worlds hd hbc hc r.empty r.tail
    mon jump link (r.low gen kb hb) (r.master_column kb hbc hc)
    r.realized.exterior r.realized.contains hom r.real gen res.1.1 v.sub
    (v.partial_mem cuts C.known) u.union.model l.critical.elem l.graph
    (by rw [eq']; exact res.2.2.2) lg (e.prefixExtension gen) big.2.1
  have same (α : Ord) (a : α < b) : q α.toZFSet = j α.toZFSet :=
    o _ (rankIn_iff.mpr ⟨UniversalDet.Limit.Packing.low e.model u.high a,(Ordinal.rank_toZFSet _).trans_lt a⟩)
  exact ⟨q,make res.1.1 (reflected v u k) (reflected v h y) hd hbc t' f
    (fun i a => (same i (a.trans hd)).trans (l.critical.fixed i a))
    ((same δ hd).trans l.height),same⟩

end
end CanonicalContinuum.Reuse
