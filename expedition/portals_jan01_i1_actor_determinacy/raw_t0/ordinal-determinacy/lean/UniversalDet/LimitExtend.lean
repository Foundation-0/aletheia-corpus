import UniversalDet.LimitCutSemantics
import UniversalDet.LimitRowFormula
import UniversalDet.ZFCUp

/-!
# Lifting the graph through the actual generic

The same coded ground, presentation, and class generic occur throughout.
The source and target bounded generics are its restrictions. Neither
the desired image rank nor the graph of the lift is assumed available.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing

def LiftedWitness (W : Z) (δ η : Ord) : Prop :=
  ∃ (ζ : Ord) (l : Z → Z), ζ.toZFSet ∈ W ∧ graphOn (rankIn W η) l ∈ W ∧
    Elementary (fun _ => False) (rankIn W η) (rankIn W ζ) l ∧ MovesPast l δ η

theorem LiftedWitness.cardinal {W : Z} {δ η : Ord} (h : LiftedWitness W δ η) (w : ModelsZF W)
    (high : η.toZFSet ∈ W) (lt : δ < η) (m : ModelsZF (rankIn W η))
    (incl : Elementary (fun _ => False) (rankIn W η) W id) :
    Ordinal.omega0 < δ ∧ CardinalIn W δ := by
  obtain ⟨ζ,l,_,_,e,move⟩ := h
  have tr := rankIn_trans w.trans ζ
  have hd := w.trans _ high (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have k := rankIn_iff.mpr ⟨hd,(Ordinal.rank_toZFSet _).trans_lt lt⟩
  have big := (critical e m.trans tr k lt move).2
  have hω : omegaZ ∈ rankIn W ζ := by
    have a := e.maps m.omega_mem
    change l Ordinal.omega0.toZFSet ∈ rankIn W ζ at a
    rwa [move.1 _ big] at a
  have n := e.zf_up m tr hω
  have p := Iteration.maps_ordinal e m.trans tr k (isOrdinal_toZFSet _)
  have c : Seed.Critical (rankIn W η) (rankIn W ζ) l δ :=
    ⟨m,n,e,k,move.1,p.isTransitive _ move.2 (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)⟩
  refine ⟨big,(Rows.initial_iff hd).mp ?_⟩
  exact ((Rows.initial_code (0 : Fin 1)).transfer incl m.trans w.trans
    (fun _ => δ.toZFSet) (fun _ => k)).mp ((Rows.initial_iff k).mpr c.cardinal)

namespace PresentedFrame
variable {s : Presentation} {E : Ord → Z} {g : Ord → Ord} {Θ K : Ord}
    {P R A S t X Y z : Z} {B : Ord → Prop} {η δ b jmp d : Ord} {j : Z → Z}
    (c : PresentedFrame s E g Θ K P R)

theorem lift (cuts : CofinalCuts s (c.D c.κ) c.G c.carrier c.relation)
    (kd : B δ) (kb : B b) (kl : B d)
    (hη : η < b) (hd : δ < b) (hbc : b < jmp) (hc : jmp < d)
    (l : Seed.Link (c.D c.κ) (rankIn (c.D c.κ) b) (rankIn (c.D c.κ) d) δ jmp j)
    (u : c.Cut b A S t) (v : c.Cut d X Y z)
    (small : Realization (c.D c.κ) A S b B) (large : Realization (c.D c.κ) X Y d B) :
    LiftedWitness (extension (c.D c.κ) c.G) δ η := by
  have k := c.structure_estimates u small kb
  have y := c.structure_estimates v large kl
  have res := c.presented.result u.toCutOrder k
  have big := c.presented.result v.toCutOrder y
  have gen := c.presented.prefix_generic v.toCutOrder
  have e : Base (c.D c.κ) X Y := ⟨c.presented.union.model,v.base⟩
  have lg (H : Z) (gH : Generic (c.D c.κ) X Y H) :
      ∃ U, Iteration.PrefixExtension (c.D c.κ) H U ∧
        Iteration.CutSemantics s.code.uniform (c.D c.κ) H U d :=
    ⟨_,e.prefixExtension gH,c.semantics v large kl gH⟩
  have liftSrc : ModelsZF (rankIn (extension (c.D c.κ) c.G) b) := by
    rw [← res.2.1]
    exact k.cut.1
  have moves : MovesPast j δ η :=
    ⟨l.critical.fixed,by rw [l.height]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hη.trans hbc)⟩
  have hei : η.toZFSet ∈ rankIn (extension (c.D c.κ) c.G) b :=
    rankIn_iff.mpr ⟨c.presented.sub (e.model.trans _ u.high
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hη)),(Ordinal.rank_toZFSet _).trans_lt hη⟩
  obtain ⟨Q,inst,T,C,a,worlds,γ,⟨r⟩,rfl,rfl,rfl⟩ := large
  have hb := hbc.trans hc
  have eq := r.earlier_eq gen kb hb l.prepared.inclusion u.union v.union u.base
  have eq' : (c.G ∩ C.poset) ∩ a.earlier b = c.G ∩ A := by
    rw [← eq]
    ext x
    rw [mem_inter,mem_inter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_sep.mp h.2).1⟩,h.2⟩⟩
  obtain ⟨φ,mon,jump,link⟩ := r.action gen kd kb hd hb l u.union v.union
  exact Iteration.Frame.lift_at_cut r.pres r.model a worlds hd hbc hc r.empty r.tail
    mon jump link (r.low gen kb hb) (r.master_column kb hbc hc) r.realized r.tokens
    r.size r.real gen res.1.1 c.presented.sub (c.presented.partial_mem cuts C.known)
    u.union.model liftSrc l.critical.elem l.graph moves hei
    (by rw [eq']; exact res.2.2.2) lg (e.prefixExtension gen) big.2.1

end PresentedFrame
end
end UniversalDet.Limit
