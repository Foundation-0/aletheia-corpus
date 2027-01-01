import UniversalDet.SearchLedger
import UniversalDet.CofinalCuts

/-!
# Ground capture for the canonical model

After comparing ordinal sets it is unnecessary to compare two full
constructibility hierarchies. Each member has a uniform definition
from an ordinal set over the expanded canonical structure. Ground
capture at a reflecting homogeneous cut works with that parameter
and the previously captured lower-rank elements.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing
variable {D W B A U G P R : Z} {N : Z → Expanded} {L : Language} {s : Presentation}

def test (L : Language) (ψ : Form (Fin 2)) : Form (Option (Fin 1)) :=
  Search.Code.rename ![none,some 0] (L.formula ψ)

theorem test_iff {S x : Z} {ψ : Form (Fin 2)}
    (b : Small.Inner W N L) (d : Defined (N W) A S ψ) (hx : x ∈ W) :
    Holds W (test L ψ) (bindVar x (fun _ => S)) ↔ x ∈ A := by
  have eq : (bindVar x (fun _ : Fin 1 => S)) ∘ ![none,some 0] = twoVars x S := by
    funext i; fin_cases i <;> rfl
  unfold test Holds
  rw [Search.Code.sat_rename,eq]
  exact (Language.test_iff b.describes ψ hx (b.describes.sub d.2.1)).trans
    (d.test b.zf.trans x)

theorem capture {S : Z} {φ : Form (Option (Fin 1))}
    (m : ModelsZF W) (sub : D ⊆ W) (cuts : Reflecting D W)
    (hb : B ∈ D) (ha : A ⊆ B) (hs : S ∈ D)
    (defn : ∀ x ∈ B, x ∈ A ↔ Holds W φ (bindVar x (fun _ => S))) : A ∈ D := by
  obtain ⟨b,P,R,t,G,V,bd,base,ht,hom,gen,ext,vz,hu,e⟩ :=
    cuts _ (m.pair _ (sub hb) _ (sub hs))
  have tr := rankIn_trans vz.trans b
  have bx := tr _ hu (show B ∈ ({B,S} : Z) from mem_pair.mpr (.inl rfl))
  have sx := tr _ hu (show S ∈ ({B,S} : Z) from mem_pair.mpr (.inr rfl))
  have inc := ground_in base.model ext (ht.member gen) (base.point ht.1)
  let v := fun _ : Fin 1 => S
  have hv : InModel D v := fun _ => hs
  apply ground_capture base ht hom gen ext hb ha (onRank φ) _ (hv.cons bd)
  intro x hx
  have xr := tr _ bx hx
  have vs : InModel (rankIn V b) v := fun _ => sx
  exact (defn x hx).trans ((Limit.cut_holds e φ _ (vs.cons xr)).symm.trans
    (onRank_iff vz (inc bd) (inc (base.model.trans _ hb hx)) _ v (fun _ => inc hs)).symm)

theorem carrier_subset (d : ModelsZF D) (m : ModelsZF W) (sub : D ⊆ W)
    (ord : ∀ a : Ord, a.toZFSet ∈ W → a.toZFSet ∈ D) (cuts : Reflecting D W)
    (b : Small.Canonical W N L) (sets : ∀ S, Small.OrdSet (N W).carrier S → S ∈ D) :
    (N W).carrier ⊆ D := by
  intro x hx
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    obtain ⟨S,hs,ψ,hψ⟩ := b.parameter x hx
    have hr := d.rank_mem (ord _ (m.rankOrdinal (b.describes.sub hx)))
    have into : x ⊆ rankIn D x.rank :=
      fun y hy => rankIn_iff.mpr ⟨ih _ hy (b.zf.trans _ hx hy),rank_lt_of_mem hy⟩
    exact capture (φ := test L ψ) m sub cuts hr into (sets _ hs)
      fun _ hy => (test_iff b.toInner hψ (sub (d.trans _ hr hy))).symm

theorem subset (u : Presented s U D G P R) (c : CofinalCuts s D G P R)
    (b : Small.Canonical (extension D G) N L)
    (sets : ∀ S, Small.OrdSet (N (extension D G)).carrier S → S ∈ D) :
    (N (extension D G)).carrier ⊆ D :=
  carrier_subset u.union.model (u.model c).1 u.sub (fun _ => u.ordinals)
    (u.reflect c) b sets

end
end UniversalDet.Successor
