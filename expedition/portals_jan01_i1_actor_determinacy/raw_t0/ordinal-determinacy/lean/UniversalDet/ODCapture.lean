import UniversalDet.PayoffDefinition
import UniversalDet.FinalTransfer

/-!
# From homogeneous set-stage presentations to all OD payoffs

No code for the payoff is assumed in the ground, nor any individual
ordinal definition of a play. The rank is chosen after the ordinal
parameters and the bound on candidate members.
-/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration

/-- Reflecting W ranks presented by homogeneous extensions of D.
Only one cut is needed per finite list of parameters. -/
def Reflecting (D W : Z) :=
  ∀ u ∈ W, ∃ (b : Ord) (P R t G V : Z), b.toZFSet ∈ D ∧
    Base D P R ∧ IsTop P R t ∧ RelativeHomogeneous D P R {t} ∧ Generic D P R G ∧
    Evaluates D V G ∧ ModelsZF V ∧ u ∈ rankIn V b ∧
    Elementary (fun _ => False) (rankIn V b) W id

variable {D W B A X : Z}

theorem capture (m : ModelsZF W) (sub : D ⊆ W)
    (ord : ∀ a : Ord, a.toZFSet ∈ W → a.toZFSet ∈ D)
    (cuts : Reflecting D W) (hb : B ∈ D) (ha : A ⊆ B) (od : OD W A) : A ∈ D := by
  obtain ⟨hA,n,φ,v,hv,ho,eq⟩ := od
  have vd : InModel D v := by
    intro i
    have h := (ho i).toZFSet_rank_eq
    exact h ▸ ord _ (h.symm ▸ hv i)
  obtain ⟨b,P,R,t,G,V,bd,base,ht,hom,gen,ext,vz,hu,e⟩ :=
    cuts _ (m.pair _ (sub hb) _ (tuple_mem m hv))
  have tr := rankIn_trans vz.trans b
  have bx := tr _ hu (show B ∈ ({B,ZFSet.range v} : Z) from mem_pair.mpr (.inl rfl))
  have vx := tr _ hu (show ZFSet.range v ∈ ({B,ZFSet.range v} : Z) from mem_pair.mpr (.inr rfl))
  have vr : InModel (rankIn V b) v :=
    fun i => tr _ vx (mem_range.mpr ⟨i,rfl⟩)
  have inc := ground_in base.model ext (ht.member gen) (base.point ht.1)
  apply ground_capture base ht hom gen ext hb ha (onRank (memberOf φ)) _
    (vd.cons bd)
  intro x hx
  have xr := tr _ bx hx
  exact (memberOf_iff φ v hA eq).symm.trans
    ((Limit.cut_holds e (memberOf φ) _ (vr.cons xr)).symm.trans
      (onRank_iff vz (inc bd) (inc (base.model.trans _ hb hx)) _ _ (fun i => inc (vd i))).symm)

theorem payoff_capture (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W)
    (ord : ∀ a : Ord, a.toZFSet ∈ W → a.toZFSet ∈ D)
    (old : OldPlays D W) (cuts : Reflecting D W)
    (hx : X ∈ D) (ha : IsPayoff W X A) (od : OD W A) : A ∈ D := by
  apply capture m sub ord cuts (d.power _ (d.product d.omega_mem hx)) _ od
  intro p hp
  obtain ⟨x,rfl⟩ := ha.2 _ hp
  exact mem_inter.mpr ⟨mem_powerset.mpr (play_isFunc x).1,
    old X hx x (m.trans _ ha.1 hp)⟩

theorem diagonal {K : Z} {D : Ord → Z} {d : Ord → Ord} {θ κ : Ord}
    (h : DiagonalStage K D d θ κ W)
    (N : NeemanAtExtendibles) (large : UnboundedExtendibles W)
    (generic : ∀ δ, ExtendibleIn W δ → ∃ E, Collapsed W δ E)
    (trees : ∀ δ, ExtendibleIn W δ → HasPairs (D (κ+1)) W (Collapsed W δ))
    (ord : ∀ a : Ord, a.toZFSet ∈ W → a < θ)
    (cuts : Reflecting (D κ) W) :
    FinalWorld W := by
  have lower (a : Ord) (k : a.toZFSet ∈ W) := (h.same _).mp (ord a k)
  refine h.final_of_capture N large generic trees ord ?_
  intro lam hl _ A ha od
  exact payoff_capture h.model.1 ((h.stages κ h.bound).model _ le_rfl) h.inclusion
    lower h.old cuts (lower lam hl) ha od
end
end UniversalDet.Forcing
