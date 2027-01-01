import Continuum.PrefixDefinition
namespace CanonicalContinuum.Referee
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
variable {s₀ : Forcing.Presentation} {π τ : Z → Prop}
local notation "V₂" => extension K G

/-- Reflection with ordinal-definable set orders. No choice of top
condition has to be definable. -/
def Windows (K B : Z) :=
  ∀ x ∈ B, ∃ (β : UniversalDet.Ord) (P R t G : Z), β.toZFSet ∈ K ∧
    Base K P R ∧ OD K P ∧ OD K R ∧ IsTop P R t ∧ RelativeHomogeneous K P R {t} ∧
    Generic K P R G ∧ ModelsZF (extension K G) ∧ x ∈ rankIn (extension K G) β ∧
    Elementary (fun _ => False) (rankIn (extension K G) β) B id

theorem windows (u : Presented s₀ U K G P R) (cuts : CofinalCuts s₀ K G P R) :
    Windows K V₂ := by
  intro x hx
  have m := u.union.model
  obtain ⟨n,hn,en⟩ := (eval_extension _ _ _).mp hx
  obtain ⟨β,hβ,A,S,t,h,k⟩ := cuts _ (m.rankOrdinal hn)
  obtain ⟨_,eq,e,_⟩ := u.result h k
  obtain ⟨a,b⟩ := prefix_def m h
  refine ⟨β,A,S,t,G ∩ A,h.high,⟨m,h.base⟩,od_iff.mpr a,od_iff.mpr b,h.top,h.hom,
    u.prefix_generic h,k.model,?_,?_⟩
  · change x ∈ rankIn (PrefixWorld K G A) β
    rw [eq]
    exact rankIn_iff.mpr ⟨hx,en ▸ ((val_rank G n).trans_lt hβ)⟩
  change Elementary _ (rankIn (PrefixWorld K G A) β) _ _
  rwa [eq]

theorem windows_down (m : ModelsZF K) (b : ModelsZF B) (sub : K ⊆ B) (c : Windows K B)
    (o : ∀ y : Z, y.IsOrdinal → τ y) (w : ∀ y ∈ B, π y → Def K τ y)
    (y : Def K τ Y) (incl : A ⊆ Y) (a : Class B π A) : Def K τ A := by
  obtain ⟨_,φ,v,hv,j,k⟩ := Pred.unpack (S := fun x => x ∈ A) a
  have vd : InModel K v := fun i => (w _ (hv i) (j i)).1
  obtain ⟨β,P,R,t,G,bd,base,p,r,ht,hom,gen,mz,hu,e⟩ :=
    c _ (b.pair _ (sub y.1) _ (tuple_mem b hv))
  have tr := rankIn_trans mz.trans β
  have bx := tr _ hu (show Y ∈ ({Y,ZFSet.range v} : Z) from mem_pair.mpr (.inl rfl))
  have vx := tr _ hu (show ZFSet.range v ∈ ({Y,ZFSet.range v} : Z) from mem_pair.mpr (.inr rfl))
  have vr : InModel (rankIn (extension K G) β) v := fun i => tr _ vx (mem_range.mpr ⟨i,rfl⟩)
  have inc := base.ground gen
  have z : ∀ i, Def K τ (bindVar β.toZFSet v i) := by
    rintro (_|i)
    · exact parameter bd (o _ (isOrdinal_toZFSet _))
    exact w _ (hv i) (j i)
  have d := (verdict_pred m ((od_iff.mp p).enlarge o)
    ((od_iff.mp r).enlarge o) (onRank φ)).constants z
  apply Class.capture m _ y.1 incl
  apply (Pred.conj y.members d).change
  intro u h
  have hx := h ()
  have l (i : u () ∈ Y) : Verdict K P R (onRank φ)
      (bindVar (u ()) (bindVar β.toZFSet v)) ↔ u () ∈ A :=
    (verdict_iff base ht hom gen _ _ ((vd.cons bd).cons hx)).trans
      ((onRank_iff mz (inc bd) (inc hx) φ v (fun j => inc (vd j))).trans
        ((Limit.cut_holds e φ _ (vr.cons (tr _ bx i))).trans (k _ (sub hx))))
  exact ⟨fun g => (l g.1).mp g.2,fun g => ⟨incl g,(l (incl g)).mpr g⟩⟩

end
end CanonicalContinuum.Referee
