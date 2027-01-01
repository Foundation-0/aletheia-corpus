import Continuum.WorldLanguage
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I

theorem subset : world V J I ⊆ V := by unfold world; exact sep_subset

theorem part_in (a : A₀ ∈ V) : part V J I α ⊆ world V J I :=
  fun _ h => in_world.mpr ⟨_,a,h⟩

theorem rank_capture (c : Setup V J₀ I) (h : Search.Code.Describes L₀ V E₀)
    (a : A₀ ∈ V) : ∃ β : UniversalDet.Ord, β.toZFSet ∈ V ∧
      rankIn K₀ α = rankIn (part V J₀ I β) α := by
  obtain ⟨β,b,t⟩ := capture c h (c.model.rank_mem a)
  refine ⟨_,b,?_⟩
  ext x
  rw [rankIn_iff,rankIn_iff]
  exact and_congr_left fun k => ⟨fun u => t _ (rankIn_iff.mpr ⟨subset u,k⟩) u,fun u => part_in b u⟩

theorem rank_internal (c : Setup V J₀ I) (h : Search.Code.Describes L₀ V E₀)
    (a : A₀ ∈ V) : rankIn K₀ α ∈ K₀ := by
  obtain ⟨_,k,e⟩ := rank_capture c h a
  rw [e]
  exact part_in k ((c.zf k).rank_mem (c.ordinals k a))

theorem definitions (c : Setup V J₀ I) (h : Search.Code.Describes L₀ V E₀) :
    Levy.Definitions V K₀ := by
  intro δ a B t
  obtain ⟨β,b,p⟩ := in_world.mp (rank_internal c h a)
  have m := c.zf b
  exact part_in b (Construct.definable_in m p m.empty t)

theorem powers (c : Setup V J₀ I) (h : Search.Code.Describes L₀ V E₀)
    (a : A ∈ K₀) : A.powerset ∩ K₀ ∈ K₀ := by
  obtain ⟨β,b,t⟩ := capture c h (c.model.power _ (subset a))
  have e : A.powerset ∩ K₀ = A.powerset ∩ part V J₀ I β := by
    ext x
    rw [mem_inter,mem_inter]
    exact and_congr_right fun l =>
      ⟨fun v => t _ (mem_inter.mpr ⟨l,subset v⟩) v,fun v => part_in b v⟩
  rw [e]
  exact part_in b ((c.zf b).power _
    (t _ (mem_inter.mpr ⟨mem_powerset.mpr (fun _ j => j),subset a⟩) a))

theorem model {φ : Form (Fin 1)}
    (c : Setup V J₀ I) (h : Search.Code.Describes L₀ V E₀) (s : Specifies φ V I) :
    ModelsZF K₀ := by
  obtain ⟨L₁,r⟩ := world_language L₀ φ
  have l := r V E₀ I c h s
  have z : Ordinal.toZFSet (0 : UniversalDet.Ord) ∈ V := by simpa using c.model.empty
  have w : omegaZ ∈ K₀ := c.world_ord c.model.omega_mem
  refine ⟨c.world_tr,by simpa using c.world_ord z,?_,?_,fun _ a => powers c h a,
    omegaZ_eq ▸ w,Levy.separates c.model l c.world_tr (definitions c h),
    Levy.replaces c.model l c.world_tr (definitions c h)⟩
  · intro a ha b hb
    obtain ⟨β,i,t⟩ := capture c h (c.model.pair _ (subset ha) _ (subset hb))
    exact part_in i ((c.zf i).pair _ (t _ (mem_pair.mpr (.inl rfl)) ha)
      _ (t _ (mem_pair.mpr (.inr rfl)) hb))
  intro a ha
  obtain ⟨_,i,t⟩ := in_world.mp ha
  exact part_in i ((c.zf i).union _ t)

def listModel (V : Z) (ρ : UniversalDet.Ord) := world V (Berkeley.N V).carrier ρ.toZFSet

theorem zf (m : ModelsZF V) (a : Next V Ω₀ α) (b : Next V α β) :
    ModelsZF (listModel V α) ∧ ModelsZF (listModel V β) := by
  obtain ⟨_,_,p⟩ := widths
  obtain ⟨f,g⟩ := p _ m _ _ a b
  exact ⟨model (auxiliary m a.mem) (Berkeley.describes m) f,
    model (auxiliary m b.mem) (Berkeley.describes m) g⟩

end
end CanonicalContinuum.Long
