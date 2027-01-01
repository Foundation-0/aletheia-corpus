import Continuum.BootLayer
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
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {φ : Form (Fin 1)} {S₁ : Stages.Series} {i₁ j₁ : UniversalDet.Ord}
open UniversalDet.Stages

def stages (φ : Form (Fin 1)) (M : Z) : Series :=
  fun i => unrecord (Recurrence.process (iteration φ) M ∅ i.toZFSet)

structure BuiltAt (φ : Form (Fin 1)) (M : Z) (i : UniversalDet.Ord) : Prop where
  coded : Recurrence.process (iteration φ) M ∅ i.toZFSet = (stages φ M i).code
  valid : Stages.Success M (stages φ M) i ∅ (stages φ M i)
  law : Identifies M (stages φ M) i (stages φ M i).P (stages φ M i).R
  hom : RelativeHomogeneous M (stages φ M i).P (stages φ M i).R {∅}

theorem earlier_stages (b : Basis M) (cnt : (M : Set Z).Countable)
    (a : A₀ ∈ M) (old : ∀ j < α, BuiltAt φ M j) : Prior M (stages φ M) α :=
  ⟨⟨b.model,cnt,a,fun _ l => (old _ l).valid.ctx,fun _ l => (old _ l).valid.terms⟩,
    fun _ l => (old _ l).law⟩

theorem stage_table (b : Basis M) (a : A₀ ∈ M) (old : ∀ j < α, BuiltAt φ M j) :
    Table M (stages φ M) α (graphOn A₀ (Recurrence.process (iteration φ) M ∅)) := by
  refine ⟨(Recurrence.graph (iteration_code φ) b.model b.model.empty (isOrdinal_toZFSet _) a).1,?_⟩
  intro j h y
  rw [pair_graphOn,and_iff_right (Ordinal.toZFSet_mem_toZFSet_iff.mpr h),(old _ h).coded]

theorem built_at (φ : Form (Fin 1)) (b : Basis M) (cnt : (M : Set Z).Countable)
    (a : A₀ ∈ M) : BuiltAt φ M α := by
  induction α using WellFoundedLT.induction with
  | ind i ih =>
    have old (j) (lt : j < i) := ih j lt (b.model.trans _ a (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))
    have d := Layer.build (earlier_stages b cnt a old) (stage_table b a old)
    obtain ⟨x,p,r,h,k,q⟩ := layer_step φ d b (fun _ l => (old _ l).valid)
    have eq := Recurrence.process_eq (iteration_code φ) b.model b.model.empty
      (isOrdinal_toZFSet _) a h.code_mem q
    have val : stages φ M i = x := by rw [stages,eq,unrecord_code]
    refine ⟨by rw [val]; exact eq,by rwa [val],?_,?_⟩
    · rw [val,p,r]
      exact d.ident
    rwa [val,p,r]

theorem first_bound (b : Basis M) (cnt : (M : Set Z).Countable)
    (s : Specifies φ M Λ) (l : Rows.Level M κ) : (stages φ M 0).γ = κ := by
  have a : (0 : UniversalDet.Ord).toZFSet ∈ M := by rw [Ordinal.toZFSet_zero]; exact b.model.empty
  have old (j) (lt : j < (0 : UniversalDet.Ord)) : BuiltAt φ M j := (not_lt_of_ge bot_le lt).elim
  have d := Layer.build (earlier_stages b cnt a old) (stage_table b a old)
  obtain ⟨x,_,_,h,_,g⟩ := layer_step φ d b (fun _ i => (old _ i).valid)
  have eq := Recurrence.process_eq (iteration_code φ) b.model b.model.empty
    (isOrdinal_toZFSet _) a h.code_mem g
  rw [stages,eq,unrecord_code]
  rcases (iteration_iff d).mp g.1 with ⟨_,K,k,D,_,U,_,c,_,_,e⟩|⟨n,_⟩
  · exact Ordinal.toZFSet_injective ((record_inj e).2.2.1.trans ((level_specified b.model s l k).mp c))
  exact (n (vacant_iff.mpr rfl)).elim
end
end CanonicalContinuum.Long
