import Continuum.SupportTables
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

variable {A₁ : ℕ → UniversalDet.Ord → Z} {F₁ R₁ : UniversalDet.Ord → UniversalDet.Ord}
local notation "D₀" => Δ 0
local notation "Good₀" => Limit.Good Ω Δ 0 A₁ F₁

variable {A₂ : ℕ → UniversalDet.Ord → Z} {φ ψ : Form (Fin 1)}
variable {S₁ S₂ : Stages.Series}

variable {s₀ s₁ : Presentation} {B₀ : UniversalDet.Ord → Prop}
variable {r₀ r₁ : Recurrence.Rule} {P₁ P₂ R₂ G₁ G₂ U₁ U₂ : Z}
open UniversalDet.Limit.Family

/-- One family of critical links is used in both sets of tables. The
ordinals bounding smaller prefixes are chosen before the critical links. -/
theorem double_tables (v : Vopenka Ω) (r : GraphStage Ω (Δ 1) D₀ ρ δ) (b : Basis D₀)
    (l : Complete r₀) (u : Complete r₁) (w : System r₀ D₀ S₁) (y : System r₁ D₀ S₂) :
    ∃ B : UniversalDet.Ord → Prop,
      Supports Ω D₀ (presentation w.code) (carrier D₀ S₁) (relation D₀ S₁) B ∧
      Supports Ω D₀ (presentation y.code) (carrier D₀ S₂) (relation D₀ S₂) B := by
  have p := (Cardinal.isSuccLimit_ord v.1.aleph0_lt.le).pos
  obtain ⟨L,a⟩ := (w.cuts v (ready_zero r) p).choose p
  obtain ⟨Y,c⟩ := (y.cuts v (ready_zero r) p).choose p
  let F := fun i => max (tableBound L i) (tableBound Y i)
  have small (i) (_ : i < Ω.ord) : F i < Ω.ord :=
    max_lt (table_small r.ready L i) (table_small r.ready Y i)
  have common := common_links v r (w.prefix_data r.ready) (y.prefix_data r.ready)
    (fun _ => False) (fun _ _ => rfl) small
  let B := paired Ω Δ (Family.labels D₀ S₁) (Family.labels D₀ S₂) F
  have left : OuterOrders (presentation w.code) D₀ (carrier D₀ S₁) (relation D₀ S₁) Ω.ord B :=
    fun i h t => w.orders i h t.1
  have right : OuterOrders (presentation y.code) D₀ (carrier D₀ S₂) (relation D₀ S₂) Ω.ord B :=
    fun i h t => y.orders i h t.2
  exact ⟨B,support_tables v b common left (l.formed w.code) (fun _ t => t.1.reflected)
    L a (fun _ t _ z => (max_lt_iff.mp (t.1.closed _ z)).1),
    support_tables v b common right (u.formed y.code) (fun _ t => t.2.reflected)
    Y c (fun _ t _ z => (max_lt_iff.mp (t.2.closed _ z)).2)⟩

theorem GraphStage.tables (r : GraphStage Ω J K ρ δ) (v : Vopenka Ω)
    (l : Complete r₀) (u : Complete r₁) (w : System r₀ K S₁) (y : System r₁ K S₂) :
    ∃ B : UniversalDet.Ord → Prop,
      Supports Ω K (presentation w.code) (carrier K S₁) (relation K S₁) B ∧
      Supports Ω K (presentation y.code) (carrier K S₂) (relation K S₂) B := by
  have h := r.worlds_eq
  generalize eq : worlds K J = D at h
  have t : D 0 = K := by rw [← eq,worlds,ite_eq_left rfl]
  have b := (link_basis v h).1
  have z := double_tables (S₁ := S₁) (S₂ := S₂) v h b l u
  rw [t] at z
  exact z w y
end
end CanonicalContinuum.Long
