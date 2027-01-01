import Continuum.StartRule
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

section
variable {Q : Type*} [Preorder Q] {T₁ : Iteration.Frame UniversalDet.Ord Q Z Z}
    {C₀ : Frame.Coding M T₁} {a₀ : Frame.Alphabet C₀} {t₀ : Q}

theorem initial_step (d : Frame.Staged a₀ S₁ H) (e : Frame.Levels C₀ S₁)
    (top : ∀ i < T₁.endPt, T₁.read t₀ i = ∅) (z : T₁.endPt = 0)
    (s : Seed.Supply M) (k : Rows.Level M κ) (spec : ∀ Y ∈ M, startAt φ M Y ↔ Y = Λ) :
    ∃ x : Data, x.P = C₀.poset ∧ x.R = a₀.relation ∧
      Success M S₁ T₁.endPt (C₀.code t₀) x ∧
      ∀ Y ∈ M, proposal φ M (C₀.code t₀) C₀.poset a₀.relation Y ↔ Y = x.code := by
  have level (G) (g : Forcing.Generic M C₀.poset a₀.relation G) :
      Rows.Level (extension M G) κ := by
    have h := d.base
    rw [Frame.empty_stage d.pres a₀ z t₀] at h g
    rwa [one_extension h g]
  obtain ⟨B,⟨b,choice⟩,unique⟩ := d.choose e top s level
  have pos := Ordinal.omega0_pos.trans k.infinite
  have mem := k.cardinal.1
  obtain ⟨eq,lt⟩ := d.choice_result e top mem pos b choice
  have ht := Frame.groundTop d.pres a₀ top
  have high := d.ctx.model.rankOrdinal b
  obtain ⟨U,⟨hu,r⟩,u⟩ := UniversalDet.Row.unique d.base ht d.ctx.count high
  let x : Data := ⟨C₀.poset,a₀.relation,κ,B.rank,U⟩
  have ch : Seed.Chosen M C₀.poset a₀.relation (C₀.code t₀) Λ B.rank.toZFSet :=
    by rwa [eq]
  refine ⟨x,rfl,rfl,⟨⟨d.base,d.ctx.count,mem,high,pos⟩,ht,hu,r,ch,level,?_,?_,lt⟩,?_⟩
  · exact fun _ h => (not_lt_of_ge bot_le (h.trans_eq z)).elim
  · exact fun i h => (not_lt_of_ge bot_le ((Order.lt_succ i).trans_eq (h.trans z))).elim
  intro Y _
  constructor
  · rintro ⟨K,hk,D,hd,V,hv,v,a,w,rfl⟩
    obtain rfl := (spec _ hk).mp v
    have h := (unique D ⟨hd,a⟩).trans eq.symm
    subst D
    rw [u V ⟨hv,w⟩]
    rfl
  rintro rfl
  exact ⟨_,mem,_,high,_,hu,(spec _ mem).mpr rfl,ch,r,rfl⟩
end

theorem layer_step (φ : Form (Fin 1)) (d : Layer M S₁ i₁ H P R) (b : Basis M)
    (old : ∀ j < i₁, Success M S₁ j ∅ (S₁ j)) :
    ∃ x : Data, x.P = P ∧ x.R = R ∧ Success M S₁ i₁ ∅ x ∧
      RelativeHomogeneous M P R {∅} ∧
      Recurrence.Single (iteration φ) M ∅ i₁.toZFSet H x.code := by
  by_cases h : i₁ = 0
  · obtain ⟨C,a,w,p,r,cuts,code⟩ := modelsLayer M d old
    have cut : ∀ j ∈ C.cuts, Stages.Cut M S₁ j := fun _ q => ((cuts _).mp q).2
    have e := Frame.Levels.of_success cut old
    have k : C.code d.top = ∅ := code d.top
    have hom := w.homogeneous e d.top_empty
    rw [p,r,k] at hom
    obtain ⟨κ,l,v⟩ := level_exists φ b.model b.dc
    obtain ⟨x,c,t,s,j⟩ := initial_step w e d.top_empty h b.supply l v
    rw [k] at s j
    rw [p,r] at j
    have ok (Y) (y : Y ∈ M) : iteration φ M ∅ i₁.toZFSet H Y ↔ Y = x.code := by
      rw [iteration_iff d,proposed,vacant_iff,and_iff_right h]
      exact or_iff_left (fun w => w.1 h) |>.trans (j _ y)
    exact ⟨x,c.trans p,t.trans r,s,hom,(ok _ s.code_mem).mpr rfl,fun _ y => (ok _ y).mp⟩
  obtain ⟨x,f,k,l⟩ := d.success b (modelsLayer M) old
  have e (Y) : iteration φ M ∅ i₁.toZFSet H Y ↔ StepValue M H i₁.toZFSet P R ∅ Y := by
    rw [iteration_iff d,proposed,vacant_iff]
    simp only [h,false_and,not_false_eq_true,true_and,false_or]
  exact ⟨x,f.1,f.2.1,k,l,(e _).mpr f.2.2.2.1,fun _ y w => f.result y ((e _).mp w)⟩
end
end CanonicalContinuum.Long
