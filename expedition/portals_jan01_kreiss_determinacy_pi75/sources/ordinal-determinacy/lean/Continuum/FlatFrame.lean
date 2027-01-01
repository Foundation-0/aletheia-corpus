import Continuum.ListLinks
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

def extra (M z : Z) := ∃ k ∈ M, ∃ n ∈ M, (∀ a ∈ k, a ≠ a) ∧ Search.Code.Succ k n ∧
  ∃ x ∈ M, ∃ y ∈ M, ∃ p ∈ M, z = pair n p ∧ p = pair x y

def flatTag (K : Z) := tagSet (fun _ => K) (fun _ => False)
def flatWorld (K M : Z) : Search.Code.Expanded := ⟨M,flatTag K⟩

theorem flat_code : Expressible (fun W (v : Fin 1 → Z) =>
    Extender.Mark W (v 0) ∨ extra W (v 0)) := by
  apply Expressible.disj Extender.mark_code
  unfold extra Search.Code.Succ
  firstOrder

theorem flat_iff (m : ModelsZF M) (s : M ⊆ K) (z : x ∈ M) :
    Extender.Mark M x ∨ extra M x ↔ flatTag K x := by
  rw [Extender.mark_iff m z]
  constructor
  · rintro (⟨n,a,b,rfl,k⟩|⟨k,_,n,_,h,v,a,_,b,l,p,_,rfl,rfl⟩)
    · match n with
      | 0 => exact ⟨0,a,b,rfl,k⟩
      | 1 => exact (notMem_empty _ k).elim
      | _+2 => exact False.elim k
    have eq : k = natZ 0 := by
      simp only [natZ,Nat.cast_zero,Ordinal.toZFSet_zero]
      exact ZFSet.ext fun i => iff_of_false (fun t => h _ t rfl) (notMem_empty i)
    subst k
    exact ⟨1,a,b,by rw [(Search.Code.succ_iff 0 n).mp v],s l⟩
  rintro ⟨n,a,b,rfl,k⟩
  match n with
  | 0 => exact Or.inl ⟨0,a,b,rfl,k⟩
  | 1 =>
    have t := snd_in m.trans z
    refine Or.inr ⟨natZ 0,natZ_mem m 0,natZ 1,natZ_mem m 1,?_,
      (Search.Code.succ_iff 0 _).mpr rfl,a,fst_in m.trans t,b,snd_in m.trans t,_,t,rfl,rfl⟩
    simp only [natZ,Nat.cast_zero,Ordinal.toZFSet_zero]
    exact fun x h => (notMem_empty x h).elim
  | _+2 => exact False.elim k

def flat_language : Language := ⟨.eq 0 0,flat_code.choose⟩

theorem flat_describes (m : ModelsZF M) (s : M ⊆ K) :
    Describes flat_language M (flatWorld K M) :=
  ⟨fun _ h => h,fun _ h => iff_of_true rfl h,
    fun _ h => (flat_code.choose_spec M m.trans (fun _ => False)
      (fun _ => _) (fun _ => h)).trans (flat_iff m s h)⟩

theorem flat_embedding (l : Seed.Link K (rankIn K α) (rankIn K β) κ γ σ)
    (a : Reflected K α) (b : Ω₀ < κ) (r : κ < α) (g : α < γ) :
    Tagged K (fun _ => K) (fun _ => False) κ α β σ := by
  let j : Image (rankIn K α) := ⟨_,l.critical.target.trans,σ,l.critical.elem,
    fun n => l.critical.fixed _ ((Ordinal.natCast_lt_omega0 n).trans b),l.critical.fixed _ b⟩
  refine ⟨l.outer,fun _ h => l.outer.trans _ a.mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr h),
    a.limit,b,r,⟨l.critical.fixed,?_⟩,Small.expanded_map (i := j) (N := flatWorld K)
      (flat_describes l.critical.source (fun _ h => (rankIn_iff.mp h).1))
      (flat_describes l.critical.target (fun _ h => (rankIn_iff.mp h).1))⟩
  rw [l.height]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr g

theorem flat_frame (v : Vopenka Ω) (s : Stage Ω K)
    {B : UniversalDet.Ord → Prop} (p : RankLinks Ω.ord K B)
    (h : ∀ i, B i → Reflected K i) :
    ∃ κ, Limit.Frame Ω.ord (fun _ => K) (fun _ => 0) κ := by
  have t := flat_tower s (Cardinal.isSuccLimit_ord v.1.aleph0_lt.le)
  obtain ⟨κ,z,a,w,k⟩ := p _ t.lim.pos
  refine ⟨κ,t,a,(h _ w).limit,fun _ _ => z,?_⟩
  intro i hi
  obtain ⟨b,l,c,d,r,g,_,y,f,_,_,σ,u⟩ := k i hi
  exact ⟨b,l,d,y,_,σ,flat_embedding u (h _ f) ((h _ w).big s.model) r g,u.graph⟩
end
end CanonicalContinuum.Long
