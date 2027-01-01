import Continuum.WorldIndex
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

def Specifies (φ : Form (Fin 1)) (V X : Z) :=
  X ∈ V ∧ ∀ x ∈ V, Holds V φ (fun _ => x) ↔ x = X

theorem omega_spec : ∃ φ, ∀ V, ModelsZF V → Specifies φ V omegaZ := by
  obtain ⟨φ,t⟩ := Seed.omega_code (0 : Fin 1)
  exact ⟨φ,fun V m => ⟨m.omega_mem,fun x a =>
    (t V m.trans (fun _ => False) (fun _ => x) (fun _ => a)).trans Seed.omega_iff⟩⟩

theorem succ_spec (φ : Form (Fin 1)) : ∃ ψ, ∀ V, ModelsZF V → ∀ α β : UniversalDet.Ord,
    Specifies φ V α.toZFSet → Next V α β → Specifies ψ V β.toZFSet := by
  have e : Expressible (fun V (v : Fin 1 → Z) =>
      ∃ x ∈ V, Holds V φ (fun _ => x) ∧ Rows.NextTest V x (v 0)) := by
    apply Expressible.bound
    exact (pure_expr φ (fun _ => none)).conj (Rows.next_code _ _)
  obtain ⟨ψ,t⟩ := e
  refine ⟨ψ,?_⟩
  intro V m α β a n
  refine ⟨n.mem,fun x i => (t V m.trans (fun _ => False) (fun _ => x) (fun _ => i)).trans ?_⟩
  constructor
  · rintro ⟨z,p,g,q⟩
    obtain rfl := (a.2 _ p).mp g
    have u := (Listing.ordinal_iff.mp q.1).toZFSet_rank_eq
    have h : x.rank.toZFSet ∈ V := by rwa [u]
    have l : Next V α x.rank := (Rows.next_iff h).mp (by rwa [u])
    exact u.symm.trans (congrArg Ordinal.toZFSet (Rows.next_unique l n))
  rintro rfl
  exact ⟨_,a.1,(a.2 _ a.1).mpr rfl,(Rows.next_iff n.mem).mpr n⟩

theorem widths : ∃ f g, ∀ V, ModelsZF V → ∀ α β, Next V Ω₀ α → Next V α β →
    Specifies f V α.toZFSet ∧ Specifies g V β.toZFSet := by
  obtain ⟨o,k⟩ := omega_spec
  obtain ⟨f,r⟩ := succ_spec o
  obtain ⟨g,s⟩ := succ_spec f
  exact ⟨f,g,fun V m _ _ a b => ⟨r V m _ _ (k V m) a,s V m _ _ (r V m _ _ (k V m) a) b⟩⟩

def bare (K : Z) : Expanded := ⟨K,fun _ => False⟩

theorem world_language (L₀ : Language) (φ : Form (Fin 1)) :
    ∃ L₁ : Language, ∀ (V : Z) (J : Expanded) (I : Z), Setup V J.carrier I →
      Search.Code.Describes L₀ V J → Specifies φ V I →
      Search.Code.Describes L₁ V (bare (world V J.carrier I)) := by
  have e : Expressible (fun V (v : Fin 1 → Z) =>
      ∃ i ∈ V, Holds V φ (fun _ => i) ∧ Inner L₀ V i (v 0)) := by
    apply Expressible.bound
    exact (pure_expr φ (fun _ => none)).conj (inner_code L₀ _ _)
  obtain ⟨ψ,t⟩ := e
  refine ⟨⟨ψ,.pred 0⟩,?_⟩
  intro V J I c h k
  refine ⟨(by change world V J.carrier I ⊆ V; unfold world; exact sep_subset),?_,fun _ _ => Iff.rfl⟩
  intro x v
  refine (t V c.model.trans (fun _ => False) (fun _ => x) (fun _ => v)).trans ?_
  constructor
  · rintro ⟨i,l,p,d⟩
    obtain rfl := (k.2 _ l).mp p
    exact (inner_iff c h v).mp d
  exact fun g => ⟨I,k.1,(k.2 _ k.1).mpr rfl,(inner_iff c h v).mpr g⟩

end
end CanonicalContinuum.Long
