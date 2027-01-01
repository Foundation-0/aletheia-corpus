import Erdos1183.CleanMachinePrice

/-!
The finite product comparison for a complete ledger of overwritten
gates. Backward closure is checked at consecutive prefixes. This
also supports a fixed reading map, including selected keys at each
column and any requested exterior data.
-/
namespace Erdos1183.Near.Schedule.Machine
open Finset Law
open scoped Classical
noncomputable section

variable {α τ β : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  [Fintype α] [Fintype τ] [∀ t h, Fintype (κ t h)]
  {M : Machine α τ κ U} {L : List Slot} {base μ ρ : Law (Store α κ U)}
  {π : List Slot → Store α κ U → β} {v : Slot → ℕ} {c : ℝ}

def Closure (π : List Slot → Store α κ U → β) (v : Slot → ℕ) (L : List Slot) :=
  ∀ P g S, L = P ++ g::S → ReadsAt g (π P) (π (P ++ [g])) (v g)

def reference (M : Machine α τ κ U) (ρ : Law (Store α κ U)) (L : List Slot) :=
  L.foldl (fun ν g => M.prior g ν) ρ

def bill (M : Machine α τ κ U) (v : Slot → ℕ) (L : List Slot) :=
  (L.map fun g => M.factor g (v g)).prod

theorem Trace.dominates (tr : M.Trace base L μ) (hr : Closure π v L)
    (hd : Dominates base ρ Set.univ (π []) c) :
    Dominates μ (M.reference ρ L) Set.univ (π L) (M.bill v L * c) := by
  induction tr with
  | start => simpa only [reference,List.foldl_nil,bill,List.map_nil,List.prod_nil,one_mul] using hd
  | @next P g μ ν tr hg hok hc hdraw ih =>
    have hp : Closure π v P := by
      intro Q a S he
      exact hr Q a (S ++ [g]) (by simp [he,List.append_assoc])
    have hlast := hr P g [] rfl
    have h := hdraw.dominates hok hlast (ih hp)
    have he : M.reference ρ (P ++ [g]) = M.prior g (M.reference ρ P) := by
      simp [reference]
    have hb : M.bill v (P ++ [g]) = M.factor g (v g) * M.bill v P := by
      simp [bill,mul_comm]
    rwa [he,hb,mul_assoc]

theorem Trace.fixed (tr : M.Trace base L μ) {σ : Store α κ U → β}
    (hr : ∀ g ∈ L, ReadsAt g σ σ (v g))
    (hd : Dominates base ρ Set.univ σ c) :
    Dominates μ (M.reference ρ L) Set.univ σ (M.bill v L * c) := by
  refine tr.dominates (π := fun _ => σ) ?_ hd
  intro P g S he
  exact hr g (by simp [he])

end
end Erdos1183.Near.Schedule.Machine
