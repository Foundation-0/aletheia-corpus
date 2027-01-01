import Erdos1183.TreeContract

/-! One finite trial. The conditional laws, alphabet and test catalogue
may all depend on the ambient length N. The upper constants and the
dyadic profile stay fixed when passing to the asymptotic statement. -/

namespace Erdos1183.Tree
open Finset Address Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {β κ Ω ι Θ : Type} [Fintype Ω] [Fintype Θ]
    {B N L N₀ : ℕ} {F : Profile B} {D R H K : ℝ}

structure Uniform (F : Profile B) (L : ℕ) (D R H K : ℝ) : Prop where
  positive : 0 < B
  raised : F.floor (exponent B) ≤ L
  rate : (2:ℝ)^L ≤ K
  local_nn : 0 ≤ D
  root_nn : 0 ≤ R
  panel_nn : 0 ≤ H

noncomputable def Catalogue.current (F : Profile B) (N L : ℕ) (e₀ : ℕ → ℕ)
    (word : Θ → Ω → ℕ → Bool) (base : Θ → Ω → ℕ → ℕ → ℝ)
    (θ : Θ) (ω : Ω) (x n : ℕ) :=
  base θ ω x n + F.extra e₀ N L (exponent B) (word θ) ω x n

structure Trial (F : Profile B) (L N : ℕ) (D R H K : ℝ)
    (β κ Ω ι Θ : Type) [Fintype Ω] [Fintype Θ] where
  ν : Law Θ
  law : Θ → Law Ω
  word : Θ → Ω → ℕ → Bool
  e₀ : ℕ → ℕ
  cat : Θ → Catalogue β κ Ω ι
  price : Θ → β → ℝ
  quick : Θ → Address → Finset β
  base : Θ → Ω → ℕ → ℕ → ℝ
  nn : ∀ θ ω x n, 0 ≤ base θ ω x n
  budget : Defect.Budget ν law base N D
  charged : ∀ θ, 0 < ν.mass θ → ∀ ω, 0 < (law θ).mass ω →
    F.Charged e₀ N L (word θ ω) (base θ ω)
  supplied : ∀ θ, F.Supplied e₀ N L (law θ) (word θ)
  projected : ∀ θ, (cat θ).Projection F N L
  funded : ∀ θ, (cat θ).Funded F (price θ) (quick θ)
  lists : ∀ θ, ((cat θ).system F).Supported (law θ) (price θ)
  roots : ∀ θ x, x ≤ N → ∀ n, 0 < n → n ≤ N+1 →
    (∑ b ∈ (cat θ).tests (root x n), price θ b) * n^(exponent B+4) ≤ R
  contracts : ∀ θ, 0 < ν.mass θ → ∀ ω, 0 < (law θ).mass ω →
    Contract F (cat θ) e₀ N L ω (word θ ω)
      (Catalogue.pay cat F N (exponent B)
        (Catalogue.current F N L e₀ word base) θ ω) H K

theorem Trial.good (s : Trial F L N D R H K β κ Ω ι Θ)
    (u : Uniform F L D R H K) :
    GoodWord N (2*H) (K+1) (2*(D+8+2*(R+1)+1)) := by
  have backed : Catalogue.Backed F s.law s.cat s.price s.quick N (exponent B) R :=
    ⟨F.exponent_le,s.funded,s.lists,s.roots⟩
  have hk : 0 ≤ K := le_trans (by positivity) u.rate
  have hd : 0 ≤ D+8 := add_nonneg u.local_nn (by norm_num)
  let fee := Catalogue.current F N L s.e₀ s.word s.base
  have hf : ∀ θ ω x n, 0 ≤ fee θ ω x n :=
    fun _ _ _ _ => add_nonneg (s.nn _ _ _ _) (F.extra_nn _ _ _ _ _ _ _ _)
  have hb : Defect.Budget s.ν s.law fee N (D+8) :=
    s.budget.plus (Profile.row_budget s.supplied u.positive u.raised)
  refine backed.good (word := s.word) u.root_nn u.panel_nn hk hd hf hb ?_
  intro θ ht ω hw
  have hh (x n : ℕ) : fee θ ω x n ≤ Catalogue.pay s.cat F N (exponent B) fee θ ω x n :=
    le_add_of_nonneg_right (Defect.root_nn _ _ _ _ _ _ _)
  exact (s.contracts θ ht ω hw).handles (s.projected θ)
    ((s.charged θ ht ω hw).covers (s.nn θ ω) hh)
    (fun x n => (hf θ ω x n).trans (hh x n)) u.raised u.rate

def Available (F : Profile B) (L N : ℕ) (D R H K : ℝ) :=
  ∃ (β κ Ω ι Θ : Type) (_ : Fintype Ω) (_ : Fintype Θ),
    Nonempty (Trial F L N D R H K β κ Ω ι Θ)

open Asymptotics Filter

theorem Uniform.theta (u : Uniform F L D R H K)
    (h : ∀ N ≥ N₀, Available F L N D R H K) :
    (fun n : ℕ => (Erdos1183.f n : ℝ)) =Θ[atTop] erdos_1183.parts.i.answer := by
  have hh := u.panel_nn
  have hk : 0 ≤ K := le_trans (by positivity) u.rate
  refine theta_of_good (N₀ := N₀) (D := 2*(D+8+2*(R+1)+1)) (H := 2*H) (K := K+1)
    (by positivity) (by positivity) ?_
  intro N hn
  obtain ⟨β,κ,Ω,ι,Θ,i,j,⟨s⟩⟩ := h N hn
  exact s.good u

end Erdos1183.Tree
