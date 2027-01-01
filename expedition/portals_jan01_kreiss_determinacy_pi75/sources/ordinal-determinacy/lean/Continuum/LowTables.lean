import Continuum.LowScan
namespace CanonicalContinuum.Low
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open CanonicalContinuum.Positions CanonicalContinuum.Algebras
open UniversalDet.Comparison.Hull

theorem small_samples (u : Width.Full D M) (j : M ⊆ V) (p : OldPlays M V) (x : X ∈ D) :
    CountableIn V X ∈ D := by
  rw [same_countable u.outer j p (u.sub x)]
  apply u.closed (u.base.power _ x) (countable_in u.outer (u.sub x))
  intro a i
  obtain ⟨h,k⟩ := countable_parts i
  exact in_space.mpr ⟨k,u.closed x h k⟩

theorem small_tables (u : Width.Full D M) (j : ListsFrom M V τ)
    (z : I ⊆ τ.toZFSet) (i : I ∈ D) (y : Y ∈ D) : Tables D V I Y := by
  refine ⟨i,y,small_samples u j.sub j.plays i,?_,?_⟩
  · rw [Positions.Shared.trace_eq j (u.sub i) z]
    apply u.closed (u.base.power _ i) (trace_mem u.outer (u.sub i))
    intro a h
    obtain ⟨c,s⟩ := trace_iff.mp h
    exact in_space.mpr ⟨s,u.closed i (club_iff.mp c).1.2 s⟩
  rw [Positions.Shared.functions j (u.sub i) z (u.sub y)]
  unfold Long.lists
  rw [← u.power (u.base.product i y)]
  exact Long.lists_mem u.base i y

theorem between (j : D ⊆ H) (k : H ⊆ V) (n : Next D α β) (p : Next V α β) :
    Next H α β :=
  ⟨j n.mem,fun h => p.large (Gap.enlarge h k),fun _ i => Gap.enlarge (n.small _ i) j⟩

theorem mirror (m : ModelsZF M) (r : Reuse.Reflects M ε) (i : α < ε)
    (l : β < ε) (n : Next M α β) : Next (rankIn M ε) α β := by
  have a := in_cut m r i
  have b := in_cut m r l
  have e := (Rows.next_code (0 : Fin 2) 1).transfer r.2.2 r.2.1.trans m.trans ![A₀,β.toZFSet]
    (by intro k; fin_cases k; exact a; exact b)
  exact (Rows.next_iff b).mp (e.mpr ((Rows.next_iff n.mem).mpr n))

theorem names_first : ∃ φ, ∀ H : Z, H.IsTransitive → omegaZ ∈ H →
    ∀ α, Next H Ω₀ α → Long.Specifies φ H α.toZFSet := by
  have e : Expressible (fun V (v : Fin 1 → Z) =>
      ∃ x ∈ V, Seed.Omega x ∧ Rows.NextTest V x (v 0)) := by
    apply Expressible.bound
    exact (Seed.omega_code _).conj (Rows.next_code _ _)
  obtain ⟨ψ,t⟩ := e
  refine ⟨ψ,?_⟩
  intro H m u α n
  refine ⟨n.mem,fun x i => (t H m (fun _ => False) (fun _ => x) (fun _ => i)).trans ?_⟩
  constructor
  · rintro ⟨_,_,g,q⟩
    obtain rfl := Seed.omega_iff.mp g
    have v := (Listing.ordinal_iff.mp q.1).toZFSet_rank_eq
    have h : x.rank.toZFSet ∈ H := by rwa [v]
    have l : Next H Ω₀ x.rank := (Rows.next_iff h).mp (by rwa [v])
    exact v.symm.trans (congrArg Ordinal.toZFSet (Rows.next_unique l n))
  rintro rfl
  exact ⟨_,u,Seed.omega_iff.mpr rfl,(Rows.next_iff n.mem).mpr n⟩

end
end CanonicalContinuum.Low
