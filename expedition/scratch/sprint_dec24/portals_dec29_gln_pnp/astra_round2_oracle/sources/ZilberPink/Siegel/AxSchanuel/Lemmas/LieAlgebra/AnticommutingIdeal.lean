import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

variable {g : ℕ}

private lemma mem_anticommuting_iff {J a : Mat g ℝ} : a ∈ pp J ↔ a * J + J * a = 0 := by
  simp [pp]

private lemma comm_comm (x p q : Mat g ℝ) :
    x * (p * q - q * p) - (p * q - q * p) * x =
      ((x * p - p * x) * q - q * (x * p - p * x)) + (p * (x * q - q * x) - (x * q - q * x) * p) := by
  noncomm_ring

private lemma normal_of_generators (P : Submodule ℝ (Mat g ℝ)) (x : Mat g ℝ)
    (h1 : ∀ p ∈ P, x * p - p * x ∈ P ⊔ commutatorSpan (P : Set (Mat g ℝ)))
    (h2 : ∀ p ∈ P, ∀ q ∈ P, x * (p * q - q * p) - (p * q - q * p) * x ∈ P ⊔ commutatorSpan (P : Set (Mat g ℝ))) :
    Normal x (P ⊔ commutatorSpan (P : Set (Mat g ℝ))) := by
  intro a ha
  let D : Mat g ℝ →ₗ[ℝ] Mat g ℝ := LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x
  have hle : P ⊔ commutatorSpan (P : Set (Mat g ℝ)) ≤ (P ⊔ commutatorSpan (P : Set (Mat g ℝ))).comap D := by
    refine sup_le (fun p hp => by simpa [D] using h1 p hp) (Submodule.span_le.2 ?_)
    rintro _ ⟨p, hp, q, hq, rfl⟩
    simpa [D] using h2 p hp q hq
  simpa [D] using hle ha

private lemma commutator_mem_pp {J c p : Mat g ℝ} (hc : J * c - c * J = 0) (hp : p ∈ pp J) :
    c * p - p * c ∈ pp J := by
  rw [mem_anticommuting_iff] at hp ⊢
  have e : (c * p - p * c) * J + J * (c * p - p * c) =
      c * (p * J + J * p) - (p * J + J * p) * c + (J * c - c * J) * p + p * (J * c - c * J) := by
    noncomm_ring
  rw [e, hp, hc]
  simp

private lemma commute_commutator_of_mem_pp {J d p : Mat g ℝ} (hd : d ∈ pp J) (hp : p ∈ pp J) :
    J * (d * p - p * d) - (d * p - p * d) * J = 0 := by
  rw [mem_anticommuting_iff] at hd hp
  have e : J * (d * p - p * d) - (d * p - p * d) * J =
      (d * J + J * d) * p - d * (p * J + J * p) - (p * J + J * p) * d + p * (d * J + J * d) := by
    noncomm_ring
  rw [e, hd, hp]
  simp

private lemma normal_of_commuting {J c : Mat g ℝ} {L : Submodule ℝ (Mat g ℝ)}
    (hc : J * c - c * J = 0) (hcL : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L) :
    Normal c ((L ⊓ pp J) ⊔ commutatorSpan ((L ⊓ pp J : Submodule ℝ _) : Set (Mat g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L ⊓ pp J := fun p hp =>
    ⟨hcL p hp, commutator_mem_pp hc hp.2⟩
  refine normal_of_generators _ c (fun p hp => Submodule.mem_sup_left (hP p hp)) ?_
  intro p hp q hq
  rw [comm_comm]
  exact Submodule.mem_sup_right (add_mem (Submodule.subset_span ⟨_, hP p hp, q, hq, rfl⟩)
    (Submodule.subset_span ⟨p, hp, _, hP q hq, rfl⟩))

private lemma normal_of_anticommuting {J d : Mat g ℝ} {L : Submodule ℝ (Mat g ℝ)}
    (hL : ∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) (hd : d ∈ L ⊓ pp J) :
    Normal d ((L ⊓ pp J) ⊔ commutatorSpan ((L ⊓ pp J : Submodule ℝ _) : Set (Mat g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, ∀ q ∈ L ⊓ pp J,
      (d * p - p * d) * q - q * (d * p - p * d) ∈ L ⊓ pp J := fun p hp q hq =>
    ⟨hL _ (hL d hd.1 p hp.1) q hq.1, commutator_mem_pp (commute_commutator_of_mem_pp hd.2 hp.2) hq.2⟩
  refine normal_of_generators _ d
    (fun p hp => Submodule.mem_sup_right (Submodule.subset_span ⟨d, hd, p, hp, rfl⟩)) ?_
  intro p hp q hq
  rw [comm_comm, ← neg_sub ((d * q - q * d) * p)]
  exact Submodule.mem_sup_left (sub_mem (hP p hp q hq) (hP q hq p hp))

theorem anticommuting_part_ideal : A5 := by
  intro g J L hJ hL hN
  constructor
  · exact normal_of_commuting (sub_self _) (fun p hp => hN p hp.1)
  · intro b hb
    have h1 : J * (J * b) = -b := by rw [← mul_assoc, hJ, neg_one_mul]
    have h2 : b * J * J = -b := by rw [mul_assoc, hJ, mul_neg_one]
    have h3 : J * b * J * J = -(J * b) := by rw [mul_assoc, hJ, mul_neg_one]
    have h4 : J * (J * b * J) = -(b * J) := by
      rw [← mul_assoc, ← mul_assoc, hJ, neg_one_mul, neg_mul]
    have heL : b + J * b * J ∈ L := by
      have e : b + J * b * J = (-2⁻¹ : ℝ) • (J * (J * b - b * J) - (J * b - b * J) * J) := by
        rw [mul_sub, sub_mul, h1, h2, ← mul_assoc]
        module
      rw [e]
      exact L.smul_mem _ (hN _ (hN b hb))
    have heP : b + J * b * J ∈ L ⊓ pp J := by
      refine ⟨heL, mem_anticommuting_iff.2 ?_⟩
      rw [add_mul, mul_add, h3, h4]
      abel
    have hcL : b - J * b * J ∈ L := by
      have e : b - J * b * J = b + b - (b + J * b * J) := by abel
      rw [e]
      exact sub_mem (add_mem hb hb) heL
    have hcJ : J * (b - J * b * J) - (b - J * b * J) * J = 0 := by
      rw [mul_sub, sub_mul, h3, h4]
      abel
    have hc := normal_of_commuting hcJ (fun p hp => hL _ hcL p hp.1)
    have he := normal_of_anticommuting hL heP
    intro a ha
    have e : b * a - a * b = (2⁻¹ : ℝ) • (((b - J * b * J) * a - a * (b - J * b * J)) +
        ((b + J * b * J) * a - a * (b + J * b * J))) := by
      simp only [sub_mul, add_mul, mul_sub, mul_add]
      module
    rw [e]
    exact Submodule.smul_mem _ _ (add_mem (hc a ha) (he a ha))

end SiegelZilberPink.AxSchanuelOnArc
