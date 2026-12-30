import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.BlockLift MvPolynomial

namespace LiftAtPoints

variable {p : ℕ} [Fact p.Prime]

theorem frobIter_intCast {S : Type} [CommRing S] (i : ℕ) (z : ℤ) :
    frobIter p i (z : WittVector p S) = z :=
  Function.iterate_fixed (map_intCast _ z) i

theorem value_at_integerPoint {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A E : Type} [Field K] [CommRing A]
    [Algebra K A] [Ring E] [Algebra K E] {t : Mon (blockOrder dep) →₀ E} {f : A →ₐ[K] E} {n : Var dep → ℕ → A} {M : ℕ}
    (h : ∀ x : Pt p (Var dep) K, val t x =
      f (∏ β, ∏ i ∈ Finset.range M, truncArtinHassePairing c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobIter p i (x β))) (n β i)))
    (z : Var dep → ℤ) :
    val t (auxiliaryPoint p K z) = f (∏ β, ∏ i ∈ Finset.range M, truncArtinHassePairing c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  rw [h]
  refine congrArg f (Finset.prod_congr rfl fun β _ => Finset.prod_congr rfl fun i _ => ?_)
  rw [auxiliaryPoint, frobIter_intCast, map_intCast]

theorem aeval_character {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (ν : ι → ℕ → A) (y : Pt p ι K) :
    aeval (fun β : Var dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (character dep c K y) =
      ∏ β : Var dep, truncArtinHassePairing c (dep β.1.1)
        (WittVector.map (algebraMap K A) (frobIter p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
  rw [character, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← RingHom.coe_coe, map_truncArtinHassePairing, RingHom.coe_coe, aeval_X]
  congr 1
  ext k
  simp [WittVector.map_coeff]

end LiftAtPoints

open LiftAtPoints in
theorem liftAtPoints (h1 : ValAtBlocks) (h2 : CorrectionWeightAt) (h3 : ProdMulCorrectionAt) (h4 : EvChrAt) (h5 : PointAt) :
    LiftAtPoints := by
  intro p _ ι _ _ dep K _ _ _ _ c hc E _ _ D t ht hcut
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, hval⟩ := ht.exists_comm
  obtain ⟨n, M, h, hM, hvalx⟩ := h1 p dep c K A E D t ht f T hc hcut hf hT hcoeff hval
  obtain ⟨M', ν, g⟩ := h.exists_tower_of_block hc
  refine ⟨_, _, lift_of_tower hc h g hM (value_at_integerPoint hvalx), fun x y hxy => ?_⟩
  have hR : AddRel fun u w : Var dep → ℕ => ∀ β, w β ≤ u β :=
    ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
  refine ⟨f (∏ β, corrAt c D n β (x β)), (mem_fam ht).1 ?_, ?_⟩
  · have := (fam ht f).prod_mem hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
      (x := fun β => corrAt c D n β (x β)) fun β _ => (fam ht f).mono (fun w hw γ => by
        by_cases e : γ = β
        · simpa [e] using hw.1
        · simp [hw.2 γ e]) (h2 p dep c K A (fam ht f) D n h hc β (x β))
    rwa [Finset.univ_sum_single fun β : Var dep => 2 * p ^ (D + β.1.2)] at this
  · rw [AlgHom.comp_apply, aeval_character, hvalx, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h3 p dep c K A (fam ht f) D n h hc β (x β) M (hM β),
      ← h4 p dep c K A (fam ht f) D n h hc y x hxy, ← map_sub]
    exact (mem_fam ht).1 (h5 p dep c K A (fam ht f) D n M' ν g h hc y)

end AbcNumberFields.DegreeFree.Words.Chars
