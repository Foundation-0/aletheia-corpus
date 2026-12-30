import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.MembershipStatement
import AbcConjecture.NumberFields.Effective.Homogenization.HomogenizationLaws
import AbcConjecture.NumberFields.Effective.Homogenization.SubstitutionLaws
import AbcConjecture.NumberFields.Effective.Homogenization.DegreeOneRelationTerms
import AbcConjecture.NumberFields.Effective.Homogenization.PlaceTerms

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.E.Homog (Tw' Rl' tT qT kap MaxSupportWeight hom rho' rNew PlacePowers HomogenisedPlaces pl')

namespace PlaceTransferW

def varMap {κ' κ : Type} (n : ℕ) (e : κ' → κ) (v : Var fun _ : κ' => n) : Var fun _ : κ => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem varMap_injective {κ' κ : Type} (n : ℕ) {e : κ' → κ} (he : Function.Injective e) :
    Function.Injective (varMap n e) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [varMap, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (he h'.1) h'.2)

theorem deg_mapDomain {κ' κ : Type} (p n : ℕ) (e : κ' → κ) (a : Mon fun _ : κ' => n) :
    deg p 1 (Finsupp.mapDomain (varMap n e) a) = deg p 1 a := by
  unfold deg
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single v m => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]; rfl

theorem rename_mem_window {κ' κ : Type} (p : ℕ) (K : Type) [Field K] (n k : ℕ) {e : κ' → κ}
    (he : Function.Injective e) {F : O K fun _ : κ' => n}
    (hF : F ∈ weightedDegreeGE p (fun _ : κ' => n) K 1 1 ⊓ weightedDegreeLE p (fun _ : κ' => n) K 1 k) :
    rename (varMap n e) F ∈ weightedDegreeGE p (fun _ : κ => n) K 1 1 ⊓ weightedDegreeLE p (fun _ : κ => n) K 1 k := by
  classical
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hF
  rw [weightedDegreeGE, mem_restrictSupport_iff] at h1
  rw [weightedDegreeLE, mem_restrictSupport_iff] at h2
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [weightedDegreeGE, mem_restrictSupport_iff, support_rename_of_injective (varMap_injective n he), Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show 1 ≤ deg p 1 _
    rw [deg_mapDomain]
    exact h1 hb
  · rw [weightedDegreeLE, mem_restrictSupport_iff, support_rename_of_injective (varMap_injective n he), Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show deg p 1 _ ≤ k
    rw [deg_mapDomain]
    exact h2 hb

theorem null₀_comp_le {κ' κ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (n k : ℕ)
    (r : Pt p κ (O K fun _ : ι => n)) {e : κ' → κ} (he : Function.Injective e) :
    null₀ p K n k (r ∘ e) ≤ null₀ p K n k r := by
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨rename (varMap n e) F, rename_mem_window p K n k he hF, ?_⟩
  simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
  rfl

theorem hom_X {ι : Type} {s : ℕ} (w : ι → ℕ) (l : ι) :
    hom (φ := Unit) (s := s) w (MaxSupportWeight w (X l)) (X l : MvPolynomial ι ℤ) = X (Sum.inl l) := by
  classical
  simp only [hom, MaxSupportWeight, support_X, Finset.sum_singleton, Finset.sup_singleton, coeff_X, Finsupp.weight_single,
    one_smul, tsub_self, Finsupp.single_zero, add_zero, Finsupp.mapDomain_single]
  rfl

theorem rNew_eq {ι κ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
    (ρ : κ → MvPolynomial ι (Witt p)) (E : κ → ℕ) (x : Rl' Empty Unit s) :
    rNew (s := s) p n k τ (fun i => i.elim) (placePoly u) x =
      relVec p n (relH n k τ E ρ u) (Sum.map Empty.elim id x) := by
  rcases x with i | ⟨⟨j, f⟩, a⟩
  · exact i.elim
  · fin_cases a <;> simp [rNew, relVec, relH, rho', placePoly, hom_X]

theorem placePowers_eq {ι : Type} (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℕ → ι) (g : ℕ → ℕ) (j : ℕ) :
    PlacePowers p n (placePoly u) (fun j _ => g j) j () = placeVec p n u g j () := by
  simp [PlacePowers, placeVec, placePoly]

theorem uNew_eq {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    HomogenisedPlaces (ι := ι) (s := s) p n (fun j _ => g j) j () = placeVec p n (placeTower (ι := ι) s) g j () := by
  simp [HomogenisedPlaces, placeVec, placeTower]

end PlaceTransferW

open PlaceTransferW in
theorem placeTransferW : PlaceTransferW := by
  intro ι κ _ _ n s k hn hnk τ u g p _ ρ E hτ j hj hg A hA
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h1, h2⟩ := AbcNumberFields.E.Homog.placeTransfer_of_laws AbcNumberFields.E.Homog.homLaws AbcNumberFields.E.Homog.phiLaws
    AbcNumberFields.E.Homog.barCoeff ι Empty Unit n s k hn hnk τ (fun i => i.elim) (placePoly u) (fun j _ => g j) p hτ j hj ()
    (by simpa [placePoly] using hk) hg A hA
  rw [placePowers_eq] at h1 h2
  rw [uNew_eq] at h2
  refine ⟨h1, ?_⟩
  have hr : rNew (s := s) p n k τ (fun i => i.elim) (placePoly u) =
      relVec p n (relH n k τ E ρ u) ∘ Sum.map Empty.elim id := funext (rNew_eq p n k τ u ρ E)
  have hinj : Function.Injective (Sum.map (Empty.elim : Empty → κ) (id : (Fin s × Unit) × Fin 2 → _)) :=
    Sum.map_injective.2 ⟨fun a => a.elim, Function.injective_id⟩
  rw [hr] at h2
  have hle := null₀_comp_le p (JetTheory.Kb p) n (AbcNumberFields.E.Homog.kH k) (relVec p n (relH n k τ E ρ u)) hinj
  exact (mul_le_mul' (sup_le_sup_left hle _) le_rfl) h2
