/- Reading edition
Relates rational subgroups of ℚ^{2g} to subgroups of (ℤ/M²ℤ)^{2g} by scaling integer
vectors by 1/M, proving membership criteria and period-lattice correspondence, then
assembles a dual-pair statement for lattices between level-one and level-M periods.
-/

module
public import P.AbelianHeights.T.ThetaTranslationActions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace DualPairForLattice
open GaloisLatticeCorrespondence

variable {g : ℕ}

def rationalLabel (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℚ := fun j => (n j : ℚ) / M

def weightLevelSet (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : LevelSquaredLabel g M := fun j => (n j : ZMod (M ^ 2))

theorem symp_add_right (l q q' : Fin g ⊕ Fin g → ℚ) : symplecticPairing4 l (q + q') = symplecticPairing4 l q + symplecticPairing4 l q' := by
  unfold symplecticPairing4
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem symp_neg_right (l q : Fin g ⊕ Fin g → ℚ) : symplecticPairing4 l (-q) = -symplecticPairing4 l q := by
  unfold symplecticPairing4
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

def residueSubgroup (M : ℕ) (P : AddSubgroup (Fin g ⊕ Fin g → ℚ)) : AddSubgroup (LevelSquaredLabel g M) where
  carrier := {a | ∃ n, weightLevelSet M n = a ∧ rationalLabel M n ∈ P}
  zero_mem' := ⟨0, by funext j; simp [weightLevelSet], by convert P.zero_mem using 1; funext j; simp [rationalLabel]⟩
  add_mem' := by
    rintro _ _ ⟨n, rfl, hn⟩ ⟨n', rfl, hn'⟩
    exact ⟨n + n', by funext j; simp [weightLevelSet], by convert P.add_mem hn hn' using 1; funext j; simp [rationalLabel, add_div]⟩
  neg_mem' := by
    rintro _ ⟨n, rfl, hn⟩
    exact ⟨-n, by funext j; simp [weightLevelSet], by convert P.neg_mem hn using 1; funext j; simp [rationalLabel, neg_div]⟩

theorem scaled_eq_add_mul_of_residue_eq {M : ℕ} (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : weightLevelSet M n = weightLevelSet M n') :
    ∃ k : Fin g ⊕ Fin g → ℤ, rationalLabel M n = rationalLabel M n' + fun j => (M : ℚ) * k j := by
  have hk : ∀ j, ∃ k : ℤ, n j = n' j + (M : ℤ) ^ 2 * k := fun j => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (n' j) (n j) (M ^ 2)).1 (congrFun h j).symm
    exact ⟨k, by push_cast at hk; linarith⟩
  choose k hk using hk
  have hMPos10 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨k, funext fun j => ?_⟩
  simp only [rationalLabel, Pi.add_apply]
  rw [hk j]
  push_cast
  field_simp

theorem residue_mem_residueSubgroup_iff {M : ℕ} (hM : 0 < M) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) {n : Fin g ⊕ Fin g → ℤ} :
    weightLevelSet M n ∈ residueSubgroup M P ↔ rationalLabel M n ∈ P := by
  refine ⟨?_, fun h => ⟨n, rfl, h⟩⟩
  rintro ⟨n', h, hn'⟩
  obtain ⟨k, hk⟩ := scaled_eq_add_mul_of_residue_eq hM h.symm
  rw [hk]
  exact P.add_mem hn' (hP k)

theorem latticeDescription_residueSubgroup {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) (hden : ∀ q ∈ P, ∃ n, q = rationalLabel M n)
    (Q : (Fin g → ℂ) → Prop) (hQ : ∀ z, Q z ↔ ∃ q ∈ P, z = remaining_condition τ q) : LatticeDescription τ M Q (residueSubgroup M P) := by
  intro z
  rw [hQ]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨n, rfl⟩ := hden q hq
    exact ⟨n, rfl, (residue_mem_residueSubgroup_iff hM hP).2 hq⟩
  · rintro ⟨n, rfl, hn⟩
    exact ⟨rationalLabel M n, (residue_mem_residueSubgroup_iff hM hP).1 hn, rfl⟩

def periodMapHom (τ : Matrix (Fin g) (Fin g) ℂ) : (Fin g ⊕ Fin g → ℚ) →+ (Fin g → ℂ) := AddMonoidHom.mk' (remaining_condition τ) (period_map_add2 τ)

public theorem dual_pair_for_lattice_of_analytic : thetaDensityStep := by
  intro base _ g M hM τ hEven hτ E _ _ x hx Θ Λ hT hTheta hLambda
  obtain ⟨-, -, -, -, hinj, -⟩ := base g M hM τ hEven hτ
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have hMPos10 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  let pullback3 : AddSubgroup (Fin g ⊕ Fin g → ℚ) := Λ.comap (periodMapHom τ)
  have hint : ∀ q ∈ pullback3, ∃ k : Fin g ⊕ Fin g → ℤ, q = fun j => (k j : ℚ) := by
    intro q hq
    obtain ⟨k, hk⟩ := hTheta _ hq
    refine ⟨k, hinj ?_⟩
    change remaining_condition τ q = _ at hk
    rw [hk]
    congr 1
    funext j
    simp
  have hMemPullback : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ pullback3 := fun k => hLambda _ ⟨k, rfl⟩
  let PD : AddSubgroup (Fin g ⊕ Fin g → ℚ) :=
    { carrier := {q | ∀ l ∈ pullback3, ∃ k : ℤ, symplecticPairing4 l q = k}
      zero_mem' := fun l _ => ⟨0, by simp [symplecticPairing4]⟩
      add_mem' := fun {q q'} hq hq' l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        obtain ⟨k', hk'⟩ := hq' l hl
        exact ⟨k + k', by rw [symp_add_right, hk, hk']; push_cast; ring⟩
      neg_mem' := fun {q} hq l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        exact ⟨-k, by rw [symp_neg_right, hk]; push_cast; ring⟩ }
  have hMemPD : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ PD := by
    intro k l hl
    obtain ⟨l', rfl⟩ := hint l hl
    exact ⟨∑ i, (l' (.inl i) * (M * k (.inr i)) - l' (.inr i) * (M * k (.inl i))), by simp [symplecticPairing4]⟩
  have hPullbackRescale : ∀ q ∈ pullback3, ∃ n, q = rationalLabel M n := by
    intro q hq
    obtain ⟨k, rfl⟩ := hint q hq
    exact ⟨fun j => M * k j, funext fun j => by simp [rationalLabel]; field_simp⟩
  have hPDRescale : ∀ q ∈ PD, ∃ n, q = rationalLabel M n := by
    intro q hq
    have hc : ∀ j, ∃ c : ℤ, (M : ℚ) * q j = c := by
      intro j
      cases j with
      | inl i =>
        obtain ⟨k, hk⟩ := hq _ (hMemPullback (Pi.single (Sum.inr i) 1))
        have e : symplecticPairing4 (fun j => (M : ℚ) * ((Pi.single (Sum.inr i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            -((M : ℚ) * q (Sum.inl i)) := by
          simp [symplecticPairing4, Pi.single_apply]
        exact ⟨-k, by push_cast; linarith⟩
      | inr i =>
        obtain ⟨k, hk⟩ := hq _ (hMemPullback (Pi.single (Sum.inl i) 1))
        have e : symplecticPairing4 (fun j => (M : ℚ) * ((Pi.single (Sum.inl i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            (M : ℚ) * q (Sum.inr i) := by
          simp [symplecticPairing4, Pi.single_apply]
        exact ⟨k, by linarith⟩
    choose c hc using hc
    exact ⟨c, funext fun j => by simp only [rationalLabel]; rw [← hc j]; field_simp⟩
  refine ⟨residueSubgroup M pullback3, residueSubgroup M PD, ⟨?_, ?_⟩, latticeDescription_residueSubgroup hM τ hMemPullback hPullbackRescale _ ?_,
    latticeDescription_residueSubgroup hM τ hMemPD hPDRescale _ ?_⟩
  · rintro a ⟨n, rfl, hn⟩
    obtain ⟨n', h1, h2⟩ := (hT.periods (remaining_condition τ (rationalLabel M n))).1 (hTheta _ hn)
    have hnn : n = n' := by
      funext j
      have h3 := congrFun (hinj h1) j
      simp only [rationalLabel] at h3
      rw [div_left_inj' hMPos10] at h3
      exact_mod_cast h3
    subst hnn
    exact h2
  · intro m
    obtain ⟨n, rfl⟩ : ∃ n, weightLevelSet M n = m := ⟨integerLabelLift m, zmod_cast_cutoff_eq m⟩
    rw [residue_mem_residueSubgroup_iff hM hMemPD]
    constructor
    · rintro hD a ⟨preimg, rfl, hna⟩
      obtain ⟨l, hl⟩ := hint _ hna
      have hScaledEq : preimg = fun j => (M : ℤ) * l j := by
        funext j
        have h3 := congrFun hl j
        simp only [rationalLabel] at h3
        rw [div_eq_iff hMPos10] at h3
        have h4 : (preimg j : ℚ) = M * l j := by rw [h3]; ring
        exact_mod_cast h4
      subst hScaledEq
      obtain ⟨k, hk⟩ := hD _ (hl ▸ hna)
      exact (hT.pair l n).2 ⟨k, hk⟩
    · intro hfix q hq
      obtain ⟨l, rfl⟩ := hint q hq
      have haG : weightLevelSet M (fun j => (M : ℤ) * l j) ∈ residueSubgroup M pullback3 :=
        ⟨_, rfl, by convert hq using 1; funext j; simp [rationalLabel]; field_simp⟩
      exact (hT.pair l n).1 (hfix _ haG)
  · intro z
    show z ∈ Λ ↔ _
    refine ⟨fun hz => ?_, fun ⟨q, hq, hQEq⟩ => hQEq ▸ hq⟩
    obtain ⟨k, hk⟩ := hTheta z hz
    exact ⟨_, show remaining_condition τ _ ∈ Λ from hk ▸ hz, hk⟩
  · intro z
    exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩, fun ⟨q, h2, h1⟩ => ⟨q, h1, h2⟩⟩

end DualPairForLattice
end ArithmeticCore.AbelianHeights2.Dual
