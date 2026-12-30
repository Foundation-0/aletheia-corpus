import ZilberPink.Siegel.GaloisConjugation.ProjectorConditions

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace P1

theorem dvd_of_cong {D : ℕ} {B : Mat g ℤ} (h : Cong D B 0) : ∃ B' : Mat g ℤ, B = (D : ℤ) • B' := by
  choose z hz using h
  exact ⟨Matrix.of z, by ext i j; simpa using hz i j⟩
theorem cong_cancel {D N : ℕ} (hD : 0 < D) {A B : Mat g ℤ} (h : Cong (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    Cong N A B := fun i j => by
  have := h i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 hD.ne') this
theorem cong_smul_zero (D : ℕ) (A : Mat g ℤ) : Cong D ((D : ℤ) • A) 0 := fun i j => by
  rw [sub_zero, Matrix.smul_apply, smul_eq_mul]; exact Dvd.intro _ rfl
theorem cong_comm {N : ℕ} {u v : Mat g ℤ} (h : Cong N (v * u) 1) : Cong N (u * v) 1 := by
  rw [cong_iff, map_mul, map_one] at *
  exact mul_eq_one_comm.1 h
theorem divide {D N : ℕ} (hD : 0 < D) {u₁ u₂ v A C : Mat g ℤ} (hv : Cong D (u₁ * v) 1)
    (h : Cong (D * N) (u₂ * ((D : ℤ) • A)) (C * u₁)) : ∃ B, C = (D : ℤ) • B ∧ Cong N (u₂ * A) (B * u₁) := by
  have a := cong_mul (cong_dvd (Dvd.intro N rfl) h) (cong_refl D v)
  have b := cong_mul (cong_refl D C) hv
  rw [mul_one, ← mul_assoc] at b
  rw [mul_smul_comm, smul_mul_assoc] at a
  obtain ⟨B, rfl⟩ := dvd_of_cong (cong_trans (cong_symm b) (cong_trans (cong_symm a) (cong_smul_zero _ _)))
  rw [mul_smul_comm, smul_mul_assoc] at h
  exact ⟨B, rfl, cong_cancel hD h⟩
theorem link_int {u₁ u₂ : ℕ → Mat g ℤ} (c₁ : ∀ N N', 0 < N' → N ∣ N' → Cong N (u₁ N) (u₁ N'))
    (c₂ : ∀ N N', 0 < N' → N ∣ N' → Cong N (u₂ N) (u₂ N')) (i₁ : ∀ N, 0 < N → ∃ v, Cong N (u₁ N * v) 1)
    {A : Mat g ℤ} {β : Mat g ℚ} (h : Link u₁ u₂ (toQ A) β) :
    ∃ B, toQ B = β ∧ ∀ N, 0 < N → Cong N (u₂ N * A) (B * u₁ N) := by
  obtain ⟨D, A', C, hD, eA, eC, c⟩ := h
  obtain rfl : A' = (D : ℤ) • A := toQ_inj (by rw [eA, toQ_smul, Int.cast_natCast])
  have k : ∀ N, 0 < N → ∃ B, toQ B = β ∧ Cong N (u₂ N * A) (B * u₁ N) := fun N hN => by
    have p := Nat.mul_pos hD hN
    obtain ⟨v, hv⟩ := i₁ _ p
    obtain ⟨B, rfl, hB⟩ := divide hD (cong_dvd (Dvd.intro N rfl) hv) (c _ p)
    rw [toQ_smul, Int.cast_natCast] at eC
    exact ⟨B, smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') eC,
      cong_trans (cong_mul (c₂ N _ p (Dvd.intro_left D rfl)) (cong_refl _ _))
        (cong_trans hB (cong_mul (cong_refl _ _) (cong_symm (c₁ N _ p (Dvd.intro_left D rfl)))))⟩
  obtain ⟨B, hB, -⟩ := k 1 one_pos
  refine ⟨B, hB, fun N hN => ?_⟩
  obtain ⟨B', hB', h⟩ := k N hN
  rwa [toQ_inj (hB.trans hB'.symm)]

theorem c0 (h2 : L2) (g2 : GaloisMarkingSymplecticCompat) (g3 : GaloisMarkingInverse) : C0 := by
  have flp : ∀ g σ (u u' : ℕ → Mat g ℤ) N, 0 < N → Cong N (u N * u' N) 1 → ∀ x x', MarkedCongruent σ u N x x' →
      MarkedCongruent σ.symm u' N x' x := by
    rintro g σ u u' N hN c x x' ⟨v, mv, cv⟩
    obtain ⟨v', mv', cv'⟩ := (g3 g σ x x' v mv).1
    refine ⟨v', mv', ?_⟩
    have a := cong_mul (cong_refl N (v' N)) (cong_trans (cong_mul cv (cong_refl N (u' N))) c)
    have b := cong_mul (cv' N hN) (cong_refl N (u' N))
    rw [mul_one, ← mul_assoc] at a
    rw [one_mul] at b
    exact cong_trans (cong_symm a) b
  intro g σ τ τ' u mk
  obtain ⟨u', mk', c⟩ := (g3 g σ τ τ' u mk).1
  refine ⟨⟨u', mk', fun N hN => ⟨c N hN, cong_comm (c N hN), fun x x' =>
    ⟨flp g σ u u' N hN (cong_comm (c N hN)) x x', flp g σ.symm u' u N hN (c N hN) x' x⟩⟩⟩, fun γ τ'' u'' m => ?_⟩
  rw [act_eq h2] at m
  obtain ⟨β, hβ, lk, e⟩ := g2 g σ τ τ' τ'' u u'' _ ((h2 g).2.1 γ).1 mk m
  obtain ⟨B, rfl, hB⟩ := link_int mk.coh m.coh (fun N hN => ⟨u' N, cong_comm (c N hN)⟩) lk
  have j : toQ (J (Fin g) ℤ) = J (Fin g) ℚ := map_J (Int.castRingHom ℚ)
  refine ⟨⟨B, SymplecticGroup.mem_iff.2 (toQ_inj ?_)⟩, by rw [act_eq h2]; exact e, hB⟩
  rw [toQ_mul, toQ_mul, j]
  exact SymplecticGroup.mem_iff.1 hβ

theorem c3a : C3a := by
  intro κ κ' _ _ L
  classical
  let f : (κ → ℚ) →ₗ[ℚ] κ' → ℚ := (L.map (Int.cast : ℤ → ℚ)).mulVecLin
  obtain ⟨s₁, h₁⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s₂, h₂⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hs : ∀ x, f (s₁ (s₂ (f x))) = f x := fun x => by
    have a : s₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun h₂ (f.rangeRestrict x)
    rw [a]; exact congrArg Subtype.val (LinearMap.congr_fun h₁ (f.rangeRestrict x))
  have cf : ∀ x : κ → ℤ, f (fun j => x j) = fun i => (((L *ᵥ x) i : ℤ) : ℚ) := fun x => by
    funext i; simp [f, Matrix.mulVec, dotProduct]
  obtain ⟨D, hD, r, hr⟩ := den_ex fun p : κ × κ' => s₁ (s₂ (Pi.single p.2 1)) p.1
  refine ⟨D, hD, fun N x hx => ?_⟩
  choose w hw using hx
  refine ⟨fun j => x j - N * ∑ i, r (j, i) * w i, ?_, fun j => by simp⟩
  have e : f (fun j => x j) = ∑ i, ((N : ℚ) * w i * D) • Pi.single i 1 := by
    rw [cf]; funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hw i]
    push_cast; ring
  have e' : (fun j => ((x j - N * ∑ i, r (j, i) * w i : ℤ) : ℚ)) = (fun j => (x j : ℚ)) - s₁ (s₂ (f fun j => x j)) := by
    funext j
    rw [e, map_sum, map_sum, Pi.sub_apply, Finset.sum_apply]
    push_cast
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← hr]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have z := cf fun j => x j - N * ∑ i, r (j, i) * w i
  rw [e', map_sub, hs, sub_self] at z
  funext i
  exact Int.cast_eq_zero.1 (congrFun z i).symm

theorem mem_near {U : Submodule ℚ (Mat g ℚ)} {N : ℕ} {u v A B : Mat g ℤ} (hv : Cong N (u * v) 1)
    (hB : toQ B ∈ U) (c : Cong N (u * A) (B * u)) :
    ∃ Z : Mat g ℤ, ((1 : ℕ) : ℚ) • LinearMap.id (R := ℚ) (toQ (u * A * v)) - (N : ℚ) • toQ Z ∈ U := by
  have b := cong_mul (cong_refl N B) hv
  rw [mul_one, ← mul_assoc] at b
  obtain ⟨Z, hZ⟩ := cong_ex (cong_trans (cong_mul c (cong_refl N v)) b)
  exact ⟨Z, by rw [Nat.cast_one, one_smul, LinearMap.id_apply, hZ]; exact hB⟩
theorem back {u : ℕ → Mat g ℤ} (coh : ∀ N N', 0 < N' → N ∣ N' → Cong N (u N) (u N')) {N N' : ℕ} (p : 0 < N')
    (d : N ∣ N') {v A C : Mat g ℤ} (hv : Cong N' (u N' * v) 1) (c : Cong N (u N' * A * v) C) :
    Cong N (u N * A) (C * u N) := by
  have a := cong_mul (cong_mul (cong_symm (coh N _ p d)) (cong_refl N A)) (cong_dvd d (cong_comm hv))
  rw [mul_one, ← mul_assoc] at a
  exact cong_trans (cong_symm a) (cong_mul c (cong_symm (coh N _ p d)))
theorem closed_near {U : Submodule ℚ (Mat g ℚ)} {A : Mat g ℚ}
    (h : ∀ N : ℕ, 0 < N → ∃ Z : Mat g ℤ, A - (N : ℚ) • toQ Z ∈ U) : A ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun l hl => ?_
  obtain ⟨F, hF, r, hr⟩ := int_fun l
  have k : ∀ N : ℕ, 0 < N → ∃ z : ℤ, (F : ℚ) * l A = N * z := fun N hN => by
    obtain ⟨Z, hZ⟩ := h N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ hZ
    rw [map_sub, map_smul, smul_eq_mul] at z
    exact ⟨_, by rw [← hr Z]; linear_combination (F : ℚ) * z⟩
  obtain ⟨z, hz⟩ := k 1 one_pos
  obtain ⟨w, hw⟩ := k (z.natAbs + 1) (by omega)
  have : z = ((z.natAbs + 1 : ℕ) : ℤ) * w := Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, Int.cast_natCast, ← hw, hz, Nat.cast_one, one_mul])
  have z0 : z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨w, this⟩ (by simp only [Int.natAbs_natCast]; omega)
  rw [z0, Int.cast_zero, mul_zero] at hz
  exact (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hF.ne')

def complexStructureCommutant (τ : Pt g) : Submodule ℚ (Mat g ℚ) where
  carrier := {A | cx τ * toR A = toR A * cx τ}
  add_mem' := fun {A B} a b => by
    have : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_add, add_mul, a, b]
  zero_mem' := by
    have : toR (0 : Mat g ℚ) = 0 := by ext i j; simp [toR]
    simp [this]
  smul_mem' := fun c A a => by
    have : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_smul_comm, smul_mul_assoc, a]

theorem c9 (g3 : GaloisMarkingInverse) (c0 : C0) (c3a : C3a) : C9 := by
  rintro g σ τ τ' u mk ⟨-, t, st, ht⟩
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have lk : ∀ A : Mat g ℤ, toQ A ∈ complexStructureCommutant τ → ∃ B, toQ B ∈ complexStructureCommutant τ' ∧ ∀ N, 0 < N → Cong N (u N * A * u' N) B := by
    intro A hA
    obtain ⟨φ, l, hφ⟩ := (g3 g σ τ τ' u mk).2 _ hA
    obtain ⟨B, rfl, hB⟩ := link_int mk.coh mk.coh (mark_inv c0 mk) l
    refine ⟨B, hφ, fun N hN => ?_⟩
    have b := cong_mul (cong_refl N B) (hu' N hN).2.1
    rw [mul_one, ← mul_assoc] at b
    exact cong_trans (cong_mul (hB N hN) (cong_refl _ _)) b
  have ssm : ∀ {D : ℕ} {A : Mat g ℚ} {T : Mat g ℤ}, toQ T = (D : ℚ) • A → IsSymplecticLie A → IsSymplecticLie T := fun {D A T} e h => by
    have : symplecticDefectMap g (toQ T) = 0 := by rw [e, map_smul, show symplecticDefectMap g A = 0 from h, smul_zero]
    exact isSymplecticLie_toQ_iff.1 this
  obtain ⟨D, hD, T, eT⟩ := int_mul t
  obtain ⟨T', -, cT⟩ := lk T (eT ▸ (complexStructureCommutant τ).smul_mem _ (ht t st rfl))
  refine ⟨mk.tgt, toQ T', ?_, fun A sA cA => ?_⟩
  · refine closed_near (U := ⊥) (A := symplecticDefectMap g (toQ T')) fun N hN => ?_
    have := exists_spm_toQ_sub_smul_mem_bot (cong_iff.1 (cT N hN) ▸ isSymplecticLie_rd_conj_of_mark mk hN (hu' N hN).2.1 (ssm eT st))
    rwa [Nat.cast_one, one_smul] at this
  · obtain ⟨E, hE, A₀, eA⟩ := int_mul A
    have cA₀ : A₀ * T' = T' * A₀ := toQ_inj (by rw [toQ_mul, toQ_mul, eA, mul_smul_comm, smul_mul_assoc, cA])
    obtain ⟨F, hF, h⟩ := near c3a {(symplecticDefectMap g, ⊥), (br (toQ T), ⊥)} (fun K => u' K * A₀ * u K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => exists_spm_toQ_sub_smul_mem_bot (isSymplecticLie_rd_conj_of_mark mk' hK (hu' K hK).1 (ssm eA sA))⟩
      · refine ⟨1, one_pos, fun K hK => ?_⟩
        have : Cong K (u' K * A₀ * u K * T - T * (u' K * A₀ * u K)) 0 := by
          have e1 := cong_iff.1 (cT K hK)
          have e2 := cong_iff.1 (hu' K hK).1
          have e3 := congrArg (fun z => rd K (u' K) * rd K z * rd K (u K)) cA₀
          rw [cong_iff]
          simp only [map_mul, map_one, map_sub, map_zero] at *
          have e4 : ∀ z, rd K (u' K) * (rd K (u K) * z) = z := fun z => by rw [← mul_assoc, e2, one_mul]
          simp only [← e1, mul_assoc, e2, e4, mul_one] at e3
          simp only [mul_assoc, e3, sub_self]
        obtain ⟨Z, hZ⟩ := cong_ex this
        refine ⟨Z, ?_⟩
        rw [toQ_sub, toQ_mul _ T, toQ_mul T] at hZ
        rw [Nat.cast_one, one_smul, bracketMap_apply, hZ, Submodule.mem_bot]
        ext i j; simp [toQ])
    refine mem_of_natCast_smul_mem_submodule (U := complexStructureCommutant τ') hE (eA ▸ closed_near fun N hN => ?_)
    obtain ⟨B, hB, cB⟩ := h N hN
    have b1 : IsSymplecticLie (toQ B) := hB _ (Or.inl rfl)
    have b2 : br (toQ T) (toQ B) = 0 := hB _ (Or.inr rfl)
    rw [bracketMap_apply, eT, mul_smul_comm, smul_mul_assoc, ← smul_sub] at b2
    obtain ⟨B', hB', cB'⟩ := lk B (ht _ b1 (sub_eq_zero.1
      ((smul_eq_zero.1 b2).resolve_left (Nat.cast_ne_zero.2 hD.ne'))))
    have a := cong_mul (cong_refl N (u N)) (back mk'.coh (Nat.mul_pos hF hN) (Dvd.intro_left F rfl)
      (hu' _ (Nat.mul_pos hF hN)).1 cB)
    have b := cong_mul (hu' N hN).2.1 (cong_refl N A₀)
    rw [← mul_assoc, ← mul_assoc] at a
    rw [one_mul] at b
    obtain ⟨Z, hZ⟩ := cong_ex (cong_trans (cong_symm b) (cong_trans a (cB' N hN)))
    exact ⟨Z, hZ ▸ hB'⟩

end P1
end SiegelZilberPink
