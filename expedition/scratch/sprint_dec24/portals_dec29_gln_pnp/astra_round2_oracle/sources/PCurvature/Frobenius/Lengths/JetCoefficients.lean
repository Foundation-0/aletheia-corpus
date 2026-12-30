import PCurvature.Frobenius.Lengths.JetsOfPairs
import PCurvature.Frobenius.Lengths.ImageCount
import PCurvature.Frobenius.Lengths.JordanBlock

noncomputable section
namespace PCurvatureTheory.Frob.Lengths.Data
open Polynomial Matrix Conjugate Hull
open scoped PowerSeries Kronecker
variable {R ι κ Λ : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype Λ] {N W d : ℕ} (D : Data R ι)

structure Rel (b : Bool) (d : ℕ) (u : R[X]) (G : Matrix ι ι R[X]) (P Q : Matrix ι ι R) : Prop where
  degree (i j) : (G i j).natDegree ≤ d
  origin : ser u • D.Y b = G.map ser * D.Y false * P.map PowerSeries.C
  point : tay D.α u • (D.Z b * Q.map PowerSeries.C) = G.map (tay D.α) * D.Z false

theorem Rel.refl {u : R[X]} (h : u.natDegree ≤ d) : D.Rel false d u (diagonal fun _ => u) 1 1 :=
  ⟨fun i j => by rw [diagonal_apply]; split_ifs <;> simp [h], by simp [smul_eq_diagonal_mul], by simp [smul_eq_diagonal_mul]⟩

variable {D} {u : R[X]} {G : Matrix ι ι R[X]} {P Q : Matrix ι ι R}

theorem Rel.move {b} (r : D.Rel b d u G P Q) (N J) : ∃ H : Matrix ι ι R[X], (∀ i j, H i j ∈ degreeLT R (N + d)) ∧
    pair H (D.Y false) = ser u * pair (D.sect b N J) (D.Y b) ∧
    jet N (H.map (tay D.α) * D.Z false) = jet N (tay D.α u • (P.map PowerSeries.C * J * Q.map PowerSeries.C)) := by
  refine ⟨P.map C * D.sect b N J * G, fun i j => ?_, (pair_change r.origin _).symm, ?_⟩
  · simp only [mul_apply, Finset.sum_mul, Matrix.map_apply, mul_assoc]
    refine sum_mem fun k _ => sum_mem fun l _ => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (mem_degreeLT.2 ((degree_mul_le_of_le le_rfl (degree_le_of_natDegree_le (r.degree k j))).trans_lt ?_))
    exact WithBot.add_lt_add_right (y := (N : WithBot ℕ)) (WithBot.natCast_ne_bot d) (D.degree_sect J l k)
  · have : (P.map C).map (tay D.α) = P.map PowerSeries.C := by ext1; simp
    rw [Matrix.map_mul, mul_assoc, ← r.point, Matrix.mul_smul, Matrix.map_mul, this]
    simp only [Algebra.smul_def, map_mul, ← D.jet_sect (b := b) J, mul_assoc]

theorem Rel.size [Finite R] (r : D.Rel true d u G P Q) (deg : u.natDegree ≤ d) (u0 : IsUnit (ser u)) (u1 : IsUnit (tay D.α u))
    (ord : ∀ h : Matrix ι ι R[X], (∀ i j, (h i j).degree < ↑(N + d)) → .X ^ W ∣ pair h (D.Y false) → h = 0) (f : Matrix Λ (κ ⊕ κ) R) :
    |size (fun J => onJets₁ f W *ᵥ D.vec N W J) - N * size (block f (Qᵀ ⊗ₖ P)).mulVec| ≤ Nat.card (Λ × ι × ι) * d * Real.log (Nat.card R) := by
  choose H₁ d₁ p₁ j₁ using (Rel.refl D deg).move N
  choose H₂ d₂ p₂ j₂ using r.move N
  let H (J : κ → _) (a) := ∑ l, f a (.inl l) • H₁ (J l) + ∑ l, f a (.inr l) • H₂ (J l)
  let L (J : κ → Matrix ι ι R⟦X⟧) (a) := ∑ l, f a (.inl l) • J l + ∑ l, f a (.inr l) • (P.map PowerSeries.C * J l * Q.map PowerSeries.C)
  let y (J : κ → _) (a) := ∑ s, f a s • pair (D.sect s.isRight N (J (s.elim id id))) (D.Y s.isRight)
  let c (J : κ → Matrix ι ι R⟦X⟧) (k : Fin N) (x : κ × ι × ι) := (J x.1 x.2.2 x.2.1).coeff k
  have low (J a i j) : H J a i j ∈ degreeLT R (N + d) := by
    simp only [H, Matrix.add_apply, Matrix.sum_apply]
    exact add_mem (sum_mem fun _ _ => Submodule.smul_mem _ _ (d₁ _ _ _)) (sum_mem fun _ _ => Submodule.smul_mem _ _ (d₂ _ _ _))
  have one (J J') : onJets₁ f W *ᵥ D.vec N W J = onJets₁ f W *ᵥ D.vec N W J' ↔ ∀ a, H J a = H J' a := by
    let g : Matrix ι ι R[X] →ₗ[R] R⟦X⟧ := ⟨⟨(pair · (D.Y false)), by simp [pair_eq, add_mul, Finset.sum_add_distrib]⟩, by simp [pair_eq, ser_apply, Finset.smul_sum]⟩
    have e (J a) : g (H J a) = ser u * y J a := by
      simp only [H, map_add, map_sum, _root_.map_smul]
      simp [show ∀ h, g h = pair h (D.Y false) from fun _ => rfl, y, p₁, p₂, mul_add, Finset.mul_sum]
    have (J : κ → _) (a : Λ) (k : Fin W) : (onJets₁ f W *ᵥ D.vec N W J) (a, k) = (y J a).coeff k := by
      simp [y, onJets₁, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, vec_apply]
    trans ∀ a, .X ^ W ∣ g (H J a - H J' a)
    · simp only [map_sub, e, ← mul_sub, u0.dvd_mul_left]
      simp [funext_iff, this, PowerSeries.X_pow_dvd_iff, sub_eq_zero, Fin.forall_iff]
    · exact forall_congr' fun a => ⟨fun h => sub_eq_zero.1 (ord _ (fun i j => mem_degreeLT.1 (sub_mem (low _ _ _ _) (low _ _ _ _))) h), fun h => by simp [h]⟩
  have two (J J') : (fun k => block f (Qᵀ ⊗ₖ P) *ᵥ c J k) = (fun k => block f (Qᵀ ⊗ₖ P) *ᵥ c J' k) ↔
      ∀ a, jet N ((H J a).map (tay D.α)) = jet N ((H J' a).map (tay D.α)) := by
    have e (J a) : jet N ((H J a).map (tay D.α) * D.Z false) = jet N (tay D.α u • L J a) := by
      have : (H J a).map (tay D.α) = ∑ l, f a (.inl l) • (H₁ (J l)).map (tay D.α) + ∑ l, f a (.inr l) • (H₂ (J l)).map (tay D.α) := by
        ext1; simp [H, Matrix.sum_apply, smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
      simp only [this, L, add_mul, Finset.sum_mul, smul_mul_assoc, smul_add, Finset.smul_sum, smul_comm (tay D.α u) (_ : R)]
      simp only [map_add, map_sum, Algebra.smul_def (R := R), (jet N).map_mul (algebraMap R _ _), j₁, j₂]
      simp
    have (J : κ → _) (a : Λ) (i j : ι) (k : Fin N) : (block f (Qᵀ ⊗ₖ P) *ᵥ c J k) (a, j, i) = (L J a i j).coeff k := by
      rw [block_mulVec]
      simp [L, c, Matrix.sum_apply, mul_apply, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
      congr! 4; ring
    trans ∀ a, jet N (L J a) = jet N (L J' a)
    · simp only [funext_iff (f := (_ : Fin N → _)), funext_iff (f := _ *ᵥ _), Prod.forall, this, jet_eq_coeff]
      exact ⟨fun h a i j k l => h ⟨k, l⟩ a j i, fun h k a j i => h a i j k k.2⟩
    · refine forall_congr' fun a => .symm ?_
      rw [← ((D.unit false).map (jet N)).mul_left_inj, ← map_mul, ← map_mul, e, e, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
        ((u1.map _).map _).mul_right_inj]
  rw [← size_pi _ (c := c) fun x => ⟨fun l => of fun i j => .mk fun k => if h : k < N then x ⟨k, h⟩ (l, j, i) else 0, by simp [c]⟩,
    abs_of_nonneg (sub_nonneg.2 (size_le fun J J' h => (two J J').2 fun a => by rw [(one J J').1 h])), sub_le_iff_le_add']
  refine (size_le_add (fun J (x : (Λ × ι × ι) × Fin d) => (taylor D.α (H J x.1.1 x.1.2.1 x.1.2.2)).coeff (N + x.2)) fun J J' h e => ?_).trans_eq
    (by rw [Nat.card_fun, Nat.card_prod]; simp; rfl)
  refine (one J J').2 fun a => Matrix.ext fun i j => taylor_injective D.α (Polynomial.ext fun k => ?_)
  obtain l | l := lt_or_ge k N
  · simpa only [Matrix.map_apply, coeff_tay] using jet_eq_coeff.1 ((two J J').1 h a) i j k l
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain l | l := lt_or_ge k d
  · exact congr($e ((a, i, j), ⟨k, l⟩))
  have z (J) : (taylor D.α (H J a i j)).coeff (N + k) = 0 :=
    (degree_lt_iff_coeff_zero _ (N + d)).1 ((degree_taylor _ _).trans_lt (mem_degreeLT.1 (low _ _ _ _))) _ (by omega)
  rw [z, z]

end PCurvatureTheory.Frob.Lengths.Data
