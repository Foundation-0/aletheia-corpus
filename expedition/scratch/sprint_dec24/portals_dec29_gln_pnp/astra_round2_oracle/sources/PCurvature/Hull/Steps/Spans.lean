import PCurvature.Hull.Steps.Defs
namespace PCurvatureTheory.Hull.Steps
open GaussianFoundations Maass RankTwoForms.Planes Filter NumberField Matrix Module Real
open GaussianFoundations.Motives (Qbar)

variable {F : Type} [Field F] [NumberField F] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} {ι ι' : τ → Type} {κ κ' : Type}
  [Finite κ] [Finite κ'] {e : F →+* Qbar} {T : ∀ i, Matrix (ι' i) (ι i) F}

theorem entries_of {P} (h : ∀ y : τ → F, (∀ᶠ i in τ.𝒰, ∃ u v, T i u v = y i) → P fun i => e (y i)) [SumClosed P] : Entries P fun i => (T i).map e := fun x m => by
  obtain ⟨y, k⟩ := Eventually.choice (r := fun i y => (∃ u v, T i u v = y) ∧ e y = x i) (m.mono fun i ⟨u, v, k⟩ => ⟨_, ⟨u, v, rfl⟩, k⟩)
  exact SumClosed.congr (h y (k.mono fun _ => And.left)) (k.mono fun _ => And.right)

variable (W e) in
theorem size_of_low {a : ℝ} (h : ∀ c > a, ∀ᶠ i in τ.𝒰, ∀ u, Low (exp (c * τ.N i)) (T i u)) : Entries (W.Size (a • W.infty)) fun i => (T i).map e :=
  entries_of fun _ m => .of_house e fun c l => (m.and (h c l)).mono fun _ ⟨⟨u, v, k⟩, h⟩ => k ▸ h u v

variable (e) in
theorem Whole.adm (h : Whole T) : Entries Adm fun i => (T i).map e := entries_of fun y m => by
  obtain ⟨C, h⟩ := h
  have : NumberField e.fieldRange := .of_ringEquiv F _ e.rangeRestrictFieldEquiv
  refine .of_conj e.fieldRange (c := C) ((m.and h).mono fun _ ⟨⟨u, v, k⟩, h⟩ => ?_)
  exact k ▸ ⟨⟨_, rfl⟩, (h u v).1.map e.toIntAlgHom, fun σ => house_le.1 (h u v).2 (σ.comp e)⟩

theorem exists_whole (h : Entries Adm fun i => (T i).map e) : ∃ d : ℕ, d ≠ 0 ∧ Whole fun i => (d ^ τ.N i : F) • T i := by
  obtain ⟨K, _, _, f, d, C, n, -, h⟩ := h.exists_integers
  refine ⟨d, n, C, h.mono fun i h u v => ?_⟩
  obtain ⟨y, k, l⟩ := h u v
  have k : e (((d ^ τ.N i : F) • T i) u v) = f y := by simp [k]
  exact ⟨(isIntegral_algHom_iff e.toIntAlgHom e.injective).1 (k ▸ y.2.map f.toIntAlgHom : IsIntegral ℤ (e _)),
    house_le_of_conj e (exp_nonneg _) fun σ => k ▸ house_le.1 l (σ.comp f)⟩

theorem whole_of_adm (h : Entries Adm fun i => (T i).map e) (k : ∀ᶠ i in τ.𝒰, ∀ u v, IsIntegral ℤ (T i u v)) : Whole T := by
  obtain ⟨d, n, C, h⟩ := exists_whole h
  refine ⟨C, (h.and k).mono fun i h u v => ⟨h.2 u v, house_le.2 fun σ => le_trans ?_ (house_le.1 (h.1 u v).2 σ)⟩⟩
  simpa using le_mul_of_one_le_left (norm_nonneg (σ (T i u v))) (one_le_pow₀ (n := τ.N i) (Nat.one_le_cast_iff_ne_zero.2 n))

variable [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {Φ : Frame W Q} {A : Space Q ι κ} {Z Z' : ∀ i, Submodule F (ι i → F)} {X X' : L.Sub κ}

namespace Spans

theorem congr (h : Spans Φ e A Z X) (k : ∀ᶠ i in τ.𝒰, Z i = Z' i) : Spans Φ e A Z' X :=
  h.imp fun _ h => ⟨h.1, (h.2.1.and k).mono fun _ h => h.1.trans h.2, h.2.2⟩

theorem rep (h : Spans Φ e A Z X) : Φ.Rep A (fun i => extend e (Z i)) X := by
  obtain ⟨G, w, h, rfl⟩ := h
  exact (Acts.Rep.range _ A A (w.adm e)).congr (h.mono fun i h => by rw [← h, extend_range])

theorem ratio (h : Spans Φ e A Z X) : Q.Ratio (fun i => finrank F (Z i)) (rk X) := by simpa using h.rep.ratio

theorem le (h : Spans Φ e A Z X) (h' : Spans Φ e A Z' X') (l : ∀ᶠ i in τ.𝒰, Z i ≤ Z' i) : X ≤ X' := h.rep.le h'.rep (l.mono fun _ l => extend_mono e l)

variable (Φ A) in
theorem range (B : Space Q ι' κ') (h : Entries Adm fun i => (T i).map e) :
    Spans Φ e B (fun i => LinearMap.range (T i).mulVecLin) (Φ.op A B fun i => (T i).map e).range := by
  obtain ⟨d, n, C, w⟩ := exists_whole h
  choose G m s using fun i => exists_rows (Set.mem_insert 0 (.range fun v => (d ^ τ.N i : F) • (T i).col v))
  have w : Whole fun i => (G i)ᵀ := ⟨C, w.mono fun i w u v => by
    obtain k | ⟨j, k⟩ := m i v
    · exact (k ▸ low_zero (exp_nonneg _) : Low _ (G i v)) u
    · exact (k ▸ (w · j) : Low _ (G i v)) u⟩
  have k : Spans Φ e B (fun i => LinearMap.range (T i).mulVecLin) _ := ⟨_, w, .of_forall fun i => by
    simp only [range_mulVecLin, col_transpose, s, Submodule.span_insert_zero, Set.range_smul]
    exact Submodule.span_smul_eq_of_isUnit _ _ (by simp [n]), rfl⟩
  exact k.rep.unique (.range _ A B h) (.of_forall fun _ => extend_range ..) ▸ k

theorem image (h : Spans Φ e A Z X) (B : Space Q ι' κ') (k : Entries Adm fun i => (T i).map e) :
    Spans Φ e B (fun i => (Z i).map (T i).mulVecLin) ((Φ.op A B fun i => (T i).map e).image X) := by
  obtain ⟨G, w, h, rfl⟩ := h
  have := range Φ A B (e := e) (T := fun i => T i * G i) (by simpa only [Matrix.map_mul] using k.mul (w.adm e) A.poly)
  simp only [Matrix.map_mul] at this
  rw [← Φ.op_comp A A B k (w.adm e), Lin.Map.range, Lin.Map.image_comp] at this
  exact this.congr (h.mono fun i h => by rw [mulVecLin_mul, LinearMap.range_comp, h])

end Spans
end PCurvatureTheory.Hull.Steps
