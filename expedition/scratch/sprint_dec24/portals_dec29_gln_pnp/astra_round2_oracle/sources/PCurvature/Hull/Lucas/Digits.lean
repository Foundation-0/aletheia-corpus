import PCurvature.Hull.Descent.Main
import PCurvature.Hull.Steps.Defs

noncomputable section
namespace PCurvatureTheory.Hull.Lucas
open GaussianFoundations Filter RankTwoForms.Planes Matrix GaussianVarieties Setting Ground
open scoped Kronecker

variable {F : Type} [Field F] [NumberField F] {m σ : Type} [Fintype m] [Fintype σ] [DecidableEq σ] {M p : ℕ}

def digit : Fin M × Fin p ≃ Fin (p * M) := finProdFinEquiv.trans (finCongr (mul_comm ..))

def digits : (σ → Fin M) × (σ → Fin p) ≃ (σ → Fin (p * M)) := (Equiv.arrowProdEquivProdArrow ..).symm.trans (.piCongrRight fun _ => digit)

def dilate (p : ℕ) (G : Matrix (m × (σ → Fin M)) (m × (σ → Fin M)) F) : Matrix (m × (σ → Fin (p * M))) (m × (σ → Fin (p * M))) F :=
  .of fun u v => if (digits.symm u.2).2 = (digits.symm v.2).2 then G (u.1, (digits.symm u.2).1) (v.1, (digits.symm v.2).1) else 0

theorem range_dilate (G : Matrix (m × (σ → Fin M)) (m × (σ → Fin M)) F) :
    LinearMap.range (dilate p G).mulVecLin = lucas p 1 (LinearMap.range G.mulVecLin) (p * M) := by
  have mul x μ l i : (dilate p G *ᵥ x) (μ, digits (l, i)) = (G *ᵥ fun v => x (v.1, digits (v.2, i))) (μ, l) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, ← (digits (p := p) (M := M) (σ := σ)).sum_comp]; simp [dilate]
  have same (l l' : σ → Fin M) (i j : σ → Fin p) : (∀ s, (digits (l, i) s : ℕ) = j s + p * l' s) ↔ l = l' ∧ i = j := by
    rw [← Prod.mk_inj, ← digits.injective.eq_iff, funext_iff]; exact forall_congr' fun _ => (Fin.ext_iff (b := digits (l', j) _)).symm
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    rw [show (dilate p G).mulVecLin x = ∑ i, fun u => if (digits.symm u.2).2 = i then (dilate p G *ᵥ x) u else 0 by ext; simp]
    exact sum_mem fun j _ => Submodule.subset_span ⟨j, _, ⟨fun v => x (v.1, digits (v.2, j)), rfl⟩, fun μ => digits.surjective.forall.2 fun ⟨l, i⟩ => by
      by_cases h : i = j <;> simp [same, mul, Finset.sum_filter, h]⟩
  rintro v ⟨j, _, ⟨x, rfl⟩, e⟩
  refine ⟨fun u => if (digits.symm u.2).2 = j then x (u.1, (digits.symm u.2).1) else 0, funext fun ⟨μ, k⟩ => ?_⟩
  obtain ⟨⟨l, i⟩, rfl⟩ := digits.surjective k
  by_cases h : i = j <;> simp [e, same, mul, Finset.sum_filter, h, ← Pi.zero_def]

theorem onLeg_digit {K : Type} [Field K] (s : σ) (a : Matrix (Fin M) (Fin M) K) :
    onLeg s ((a ⊗ₖ (1 : Matrix (Fin p) _ K)).submatrix digit.symm digit.symm) = (onLeg s a ⊗ₖ 1).submatrix digits.symm digits.symm := by
  have one (u v : σ → Fin p) : (1 : Matrix _ _ K) u v = ∏ l, (1 : Matrix _ _ K) (u l) (v l) := by simp [one_apply, Finset.prod_ite_zero, funext_iff]
  ext u v
  simp only [submatrix_apply, kroneckerMap_apply, onLeg, of_apply, one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  split
  · rfl
  rw [← submatrix_one_equiv digit.symm, ← one_kronecker_one]; rfl

variable [Ground]

theorem exists_factor {Q Q' : Width τ} (G : Frame matrices Q') {ρ : Type} [Fintype ρ] [DecidableEq ρ] (e : ∀ i, Fin (Q i) × ρ ≃ Fin (Q' i)) :
    ∃ H : Frame matrices Q, H.sites = G.sites ∧ ∀ a, H.act a = G.act fun i => (a i ⊗ₖ 1).submatrix (e i).symm (e i).symm := by
  have en {a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar} (h : Entries Adm a) : Entries Adm fun i => (a i ⊗ₖ 1).submatrix (e i).symm (e i).symm :=
    (h.kronecker (P' := Adm) .one fun _ _ => Adm.mul).submatrix _ _
  refine ⟨⟨⟨fun a => G.act fun i => (a i ⊗ₖ 1).submatrix (e i).symm (e i).symm, by simpa using G.act_one,
    fun h k => G.act_congr (en h) (k.mono fun _ k => by rw [k]), fun h k => by simp only [← G.act_add (en h) (en k), add_kronecker]; rfl,
    fun h k => by simp [← G.act_mul (en h) (en k), ← mul_kronecker_mul]⟩, (G.chart.comap fun i => (e i).toEmbedding).fst, ?_⟩, rfl, fun _ => rfl⟩
  intro K _ _ f a h
  refine .trans (by dsimp only; congr 1; ext; simp [apply_ite f, one_apply]) ((G.act_eq f (a := fun i => (a i ⊗ₖ 1).submatrix (e i).symm (e i).symm)
    (h.of_entries (.of_forall fun i u v => ?_))).trans (congrArg _ ?_))
  · by_cases k : ((e i).symm u).2 = ((e i).symm v).2 <;> simp [one_apply, k]
    exact .inr ⟨_, _, rfl⟩
  rw [← Maass.Chart.kernel_eq (R' := G.chart.comap fun i => (e i).toEmbedding) (b := fun i => a i ⊗ₖ 1) (fun i => e i) (fun _ _ _ _ _ => .rfl) (by simp) (by simp)]
  generalize (G.chart.comap fun i => (e i).toEmbedding) = R
  funext i x y
  by_cases h : ∃ u v, R.fst.Links (i := i) u v x y
  · obtain ⟨u, v, h⟩ := h
    obtain ⟨k, l⟩ := h.2
    exact (Maass.Chart.Links.kernel (R := R) (u := (u, k.1)) (v := (v, k.1)) ⟨h.1, k.2, l⟩ _).trans (by simp [h.kernel a])
  rw [Maass.Chart.kernel_eq_zero (a := a) fun u v l => (h ⟨u, v, l⟩).elim]
  exact Maass.Chart.kernel_eq_zero fun ⟨u, r⟩ ⟨v, s⟩ ⟨o, k, l⟩ => mul_eq_zero_of_right _ (one_apply_ne (by rintro (rfl : r = s); exact h ⟨u, v, o, (r, k), l⟩))

theorem op_eq (B : Board σ) (a) : B.frame.op (B.space m) (B.space m) a = ofBlocks fun k l => B.frame.act fun i => (a i).submatrix (k, B.equiv i ·) (l, B.equiv i ·) := by
  classical
  rw [Acts.op_eq, ofBlocks]; congr; ext k l : 2; congr 1; ext i u v
  have same k u x : (k, u) = (B.space m).emb i x ↔ (k, B.equiv i u) = x := by simp [Board.space, Prod.ext_iff, Equiv.eq_symm_apply]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr (and_congr (same k u x) (same l v y)) rfl rfl).trans ?_
  simp [ite_and]

variable [Nonempty σ] {Q : Width τ} [Q.Linear]

theorem exists_coarser (pos : 0 < Q.scale) (p : ℕ+) (pos' : 0 < (Q.times p).scale) (G : σ → Frame matrices (Q.times p)) (d) :
    ∃ (H : σ → Frame matrices Q) (d' : _) (width frame equiv : _) (act : _), letI B : Board σ := ⟨Q, pos, H, d', width, frame, equiv, act⟩; letI B' := Board.ofLegs pos' G d
      (∀ s, (H s).sites = (G s).sites ∧ (H s).Coarser (G s).toActs p) ∧
      ∀ (e : F →+* Qbar) Z X, Steps.Spans B.frame e (B.space m) Z X → Steps.Spans B'.frame e (B'.space m) (fun i => lucas p 1 (Z i) (p * Q i)) X := by
  choose H sites act using fun s => exists_factor (Q := Q) (G s) fun _ => digit
  have d' : Pairwise fun s s' => Disjoint (H s).sites (H s').sites := by simpa only [sites] using d
  obtain ⟨width, -, equiv, -⟩ := Board.exists_frame H d'
  let B' := Board.ofLegs pos' G d
  obtain ⟨frame, -, eq⟩ := exists_factor B'.frame fun i => ((equiv i).prodCongr (.refl _)).trans (digits.trans (B'.equiv i).symm)
  refine ⟨H, d', width, frame, equiv, fun s a h => ?_, fun s => ⟨sites s, .of_forall fun _ => rfl, fun a _ => ?_⟩, ?_⟩
  · rw [eq, act]
    refine .trans (congrArg _ (funext fun i => ?_)) (B'.act_leg s ((h.kronecker (P' := Adm) .one fun _ _ => Adm.mul).submatrix _ _))
    refine .trans ?_ (congrArg (submatrix · _ _) (onLeg_digit (p := p) s (a i)).symm)
    ext; simp; rfl
  · rw [act]; congr; ext i u v
    exact (mul_boole ..).trans (if_congr Fin.ext_iff rfl rfl)
  rintro e Z _ ⟨T, ⟨C, low⟩, span, rfl⟩
  refine ⟨fun i => dilate p (T i), ⟨C, low.mono fun i h u v => ?_⟩, span.mono fun i h => (range_dilate _).trans (by rw [h]), congrArg _ ?_⟩
  · change IsIntegral ℤ (ite ..) ∧ NumberField.house (ite ..) ≤ _
    split; exacts [h _ _, ⟨isIntegral_zero, by simp [NumberField.house, Real.exp_nonneg]⟩]
  refine (op_eq B' _).trans (.trans (congrArg _ (funext₂ fun k l => ?_)) (op_eq ⟨Q, pos, H, d', width, frame, equiv, _⟩ _).symm)
  refine .trans (congrArg _ ?_) (eq _).symm
  ext i u v; simp [one_apply]
  exact (apply_ite e ..).trans (if_congr .rfl rfl (map_zero e))

end PCurvatureTheory.Hull.Lucas
