module

public import AbcConjecture.Foundations.Places.DegreeExistence.Cycle.Membership

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Arith
namespace DegreeCycle
variable {A : Arith} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def Iso (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, perm e S = S'

theorem perm_eq {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : perm e S = S' :=
  sub_ext fun x => (mem_perm e S x).trans (h x)

theorem mem_of_perm_eq {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : perm e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  rw [← h, mem_perm]

theorem Iso.refl (S : A.M.Sub ι) : Iso S S := ⟨.refl ι, perm_eq _ fun _ => Iff.rfl⟩

theorem Iso.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Iso S S') : Iso S' S := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, perm_eq _ fun x => ?_⟩
  rw [← mem_of_perm_eq h]
  simp

theorem Iso.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : Iso S S') (h' : Iso S' S'') :
    Iso S S'' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.trans e', perm_eq _ fun x => ?_⟩
  rw [← mem_of_perm_eq h', ← mem_of_perm_eq h]
  rfl

theorem Iso.iso_directSum {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : Iso S S') (h' : Iso T T') :
    Iso (subDirectSum S T) (subDirectSum S' T') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.sumCongr e', perm_eq _ fun x => ?_⟩
  rw [mem_subDirectSum, mem_subDirectSum, ← mem_of_perm_eq h', ← mem_of_perm_eq h]
  rfl

theorem Iso.copies {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Iso S S') (n : ℕ) : Iso (copies n S) (copies n S') := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.prodCongr (.refl _), perm_eq _ fun x => ?_⟩
  rw [mem_pi, mem_pi]
  refine forall_congr' fun j => ?_
  rw [← mem_of_perm_eq h]
  rfl

theorem iso_directSum_comm (S : A.M.Sub ι) (T : A.M.Sub κ) : Iso (subDirectSum S T) (subDirectSum T S) :=
  ⟨Equiv.sumComm ι κ, perm_eq _ fun x => by rw [mem_subDirectSum, mem_subDirectSum, and_comm]; rfl⟩

theorem iso_directSum_assoc (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    Iso (subDirectSum (subDirectSum S T) V) (subDirectSum S (subDirectSum T V)) :=
  ⟨Equiv.sumAssoc ι κ μ, perm_eq _ fun x => by simp only [mem_subDirectSum, and_assoc]; rfl⟩

theorem iso_directSum_empty [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : Iso (subDirectSum S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, perm_eq _ fun x => ?_⟩
  rw [mem_subDirectSum, Subsingleton.elim (fun k => x (Equiv.sumEmpty ι κ (.inr k))) 0]
  exact and_iff_left T.1.zero_mem

theorem iso_copies_directSum (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    Iso (copies n (subDirectSum S T)) (subDirectSum (copies n S) (copies n T)) :=
  ⟨Equiv.sumProdDistrib ι κ _, perm_eq _ fun x => by simp only [mem_subDirectSum, mem_pi, forall_and]; rfl⟩

theorem copies_familyDirectSum (n : ℕ) (U : ι → A.M.Sub Unit) :
    copies n (HarderNarasimhan.directSumSub U) = HarderNarasimhan.directSumSub fun p : ι × Fin n => U p.1 :=
  sub_ext fun x => by
    simp only [mem_pi, mem_tensorDirectSum, Prod.forall]
    exact forall_comm

theorem iso_copies_mul (m n : ℕ) (S : A.M.Sub ι) : Iso (copies m (copies n S)) (copies (n * m) S) := by
  refine ⟨(Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr finProdFinEquiv), perm_eq _ fun x => ?_⟩
  simp only [mem_pi]
  rw [forall_comm, ← finProdFinEquiv.forall_congr_right, Prod.forall]
  rfl

def succEquiv (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem perm_succEquiv {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    perm (succEquiv ι n) (subDirectSum (S 0) (PP.Sub.pi fun j : Fin n => S j.succ)) = PP.Sub.pi S :=
  perm_eq _ fun x => by
    rw [mem_subDirectSum, mem_pi, mem_pi, Fin.forall_fin_succ]
    rfl

theorem iso_copies_succ (n : ℕ) (S : A.M.Sub ι) : Iso (subDirectSum S (copies n S)) (copies (n + 1) S) :=
  ⟨succEquiv ι n, perm_succEquiv fun _ => S⟩

theorem length_map_of_injective₃ {t : Matrix κ ι ℚ} (ht : Function.Injective (act A.M.W t)) (S : A.M.Sub ι) :
    FiniteLengthSystem.lg (PP.Sub.map t S : A.M.Sub κ) = FiniteLengthSystem.lg S := by
  have hk : S ⊓ PP.Sub.comap t ⊥ = ⊥ := sub_ext fun x => by
    rw [mem_inf, mem_comap, mem_bot, mem_bot, map_eq_zero_iff _ ht]
    exact and_iff_right_of_imp fun h => h ▸ S.1.zero_mem
  rw [FiniteLengthSystem.length_eq_map_add_ker t S, hk, FiniteLengthSystem.length_bot₂, add_zero]

theorem Iso.lg_eq {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Iso S S') : FiniteLengthSystem.lg S = FiniteLengthSystem.lg S' := by
  obtain ⟨e, rfl⟩ := h
  refine (length_map_of_injective₃ (fun x y h => ?_) S).symm
  rw [act_bijectionMatrix_rat, act_bijectionMatrix_rat] at h
  ext i
  simpa using congrFun h (e i)

theorem length_of_isEmpty [IsEmpty ι] (S : A.M.Sub ι) : FiniteLengthSystem.lg S = 0 := by
  have : S = ⊥ := sub_ext fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [this, FiniteLengthSystem.length_bot₂]

theorem length_pi_fin {n : ℕ} (S : Fin n → A.M.Sub ι) :
    FiniteLengthSystem.lg (PP.Sub.pi S : A.M.Sub (ι × Fin n)) = ∑ j, FiniteLengthSystem.lg (S j) := by
  induction n with
  | zero => simp [length_of_isEmpty]
  | succ n ih => rw [← Iso.lg_eq ⟨_, perm_succEquiv S⟩, FiniteLengthSystem.length_oplus, ih, Fin.sum_univ_succ]

theorem length_copies₂ (n : ℕ) (S : A.M.Sub ι) : FiniteLengthSystem.lg (copies n S) = n * FiniteLengthSystem.lg S := by
  simp [length_pi_fin]

theorem length_tensorDirectSum (U : ι → A.M.Sub Unit) : FiniteLengthSystem.lg (HarderNarasimhan.directSumSub U) = ∑ j, FiniteLengthSystem.lg (U j) := by
  let e := (Fintype.equivFin ι).symm
  have : Iso (PP.Sub.pi (fun j => U (e j)) : A.M.Sub (Unit × Fin _)) (HarderNarasimhan.directSumSub U) :=
    ⟨(Equiv.uniqueProd _ _).trans e, perm_eq _ fun x => by
      rw [mem_pi, mem_tensorDirectSum, ← e.forall_congr_right]
      rfl⟩
  rw [← this.lg_eq, length_pi_fin, e.sum_comp fun j => FiniteLengthSystem.lg (U j)]

theorem length_flat_add_length_sharp (S : A.M.Sub (ι ⊕ κ)) : FiniteLengthSystem.lg (flat S) + FiniteLengthSystem.lg (sharp S) = FiniteLengthSystem.lg S := by
  have hk : S ⊓ PP.Sub.comap (intCastMatrix₂ ℚ (fstProjMatrix ι κ)) ⊥ = img (inrMatrix ι κ) (flat S) := sub_ext fun x => by
    rw [mem_inf, mem_comap, mem_bot, mem_map, act_fstProjMatrix_rat]
    constructor
    · rintro ⟨hx, h0⟩
      have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        ext (i | k)
        · exact (congrFun h0 i).symm
        · rfl
      exact ⟨fun k => x (.inr k), by rwa [mem_flat, e], by rwa [act_inrMatrix_rat]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [act_inrMatrix_rat]
      exact ⟨(mem_flat S y).1 hy, rfl⟩
  have hi : Function.Injective (act A.M.W (intCastMatrix₂ ℚ (inrMatrix ι κ))) := fun x y h => by
    rw [act_inrMatrix_rat, act_inrMatrix_rat] at h
    ext k
    exact congrFun h (.inr k)
  rw [FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ (fstProjMatrix ι κ)) S, hk, length_map_of_injective₃ hi, add_comm]

omit [Fintype κ] in
theorem act_mul (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    act A.M.W (s * t) x = act A.M.W s (act A.M.W t x) := by
  ext k
  simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem act_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (act A.M.W (intCastMatrix₂ ℚ g)) := by
  classical
  have hq : Function.Injective (intCastMatrix₂ ℚ g).mulVec := by
    rw [Matrix.mulVec_injective_iff] at hg ⊢
    have e : (intCastMatrix₂ ℚ g).col = fun i => algebraMap ℤ ℚ ∘ g.col i := by
      ext i k
      simp
    rw [e]
    exact linearIndependent_algebraMap_comp_iff.2 hg
  obtain ⟨s, hs⟩ := (Matrix.toLin' (intCastMatrix₂ ℚ g)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hq)
  have h1 : LinearMap.toMatrix' s * intCastMatrix₂ ℚ g = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hs, Matrix.toLin'_one]
  have h2 (x : ι → A.M.W) : act A.M.W (LinearMap.toMatrix' s) (act A.M.W (intCastMatrix₂ ℚ g) x) = x := by
    rw [← act_mul, h1]
    ext i
    simp [act_apply, Matrix.one_apply]
  exact Function.LeftInverse.injective h2

theorem length_img {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FiniteLengthSystem.lg (img g S) = FiniteLengthSystem.lg S := length_map_of_injective₃ (act_injective hg) S

theorem binEntropy_length_nonneg (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (FiniteLengthSystem.lg U) :=
  Real.binEntropy_nonneg ENNReal.toReal_nonneg ((FiniteLengthSystem.length_strictMono.monotone le_top).trans A.mass.le)

end DegreeCycle
end Arith
end AbcFoundations
