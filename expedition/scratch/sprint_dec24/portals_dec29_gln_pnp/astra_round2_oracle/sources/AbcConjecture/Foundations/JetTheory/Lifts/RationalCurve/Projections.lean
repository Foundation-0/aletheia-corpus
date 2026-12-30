module

public import AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations
public import AbcConjecture.Foundations.JetTheory.IndependenceClass
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.Step
open HCone Hadamard

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {𝒦 : Set X}

theorem nrm_proj_sq (h : IsCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    nrm (proj 𝒦 z) ^ 2 = nrm z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_eq, (proj_cone h hc z).2.1]
  ring

theorem nrm_proj_le (h : IsCone 𝒦) (hc : IsClosed 𝒦) (z : X) : nrm (proj 𝒦 z) ≤ nrm z :=
  (sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (by rw [nrm_proj_sq h hc]; exact sub_le_self _ (sq_nonneg _))

omit [Hadamard X] in
theorem nrm_le_add_dist (x y : X) : nrm x ≤ nrm y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)

theorem nrm_box_le (x y : X) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by
  simpa [nrm] using dist_box x y 0 0

theorem sq_le_nrm_proj (h : IsCone 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ} (hϱ : 0 ≤ ϱ) (hκ : 0 ≤ κ)
    (low : ϱ * nrm g ^ 2 - κ * nrm g ≤ ip u g) : ϱ ^ 2 * nrm g ^ 2 - 2 * κ * ϱ * nrm g ≤ nrm (proj 𝒦 u) ^ 2 := by
  have up : ip u g ≤ nrm (proj 𝒦 u) * nrm g :=
    ((proj_cone h hc u).2.2.1 g hg).trans ((le_abs_self _).trans (abs_coneInner_le _ _))
  rcases (nrm_nonneg g).eq_or_lt with h₀ | pos
  · simp [← h₀, sq_nonneg]
  have lin : ϱ * nrm g - κ ≤ nrm (proj 𝒦 u) := le_of_mul_le_mul_right (by linarith) pos
  have : 0 ≤ ϱ * nrm g := by positivity
  rcases le_total (ϱ * nrm g) κ with hle | hle
  · nlinarith [sq_nonneg (nrm (proj 𝒦 u))]
  · nlinarith [sq_nonneg κ, pow_le_pow_left₀ (sub_nonneg.2 hle) lin 2]
end Cone

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ : Type}

theorem mass_one (W : LeveledPartitionPartyModel K) : mass (W.M.Sub Unit) = 1 := W.mass

theorem dist_centered_self (x : W.M.F) : dist x.ctr x = |x.mean| := by
  rw [Fil.ctr, Fil.dist_addConst_self (mass_one W), abs_neg]

theorem dist_proj_proj_le₂ (Z : NameSampleSpace → Γ) (x y : W.M.F) : dist (prZ Z x) (prZ Z y) ≤ dist x y := by
  simpa [prZ] using (proj_lip ((cone_fix Z).1.cconv (cone_fix Z).2)).dist_le_mul x y

theorem fix_proj₂ (Z : NameSampleSpace → Γ) (x : W.M.F) : Fix Z (prZ Z x) := (proj_cone (cone_fix Z).1 (cone_fix Z).2 x).1

theorem mean_proj_eq_zero (Z : NameSampleSpace → Γ) {x : W.M.F} (hx : x.mean = 0) : (prZ Z x).mean = 0 := by
  have fix : Fix Z (prZ Z x).ctr := fun g hg => by
    rw [Fil.ctr, W.smul_def, W.mv_addConst, ← W.smul_def, fix_proj₂ Z x g hg]
  have near : dist x (prZ Z x).ctr ≤ dist x (prZ Z x) := by
    rw [dist_comm, dist_comm x]
    exact (dist_centered_le (mass_one W) _ hx).1
  have e : (prZ Z x).ctr = prZ Z x := proj_unique ((cone_fix Z).1.cconv (cone_fix Z).2) fix near
  rw [← e, Fil.mean_centered (mass_one W)]

theorem norm_projInvariant_le_abs_mean {A : Arith} (u : A.M.F) : nrm (pr0 u) ≤ |u.mean| := by
  obtain ⟨inv, self, -⟩ := proj_cone (X := A.M.F) isCone_isRenamingInvariant.1 isCone_isRenamingInvariant.2 u
  change ip u (pr0 u) = nrm (pr0 u) ^ 2 at self
  have ctr : ip u.ctr (pr0 u) ≤ 0 := inInvariantPolarCone_of_mean_eq_zero₂ (Fil.mean_centered (mass_one _) u) _ inv
  rw [Fil.ctr, Fil.inner_addConst_left, self] at ctr
  have mean : u.mean * (pr0 u).mean ≤ |u.mean| * nrm (pr0 u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Fil.abs_mean_le_nrm (mass_one _) _) (abs_nonneg _)
  rcases (nrm_nonneg (pr0 u)).eq_or_lt with h₀ | pos
  · exact h₀ ▸ abs_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) pos

end AbcFoundations.JetTheory.Step
