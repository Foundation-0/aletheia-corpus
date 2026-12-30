module

public import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabels
public import AbcConjecture.Foundations.Places.FormalWords
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace AbcPoint
open HarderNarasimhan PP.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

theorem pow_dvd_formMat (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ formMat g e i j := by
  rw [formMat, coeff_mul]
  refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_right ?_ _
  have hp : p.1 ≤ i := Nat.le.intro (by simpa using hp)
  rw [rowLinearForm, add_pow, finsetSum_coeff]
  refine Finset.dvd_sum fun m _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exact ((pow_dvd_pow _ (by omega)).mul_left _).mul_right _
  · simp

theorem formMat_eq_zero (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : formMat g e i j = 0 := by
  have := pow_dvd_formMat (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at this

theorem formMat_taylor (a c : A) (j i : Fin e) :
    formMat !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  have l : rowLinearForm !![1, a; 0, c] 0 = X + C a := by simp [rowLinearForm]
  have l' : rowLinearForm !![1, a; 0, c] 1 = C c := by simp [rowLinearForm]
  rw [formMat, l, l', ← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def taylor (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * formMat !![1, a; 0, c] e

theorem trunc_mul {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.castLE h) (fun k _ hk => ?_) (by simp)]
  · simp [trunc]
  · rw [trunc, ite_eq_right fun e => hk (Fin.ext e.symm), zero_mul]

theorem taylor_apply {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    taylor a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [taylor, trunc_mul h, formMat_taylor]
  rfl

theorem intCastMatrix_taylor {q : ℕ} (h : q ≤ e) (a c : ℕ) : intCastMatrix₂ ℚ (taylor (a : ℤ) c q e) = taylor (a : ℚ) c q e := by
  ext j i
  simp [taylor_apply h]

theorem pow_dvd_taylor_mul {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (taylor a c q e * formMat g e) j i := by
  rw [taylor, Matrix.mul_assoc, ← formMat_mul, trunc_mul h]
  simpa [Matrix.mul_apply] using pow_dvd_formMat (g := g * !![1, a; 0, c]) (j.castLE h) i
end Ring

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem map_tensorDirectSum_le {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (directSumSub U).map t ≤ directSumSub V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_directSumSub _ _).2 fun k => ?_
  have : (fun _ : Unit => act M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [act_apply]
  rw [this]
  refine (V k).1.sum_mem fun i _ => ?_
  by_cases hi : t k i = 0
  · rw [hi, zero_smul]; exact (V k).1.zero_mem
  · exact (V k).1.smul_mem _ (h k i hi ((mem_directSumSub _ _).1 hx i))

def coef (z : M.F) (R e : ℕ) : M.Sub (Fin e) := directSumSub fun j : Fin e => z.step (R - j)
def node (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) := (coef z R e).map (formMat g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem node_one : node 1 z R e = coef z R e := by rw [node, formMat_one, PP.Sub.map_one]

theorem node_le (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) : node g' z R e ≤ node g z R e := by
  have e₁ : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit).symm
  have e₂ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_smul]
    simp [Matrix.mul_apply, h]
  rw [node, e₁, formMat_mul, ← PP.Sub.map_map]
  refine map_mono _ (map_tensorDirectSum_le fun k i hk => z.anti (sub_le_sub_left ?_ _))
  exact_mod_cast not_lt.1 fun hlt => hk (formMat_eq_zero e₂ hlt)

theorem node_congr (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    node g' z R e = node g z R e :=
  le_antisymm (node_le hg h) (node_le hg' (by linear_combination -h))

theorem comap_node (hγ : γ.det ≠ 0) : (node (g * γ) z R e).comap (formMat γ e) = node g z R e := by
  rw [node, formMat_mul, ← PP.Sub.map_map, comap_map,
    ker_eq_bot (Matrix.nonsing_inv_mul _ (formMat_det hγ e).isUnit), sup_bot_eq, node]

theorem coef_eq_comap (hz : IsIntegerLabel z R) (he : 2 * R ≤ e) : coef z R e = (filtrationLattice z R).comap (trunc K (2 * R) e) := by
  have act_trunc : ∀ x : Fin e → M.W, act M.W (trunc K (2 * R) e) x = fun j => x (j.castLE he) := fun x =>
    act_pick _ _ (fun j => by simp [trunc]) (fun j i h => by simpa [trunc] using fun e => h (Fin.ext e.symm)) x
  refine ext_mem fun x => ?_
  rw [mem_comap, act_trunc, coef, filtrationLattice, mem_directSumSub, mem_directSumSub]
  refine ⟨fun h j => h (j.castLE he), fun h j => ?_⟩
  rcases lt_or_ge (j : ℕ) (2 * R) with hj | hj
  · exact h ⟨j, hj⟩
  · have hj : 2 * (R : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    rw [top_le_iff.1 (hz.2.1.ge.trans (z.anti (show (R : ℝ) - (j : ℕ) ≤ -R by linarith)))]
    exact mem_top _

theorem node_eq_comap {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a]) (hz : IsIntegerLabel z R)
    (he : 2 * R ≤ e) : node g z R e = (filtrationLattice z R).comap (taylor a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simpa using hc
  rw [← comap_node hγ, taylor, ← comap_comap, ← coef_eq_comap hz he, ← node_one,
    node_congr (g := 1) (by simp) (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ)]
  simp [Matrix.mul_apply, h, mul_comm]

variable {k : ℕ} {D D' : Data M k}

theorem Gam_eq (D : Data M k) (e : ℕ) : D.Gam e = ⨅ v, node (D.g v) (D.z v) (D.R v) e := rfl

theorem Gam_congr (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.Gam e = D.Gam e := by
  rw [Gam_eq, Gam_eq, hz, hR]
  exact iInf_congr fun v => node_congr (D.det v) (D'.det v) (by rw [hg, mul_comm])

theorem fib_congr (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) {p : K × K} (hp : D.Off p) :
    D'.Off p ∧ D'.fib p = D.fib p := by
  have hp' : D'.Off p := ⟨hp.1, fun v => by rw [Data.lin, hg]; exact hp.2 v⟩
  refine ⟨hp', Fil.ext (funext fun a => ?_)⟩
  have idx : D'.idx a = D.idx a := by rw [Data.idx, Data.RR, hR]; rfl
  rw [D'.fib_step hp', D.fib_step hp, Gam_congr hg hz hR, idx]

theorem Gam_succ (D : Data M (k + 1)) (D₀ : Data M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.Gam e = D₀.Gam e ⊓ node (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have same : ∀ v, node (D₀.g v) (D₀.z v) (D₀.R v) e = node (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e :=
    fun v => by rw [hz, hR]; exact node_congr (D.det _) (D₀.det v) (by rw [hg, mul_comm])
  rw [Gam_eq, Gam_eq]
  simp only [same]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  cases v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem length_Gamma_eq (D : Data M k) (he : 2 * D.RR ≤ e) :
    FiniteLengthSystem.lg (D.Gam e) = (e - 2 * D.RR) * M.mass + ∑ v, ((D.z v).mean + D.R v * M.mass) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.length_Gamma_large]
  push_cast
  ring

theorem length_lattice_eq_mean_add (hz : IsIntegerLabel z R) : FiniteLengthSystem.lg (filtrationLattice z R) = z.mean + R * M.mass := by
  rw [filtrationLattice, length_directSumSub, hz.mean_eq, ← Fin.sum_univ_eq_sum_range fun i => FiniteLengthSystem.lg (z.step (R - i))]

end AbcPoint
end AbcFoundations
