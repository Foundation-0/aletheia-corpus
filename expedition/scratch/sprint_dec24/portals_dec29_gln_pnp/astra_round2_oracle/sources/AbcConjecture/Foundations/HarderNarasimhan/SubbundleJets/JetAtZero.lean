module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleRank
public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.PolynomialColumns

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace BundleJets
open PP.Sub FiniteLengthSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (𝔟 : Subbundle₂ M)

theorem rank_degree_congr {N : FiniteLengthSystem.{0} K} {𝔞 : Subbundle₂ N} {𝔟 : Subbundle₂ M} (h : ∀ e, lg (𝔞.b e) = lg (𝔟.b e)) :
    𝔞.rk = 𝔟.rk ∧ (𝔞.FinDeg ↔ 𝔟.FinDeg) ∧ 𝔞.dg = 𝔟.dg := by
  simp only [Subbundle₂.FinDeg, Subbundle₂.dg, Subbundle₂.rk, h, and_self]

theorem tendsto_length_add_sub (q : ℕ) : Tendsto (fun e => lg (𝔟.b (e + q)) - lg (𝔟.b e)) atTop (𝓝 (q * 𝔟.rk)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (𝔟.tendsto_rk.comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔟.rk]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl

def jet0 (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)

theorem monotone_map_trunc (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) :=
  monotone_nat_of_le_succ fun e => by
    rw [trunc_eq q e, ← trunc_mul_mulBy (e' := e + 1) (by simp), ← PP.Sub.map_map]
    exact map_mono _ (map_mulBy_le 𝔟.sat.mul fun j hj => by simp; omega)

theorem map_mulBy_le_jetAtZero (p : K[X]) (e q : ℕ) : (𝔟.b e).map (mulBy p e q) ≤ jet0 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← trunc_mul_mulBy le_rfl q, ← PP.Sub.map_map]
  exact map_mono _ (map_mulBy_le 𝔟.sat.mul fun j hj => by omega)

theorem length_jetAtZero (q : ℕ) : lg (jet0 𝔟 q) = q * 𝔟.rk := by
  have h := (RkLat.tendsto_val_iSup (L := M.Sub (Fin q)) (monotone_map_trunc 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (tendsto_length_add_sub 𝔟 q)
  rw [length_eq_length_map_add_length_comap (ker_mulBy_X_pow q e) (ker_trunc q e) (𝔟.b (e + q)),
    (SatBy.X_pow 𝔟.sat q).comap_eq e _ rfl, add_sub_cancel_right]
  rfl

theorem jetAtZero_map_trunc {q q' : ℕ} (h : q ≤ q') : (jet0 𝔟 q').map (trunc K q q') = jet0 𝔟 q := by
  simp only [jet0, map_iSup, PP.Sub.map_map, trunc_mul_trunc h]

theorem jetAtZero_map_mulBy_le (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (jet0 𝔟 q).map (mulBy (r * X ^ i) q n) ≤ jet0 𝔟 n := by
  simp only [jet0, map_iSup, PP.Sub.map_map, mulBy_mul_trunc r hn]
  exact iSup_le fun e => map_mulBy_le_jetAtZero 𝔟 _ e n

theorem jetAtZero_map_mulBy_le_self (r : K[X]) (q : ℕ) : (jet0 𝔟 q).map (mulBy r q q) ≤ jet0 𝔟 q := by
  simpa using jetAtZero_map_mulBy_le 𝔟 r (i := 0) (le_refl q)

theorem jetAtZero_comap_pow (q i : ℕ) : (jet0 𝔟 (q + i)).comap (mulBy (X ^ i) q (q + i)) = jet0 𝔟 q := by
  refine (eq_of_le_of_length_le (map_le_iff.1 ?_) ?_).symm
  · simpa using jetAtZero_map_mulBy_le 𝔟 1 (le_refl (q + i))
  · have h := length_eq_length_map_add_length_comap (ker_mulBy_X_pow i q) (ker_trunc i q) (jet0 𝔟 (q + i))
    rw [jetAtZero_map_trunc 𝔟 (Nat.le_add_left i q), length_jetAtZero, length_jetAtZero, Nat.cast_add] at h
    rw [length_jetAtZero]
    linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem inv_formMat (e : ℕ) : (formMat g e)⁻¹ = formMat g⁻¹ e :=
  Matrix.inv_eq_left_inv (by rw [← formMat_mul, Matrix.mul_nonsing_inv g hg.isUnit, formMat_one])

theorem comap_formMat {e : ℕ} (A : M.Sub (Fin e)) : A.comap (formMat g e) = A.map (formMat g⁻¹ e) := by
  rw [comap_eq_map_inv (formMat_det hg e), inv_formMat hg]

theorem sat_chart : Fam.Sat fun e => (𝔟.b e).comap (formMat g e) := by
  simp only [comap_formMat hg]
  simpa using 𝔟.sat.sat_mobius (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)⁻¹

def chart : Subbundle₂ M := ⟨_, sat_chart 𝔟 hg⟩

theorem jet_eq (q : ℕ) : 𝔟.jet g q = jet0 (chart 𝔟 hg) q := rfl

theorem rk_chart : (chart 𝔟 hg).rk = 𝔟.rk :=
  (rank_degree_congr fun e => (length_map_of_ker_eq_bot (ker_eq_bot_of_det (formMat_det hg e)) _).symm.trans
    (congrArg lg (map_comap_of_det (formMat_det hg e) _))).1

theorem length_jet_eq_mul_rank (q : ℕ) : lg (𝔟.jet g q) = q * 𝔟.rk := by rw [jet_eq 𝔟 hg, length_jetAtZero, rk_chart]

theorem map_jetMat (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (jetMat g q e) = (A.comap (formMat g e)).map (trunc K q e) := by
  rw [comap_eq_map_inv (formMat_det hg e), PP.Sub.map_map, jetMat]

omit hg in
theorem evRow_zeroPt (e : ℕ) : evRow (zeroPt g) e * formMat g e = g.det ^ (e - 1) • (coord K 1 0 * trunc K 1 e) := by
  rw [evRow_mul_formMat]
  ext _ j
  have h₀ : g 0 0 * -g 0 1 + g 0 1 * g 0 0 = 0 := by ring
  have h₁ : g 1 0 * -g 0 1 + g 1 1 * g 0 0 = g.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [evRow, zeroPt, h₀, h₁, Matrix.smul_apply, Matrix.mul_apply, coord, trunc]
  rcases eq_or_ne (j : ℕ) 0 with h | h
  · simp [h]
  · simp [h, h.symm]

theorem jet_one : (𝔟.jet g 1).map (coord K 1 0) = 𝔟.fib (zeroPt g) := by
  rw [Subbundle₂.jet, map_iSup]
  refine iSup_congr fun e => ?_
  rw [PP.Sub.map_map, ← map_smul_of_isUnit (hg.isUnit.pow (e - 1)), ← evRow_zeroPt, ← PP.Sub.map_map,
    map_comap_of_det (formMat_det hg e)]

omit hg in
theorem map_directSumSub_le {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (directSumSub fun _ => S).map t ≤ directSumSub fun _ => S := by
  have h : ∀ n, (directSumSub fun _ : Fin n => S) = S.pow (Fin n) := fun n =>
    ext_mem fun x => (mem_directSumSub _ x).trans mem_pow.symm
  rw [h, h]
  exact map_pow_le t S

theorem const_jet (S : M.Sub Unit) (q : ℕ) : (Subbundle₂.const S).jet g q = directSumSub fun _ => S := by
  refine eq_of_le_of_length_le (iSup_le fun e => ?_) ?_
  · rw [← map_jetMat hg]
    exact map_directSumSub_le _ S
  · simp [length_directSumSub, length_jet_eq_mul_rank _ hg, Subbundle₂.const_rk]

end BundleJets
end HarderNarasimhan
end AbcFoundations
