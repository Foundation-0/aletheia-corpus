module
public import AbcConjecture.Preliminaries.WittJets.Carry

@[expose] public section

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem ev_X (z : Fin n → WittVector p S) (v : V n) : ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
theorem map_ev (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  have : φ.comp (ev k z) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) := by
    ext v; simp [ev]
  exact DFunLike.congr_fun this P
theorem map_uni (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (uni p k i) = z i := by
  ext j; simp [ev, uni]
theorem map_cst (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (cst p k S c) = cst p k S' c := by
  ext j; simp [cst]
theorem map_act (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (act B z i) =
      act B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp only [act, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, map_cst]
theorem map_wittOneCons (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (wittOneCons p y) = wittOneCons p fun j => φ (y j) := by
  ext j; by_cases h : j = 0 <;> simp [wittOneCons, h]
theorem map_chart (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (chart p e i0 y i) = chart p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [chart, h, map_wittOneCons]
theorem act_act (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    act B' (act B z) = act (B' * B) z := by
  simp only [act, Matrix.mulVec_mulVec, Matrix.map_mul]
theorem act_one (z : Fin n → WittVector p S) :
    act (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  simp [act]
theorem act_add (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    act B (fun i => z i + z' i) = fun i => act B z i + act B z' i :=
  Matrix.mulVec_add _ z z'
theorem ev_uni (P : MvPolynomial (V n) k) : ev k (uni p k) P = P := by
  have : ev k (uni p k) = AlgHom.id k (MvPolynomial (V n) k) := by
    ext v : 1; simp [ev, uni]
  rw [this]; rfl
theorem ev_congr {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v hv _
    simpa [ev] using truncate_eq_iff.1 (h v.1) v.2 (hP hv)
theorem truncate_act {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (act B z i) = WittVector.truncate m (act B z' i) := by
  simp only [act, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

end WittJetsTheory
