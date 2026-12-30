module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialClass
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.PowerLocus
open MvPolynomial WittJetsTheory

section near
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetsTheory.Fil S} {m : ℕ} {a a' b b' : WittVector p S}

structure Near (Φ : WittJetsTheory.Fil S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : ComponentsInFiltration Φ 0 m b
  diff : ComponentsInFiltration Φ (-1) m (a - b)

theorem Near.left (hm : Monotone Φ.F) (h : Near Φ m a b) : ComponentsInFiltration Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem Near.sub (h : Near Φ m a b) (h' : Near Φ m a' b') : Near Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.neg, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.neg

theorem Near.mul (hm : Monotone Φ.F) (h : Near Φ m a b) (h' : Near Φ m a' b') : Near Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).of_eq (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).of_eq (by simp)).add ((h.base.mul h'.diff).of_eq (by simp))

theorem Near.pow (hm : Monotone Φ.F) (h : Near Φ m a b) (e : ℕ) : Near Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using ComponentsInFiltration.one, by simpa using ComponentsInFiltration.zero⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end near

def par (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def ab : Fin 2 → Fin 7 := ![0, 1]

theorem par_ne (v k : Fin 3) : par v k ≠ 6 := by revert v k; decide
theorem ab_ne (k : Fin 2) : ab k ≠ 6 := by revert k; decide
theorem par_mem (v k : Fin 3) : par v k ∈ one := by revert v k; decide
theorem ab_mem (k : Fin 2) : ab k ∈ one := by revert k; decide

theorem sevenTowerDepth_of_ne {n : ℕ} {l : Fin 7} (h : l ≠ 6) : sevenTowerDepth n l = n := ite_eq_right h
theorem sevenTowerDepth_le (m : ℕ) (l : Fin 7) : sevenTowerDepth (m + 1) l ≤ m + 1 := by unfold sevenTowerDepth; split_ifs <;> omega
theorem dep_par (n : ℕ) (v k : Fin 3) : constDepth 3 n k = sevenTowerDepth n (par v k) := (sevenTowerDepth_of_ne (par_ne v k)).symm
theorem dep_ab (n : ℕ) (k : Fin 2) : constDepth 2 n k = sevenTowerDepth n (ab k) := (sevenTowerDepth_of_ne (ab_ne k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def xs (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (par v i)) (ab k)

theorem map_sig (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (ab k)) = sig v e (fun i => f (z i)) (ab k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, ab]

theorem map_powerLocusCoord (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (xs v e w k) = xs v e (fun l => f (w l)) k :=
  map_sig v e f _ k

theorem xs_sig_eq_sig_ab (z : Fin 3 → A) (k : Fin 2) : xs v e (sig v e z) k = sig v e z (ab k) := by
  have : (fun i => sig v e z (par v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [xs, this]
end ring

section fil
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetsTheory.Fil S} {m : ℕ} (v : Fin 3) (e : ℕ)

theorem sigma_isobaric (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, ComponentsInFiltration Φ 1 m (z i)) (k : Fin 2) :
    ComponentsInFiltration Φ (e + 1 : ℕ) m (sig v e z (ab k)) := by
  have h0 : ComponentsInFiltration Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : ComponentsInFiltration Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).of_eq (by simp)
  have h2 : ComponentsInFiltration Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.neg
  fin_cases v <;> fin_cases k <;> assumption

theorem sig_near (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i, Near Φ m (z i) (z' i)) (k : Fin 2) :
    Near Φ m (sig v e z (ab k)) (sig v e z' (ab k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.sub h0
  fin_cases v <;> fin_cases k <;> assumption
end fil

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def eta : Pt p (Fin 2) (O K (sevenTowerDepth (m + 1))) :=
  fun k => uni p (sevenTowerDepth (m + 1)) K (ab k) - xs v e (uni p (sevenTowerDepth (m + 1)) K) k

variable (K m) in
def renameIntoSevenTower : O K (constDepth 3 (m + 1)) →ₐ[K] O K (sevenTowerDepth (m + 1)) := rename (vmap (par v) (dep_par (m + 1) v))

theorem jv_ev_xo_eq_ev_xs (Q : O K (constDepth 2 (m + 1))) :
    renameIntoSevenTower K m v (ev K _ (xo p K m v e) Q) = ev K _ (xs v e (uni p (sevenTowerDepth (m + 1)) K)) Q := by
  rw [map_ev]
  congr 2
  funext k
  have hx : xo p K m v e k = sig v e (uni p (constDepth 3 (m + 1)) K) (ab k) := by fin_cases k <;> rfl
  rw [Pt.map, hx, map_sig, xs]
  congr 1
  funext i
  exact map_rename_uni (dep_par (m + 1) v) i

theorem uni_isobaric_sevenTowerDepth {l : Fin 7} (hl : l ≠ 6) :
    ComponentsInFiltration (degFil p (sevenTowerDepth (m + 1)) K (m + 1) Finset.univ) 1 m (uni p (sevenTowerDepth (m + 1)) K l) := by
  simpa [sevenTowerDepth_of_ne hl] using uni_isobaric_degFil (p := p) (dep := sevenTowerDepth (m + 1)) (K := K) (n := m + 1) Finset.univ l m

theorem inI_degFil_xs (k : Fin 2) : ComponentsInFiltration (degFil p (sevenTowerDepth (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (xs v e (uni p (sevenTowerDepth (m + 1)) K) k) :=
  sigma_isobaric v e degFil_mono (fun i => uni_isobaric_sevenTowerDepth (par_ne v i)) k

theorem eta_isobaric_degFil (k : Fin 2) :
    ComponentsInFiltration (degFil p (sevenTowerDepth (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (eta p K m v e k) := by
  rw [eta, sub_eq_add_neg]
  exact ((uni_isobaric_sevenTowerDepth (ab_ne k)).mono degFil_mono (by omega)).add (inI_degFil_xs v e k).neg

theorem uni_near (y : Pt p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ one) :
    Near (indFil (sevenTowerDepth (m + 1)) K (m + 1) one y) m (uni p (sevenTowerDepth (m + 1)) K l)
      (Pt.map (C : K →+* O K (sevenTowerDepth (m + 1))) y l) := by
  refine ⟨ComponentsInFiltration.cst (indFil_C y) (y l), ?_⟩
  simpa [sevenTowerDepth_of_ne hl, hl'] using uni_sub_isobaric_indFil (dep := sevenTowerDepth (m + 1)) (n := m + 1) one y l (m := m)
    (by rw [sevenTowerDepth_of_ne hl]; omega)

theorem eta_isobaric_indFil (z : Fin 3 → ℤ) (k : Fin 2) :
    ComponentsInFiltration (indFil (sevenTowerDepth (m + 1)) K (m + 1) one (auxiliaryPoint p K (sig v e z))) (-1) m (eta p K m v e k) := by
  set y := auxiliaryPoint p K (sig v e z) with hy
  have h1 := uni_near (m := m) y (ab_ne k) (ab_mem k)
  have h2 := sig_near v e (indFil_mono y) (fun i => uni_near (m := m) y (par_ne v i) (par_mem v i)) k
  have h3 := (h1.sub h2).diff
  have h4 : xs v e (Pt.map (C : K →+* O K (sevenTowerDepth (m + 1))) y) k = Pt.map (C : K →+* O K (sevenTowerDepth (m + 1))) y (ab k) := by
    rw [hy, Pt.map_integerPoint]
    have := map_powerLocusCoord v e (Int.castRingHom (WittVector p (O K (sevenTowerDepth (m + 1))))) (sig v e z) k
    rw [xs_sig_eq_sig_ab] at this
    exact this.symm
  rw [xs] at h4
  rwa [h4, sub_self, sub_zero] at h3

theorem taylor_genericPoint (P : O K (constDepth 2 (m + 1))) :
    ev K _ (fun k => uni p (sevenTowerDepth (m + 1)) K (ab k)) P = ∑ I ∈ (cop p _ K P).support,
      renameIntoSevenTower K m v (ev K _ (xo p K m v e) (D p K I P)) * ev K _ (eta p K m v e) (monomial I 1) := by
  have : (fun k => uni p (sevenTowerDepth (m + 1)) K (ab k)) = xs v e (uni p (sevenTowerDepth (m + 1)) K) + eta p K m v e := by
    funext k; simp [eta]
  rw [this, taylor _ _ P subset_rfl]
  simp only [jv_ev_xo_eq_ev_xs]

theorem term_dLe {P : O K (constDepth 2 (m + 1))} {δ : ℝ} (hδ : P ∈ weightedDegreeLE p _ K 1 δ) (I : Mon (constDepth 2 (m + 1))) :
    renameIntoSevenTower K m v (ev K _ (xo p K m v e) (D p K I P)) * ev K _ (eta p K m v e) (monomial I 1) ∈
      weightedDegreeLE p (sevenTowerDepth (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := ev_dLe (sevenTowerDepth_le m) (inI_degFil_xs v e) (D_dLe I hδ)
  have hI : (monomial I 1 : O K (constDepth 2 (m + 1))) ∈ weightedDegreeLE p _ K 1 (deg p 1 I) :=
    mem_dLe.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := ev_dLe (sevenTowerDepth_le m) (eta_isobaric_degFil v e) hI
  rw [jv_ev_xo_eq_ev_xs]
  convert dLe_mul h1 h2 using 2
  push_cast; ring

theorem eta_pow_indGt (z : Fin 3 → ℤ) {θ : ℝ} {I : Mon (constDepth 2 (m + 1))} (hI : θ < deg p 1 I) :
    ev K _ (eta p K m v e) (monomial I 1) ∈ indGt _ K (auxiliaryPoint p K (sig v e z)) (towerIndicator one) θ :=
  dGt_of_dGe (ev_monomial_dGe (sevenTowerDepth_le m) (eta_isobaric_indFil v e z) I) hI

end AbcFoundations.WittJets.WittPolynomials.PowerLocus
