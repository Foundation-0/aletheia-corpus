module
public import AbcConjecture.Preliminaries.WittJets.Evaluation
public import AbcConjecture.Preliminaries.WittJets.Truncation

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace AuxWAux
def supFil (k : Type*) [Field k] (n m : ℕ) : Fil (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem mem_supFil {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (supFil k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl

theorem supFil_mono (m : ℕ) : Monotone (supFil k n m).F := fun _ _ _ => le_rfl

theorem supFil_alg (m : ℕ) (c : k) : algebraMap k (MvPolynomial (V n) k) c ∈ (supFil k n m).F 0 :=
  (supported k _).algebraMap_mem c

theorem X_mem_supFil {m : ℕ} {v : V n} (hv : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (supFil k n m).F x :=
  mem_supFil.2 (X_mem_supported.2 hv)

theorem componentsInFiltration_supFil_wittOneCons (m : ℕ) (i : Fin n) :
    ComponentsInFiltration (supFil k n m) 0 m (wittOneCons p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  by_cases h : j = 0
  · simp only [wittOneCons, WittVector.coeff_mk, h, if_true]
    exact (supFil k n m).one |> fun h1 => by simpa using h1
  · simp only [wittOneCons, WittVector.coeff_mk, h, if_false]
    exact X_mem_supFil hj _

theorem componentsInFiltration_supFil_chart (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ComponentsInFiltration (supFil k n m) 0 m (chart p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h1 : ComponentsInFiltration (supFil k n m) 0 m (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    ComponentsInFiltration.teich (X_mem_supFil (Nat.zero_le m) 0)
  have h2 := ComponentsInFiltration.pow (componentsInFiltration_supFil_wittOneCons (p := p) (k := k) m i0) (e i)
  have h3 : ComponentsInFiltration (supFil k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittOneCons p fun j => X (i, j)) := by
    split_ifs
    · exact ComponentsInFiltration.one
    · exact componentsInFiltration_supFil_wittOneCons m i
  have := ComponentsInFiltration.mul (ComponentsInFiltration.mul h1 h2) h3
  simpa [chart] using this

end AuxWAux

open AuxWAux in
theorem ev_supported {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (act B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, ComponentsInFiltration (supFil k n m) 0 m (z i) := fun i j hj => mem_supFil.2 (hz i j hj)
  have hact := fun i => ComponentsInFiltration.act (supFil_alg m) B hz' i
  have : ev k (act B z) P ∈ (supFil k n m).F 0 := by
    refine Fil.aeval_le (supFil k n m) (supFil_mono m) (supFil_alg m) (fun _ => 0) _ 0 P ?_ ?_
    · intro v hv
      have hv2 : v.2 ≤ m := (mem_supported.1 hP) hv
      exact mem_supFil.2 (mem_supFil.1 (hact v.1 v.2 hv2))
    · intro a _; simp [Finsupp.weight_apply]
  exact mem_supFil.1 this

theorem uni_supported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (uni p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [uni, WittVector.coeff_mk]
  exact X_mem_supported.2 hj

open AuxWAux in
theorem chart_supported (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (chart p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := fun j hj =>
  mem_supFil.1 (componentsInFiltration_supFil_chart m e i0 i j hj)

namespace AuxWAux
variable {s : ℕ}

theorem ev_act_mem (Φ : Fil (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, InR Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : WeightedDegreeLe (jetSigmaWeight p) s P) :
    ev k (act B z) P ∈ Φ.F s := by
  refine Fil.aeval_le Φ hm hk (fun v => (jetSigmaWeight p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := InR.act hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [jetSigmaWeight]; push_cast; ring
  · intro a ha
    rw [weight_cast (w := jetSigmaWeight p)]
    exact_mod_cast hP a ha

theorem algebraMap_mem_filLe_zero (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (filLe k u).F 0 := by
  rw [algebraMap_eq]; exact C_mem_filLe u c

theorem inR_jetVariableWeight_wittOneCons (m : ℕ) (i : Fin n) :
    InR (filLe k fun v : V n => (jetVariableWeight p v : ℤ)) 0 m
      (wittOneCons p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [wittOneCons, WittVector.coeff_mk, if_true]
    simpa using (filLe k fun v : V n => (jetVariableWeight p v : ℤ)).one
  · simp only [wittOneCons, WittVector.coeff_mk, h, if_false]
    convert X_mem_filLe (R := k) (fun v : V n => (jetVariableWeight p v : ℤ)) (i, j) using 2
    simp [jetVariableWeight, h]

theorem chart_inR_sig' (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    InR (filLe k fun v : V n => (jetVariableWeight p v : ℤ)) 1 m
      (chart p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := filLe_mono (R := k) fun v : V n => (jetVariableWeight p v : ℤ)
  have h1 : InR (filLe k fun v : V n => (jetVariableWeight p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) := by
    refine ComponentsInFiltration.toR hm (ComponentsInFiltration.teich ?_)
    convert X_mem_filLe (R := k) (fun v : V n => (jetVariableWeight p v : ℤ)) (i, 0) using 2
    simp [jetVariableWeight]
  have h2 := InR.pow hm (inR_jetVariableWeight_wittOneCons (p := p) (k := k) m i0) (e i)
  have h3 : InR (filLe k fun v : V n => (jetVariableWeight p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittOneCons p fun j => X (i, j)) := by
    split_ifs
    · exact ComponentsInFiltration.toR hm ComponentsInFiltration.one
    · exact inR_jetVariableWeight_wittOneCons m i
  have := InR.mul hm (InR.mul hm h1 h2) h3
  simpa [chart] using this

theorem componentsInFiltration_filLe_wittOneCons (m : ℕ) (i i1 : Fin n) :
    ComponentsInFiltration (filLe k fun v : V n => -(w0 i v : ℤ)) 0 m
      (wittOneCons p fun j => (X (i1, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [wittOneCons, WittVector.coeff_mk, if_true]
    simpa using (filLe k fun v : V n => -(w0 i v : ℤ)).one
  · simp only [wittOneCons, WittVector.coeff_mk, h, if_false]
    convert X_mem_filLe (R := k) (fun v : V n => -(w0 i v : ℤ)) (i1, j) using 2
    simp [w0, h]

theorem componentsInFiltration_filLe_chart (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    ComponentsInFiltration (filLe k fun v : V n => -(w0 i v : ℤ)) (if i' = i then -1 else 0) m
      (chart p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  have h1 : ComponentsInFiltration (filLe k fun v : V n => -(w0 i v : ℤ)) (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (V n) k)) := by
    refine ComponentsInFiltration.teich ?_
    convert X_mem_filLe (R := k) (fun v : V n => -(w0 i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [w0, h]
  have h2 := ComponentsInFiltration.pow (componentsInFiltration_filLe_wittOneCons (p := p) (k := k) m i i0) (e i')
  have h3 : ComponentsInFiltration (filLe k fun v : V n => -(w0 i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittOneCons p fun j => X (i', j)) := by
    split_ifs
    · exact ComponentsInFiltration.one
    · exact componentsInFiltration_filLe_wittOneCons m i i'
  have := ComponentsInFiltration.mul (ComponentsInFiltration.mul h1 h2) h3
  simpa [chart] using this

end AuxWAux

open AuxWAux in
theorem weightedDegreeLe_act_universal (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : WeightedDegreeLe (jetSigmaWeight p) s P) : WeightedDegreeLe (jetSigmaWeight p) s (ev k (act B (uni p k)) P) := by
  have hz : ∀ i m, InR (filLe k fun v : V n => (jetSigmaWeight p v : ℤ)) 1 m (uni p k i) := by
    intro i m j _
    simp only [uni, WittVector.coeff_mk]
    convert X_mem_filLe (R := k) (fun v : V n => (jetSigmaWeight p v : ℤ)) (i, j) using 2
    simp only [jetSigmaWeight]; push_cast; ring
  exact mem_filLe_iff_weightedDegreeLe.1 (ev_act_mem _ (filLe_mono _) (algebraMap_mem_filLe_zero _) B _ hz hP)

open AuxWAux in
theorem weightedDegreeLe_act_chart (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : WeightedDegreeLe (jetSigmaWeight p) s P) :
    WeightedDegreeLe (jetVariableWeight p) s (ev k (act B (chart p e i0 (X : V n → MvPolynomial (V n) k))) P) :=
  mem_filLe_iff_weightedDegreeLe.1 (ev_act_mem _ (filLe_mono _) (algebraMap_mem_filLe_zero _) B _
    (fun i m => chart_inR_sig' m e i0 i) hP)

open AuxWAux in
theorem weightGe_act_chart (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : WeightGe (jetTowerWeight p i) μ (ev k (act B (uni p k)) P)) :
    WeightGe (w0 i) μ (ev k (act B (chart p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set z := chart p e i0 (X : V n → MvPolynomial (V n) k) with hzdef
  have heq : ev k (act B z) P = ev k z (ev k (act B (uni p k)) P) := by
    rw [map_ev]; simp only [map_act, map_uni]
  rw [heq]
  refine mem_filLe_iff_weightGe.1 ?_
  refine Fil.aeval_le _ (filLe_mono _) (algebraMap_mem_filLe_zero _) (fun v => -(jetTowerWeight p i v : ℤ)) _ (-μ) _ ?_
    (mem_filLe.1 (mem_filLe_iff_weightGe.2 hP))
  intro v _
  have := componentsInFiltration_filLe_chart (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [jetTowerWeight, h]

end WittJetsTheory
