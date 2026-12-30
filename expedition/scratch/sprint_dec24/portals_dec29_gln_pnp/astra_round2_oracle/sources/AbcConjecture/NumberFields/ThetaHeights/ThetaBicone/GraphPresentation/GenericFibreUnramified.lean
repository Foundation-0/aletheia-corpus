module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.SmoothPresentation
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

private theorem eval_linearCoord [Fintype ι] (a : Fin d → ι → ℂ) (x : ι → ℂ) (j : Fin d) :
    eval x (linearCoord a j) = ∑ i, a j i * x i := by
  simp [linearCoord]

private theorem continuous_mvEval {σ : Type} (Q : MvPolynomial σ ℂ) :
    Continuous (fun s : σ → ℂ => eval s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply i)

private theorem contDiff_mvEval {σ : Type} [Fintype σ] {n : WithTop ℕ∞} (Q : MvPolynomial σ ℂ) :
    ContDiff ℂ n (fun s : σ → ℂ => eval s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem contDiff_evalPair {n : WithTop ℕ∞} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun w : (Fin d → ℂ) × ℂ => evalPair F w.1 w.2) := by
  have : (fun w : (Fin d → ℂ) × ℂ => evalPair F w.1 w.2) = fun w =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval w.1 (F.coeff k) * w.2 ^ k := by
    funext w
    simp [evalPair, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact ContDiff.sum fun k _ => ((contDiff_mvEval _).comp contDiff_fst).mul (contDiff_snd.pow k)

private theorem exists_equiv_hasFDerivAt (φ : (Fin d → ℂ) × ℂ → ℂ) (z : (Fin d → ℂ) × ℂ)
    (hφ : DifferentiableAt ℂ φ z) {c : ℂ} (hc : HasDerivAt (fun y => φ (z.1, y)) c z.2)
    (hc0 : c ≠ 0) :
    ∃ e : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ),
      HasFDerivAt (fun w => (w.1, φ w)) (e : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) z := by
  set L : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ φ z)
  have hLd : HasFDerivAt (fun w : (Fin d → ℂ) × ℂ => (w.1, φ w)) L z :=
    hasFDerivAt_fst.prodMk hφ.hasFDerivAt
  have h01 : fderiv ℂ φ z (0, 1) = c := by
    have h1 : HasDerivAt (fun y : ℂ => ((z.1, y) : (Fin d → ℂ) × ℂ)) ((0 : Fin d → ℂ), (1 : ℂ))
        z.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := hφ.hasFDerivAt.comp_hasDerivAt z.2 h1
    exact h2.unique hc
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
    have hw1 : w.1 = 0 := congrArg Prod.fst hw
    have hw2 : fderiv ℂ φ z w = 0 := congrArg Prod.snd hw
    have hw' : w = w.2 • ((0 : Fin d → ℂ), (1 : ℂ)) := by
      ext <;> simp [hw1]
    rw [hw', map_smul, h01, smul_eq_mul] at hw2
    have : w.2 = 0 := by
      rcases mul_eq_zero.1 hw2 with h | h
      · exact h
      · exact absurd h hc0
    rw [hw', this, zero_smul]
  refine ⟨(LinearEquiv.ofInjectiveEndo (L : ((Fin d → ℂ) × ℂ) →ₗ[ℂ] ((Fin d → ℂ) × ℂ))
    hinj).toContinuousLinearEquiv, ?_⟩
  convert hLd using 1
  exact ContinuousLinearMap.ext fun w => rfl

private theorem continuous_coords (𝒢 : GraphData ι d) : Continuous 𝒢.coords :=
  continuous_pi fun j => continuous_mvEval (𝒢.coord j)

private theorem exists_local_graph [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {𝒢 : GraphData ι d} (h𝒢 : 𝒢.IsPresentation P h) {q : ι → ℂ}
    (hq : q ∈ zeroLocus ℂ P) (hD : eval (𝒢.coords q) 𝒢.disc ≠ 0) :
    ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → ι → ℂ), IsOpen U ∧ 𝒢.coords q ∈ U ∧
      (∀ s ∈ U, ContDiffAt ℂ 1 ψ s) ∧ (∀ s ∈ U, ψ s ∈ zeroLocus ℂ P ∧ 𝒢.coords (ψ s) = s) ∧
      ∃ O : Set (ι → ℂ), IsOpen O ∧ q ∈ O ∧
        ∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.coords x ∈ U ∧ ψ (𝒢.coords x) = x := by
  obtain ⟨-, -, -, -, -, hF, hG, hroot, hsep⟩ := h𝒢
  let φ : (Fin d → ℂ) × ℂ → ℂ := fun w => evalPair 𝒢.eqn w.1 w.2
  let dφ : (Fin d → ℂ) × ℂ → ℂ := fun w => evalPair (Polynomial.derivative 𝒢.eqn) w.1 w.2
  have hφd : ContDiff ℂ 1 φ := contDiff_evalPair 𝒢.eqn
  have hdφc : Continuous dφ := (contDiff_evalPair (n := 0) _).continuous
  have hderiv : ∀ w : (Fin d → ℂ) × ℂ, HasDerivAt (fun y => φ (w.1, y)) (dφ w) w.2 := by
    intro w
    have := (𝒢.eqn.map (MvPolynomial.eval w.1)).hasDerivAt w.2
    simpa [φ, dφ, evalPair, Polynomial.derivative_map] using this
  have hequiv : ∀ w, dφ w ≠ 0 → ∃ e : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ),
      HasFDerivAt (fun w => (w.1, φ w)) (e : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) w :=
    fun w hw => exists_equiv_hasFDerivAt φ w
      ((hφd.differentiable one_ne_zero) w) (hderiv w) hw
  let Φ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun w => (w.1, φ w)
  have hΦ : ContDiff ℂ 1 Φ := contDiff_fst.prodMk hφd
  set z₀ : (Fin d → ℂ) × ℂ := (𝒢.coords q, eval q 𝒢.sep)
  have hdz₀ : dφ z₀ ≠ 0 := by
    have hs := hsep _ hD
    have h0 : Polynomial.aeval (eval q 𝒢.sep) (𝒢.eqn.map (MvPolynomial.eval (𝒢.coords q))) = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]
      exact hF q hq
    have := hs.aeval_derivative_ne_zero h0
    rw [Polynomial.coe_aeval_eq_eval] at this
    simpa [dφ, evalPair, z₀, Polynomial.derivative_map] using this
  obtain ⟨e₀, he₀⟩ := hequiv z₀ hdz₀
  set R := (hΦ.contDiffAt (x := z₀)).toOpenPartialHomeomorph Φ he₀ one_ne_zero
  have hRcoe : (R : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ) = Φ := rfl
  have hV : IsOpen (R.target ∩ R.symm ⁻¹' {w | dφ w ≠ 0}) :=
    R.continuousOn_symm.isOpen_inter_preimage R.open_target (isOpen_ne_fun hdφc continuous_const)
  let U : Set (Fin d → ℂ) := ((fun s => ((s, 0) : (Fin d → ℂ) × ℂ)) ⁻¹'
    (R.target ∩ R.symm ⁻¹' {w | dφ w ≠ 0})) ∩ {s | eval s 𝒢.disc ≠ 0}
  have hUo : IsOpen U := (hV.preimage (continuous_id.prodMk continuous_const)).inter
    (isOpen_ne_fun (continuous_mvEval _) continuous_const)
  let y : (Fin d → ℂ) → ℂ := fun s => (R.symm (s, 0)).2
  let ψ : (Fin d → ℂ) → ι → ℂ := fun s i => evalPair (𝒢.numer i) s (y s) / eval s 𝒢.disc
  have hRs : ∀ s ∈ U, R.symm (s, 0) = (s, y s) ∧ φ (s, y s) = 0 := by
    intro s hs
    have h1 := R.right_inv hs.1.1
    rw [hRcoe] at h1
    have ha : (R.symm (s, 0)).1 = s := congrArg Prod.fst h1
    have hb : φ (R.symm (s, 0)) = 0 := congrArg Prod.snd h1
    have he : R.symm (s, 0) = (s, y s) := Prod.ext ha rfl
    exact ⟨he, he ▸ hb⟩
  have hψpt : ∀ x ∈ zeroLocus ℂ P, ∀ s, 𝒢.coords x = s → eval x 𝒢.sep = y s →
      eval s 𝒢.disc ≠ 0 → ψ s = x := by
    intro x hx s hxs hxl hDs
    have hx' := (hG x hx (by rw [hxs]; exact hDs)).2
    funext i
    have hi := hx' i
    rw [hxs, hxl] at hi
    change evalPair (𝒢.numer i) s (y s) / eval s 𝒢.disc = x i
    rw [div_eq_iff hDs, mul_comm]
    exact hi.symm
  let O : Set (ι → ℂ) := (fun x => (𝒢.coords x, eval x 𝒢.sep)) ⁻¹'
      (R.source ∩ ({w | dφ w ≠ 0} ∩ {w | eval w.1 𝒢.disc ≠ 0}))
  have hOo : IsOpen O :=
    (R.open_source.inter ((isOpen_ne_fun hdφc continuous_const).inter
      (isOpen_ne_fun ((continuous_mvEval _).comp continuous_fst) continuous_const))).preimage
      ((continuous_coords 𝒢).prodMk (continuous_mvEval _))
  have hqO : q ∈ O :=
    ⟨(hΦ.contDiffAt (x := z₀)).mem_toOpenPartialHomeomorph_source he₀ one_ne_zero, hdz₀, hD⟩
  have hOgood : ∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.coords x ∈ U ∧ ψ (𝒢.coords x) = x := by
    rintro x ⟨hxX, hxO, hxd, hxD⟩
    have hmap : R (𝒢.coords x, eval x 𝒢.sep) = (𝒢.coords x, 0) := by
      rw [hRcoe]
      exact Prod.ext rfl (hF x hxX)
    have htgt : ((𝒢.coords x, 0) : (Fin d → ℂ) × ℂ) ∈ R.target := hmap ▸ R.map_source hxO
    have hinv : R.symm (𝒢.coords x, 0) = (𝒢.coords x, eval x 𝒢.sep) := by
      rw [← hmap]; exact R.left_inv hxO
    have hmem : 𝒢.coords x ∈ U := ⟨⟨htgt, by
      change dφ (R.symm (𝒢.coords x, 0)) ≠ 0
      rw [hinv]; exact hxd⟩, hxD⟩
    refine ⟨hmem, hψpt x hxX _ rfl ?_ hxD⟩
    change eval x 𝒢.sep = (R.symm (𝒢.coords x, 0)).2
    rw [hinv]
  refine ⟨U, ψ, hUo, (hOgood q ⟨hq, hqO⟩).1, ?_, ?_, O, hOo, hqO, hOgood⟩
  · intro s hs
    have hy : ContDiffAt ℂ 1 y s := by
      obtain ⟨e, he⟩ := hequiv (R.symm (s, 0)) hs.1.2
      have hsymm : ContDiffAt ℂ 1 R.symm (s, 0) :=
        R.contDiffAt_symm hs.1.1 he hΦ.contDiffAt
      exact contDiffAt_snd.comp s (hsymm.comp s (contDiffAt_id.prodMk contDiffAt_const))
    have hpair : ContDiffAt ℂ 1 (fun s => (s, y s)) s := contDiffAt_id.prodMk hy
    refine contDiffAt_pi.2 fun i => ?_
    exact (((contDiff_evalPair (𝒢.numer i)).contDiffAt).comp s hpair).div
      (contDiff_mvEval _).contDiffAt hs.2
  · intro s hs
    obtain ⟨-, hφ0⟩ := hRs s hs
    obtain ⟨x, hxX, hxc, hxl⟩ := hroot s (y s) hs.2 hφ0
    have := hψpt x hxX s hxc hxl hs.2
    rw [this]
    exact ⟨hxX, hxc⟩


private theorem coordInjectiveNear_of_graph [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (a : Fin d → ι → ℂ) (t : (ι → ℂ) → Fin d → ℂ) (ψ : (Fin d → ℂ) → ι → ℂ) {q : ι → ℂ}
    {O : Set (ι → ℂ)} (ht : ContinuousAt t q) (hO : O ∈ nhds q)
    (hψO : ∀ x ∈ zeroLocus ℂ P ∩ O, ψ (t x) = x) (hψ : ContDiffAt ℂ 1 ψ (t q))
    (hinj : Function.Injective
      (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ (t q) u i)) :
    CoordInjectiveNear P (linearCoord a) q := by
  let L : (ι → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => ∑ i, a j i • ContinuousLinearMap.proj i
  have hL : ∀ v j, L v j = ∑ i, a j i * v i := by
    intro v j
    simp [L, smul_eq_mul]
  set f' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := L.comp (fderiv ℂ ψ (t q))
  have hf'inj : Function.Injective f' := by
    intro u v huv
    apply hinj
    funext j
    have := congrFun huv j
    simpa [f', hL] using this
  let e : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    (LinearEquiv.ofInjectiveEndo (f' : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
      hf'inj).toContinuousLinearEquiv
  have he : (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) = f' := by
    ext u : 1
    rfl
  have hstrict :
      HasStrictFDerivAt (fun s => L (ψ s)) (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (t q) := by
    rw [he]
    exact L.hasStrictFDerivAt.comp (t q) (hψ.hasStrictFDerivAt one_ne_zero)
  set W := (hstrict.toOpenPartialHomeomorph (fun s => L (ψ s))).source with hW
  have hWn : W ∈ nhds (t q) :=
    (hstrict.toOpenPartialHomeomorph _).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source
  have hWinj : Set.InjOn (fun s => L (ψ s)) W := by
    have := (hstrict.toOpenPartialHomeomorph (fun s => L (ψ s))).injOn
    simpa [hstrict.toOpenPartialHomeomorph_coe] using this
  refine ⟨O ∩ t ⁻¹' W, Filter.inter_mem hO (ht.preimage_mem_nhds hWn), ?_⟩
  rintro x ⟨hxP, hxO, hxW⟩ y ⟨hyP, hyO, hyW⟩ hxy
  have hx : ψ (t x) = x := hψO x ⟨hxP, hxO⟩
  have hy : ψ (t y) = y := hψO y ⟨hyP, hyO⟩
  have hLxy : L (ψ (t x)) = L (ψ (t y)) := by
    rw [hx, hy]
    funext j
    have := congrFun hxy j
    simp only [eval_linearCoord] at this
    simpa [hL] using this
  have htxy : t x = t y := hWinj hxW hyW hLxy
  rw [← hx, ← hy, htxy]


private def solveColumn [Fintype ι] [DecidableEq ι] (ψ : (Fin d → ℂ) → ι → ℂ) (p : ι → ℂ)
    (i₀ : ι) (c : Fin d → ι → ℂ) : Fin d → ι → ℂ :=
  fun j i => if i = i₀ then
    -(∑ i' ∈ Finset.univ.erase i₀, c j i' * (ψ (fun k => c k i₀) i' - p i')) /
      (ψ (fun k => c k i₀) i₀ - p i₀)
  else c j i

private theorem differentiableAt_solveColumn [Fintype ι] [DecidableEq ι]
    {ψ : (Fin d → ℂ) → ι → ℂ} {p : ι → ℂ} {i₀ : ι} {c : Fin d → ι → ℂ}
    (hψ : DifferentiableAt ℂ ψ (fun k => c k i₀)) (hne : ψ (fun k => c k i₀) i₀ ≠ p i₀) :
    DifferentiableAt ℂ (solveColumn ψ p i₀) c := by
  have hcol : DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => fun k => c k i₀) c := by fun_prop
  have hψc : DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => ψ (fun k => c k i₀)) c :=
    hψ.comp c hcol
  have hcomp : ∀ i', DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => ψ (fun k => c k i₀) i') c :=
    fun i' => differentiableAt_pi.1 hψc i'
  rw [differentiableAt_pi]
  intro j
  rw [differentiableAt_pi]
  intro i
  by_cases hi : i = i₀
  · subst hi
    simp only [solveColumn, ↓reduceIte, div_eq_mul_inv]
    have hden : DifferentiableAt ℂ (fun x : Fin d → ι → ℂ => ψ (fun k => x k i) i - p i) c :=
      (hcomp i).sub_const _
    have hinv : DifferentiableAt ℂ
        (fun x : Fin d → ι → ℂ => (ψ (fun k => x k i) i - p i)⁻¹) c :=
      (hasDerivAt_inv (sub_ne_zero.2 hne)).differentiableAt.comp c hden
    refine DifferentiableAt.mul ?_ hinv
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum fun i' _ => ?_
    exact (by fun_prop : DifferentiableAt ℂ (fun x : Fin d → ι → ℂ => x j i') c).mul
      ((hcomp i').sub_const _)
  · simp only [solveColumn, hi, ↓reduceIte]
    fun_prop

private theorem fderiv_solveColumn_apply [Fintype ι] [DecidableEq ι]
    {ψ : (Fin d → ℂ) → ι → ℂ} {p : ι → ℂ} {i₀ : ι} {c : Fin d → ι → ℂ} {u : Fin d → ℂ}
    (hψ : DifferentiableAt ℂ ψ (fun k => c k i₀)) (hne : ψ (fun k => c k i₀) i₀ ≠ p i₀)
    (hker : ∀ j, ∑ i, solveColumn ψ p i₀ c j i * fderiv ℂ ψ (fun k => c k i₀) u i = 0) :
    fderiv ℂ (solveColumn ψ p i₀) c (fun j i => if i = i₀ then u j else 0) = 0 := by
  set s : Fin d → ℂ := fun k => c k i₀ with hs
  set e : Fin d → ι → ℂ := fun j i => if i = i₀ then u j else 0 with he
  set v := fderiv ℂ ψ s u with hv
  have hline : HasDerivAt (fun ε : ℂ => c + ε • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add c
  have h1 : HasDerivAt (fun ε : ℂ => solveColumn ψ p i₀ (c + ε • e))
      (fderiv ℂ (solveColumn ψ p i₀) c e) 0 :=
    (differentiableAt_solveColumn hψ hne).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hline
      (by simp)
  have hsl : HasDerivAt (fun ε : ℂ => s + ε • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add s
  have hγ : HasDerivAt (fun ε : ℂ => ψ (s + ε • u)) v 0 :=
    hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hsl (by simp)
  have hγi : ∀ i', HasDerivAt (fun ε : ℂ => ψ (s + ε • u) i') (v i') 0 :=
    fun i' => hasDerivAt_pi.1 hγ i'
  have hcolumn : ∀ ε : ℂ, (fun k => (c + ε • e) k i₀) = s + ε • u := by
    intro ε; funext k; simp [he, hs]
  have hfun : (fun ε : ℂ => solveColumn ψ p i₀ (c + ε • e)) = fun ε j i =>
      if i = i₀ then -(∑ i' ∈ Finset.univ.erase i₀, c j i' * (ψ (s + ε • u) i' - p i')) /
        (ψ (s + ε • u) i₀ - p i₀) else c j i := by
    funext ε j i
    simp only [solveColumn, hcolumn]
    split_ifs with hi
    · congr 2
      refine Finset.sum_congr rfl fun i' hi' => ?_
      have : i' ≠ i₀ := Finset.ne_of_mem_erase hi'
      simp [he, this]
    · simp [he, hi]
  have h2 : HasDerivAt (fun ε : ℂ => solveColumn ψ p i₀ (c + ε • e)) 0 0 := by
    rw [hfun, hasDerivAt_pi]
    intro j
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, Pi.zero_apply]
      have hM : ψ (s + (0 : ℂ) • u) i - p i ≠ 0 := by simpa using sub_ne_zero.2 hne
      have hN := HasDerivAt.fun_sum (u := Finset.univ.erase i) fun i' _ =>
        ((hγi i').sub_const (p i')).const_mul (c j i')
      have hD := (hN.neg.div ((hγi i).sub_const (p i)) hM)
      convert hD using 1
      simp only [Pi.neg_apply, zero_smul, add_zero]
      have hk := hker j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hk
      have hrest : ∑ x ∈ Finset.univ.erase i, solveColumn ψ p i c j x * v x =
          ∑ x ∈ Finset.univ.erase i, c j x * v x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [solveColumn, Finset.ne_of_mem_erase hx]
      rw [hrest] at hk
      simp only [solveColumn, ↓reduceIte] at hk
      simp only [← hs] at hk
      have hM' : ψ s i - p i ≠ 0 := sub_ne_zero.2 hne
      have hk2 : (∑ x ∈ Finset.univ.erase i, c j x * v x) * (ψ s i - p i) -
          (∑ x ∈ Finset.univ.erase i, c j x * (ψ s x - p x)) * v i = 0 := by
        field_simp at hk
        linear_combination hk
      rw [eq_comm, div_eq_zero_iff]
      left
      linear_combination -hk2
    · simp only [hi, ↓reduceIte]
      exact hasDerivAt_const _ _
  have := h1.unique h2
  simpa using this

private theorem volume_critical_null [Fintype ι] (U : Set (Fin d → ℂ))
    (ψ : (Fin d → ℂ) → ι → ℂ) (hψ : ∀ s ∈ U, DifferentiableAt ℂ ψ s) (p : ι → ℂ) (i₀ : ι) :
    volume {a : Fin d → ι → ℂ | ∃ s ∈ U, ψ s i₀ ≠ p i₀ ∧
      (∀ j, ∑ i, a j i * ψ s i = ∑ i, a j i * p i) ∧
      ¬ Function.Injective
        (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ s u i)} = 0 := by
  classical
  set sol := solveColumn ψ p i₀ with hsol
  let S : Set (Fin d → ι → ℂ) := {c | (fun k => c k i₀) ∈ U ∧ ψ (fun k => c k i₀) i₀ ≠ p i₀ ∧
    ∃ u : Fin d → ℂ, u ≠ 0 ∧
      ∀ j, ∑ i, sol c j i * fderiv ℂ ψ (fun k => c k i₀) u i = 0}
  have hsub : {a : Fin d → ι → ℂ | ∃ s ∈ U, ψ s i₀ ≠ p i₀ ∧
      (∀ j, ∑ i, a j i * ψ s i = ∑ i, a j i * p i) ∧
      ¬ Function.Injective
        (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ s u i)} ⊆ sol '' S := by
    rintro a ⟨s, hsU, hne, exists_place_above₆, hinj⟩
    set c : Fin d → ι → ℂ := fun j i => if i = i₀ then s j else a j i with hc
    have hcol : (fun k => c k i₀) = s := by funext k; simp [hc]
    have hca : sol c = a := by
      funext j i
      by_cases hi : i = i₀
      · subst hi
        simp only [hsol, solveColumn, ↓reduceIte, hcol]
        have hrest : ∑ x ∈ Finset.univ.erase i, c j x * (ψ s x - p x) =
            ∑ x ∈ Finset.univ.erase i, a j x * (ψ s x - p x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [hc, Finset.ne_of_mem_erase hx]
        rw [hrest]
        have h0 : ∑ x, a j x * (ψ s x - p x) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, exists_place_above₆ j, sub_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
        have hM : ψ s i - p i ≠ 0 := sub_ne_zero.2 hne
        rw [neg_div, neg_eq_iff_eq_neg, div_eq_iff hM]
        linear_combination h0
      · simp [hsol, solveColumn, hi, hc]
    refine ⟨c, ⟨by rw [hcol]; exact hsU, by rw [hcol]; exact hne, ?_⟩, hca⟩
    rw [hcol, hca]
    obtain ⟨u₁, u₂, h12, hne12⟩ : ∃ u₁ u₂ : Fin d → ℂ, (fun j => ∑ i, a j i *
        fderiv ℂ ψ s u₁ i) = (fun j => ∑ i, a j i * fderiv ℂ ψ s u₂ i) ∧ u₁ ≠ u₂ := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨u₁, u₂, h, hne⟩ := hinj
      exact ⟨u₁, u₂, h, hne⟩
    refine ⟨u₁ - u₂, sub_ne_zero.2 hne12, fun j => ?_⟩
    have := congrFun h12 j
    simp only [map_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 this
  refine measure_mono_null hsub ?_
  have : (volume : Measure (Fin d → ι → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ => (volume : Measure (ι → ℂ)))
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
    (f' := fun c => (fderiv ℂ sol c).restrictScalars ℝ) (fun c hc => ?_) (fun c hc => ?_)
  · exact ((differentiableAt_solveColumn (hψ _ hc.1) hc.2.1).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  · obtain ⟨hcU, hne, u, hu, hker⟩ := hc
    have hzero := fderiv_solveColumn_apply (hψ _ hcU) hne hker
    by_contra hdet
    have hunit : IsUnit ((fderiv ℂ sol c).restrictScalars ℝ : (Fin d → ι → ℂ) →ₗ[ℝ]
        (Fin d → ι → ℂ)) := by
      rw [LinearMap.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.2 hdet
    have hinj := (Module.End.isUnit_iff _).1 hunit |>.1
    have he : (fun j i => if i = i₀ then u j else 0 : Fin d → ι → ℂ) ≠ 0 := by
      intro h0
      apply hu
      funext k
      simpa using congrFun (congrFun h0 k) i₀
    apply he
    apply hinj
    simpa using hzero


theorem genericFibreUnramified_holds : GenericFibreUnramified := by
  intro ι _ P h d 𝒢 _ h𝒢 p
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Filter.Eventually.of_forall fun a q _ hqp => absurd (Subsingleton.elim q p) hqp
  set G : Set (ι → ℂ) := {q | q ∈ zeroLocus ℂ P ∧ q ≠ p ∧ eval (𝒢.coords q) 𝒢.disc ≠ 0}
    with hG
  have comp_eq_chart : ∀ q₀ ∈ G, ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → ι → ℂ)
      (O : Set (ι → ℂ)) (i₀ : ι), IsOpen O ∧ q₀ ∈ O ∧ (∀ s ∈ U, ContDiffAt ℂ 1 ψ s) ∧
        (∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.coords x ∈ U ∧ ψ (𝒢.coords x) = x) ∧
        ∀ x ∈ O, x i₀ ≠ p i₀ := by
    rintro q₀ ⟨hqX, hqp, hqD⟩
    obtain ⟨U, ψ, -, -, hψ, -, O, hO, hqO, hOx⟩ := exists_local_graph h𝒢 hqX hqD
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, q₀ i₀ ≠ p i₀ := by
      by_contra hc
      push Not at hc
      exact hqp (funext hc)
    refine ⟨U, ψ, O ∩ {x | x i₀ ≠ p i₀}, i₀,
      hO.inter (isOpen_ne_fun (continuous_apply i₀) continuous_const), ⟨hqO, hi₀⟩, hψ,
      fun x hx => hOx x ⟨hx.1, hx.2.1⟩, fun x hx => hx.2⟩
  choose! U ψ O i₀ hO hqO hψ hOx hi₀ using comp_eq_chart
  obtain ⟨T, hTG, hTc, hGT⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := G) (f := O)
    fun q hq => mem_nhdsWithin_of_mem_nhds ((hO q hq).mem_nhds (hqO q hq))
  rw [ae_iff]
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hTc).2 fun q₀ hq₀ =>
    volume_critical_null (U q₀) (ψ q₀)
      (fun s hs => (hψ q₀ (hTG hq₀) s hs).differentiableAt one_ne_zero) p (i₀ q₀))
  intro a ha
  simp only [Set.mem_ofPred_eq, not_forall] at ha
  obtain ⟨q, hqF, hqp, hqD, hni⟩ := ha
  have hqG : q ∈ G := ⟨hqF.1, hqp, hqD⟩
  obtain ⟨q₀, hq₀T, hqO₀⟩ := Set.mem_iUnion₂.1 (hGT hqG)
  have hq₀G := hTG hq₀T
  obtain ⟨htU, hψq⟩ := hOx q₀ hq₀G q ⟨hqF.1, hqO₀⟩
  refine Set.mem_iUnion₂.2 ⟨q₀, hq₀T, 𝒢.coords q, htU, ?_, ?_, ?_⟩
  · rw [hψq]
    exact hi₀ q₀ hq₀G q hqO₀
  · intro j
    rw [hψq]
    have := hqF.2 j
    simp only [eval_linearCoord] at this
    exact this
  · intro hinj
    exact hni (coordInjectiveNear_of_graph a 𝒢.coords (ψ q₀) (continuous_coords 𝒢).continuousAt
      ((hO q₀ hq₀G).mem_nhds hqO₀) (fun x hx => (hOx q₀ hq₀G x hx).2) (hψ q₀ hq₀G _ htU) hinj)

end AbcNumberFields.ThetaHeights
