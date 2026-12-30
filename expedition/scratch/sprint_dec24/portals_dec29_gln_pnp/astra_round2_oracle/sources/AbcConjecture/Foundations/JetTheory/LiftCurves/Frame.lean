module

public import AbcConjecture.Foundations.JetTheory.Cones

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LiftCurves
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

theorem two_le_q (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  Nat.one_lt_pow j.succ_ne_zero (Fact.out : p.Prime).one_lt
private theorem digit_zero_natCast (n : ℕ) : dig p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [dig, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero)
theorem reduceVecModP_add (a b : AA p j) : reduceVecModP (a + b) = reduceVecModP a + reduceVecModP b :=
  Finsupp.ext fun i => digit_zero_add (a i) (b i)
theorem reduceVecModP_smul (s : ZMod p) (a : AA p j) : reduceVecModP ((s.val : ZMod (p ^ (j + 1))) • a) = s • reduceVecModP a :=
  Finsupp.ext fun i => (digit_zero_mul _ (a i)).trans (by rw [digit_zero_natCast, ZMod.natCast_zmod_val]; rfl)
theorem reduceVecModP_eA (i : ℕ) : reduceVecModP (eA i : AA p j) = Finsupp.single i 1 := by
  rw [reduceVecModP, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), digit_zero_natCast, Nat.cast_one]
theorem indep_fr (g : FinitaryGLZModPow p j) : LinearIndependent (ZMod p) ![reduceVecModP (fr g 0), reduceVecModP (fr g 1)] := by
  obtain ⟨b, -, hb, -⟩ := exists_finitaryGL_reduction (p := p) (n := j)
  have base : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : Vec p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => ⟨by simpa using congrArg (· 0) e, by simpa using congrArg (· 1) e⟩
  have := base.map' (b g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, reduceVecModP_eA]

def other : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty
theorem ne_other (s : OnePoint (ZMod p)) : s ≠ other s := by
  induction s using OnePoint.rec
  exacts [OnePoint.infty_ne_coe _, OnePoint.coe_ne_infty _]
theorem indep_line {d d' : Vec p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![planeLine₂ p d d' s, planeLine₂ p d d' (other s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [planeLine₂, other] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h
theorem line_ne_zero {d d' : Vec p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    planeLine₂ p d d' s ≠ 0 := (indep_line h s).ne_zero 0

structure LineFrame (g g' : FinitaryGLZModPow p j) (s : OnePoint (ZMod p)) : Prop where
  line : fE (fr g' 0) = planeLine (fE (fr g 0)) (fE (fr g 1)) s
  coline : fE (fr g' 1) = colineVar (fE (fr g 0)) (fE (fr g 1)) s
  bar₀ : reduceVecModP (fr g' 0) = planeLine₂ p (reduceVecModP (fr g 0)) (reduceVecModP (fr g 1)) s
  bar₁ : reduceVecModP (fr g' 1) = planeLine₂ p (reduceVecModP (fr g 0)) (reduceVecModP (fr g 1)) (other s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (fr g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (fr g '' ({0, 1} : Finset ℕ))
private theorem exists_frame₂ {a b : AA p j} (h : LinearIndependent (ZMod p) ![reduceVecModP a, reduceVecModP b]) :
    ∃ g : FinitaryGLZModPow p j, fr g 0 = a ∧ fr g 1 = b := by
  obtain ⟨g, hg⟩ := exists_frame ![a, b] (by convert h using 1; ext1 i; fin_cases i <;> rfl) Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩
theorem exists_lineFrame (g : FinitaryGLZModPow p j) (s : OnePoint (ZMod p)) : ∃ g', LineFrame g g' s := by
  have h := indep_fr g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', e₀, e₁⟩ := exists_frame₂ (a := fr g 1) (b := fr g 0) (LinearIndependent.pair_symm_iff.1 h)
    refine ⟨g', congrArg fE e₀, congrArg fE e₁, congrArg reduceVecModP e₀, by simp [e₁, planeLine₂, other], ?_⟩
    simp only [Finset.coe_pair, Set.image_pair, e₀, e₁, Set.pair_comm]
  | coe s =>
    have bar : reduceVecModP (fr g 0 + (s.val : ZMod (p ^ (j + 1))) • fr g 1) = reduceVecModP (fr g 0) + s • reduceVecModP (fr g 1) := by
      rw [reduceVecModP_add, reduceVecModP_smul]
    obtain ⟨g', e₀, e₁⟩ := exists_frame₂ (bar ▸ (LinearIndependent.pair_add_smul_left_iff s).2 h)
    refine ⟨g', ?_, congrArg fE e₁, (congrArg reduceVecModP e₀).trans bar, congrArg reduceVecModP e₁, ?_⟩
    · rw [e₀, fE, form_add, form_smul]
      rfl
    · simp only [Finset.coe_pair, Set.image_pair, e₀, e₁]
      refine Submodule.ext fun x => ?_
      simp only [Submodule.mem_span_pair]
      exact ⟨fun ⟨a, b, e⟩ => ⟨a, b + a * s.val, by rw [← e]; module⟩,
        fun ⟨a, b, e⟩ => ⟨a, b - a * s.val, by rw [← e]; module⟩⟩

omit [Fact p.Prime] in
theorem fr_one (i : ℕ) : fE (fr (1 : FinitaryGLZModPow p j) i) = coord (p ^ (j + 1)) (ιE i) := form_single ιE i
theorem unif_fr_pair (g : FinitaryGLZModPow p j) : Unif (pair (fE (fr g 0)) (fE (fr g 1))) :=
  (unif_fr g Fin.valEmbedding).comp (balanced_equiv (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1))))
theorem unif_fr_one (g : FinitaryGLZModPow p j) (i : ℕ) : Unif (fE (fr g i)) :=
  (unif_pi_iff.1 (unif_fr g (⟨fun _ : Unit => i, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
private theorem Unif.sameLaw {Γ : Type} [Fintype Γ] {E E' : NameSampleSpace → Γ} (h : Unif E) (h' : Unif E') : SameLaw E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem exists_conj {E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif (pair E₁ E₂)) :
    ∃ σ : Ren, variableMap₂ σ E₁ = fE (fr (1 : FinitaryGLZModPow p j) 0) ∧ variableMap₂ σ E₂ = fE (fr (1 : FinitaryGLZModPow p j) 1) := by
  obtain ⟨σ, e⟩ := conj' hE.1 (unif_fr_pair 1).1 (Unif.sameLaw hE (unif_fr_pair 1))
  exact ⟨σ, congrArg (Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ ·) e⟩
private theorem exists_conj_off {Δ : Type} {Z : NameSampleSpace → Δ} (hZ : Loc Z) : ∃ σ : Ren, VarOffA p j (variableMap₂ σ Z) := by
  obtain ⟨I, hI⟩ := hZ
  let Γ := (n : I) → Fin (Alphabet.size (n : Name))
  let N := Fintype.card (Γ × Fin (p ^ (j + 1) + 1))
  have hN : p ^ (j + 1) + 1 ≤ N := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hq := two_le_q p j
  have : NeZero N := ⟨by omega⟩
  let e : ZMod N ≃ Γ × Fin (p ^ (j + 1) + 1) := Fintype.equivOfCardEq (ZMod.card N)
  have u : Unif (coord N 0) :=
    (unif_pi_iff.1 (unif_coord (q := N) (by omega) (⟨fun _ : Unit => 0, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
  have u' : Unif (Prod.fst ∘ e ∘ coord N 0) :=
    (unif_pair_iff.1 (show Unif (pair _ (Prod.snd ∘ e ∘ coord N 0)) from u.comp (balanced_equiv e))).1
  obtain ⟨σ, hσ⟩ := conj' (uniform_coordinateRestriction I).1 u'.1 (Unif.sameLaw (uniform_coordinateRestriction I) u')
  refine ⟨σ, {nm N 0}, fun ω ω' h => hI fun n hn => ?_, fun l hl => ?_⟩
  · have c : coord N 0 ω = coord N 0 ω' := by rw [coord, coord, h _ (by simp)]
    have : variableMap₂ σ (CoordinateRestriction₂ I) ω = variableMap₂ σ (CoordinateRestriction₂ I) ω' := by simp only [hσ, Function.comp, c]
    exact congrFun this ⟨n, hn⟩
  · have := congrArg Prod.fst (Finset.mem_singleton.1 hl)
    simp only [nm] at this
    omega
theorem exists_conj_indep {E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif (pair E₁ E₂)) {Δ : Type} {Z : NameSampleSpace → Δ}
    (hZ : Indep (pair E₁ E₂) Z) : ∃ σ : Ren, variableMap₂ σ E₁ = fE (fr (1 : FinitaryGLZModPow p j) 0) ∧
      variableMap₂ σ E₂ = fE (fr (1 : FinitaryGLZModPow p j) 1) ∧ VarOffA p j (variableMap₂ σ Z) := by
  obtain ⟨τ, I, hI, off⟩ := exists_conj_off (p := p) (j := j) hZ.2.1
  have u := unif_fr_pair (1 : FinitaryGLZModPow p j)
  have dep : DependsOn (pair (fE (fr (1 : FinitaryGLZModPow p j) 0)) (fE (fr (1 : FinitaryGLZModPow p j) 1)))
      (({nm (p ^ (j + 1)) (ιE 0), nm (p ^ (j + 1)) (ιE 1)} : Finset Name) : Set Name) := fun ω ω' h => by
    simp only [fr_one, pair, coord]
    rw [h _ (by simp), h _ (by simp)]
  have ind := indep_of_disjoint dep hI (by simp [off])
  obtain ⟨σ, e⟩ := conj' (hE.1.pair hZ.2.1) (u.1.pair ind.2.1) fun c => by
    have law : pr (fun ω => variableMap₂ τ Z ω = c.2) = pr fun ω => Z ω = c.2 := prob_renameVar τ (hZ.2.1.comp (· = c.2))
    simp only [Prod.ext_iff (y := c)]
    rw [hZ.2.2, ind.2.2, law, Unif.sameLaw hE u]
  have eZ : variableMap₂ σ Z = variableMap₂ τ Z := congrArg (Prod.snd ∘ ·) e
  exact ⟨σ, congrArg (Prod.fst ∘ Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ Prod.fst ∘ ·) e, I, eZ ▸ hI, off⟩
theorem g_nrm (σ : Ren) (x : W.M.F) : nrm (σ • x) = nrm x := by rw [nrm, nrm, ← dist_smul σ x, g_zero]
theorem smul_label_eq_label_renameVar {q y : UniformVariablePoint W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))}
    (hE : Unif (pair E₁ E₂)) (σ : Ren) (s) : σ • lab q y E₁ E₂ s = lab q y (variableMap₂ σ E₁) (variableMap₂ σ E₂) s := by
  obtain ⟨u, u', -⟩ := unif_pair_iff.1 (unif_line hE s).1
  rw [lab, g_box, hq σ _ u, hy σ _ u']
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]
theorem off_fr {x : UniformVariablePoint W (j + 1)} (hx : Eqv x) (g : FinitaryGLZModPow p j) : (frBlk ιE g 0).Off W (x (fE (fr g 1))) := by
  have u := (unif_pair_iff.1 (unif_fr_pair (1 : FinitaryGLZModPow p j))).2.1
  have e : x (fE (fr g 1)) = rho _ ιE g • x (fE (fr 1 1)) := by
    rw [hx _ _ u, rho_form ιE (two_le_q p j)]
    rfl
  rw [e, Blk.Off, frBlk, inv_smul_smul]
  refine ((hx.fix u).livesOn (I := {nm (p ^ (j + 1)) (ιE 1)}) fun ω ω' h => ?_).off
    (Finset.disjoint_singleton.2 fun e => zero_ne_one (ιE.injective (congrArg Prod.snd e)))
  rw [fr_one, coord, coord, h _ (by simp)]
theorem OffA.off {y : W.M.F} (hy : LivesOffEvenAndOddNames p j y) (i : ℕ) : (frBlk ιE (1 : FinitaryGLZModPow p j) i).Off W y := by
  obtain ⟨I, hI, off⟩ := hy
  rw [Blk.Off, frBlk, map_one, inv_one, one_smul]
  exact hI.off (by simp [off])

end AbcFoundations.JetTheory.LiftCurves
