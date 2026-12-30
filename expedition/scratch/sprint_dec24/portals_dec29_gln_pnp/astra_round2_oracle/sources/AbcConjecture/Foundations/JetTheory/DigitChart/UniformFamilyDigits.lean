module

public import AbcConjecture.Foundations.JetTheory.DigitChart.Defs
public import AbcConjecture.Foundations.Preliminaries.ConeSums.Regrouping

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

section Coords
variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → NameSampleSpace → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem Unif.surjective {Z : NameSampleSpace → Γ} (h : Unif Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have : Nonempty Γ := ⟨c⟩
  have e := h.2 c
  rw [pr, Set.eq_empty_of_forall_notMem (s := {ω | Z ω = c}) fun ω hω => hc ⟨ω, hω⟩, measureReal_empty] at e
  exact (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne e

omit [Fintype τ] [DecidableEq τ] in
theorem Unif.of_ker {Z Z' : NameSampleSpace → Γ} (h : Unif Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : Unif Z' := by
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  have inj : Function.Injective (Z' ∘ r) := fun a b hab => by rw [← hr a, ← hr b]; exact (e _ _).2 hab
  have : Z' = Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj) ∘ Z :=
    funext fun ω => (e _ _).1 (hr (Z ω)).symm
  rw [this]
  exact h.comp (balanced_equiv _)

theorem unif_split (he : Unif fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    Unif (pair (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  he.comp (balanced_equiv (Equiv.piEquivPiSubtypeProd P fun _ => Γ))

theorem indep_coords (he : Unif fun ω a => e a ω) (P : τ → Prop) {Z : NameSampleSpace → Δ} {Z' : NameSampleSpace → Θ}
    (hZ : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact (unif_pair_iff.1 (unif_split he P)).2.2.mono (fun ω ω' h => hZ ω ω' fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => hZ' ω ω' fun a ha => congrFun h ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem unif_two {E₁ E₂ : NameSampleSpace → Γ} : (Unif fun ω α => ![E₁, E₂] α ω) ↔ Unif (pair E₁ E₂) := by
  refine ⟨fun h => h.comp (balanced_equiv (finTwoArrowEquiv Γ)), fun h => ?_⟩
  convert h.comp (balanced_equiv (finTwoArrowEquiv Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense]
theorem variableFiltration_coords (he : Unif fun ω a => e a ω) (s : Finset τ) {Z : NameSampleSpace → Δ}
    (hZ : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') : FZ W Z = finsetBoxSum s fun a => FZ W (e a) := by
  obtain ⟨unif, ind⟩ := unif_pi_iff.1 he
  obtain ⟨𝒦, flat, mem, -⟩ := N_flat (W := W) ind fun a => ⟨inInvariantPolarCone_variableFiltration (unif a).1, fix_varFiltration (unif a).1⟩
  have key : FZ W (fun ω (a : s) => e a ω) = finsetBoxSum s fun a => FZ W (e a) := by
    clear hZ
    induction s using Finset.induction_on with
    | empty =>
      rw [finsetBoxSum_empty₃, ← varFiltration_const (W := W) ()]
      exact varFiltration_congr (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    | insert a s ha ih =>
      rw [finsetBoxSum_insert flat ha fun b _ => mem b, ← ih, ← (varFiltration_pair (indep_coords he (· = a) (fun _ _ h => h a rfl)
        fun _ _ h => funext fun b : s => h b fun hb => ha (hb ▸ b.2))).1]
      refine varFiltration_congr (fun ω ω' h => funext fun b => ?_) fun ω ω' h => Prod.ext
        (congrFun h ⟨a, Finset.mem_insert_self a s⟩) (funext fun b => congrFun h ⟨b, Finset.mem_insert_of_mem b.2⟩)
      rcases Finset.mem_insert.1 b.2 with hb | hb
      · rw [hb]; exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨b, hb⟩
  rw [← key]
  exact varFiltration_congr (fun ω ω' h => (hZ ω ω').2 fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => funext fun a => (hZ ω ω').1 h a a.2

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem inner_FZ_pair_of_indep {Z : NameSampleSpace → Δ} {Z' : NameSampleSpace → Θ} (h : Indep Z Z') {y : W.M.F} (hy : Fix Z y) :
    ip y (FZ W (pair Z Z')) = ip y (FZ W Z) ∧ ip y (FZ W Z') = 0 := by
  have zero : InInvariantPolarCone (0 : W.M.F) := fun u _ => (coneInner_zero_left u).le
  have prod := (N_prod_var h.symm (inInvariantPolarCone_variableFiltration h.2.1) zero (by simpa using inInvariantPolarCone_variableFiltration h.2.1) (fix_varFiltration h.2.1)
    (cone_fix Z').1.zero (fix_varFiltration h.1) hy).2.1
  refine ⟨?_, by rw [coneInner_comm, N_var h.symm (inInvariantPolarCone_variableFiltration h.2.1) (fix_varFiltration h.2.1) hy]⟩
  rw [(varFiltration_pair h).1, box_comm, coneInner_comm, coneInner_comm y]
  simpa using prod
end Coords

section Frames
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

theorem red_eq_iff_digit_eq {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    red p i x = red p i y ↔ ∀ k < i, dig p k x = dig p k y := by
  refine ⟨fun h k hk => by rw [← digit_red hk hi, h, digit_red hk hi], fun h => (bijective_digits i).1 ?_⟩
  funext k
  simp only [digit_red k.2 hi, h k k.2]

def flatLin (a : σ → ZMod (p ^ n)) (E : σ → NameSampleSpace → ZMod (p ^ n)) : NameSampleSpace → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (bijective_digits n)).symm fun i : Fin n => digitOfLinearForm i a E ω
theorem digit_comp_flatLin (a : σ → ZMod (p ^ n)) (E : σ → NameSampleSpace → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    dig p i ∘ flatLin a E = digitOfLinearForm i a E := funext fun ω =>
  congrFun ((Equiv.ofBijective _ (bijective_digits n)).apply_symm_apply fun i : Fin n => digitOfLinearForm i a E ω) ⟨i, hi⟩

def SameLow (E L : σ → NameSampleSpace → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, red p i (E α ω) = red p i (E α ω')) ↔ ∀ α, red p i (L α ω) = red p i (L α ω')

variable [DecidableEq σ] {E L : σ → NameSampleSpace → ZMod (p ^ n)}
omit [Fintype σ] [DecidableEq σ] in
theorem SameLow.ker (h : SameLow E L) (ω ω' : NameSampleSpace) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [red_self, funext_iff] using h n le_rfl ω ω'
theorem SameLow.unif (h : SameLow E L) (hE : Unif fun ω α => E α ω) : Unif fun ω α => L α ω := hE.of_ker h.ker

private theorem mulVec_inj {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : Matrix σ σ R} (hg : IsUnit g)
    (x y : σ → S) : (∀ α, x α = y α) ↔ ∀ α, ∑ β, φ (g α β) * x β = ∑ β, φ (g α β) * y β :=
  ⟨fun h α => by simp only [h], fun h => congrFun
    (Matrix.mulVec_injective_of_isUnit (hg.map φ.mapMatrix) (funext h))⟩

theorem sameLow_lin (E : σ → NameSampleSpace → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    SameLow E fun α => lin (g α) E := fun i hi ω ω' => by
  simpa only [red_eq_cast hi, lin, map_sum, map_mul] using mulVec_inj (ZMod.castHom (pow_dvd_pow p hi) _) hg _ _

theorem digit_zero_eq_castHom (x : ZMod (p ^ (n + 1))) :
    dig p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  simp [dig]

theorem sameLow_flatLin (E : σ → NameSampleSpace → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) :
    SameLow E fun α => flatLin (g α) E := fun i hi ω ω' => by
  simp only [red_eq_iff_digit_eq hi]
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun k => ?_
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun hk => ?_
  have dg := fun α ω => congrFun (digit_comp_flatLin (g α) E (hk.trans_le hi)) ω
  simp only [Function.comp_apply] at dg
  simpa only [dg, digitOfLinearForm, lin, digit_zero_eq_castHom, Function.comp_apply] using mulVec_inj _ hg _ _

theorem unif_digits (hE : Unif fun ω α => E α ω) :
    Unif fun ω (a : σ × Fin n) => (dig p a.2 ∘ E a.1) ω :=
  hE.comp (balanced_equiv ((Equiv.arrowCongr (Equiv.refl σ) (Equiv.ofBijective _ (bijective_digits n))).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))
end Frames

end AbcFoundations.JetTheory
