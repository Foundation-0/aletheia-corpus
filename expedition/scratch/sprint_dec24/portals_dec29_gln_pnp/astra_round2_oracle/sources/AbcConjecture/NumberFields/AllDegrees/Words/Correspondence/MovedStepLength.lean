import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement
import AbcConjecture.NumberFields.LiouvilleRule.WordsAndMirrors

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (ResData)

private theorem eval_congr {α L : Type} [Lattice L] {f g : α → L} {x : LatticeWord α} (h : x.All fun a => f a = g a) :
    x.eval f = x.eval g := by
  induction x with
  | atom a => exact h
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih h.1) (ih' h.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih h.1) (ih' h.2)

section Scale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private def ZeroBelow {V : Type} [Zero V] (x : G.Atom dep V) : Prop := x.y = 0 ∧ x.s ≤ x.t

omit [Fintype ι] in
private theorem all_mβ {V : Type} [Zero V] (s : Scale) (β : G.Blk dep) : (G.Scale.mβ dep s (V := V) β).All ZeroBelow :=
  ⟨⟨rfl, le_rfl⟩, ⟨rfl, fun _ => zero_le⟩⟩

private theorem all_M {V : Type} [Zero V] (s : Scale) : (G.Scale.M dep s (V := V)).All ZeroBelow := by
  unfold G.Scale.M
  split
  · exact ⟨rfl, le_rfl⟩
  · refine (LatticeWord.all_infs _ _ _).2 ⟨all_mβ s _, fun x hx => ?_⟩
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    exact all_mβ s β

private theorem all_O {V : Type} [Zero V] (s : Scale) : (G.Scale.O dep s (V := V)).All ZeroBelow := by
  refine ⟨all_M s, (LatticeWord.all_sups _ _ _).2 ⟨⟨rfl, fun _ => zero_le⟩, fun x hx => ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, le_rfl⟩

private theorem M_map {V V' : Type} [Zero V] [Zero V'] (s : Scale) :
    (G.Scale.M dep s (V := V)).map (G.Atom.map fun _ => (0 : V')) = G.Scale.M dep s (V := V') := by
  unfold G.Scale.M
  rcases h : (Finset.univ : Finset (G.Blk dep)).toList with _ | ⟨β, l⟩
  · rfl
  · simp only [LatticeWord.map, LatticeWord.bind_infs, List.map_map]
    rfl

private theorem O_map {V V' : Type} [Zero V] [Zero V'] (s : Scale) :
    (G.Scale.O dep s (V := V)).map (G.Atom.map fun _ => (0 : V')) = G.Scale.O dep s (V := V') := by
  unfold G.Scale.O
  show LatticeWord.bind _ (LatticeWord.inf _ _) = LatticeWord.inf _ _
  rw [LatticeWord.bind]
  congr 1
  · exact M_map s
  · rw [LatticeWord.bind_sups, List.map_map]
    rfl

private theorem eval_M {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : Scale) (f : G.Atom dep V → L)
    (g : G.Atom dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.Scale.M dep s (V := V)).eval f = (G.Scale.M dep s (V := V')).eval g := by
  rw [← M_map (V := V) (V' := V') s, LatticeWord.eval_map]
  refine eval_congr (LatticeWord.All.mono (fun x hx => ?_) (all_M s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e

private theorem eval_O {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : Scale) (f : G.Atom dep V → L)
    (g : G.Atom dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.Scale.O dep s (V := V)).eval f = (G.Scale.O dep s (V := V')).eval g := by
  rw [← O_map (V := V) (V' := V') s, LatticeWord.eval_map]
  refine eval_congr (LatticeWord.All.mono (fun x hx => ?_) (all_O s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
end Scale

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [DecidableEq ι] in
private theorem fr_zero {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (w : G.BlockVariableName dep → M) :
    G.fr dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.fr]

omit [Fintype ι] in
private theorem of_unitFrame : Matrix.of (unitFrame dep p) = 1 := by
  ext α l
  by_cases h : α = l
  · subst h
    simp [unitFrame]
  · simp [unitFrame, h, Ne.symm h]

private theorem linearIndependent_update_add {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hv : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hv _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hv _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

private theorem isFrame_updateRow {A σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix σ A (Witt p)}
    (h : IsFrame M) {α γ : σ} (hne : α ≠ γ) (χ : Witt p) : IsFrame (M.updateRow α (M α + χ • M γ)) := by
  unfold IsFrame at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependent_update_add h hne _

private theorem isFrame_unit : IsFrame (Matrix.of (unitFrame dep p)) := by
  unfold IsFrame
  have e : (fun α l => (Matrix.of (unitFrame dep p) α l).coeff 0) = fun α => Pi.basisFun (JetTheory.Kb p) (G.BlockVariableName dep) α := by
    funext α l
    by_cases h : l = α
    · subst h
      simp [unitFrame]
    · simp [unitFrame, h]
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

private def part (z : ι → Witt p) (S : Finset (G.Blk dep)) : G.BlockVariableName dep → G.BlockVariableName dep → Witt p := fun α =>
  if α.2 = false ∧ α.1 ∈ S then unitFrame dep p α + z (G.Blk.l α.1) • unitFrame dep p (α.1, true)
  else unitFrame dep p α

omit [Fintype ι] in
private theorem part_empty (z : ι → Witt p) : part z (∅ : Finset (G.Blk dep)) = unitFrame dep p := by
  funext α
  simp [part]

private theorem part_univ (z : ι → Witt p) : part z (Finset.univ : Finset (G.Blk dep)) = G.fr dep z (unitFrame dep p) := by
  funext ⟨β, b⟩
  cases b <;> simp [part, G.fr]

omit [Fintype ι] in
private theorem part_insert (z : ι → Witt p) {S : Finset (G.Blk dep)} {β : G.Blk dep} (hβ : β ∉ S) :
    Matrix.of (part z (insert β S)) = (Matrix.of (part z S)).updateRow (β, false)
      (Matrix.of (part z S) (β, false) + ((p : Witt p) ^ 0 * z (G.Blk.l β)) • Matrix.of (part z S) (β, true)) := by
  ext ⟨β', b⟩ l
  by_cases h : (β', b) = (β, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [part, hβ]
  · rw [Matrix.updateRow_ne h]
    cases b
    · have : β' ≠ β := fun e => h (by rw [e])
      simp [part, this]
    · simp [part]

variable [NeZero p] {W : ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ}

private theorem shear_part (hξ : IsFrameRule ζ ξ κ) {E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω)
    (z : ι → Witt p) {s t : G.Blk dep → ℝ≥0} (hst : s ≤ t) (S : Finset (G.Blk dep)) :
    IsFrame (Matrix.of (part z S)) ∧
      ξ E (Matrix.of (part z S)) (G.wt dep s t) = ξ E (Matrix.of (unitFrame dep p)) (G.wt dep s t) := by
  induction S using Finset.induction_on with
  | empty => rw [part_empty]; exact ⟨isFrame_unit, rfl⟩
  | insert β S hβ ih =>
    rw [part_insert z hβ]
    have ne : ((β, false) : G.BlockVariableName dep) ≠ (β, true) := by simp
    refine ⟨isFrame_updateRow ih.1 ne _, ?_⟩
    rw [hξ.shear E _ _ _ _ 0 _ ne hE ih.1 fun m => ?_, ih.2]
    show ∑ j : Fin n, (if m + 0 ≤ (j : ℕ) then (if (j : ℕ) = G.Blk.j β then s β else 0) else 0) ≤
      ∑ j : Fin n, (if m ≤ (j : ℕ) then (if (j : ℕ) = G.Blk.j β then t β else 0) else 0)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_zero]
    split_ifs
    exacts [hst β, le_rfl, le_rfl]
end Frame

section Values
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p}
  {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ} {E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n)}

private theorem atom_unit (hξ : IsFrameRule ζ ξ κ) (hE : Unif fun ω α => E α ω) (σ : ℝ) (a b : G.Blk dep → ℝ≥0)
    (e : ℝ) : atomValue ξ E (unitFrame dep p) σ ⟨0, a, b, e⟩ = G.atP ζ E σ ⟨0, a, b, e⟩ := by
  unfold atomValue G.atP
  rw [fr_zero, fr_zero, of_unitFrame]
  beta_reduce
  rw [hξ.base E _ hE]

private theorem atom_shear (hξ : IsFrameRule ζ ξ κ) (hE : Unif fun ω α => E α ω) (σ : ℝ) (z : ι → Witt p)
    {a b : G.Blk dep → ℝ≥0} (hab : a ≤ b) (e : ℝ) :
    atomValue ξ E (G.fr dep z (unitFrame dep p)) σ ⟨0, a, b, e⟩ = atomValue ξ E (unitFrame dep p) σ ⟨0, a, b, e⟩ := by
  unfold atomValue
  rw [fr_zero, fr_zero, ← part_univ]
  beta_reduce
  rw [(shear_part hξ hE z hab _).2]
end Values

theorem movedLength : MovedLength := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P hF hC ok z T a hT
  have hξ := hC.jets
  have hE := d.unif
  have hB : Nonempty (G.Blk dep) := ⟨hT.choose⟩
  have hεΔ : P.ε * P.Δ = P.ε ^ 2 * P.N := by rw [ok.Δ_eq]; ring
  have hN : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.big] : 0 < P.ε ^ 2 * P.N) (sq_nonneg _)
  have hε := ok.ε_pos
  have hAp := ok.A_pos
  have hq : 0 < P.ε * P.A / P.N := by positivity
  set c := √(P.ε * P.A / P.N) with hc
  have c_pos : 0 < c := Real.sqrt_pos.2 hq
  have c_sq : c ^ 2 = P.ε * P.A / P.N := Real.sq_sqrt hq.le
  let s : Scale := ⟨c, P.ε, c_pos, hε⟩
  set σ := P.A / c with hσ
  have σ_ne : σ ≠ 0 := (div_pos hAp c_pos).ne'
  have hA : P.A = s.A * σ := by
    show P.A = c * (P.A / c)
    field_simp
  have hNs : P.N = s.N * σ := by
    show P.N = P.ε / c * (P.A / c)
    rw [div_mul_div_comm, ← sq, c_sq]
    field_simp
  have hΔ : P.Δ = s.ε * P.N := ok.Δ_eq
  let x : LatticeWord (G.Atom dep (ι → Witt p)) :=
    G.Scale.M dep s ⊓ .atom ⟨0, chi (above dep T), 0, a / σ⟩ ⊔ G.Scale.O dep s
  have MU : (G.Scale.M dep s (V := ι → Witt p)).eval (atomValue ξ E (unitFrame dep p) σ) = d.geo.M P :=
    (eval_M s (atomValue ξ E (unitFrame dep p) σ) (G.atP ζ E σ) (atom_unit hξ hE σ)).trans (G.ScaleWordMirrors.val_M d hB hA)
  have OU : (G.Scale.O dep s (V := ι → Witt p)).eval (atomValue ξ E (unitFrame dep p) σ) = d.geo.O P :=
    (eval_O s (atomValue ξ E (unitFrame dep p) σ) (G.atP ζ E σ) (atom_unit hξ hE σ)).trans (G.ScaleWordMirrors.val_O d hB hA hNs hΔ)
  have MZ : (G.Scale.M dep s (V := ι → Witt p)).eval (atomValue ξ E (G.fr dep z (unitFrame dep p)) σ) = d.geo.M P := by
    rw [← MU]
    exact eval_congr (LatticeWord.All.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact atom_shear hξ hE σ z hab e)
      (all_M s))
  have OZ : (G.Scale.O dep s (V := ι → Witt p)).eval (atomValue ξ E (G.fr dep z (unitFrame dep p)) σ) = d.geo.O P := by
    rw [← OU]
    exact eval_congr (LatticeWord.All.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact atom_shear hξ hE σ z hab e)
      (all_O s))
  have YZ : (atomValue ξ E (G.fr dep z (unitFrame dep p)) σ) ⟨0, chi (above dep T), 0, a / σ⟩ = pointSteps ξ E z T a := by
    simp only [atomValue, pointSteps, fr_zero, div_mul_cancel₀ a σ_ne, mul_one]
  have YU : (atomValue ξ E (unitFrame dep p) σ) ⟨0, chi (above dep T), 0, a / σ⟩ = d.geo.Y 0 (chi (above dep T)) 0 a := by
    rw [atom_unit hξ hE σ, G.ScaleWordMirrors.atP_eq d, div_mul_cancel₀ a σ_ne]
    congr 1
    funext β
    simp
  have frame : IsFrame (Matrix.of (G.fr dep z (unitFrame dep p))) := by
    rw [← part_univ]
    exact (shear_part hξ hE z (le_refl (0 : G.Blk dep → ℝ≥0)) _).1
  have := hF p W n ζ ξ κ σ l dep E (unitFrame dep p) E (G.fr dep z (unitFrame dep p)) x hC hE isFrame_unit hE frame
  simp only [x, LatticeWord.eval_sup, LatticeWord.eval_inf, LatticeWord.eval_atom, MU, OU, MZ, OZ, YZ, YU] at this
  rw [← FiniteLengthSystem.val_eq_length, ← FiniteLengthSystem.val_eq_length]
  exact this.symm

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
