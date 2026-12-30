module

public import AbcConjecture.Foundations.Places.Real.Tags
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace RealTag
open Arith
variable {A : Arith} {σ : RScale}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_perm {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (perm e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, AbcFoundations.act A.M.W (bijectionMatrix ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [act_apply, bijectionMatrix, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩

theorem ratVolume_eq_of_reindex (d : Degree A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.Word S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.ratVolume S' t' = d.ratVolume S t := by
  have h₁ : S' = perm e S := PP.Sub.ext fun x => (hm x).trans mem_perm.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.ratVolume_perm e (Equiv.refl κ) hS]

def Carries (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, AbcFoundations.act A.M.W g x ∈ S.1 ∧ AbcFoundations.act A.M.W t' x = AbcFoundations.act A.M.W t (AbcFoundations.act A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem carries_iff {g : Matrix ι ι' ℚ} : Carries g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ PP.Sub.comap (t' - t * g) ⊥ := by
  rw [PP.Sub.map_le_iff]
  simp only [Carries, PP.Sub.le_iff_mem, PP.Sub.mem_comap, PP.Sub.mem_bot, act_sub, act_mul, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem carries_perm_left (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    Carries g (perm e S') (t'.submatrix id e.symm) S t ↔ Carries (g.submatrix id e) S' t' S t := by
  simp only [Carries, mem_perm, act_submatrix, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx

theorem carries_perm_right (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    Carries g S' t' (perm e S) (t.submatrix id e.symm) ↔ Carries (g.submatrix e id) S' t' S t := by
  simp only [Carries, mem_perm, act_submatrix, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm

section Below
variable {ι ι' κ κ' : ℕ → Type}

def Small (σ : RScale) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), NormLe (g J) (Real.exp (ε * σ.u J))

theorem _root_.AbcFoundations.RScale.eventually_pos (σ : RScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tend.eventually_gt_atTop 0

theorem small_of_le_one {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : Small σ g := by
  intro ε hε
  filter_upwards [σ.eventually_pos] with J hJ k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))

theorem small_selection (f : ∀ J, ι J → ι' J) : Small σ fun J => sel ℚ (f J) :=
  small_of_le_one fun J k i => by unfold sel; split_ifs <;> simp

theorem small_zero : Small σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := small_of_le_one fun J k i => by simp

theorem Small.neg {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : Small σ g) : Small σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J hJ k i => by simpa using hJ k i

theorem Small.fromRows {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : Small σ g)
    (h' : Small σ g') : Small σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J hJ hJ' k i
  cases k with
  | inl k => exact hJ k i
  | inr k => exact hJ' k i

theorem Small.submatrix {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : Small σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : Small σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ hJ _ _ => hJ _ _

variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def Below (σ : RScale) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, Small σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), Carries (g J) (S' J) (t' J) (S J) (t J)

theorem le_iff_below {l' l : RealTag A σ} : l' ≤ l ↔ Below σ l'.S l'.t l.S l.t := by
  simp only [Below, carries_iff]
  rfl

variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem below_perm_left (e : ∀ J, ι' J ≃ κ' J) :
    Below σ (fun J => perm (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ Below σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrix (fun _ => id) fun J => e J, h.mono fun J => (carries_perm_left (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrix (fun _ => id) fun J => (e J).symm, h.mono fun J hJ => (carries_perm_left (e J)).2 ?_⟩
    simpa using hJ

theorem below_perm_right (e : ∀ J, ι J ≃ κ J) :
    Below σ S' t' (fun J => perm (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ Below σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrix (fun J => e J) fun _ => id, h.mono fun J => (carries_perm_right (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrix (fun J => (e J).symm) fun _ => id, h.mono fun J hJ => (carries_perm_right (e J)).2 ?_⟩
    simpa using hJ

theorem of_le_iff {w r n} {l : RealTag A σ} : of S t w r n ≤ l ↔ Below σ S t l.S l.t :=
  le_iff_below.trans (below_perm_left _)

theorem le_of_iff {w r n} {l : RealTag A σ} : l ≤ of S t w r n ↔ Below σ l.S l.t S t :=
  le_iff_below.trans (below_perm_right _)

theorem of_le_of_iff {w r n w' r' n'} : (of S' t' w' r' n' : RealTag A σ) ≤ of S t w r n ↔ Below σ S' t' S t :=
  of_le_iff.trans (below_perm_right _)

theorem floor_le_iff {φ : ℝ} {l : RealTag A σ} : sh (-φ) o ≤ l ↔
    Below σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => Npow (σ.u J) (-φ) • 1) l.S l.t :=
  le_iff_below.trans (below_perm_left (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => Npow (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)

theorem floor_le_of_iff {φ : ℝ} {w r n} : sh (-φ) o ≤ (of S t w r n : RealTag A σ) ↔
    Below σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => Npow (σ.u J) (-φ) • 1) S t :=
  floor_le_iff.trans (below_perm_right _)

theorem ratVolume_of (d : Degree A) {w r n} (J : ℕ) :
    d.ratVolume ((of S t w r n : RealTag A σ).S J) ((of S t w r n : RealTag A σ).t J) = d.ratVolume (S J) (t J) :=
  d.ratVolume_perm (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end Below

section Window
variable {κ : Type} [Fintype κ]

theorem mem_famSub (l : κ → RealTag A σ) (J : ℕ) (x) :
    x ∈ (famSub Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [famSub, PP.Sub.mem_oplus, ← Finset.inf_univ_eq_iInf, and_iff_left (PP.Sub.mem_top _)]
  refine (PP.Sub.mem_finset_inf (M := A.M.toPP)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine PP.Sub.mem_comap.trans ?_
  congr! 1
  funext a
  simp [AbcFoundations.act]

variable {d : Degree A} (R : (sys d σ).Real)

theorem tendsto_vol_window_finsetSup (φ : ℝ) (l : κ → RealTag A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.ratVolume (subDirectSum (S J) ⊤) (Matrix.fromCols (t J) (Npow (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toNormSys.vol (R.C.win φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : PP.Sub.span (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => PP.Sub.map_one (R.U (l i)) ▸ congrArg (PP.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (tendsto_r d φ _ l).congr fun J => ?_
  congr 1
  refine (ratVolume_eq_of_reindex d ((e J).sumCongr (Equiv.refl Unit)) (word_famSub l J) (fun x => ?_) ?_).symm
  · rw [mem_famSub, PP.Sub.mem_oplus, and_iff_left (PP.Sub.mem_top _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [famMat, ht, Matrix.fromCols]

theorem tendsto_vol_window_of (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.ratVolume (subDirectSum (S J) ⊤) (Matrix.fromCols (t J) (Npow (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toNormSys.vol (R.C.win φ (R.U (of S t w r n))))) := by
  have h := tendsto_vol_window_finsetSup R φ (fun _ : Unit => of S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ mem_perm.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm

theorem tendsto_vol_window_sup (φ : ℝ) (l l' : RealTag A σ) :
    Tendsto (fun J => d.ratVolume (subDirectSum (subDirectSum (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (Npow (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toNormSys.vol (R.C.win φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := tendsto_vol_window_finsetSup R φ (fun b => cond b l l') e (fun J => subDirectSum (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window

end RealTag
end AbcFoundations
