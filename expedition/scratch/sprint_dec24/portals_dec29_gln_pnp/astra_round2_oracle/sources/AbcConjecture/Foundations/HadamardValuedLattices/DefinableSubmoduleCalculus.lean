module

public import AbcConjecture.Foundations.HadamardValuedLattices.DefinableSubmodules

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u
set_option linter.unusedSectionVars false

namespace PP
variable {R : Type} [CommRing R] {M N P : PP.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem le_def {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem coe_inf (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem coe_sup (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem coe_top : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem coe_bot : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem coe_map (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (act M.W t) := rfl
@[simp] theorem coe_comap (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap t).1 = B.1.comap (act M.W t) := rfl
theorem mem_map {t : Matrix κ ι R} {A : M.Sub ι} {y} : y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, act M.W t x = y := Iff.rfl
theorem mem_comap {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.comap t).1 ↔ act M.W t x ∈ B.1 := Iff.rfl
theorem mem_oplus {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.oplus B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem mem_pi {A : J → M.Sub ι} {x} : x ∈ (Sub.pi A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem mem_pow {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem mem_col {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.col v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun i => by simp [act_apply]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, funext fun i => by simp [act_apply]⟩
instance instIsModularLattice : IsModularLattice (M.Sub ι) := ⟨fun {x} y {z} h => sup_inf_le_assoc_of_le (x := x.1) y.1 (z := z.1) h⟩
theorem coe_finsetSup (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 :=
  Finset.apply_sup_eq_sup_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl
theorem coe_finsetInf (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 :=
  Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl

theorem gc_map_comap (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.comap t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem map_le_iff {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.comap t :=
  gc_map_comap t A B
theorem map_mono (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (gc_map_comap t).monotone_l h
theorem comap_mono (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.comap t ≤ B.comap t :=
  (gc_map_comap t).monotone_u h
theorem map_sup (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t := (gc_map_comap t).l_sup
theorem comap_inf (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).comap t = A.comap t ⊓ B.comap t :=
  (gc_map_comap t).u_inf
@[simp] theorem map_bot (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (gc_map_comap t).l_bot
@[simp] theorem comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap t = ⊤ := (gc_map_comap t).u_top
theorem map_map (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) :=
  Subtype.ext <| by simp [act_mul_eq, Submodule.map_comp]
theorem comap_comap (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) : (C.comap s).comap t = C.comap (s * t) :=
  Subtype.ext <| by simp [act_mul_eq, Submodule.comap_comp]
@[simp] theorem map_one [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem map_zero_matrix (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ := Subtype.ext <| by simp
@[simp] theorem comap_zero (B : M.Sub κ) : B.comap (0 : Matrix κ ι R) = ⊤ := Subtype.ext <| by simp
theorem map_inf_comap (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) : (A ⊓ B.comap t).map t = A.map t ⊓ B :=
  Subtype.ext Submodule.map_inf_eq_map_inf_comap.symm
theorem map_comap (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← map_inf_comap, top_inf_eq]
theorem comap_map (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).comap t = A ⊔ (⊥ : M.Sub κ).comap t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem map_eq_comap [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.comap s := by
  refine le_antisymm (map_le_iff.2 ?_) ?_
  · rw [comap_comap, h', comap_one]
  · intro y hy
    exact ⟨_, hy, by rw [act_act, h, act_one]⟩
theorem mem_comap_selection_iff {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.comap (sel R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [mem_comap, act_sel_apply_eq_comp]
theorem mem_map_selection_iff {f : κ → ι} {A : M.Sub ι} {y} : y ∈ (A.map (sel R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [mem_map, act_sel_apply_eq_comp]
theorem oplus_eq (A : M.Sub ι) (B : M.Sub κ) : A.oplus B = A.comap (sel R Sum.inl) ⊓ B.comap (sel R Sum.inr) :=
  Sub.ext fun _ => mem_oplus.trans (and_congr mem_comap_selection_iff.symm mem_comap_selection_iff.symm)
theorem pi_eq (A : J → M.Sub ι) : Sub.pi A = Finset.univ.inf fun j => (A j).comap (sel R fun i => (i, j)) :=
  Sub.ext fun x => by
    simp only [mem_pi, coe_finsetInf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, mem_comap_selection_iff]
    rfl
theorem pow_eq (U : M.Sub Unit) : U.pow ι = Finset.univ.inf fun i => U.comap (sel R fun _ : Unit => i) :=
  Sub.ext fun x => by
    simp only [mem_pow, coe_finsetInf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, mem_comap_selection_iff]
    rfl
theorem oplus_mono {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') : A.oplus B ≤ A'.oplus B' :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩
theorem pi_mono {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.pi A ≤ Sub.pi B :=
  fun _ hx => mem_pi.2 fun j => h j (mem_pi.1 hx j)
theorem pow_mono {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  fun _ hx => mem_pow.2 fun j => h (mem_pow.1 hx j)
theorem col_mono (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.col v ≤ V.col v := map_mono _ h
@[simp] theorem oplus_top : (⊤ : M.Sub ι).oplus (⊤ : M.Sub κ) = ⊤ := by simp [oplus_eq]
@[simp] theorem pi_top : Sub.pi (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := top_unique fun _ _ => mem_pi.2 fun _ => trivial
@[simp] theorem pow_top : (⊤ : M.Sub Unit).pow ι = ⊤ := top_unique fun _ _ => mem_pow.2 fun _ => trivial
@[simp] theorem oplus_bot : (⊥ : M.Sub ι).oplus (⊥ : M.Sub κ) = ⊥ := bot_unique fun x hx => by
  funext k; cases k with
  | inl i => exact congrFun (show x ∘ Sum.inl = 0 from hx.1) i
  | inr i => exact congrFun (show x ∘ Sum.inr = 0 from hx.2) i
@[simp] theorem pi_bot : Sub.pi (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := bot_unique fun x hx => by
  funext p; exact congrFun (show (fun i => x (i, p.2)) = 0 from mem_pi.1 hx p.2) p.1
@[simp] theorem pow_bot : (⊥ : M.Sub Unit).pow ι = ⊥ := bot_unique fun x hx => by
  funext i; exact congrFun (show (fun _ : Unit => x i) = 0 from mem_pow.1 hx i) ()
theorem oplus_inf (A A' : M.Sub ι) (B B' : M.Sub κ) : A.oplus B ⊓ A'.oplus B' = (A ⊓ A').oplus (B ⊓ B') := by
  simp only [oplus_eq, comap_inf]; ac_rfl
theorem pi_inf (A B : J → M.Sub ι) : (Sub.pi fun j => A j ⊓ B j) = Sub.pi A ⊓ Sub.pi B :=
  Sub.ext fun x => by simp only [coe_inf, Submodule.mem_inf, mem_pi, forall_and]
theorem pow_inf (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι :=
  Sub.ext fun x => by simp only [coe_inf, Submodule.mem_inf, mem_pow, forall_and]
theorem pi_sup (A B : J → M.Sub ι) : (Sub.pi fun j => A j ⊔ B j) = Sub.pi A ⊔ Sub.pi B := by
  refine le_antisymm (fun x hx => ?_) (sup_le (pi_mono fun _ => le_sup_left) (pi_mono fun _ => le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_pi.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, mem_pi.2 ha, fun p => b p.2 p.1, mem_pi.2 hb,
    funext fun p => congrFun (e p.2) p.1⟩
theorem pow_sup (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx => ?_) (sup_le (pow_mono le_sup_left) (pow_mono le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_pow.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun i => a i (), mem_pow.2 ha, fun i => b i (), mem_pow.2 hb,
    funext fun i => congrFun (e i) ()⟩
theorem oplus_sup (A A' : M.Sub ι) (B B' : M.Sub κ) : (A ⊔ A').oplus (B ⊔ B') = A.oplus B ⊔ A'.oplus B' := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (oplus_mono le_sup_left le_sup_left) (oplus_mono le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 hx.2
  refine Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext fun k => ?_⟩
  cases k with
  | inl i => exact congrFun e i
  | inr i => exact congrFun e' i
theorem col_map (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) : (U.col v).map t = U.col (t.mulVec v) := by
  rw [col, map_map]; rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact BoundedLatticeHom.ext (h ι)
protected def id (M : PP.{u} R) : M.Hom M := ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  app_map t A := by simp only [BoundedLatticeHom.comp_apply, φ.app_map, ψ.app_map]
  app_comap t A := by simp only [BoundedLatticeHom.comp_apply, φ.app_comap, ψ.app_comap]
@[simp] theorem id_app (A : M.Sub ι) : (Hom.id M).app ι A = A := rfl
@[simp] theorem comp_app (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) : (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem app_inf (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := InfHomClass.map_inf _ A B
@[simp] theorem app_sup (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := SupHomClass.map_sup _ A B
@[simp] theorem app_top : φ.app ι ⊤ = ⊤ := (φ.app ι).map_top'
@[simp] theorem app_bot : φ.app ι ⊥ = ⊥ := (φ.app ι).map_bot'
theorem app_finsetSup (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) :=
  map_finset_sup _ s A
theorem app_finsetInf (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) :=
  map_finset_inf _ s A
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem app_oplus (A : M.Sub ι) (B : M.Sub κ) : φ.app _ (A.oplus B) = (φ.app ι A).oplus (φ.app κ B) := by
  simp only [Sub.oplus_eq, app_inf, φ.app_comap]
theorem app_pi (A : J → M.Sub ι) : φ.app _ (Sub.pi A) = Sub.pi fun j => φ.app ι (A j) := by
  simp only [Sub.pi_eq, map_finset_inf, Function.comp_def, φ.app_comap]
theorem app_pow (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.pow_eq, map_finset_inf, Function.comp_def, φ.app_comap]
theorem app_col (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.col v) = (φ.app Unit U).col v := φ.app_map _ U
theorem word {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, Word 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : Word 𝒰 ι A) : Word 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [app_bot]; exact .bot _
  | inf _ _ a b => rw [app_inf]; exact a.inf b
  | sup _ _ a b => rw [app_sup]; exact a.sup b
  | map t _ a => rw [φ.app_map]; exact a.map t
  | comap t _ a => rw [φ.app_comap]; exact a.comap t
theorem eq_on_word {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : Word 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [app_bot, app_bot]
  | inf _ _ a b => rw [app_inf, app_inf, a, b]
  | sup _ _ a b => rw [app_sup, app_sup, a, b]
  | map t _ a => rw [φ.app_map, ψ.app_map, a]
  | comap t _ a => rw [φ.app_comap, ψ.app_comap, a]
end Hom

namespace Word
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : Word 𝒰 ι ⊤ := by
  simpa using (Word.bot (𝒰 := 𝒰) ι).comap (0 : Matrix ι ι R)
theorem finsetSup (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, Word 𝒰 ι (A j)) : Word 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
theorem finsetInf (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, Word 𝒰 ι (A j)) : Word 𝒰 ι (s.inf A) :=
  Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
theorem oplus {A : M.Sub ι} {B : M.Sub κ} (a : Word 𝒰 ι A) (b : Word 𝒰 κ B) : Word 𝒰 _ (A.oplus B) := by
  rw [Sub.oplus_eq]; exact (a.comap _).inf (b.comap _)
theorem pi {A : J → M.Sub ι} (h : ∀ j, Word 𝒰 ι (A j)) : Word 𝒰 _ (Sub.pi A) := by
  rw [Sub.pi_eq]; exact finsetInf _ fun j _ => (h j).comap _
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, Word 𝒱 Unit U) {A : M.Sub ι} (hA : Word 𝒰 ι A) : Word 𝒱 ι A :=
  (Hom.id M).word h hA
end Word

namespace Act
variable {G : Type} [Group G] (a : Act G M)
@[simp] theorem inv_app (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem app_inv (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def orderIso (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.inv_app g
  right_inv := a.app_inv g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem orderIso_apply (g : G) (A : M.Sub ι) : a.orderIso g ι A = (a.hom g).app ι A := rfl
def comap {H : Type} [Group H] (f : H →* G) : Act H M where
  hom h := a.hom (f h)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
end Act
end PP

end AbcFoundations
