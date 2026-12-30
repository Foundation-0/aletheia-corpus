module

public import AbcConjecture.Foundations.HadamardValuedLattices
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K]
structure Act (G : Type) [Group G] (M : FiniteLengthSystem.{0} K) extends PP.Act G M.toPP where
  lg : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := M) ((hom g).app ι S) = FiniteLengthSystem.lg S
variable {G G' : Type} [Group G] [Group G'] {M N P : FiniteLengthSystem.{0} K}
def Act.fil (a : Act G M) (g : G) (x : M.F) : M.F := FiniteLengthSystem.mapFiltration₂ (a.hom g) (a.lg g Unit) x
def Act.comp (a : Act G M) (ρ : G' →* G) : Act G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  lg g := a.lg (ρ g)
@[simp] theorem Act.comp_fil (a : Act G M) (ρ : G' →* G) (g x) : (a.comp ρ).fil g x = a.fil (ρ g) x := rfl

structure EDegen (a : Act G M) (b : Act G N) extends FiniteLengthSystem.Degen M N where
  equi : ∀ g ι [Fintype ι] (S : M.Sub ι), gr ι ((a.hom g).app ι S) = (b.hom g).app ι (gr ι S)
structure EquivariantHom (a : Act G M) (b : Act G N) where
  hom : M.toPP.Hom N.toPP
  lg : ∀ ι [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := N) (hom.app ι S) = FiniteLengthSystem.lg S
  equi : ∀ g ι [Fintype ι] (S : M.Sub ι), hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : Act G M} {b : Act G N} {c : Act G P}
def EDegen.fil (d : EDegen a b) (x : M.F) : N.F := d.toDegen.fil x
def EquivariantHom.fil (i : EquivariantHom a b) (x : M.F) : N.F := FiniteLengthSystem.mapFiltration₂ i.hom (i.lg Unit) x
theorem hom_oplus (φ : M.toPP.Hom N.toPP) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    φ.app (ι ⊕ κ) (A.oplus B) = (φ.app ι A).oplus (φ.app κ B) := φ.app_oplus A B
def EquivariantHom.degen (i : EquivariantHom a b) : EDegen a b where
  gr ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  lengthGr := i.lg
  gr_top ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.app_map t A).ge
  le_comap t B := (i.hom.app_comap t B).le
  gr_oplus A B := hom_oplus i.hom A B
  equi := i.equi
@[simp] theorem EquivariantHom.degen_fil (i : EquivariantHom a b) (x) : i.degen.fil x = i.fil x := rfl
def EDegen.trans (d : EDegen a b) (d' : EDegen b c) : EDegen a c where
  gr ι _ := (d'.gr ι).comp (d.gr ι)
  lengthGr ι _ A := (d'.lengthGr ι _).trans (d.lengthGr ι A)
  gr_top ι _ := by simp [d.gr_top, d'.gr_top]
  map_le t A := (d'.map_le t _).trans ((d'.gr _).mono (d.map_le t A))
  le_comap t B := ((d'.gr _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  gr_oplus A B := by simp [d.gr_oplus, d'.gr_oplus]
  equi g ι _ S := by simp [d.equi, d'.equi]
@[simp] theorem EDegen.trans_fil (d : EDegen a b) (d' : EDegen b c) (x) :
    (d.trans d').fil x = d'.fil (d.fil x) := rfl
def EquivariantHom.trans (i : EquivariantHom a b) (i' : EquivariantHom b c) : EquivariantHom a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           app_map t A := by simp [i.hom.app_map, i'.hom.app_map]
           app_comap t A := by simp [i.hom.app_comap, i'.hom.app_comap] }
  lg ι _ S := (i'.lg ι _).trans (i.lg ι S)
  equi g ι _ S := by simp [i.equi, i'.equi]
@[simp] theorem EquivariantHom.trans_fil (i : EquivariantHom a b) (i' : EquivariantHom b c) (x) : (i.trans i').fil x = i'.fil (i.fil x) := rfl
def EquivariantHom.refl (a : Act G M) : EquivariantHom a a where
  hom := { app ι _ := BoundedLatticeHom.id _, app_map _ _ := rfl, app_comap _ _ := rfl }
  lg _ _ _ := rfl
  equi _ _ _ _ := rfl
@[simp] theorem EquivariantHom.refl_fil (x) : (EquivariantHom.refl a).fil x = x := rfl
def EDegen.res (d : EDegen a b) (ρ : G' →* G) : EDegen (a.comp ρ) (b.comp ρ) :=
  { d.toDegen with equi := fun g => d.equi (ρ g) }
def EquivariantHom.res (i : EquivariantHom a b) (ρ : G' →* G) : EquivariantHom (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, lg := i.lg, equi := fun g => i.equi (ρ g) }
@[simp] theorem EDegen.res_fil (d : EDegen a b) (ρ : G' →* G) (x) : (d.res ρ).fil x = d.fil x := rfl
@[simp] theorem EquivariantHom.res_fil (i : EquivariantHom a b) (ρ : G' →* G) (x) : (i.res ρ).fil x = i.fil x := rfl

theorem Act.fil_one (x : M.F) : a.fil 1 x = x := Fil.ext (funext fun _ => a.one Unit _)
theorem Act.fil_mul (g h) (x : M.F) : a.fil (g * h) x = a.fil g (a.fil h x) :=
  Fil.ext (funext fun _ => a.mul g h Unit _)
theorem EDegen.fil_act (d : EDegen a b) (g x) : d.fil (a.fil g x) = b.fil g (d.fil x) :=
  Fil.ext (funext fun _ => d.equi g Unit _)
theorem EquivariantHom.fil_act (i : EquivariantHom a b) (g x) : i.fil (a.fil g x) = b.fil g (i.fil x) :=
  Fil.ext (funext fun _ => i.equi g Unit _)
theorem degen_mass (d : FiniteLengthSystem.Degen M N) : N.mass = M.mass := by
  rw [FiniteLengthSystem.mass, FiniteLengthSystem.mass, ← d.lengthGr Unit ⊤, d.gr_top]
section MapF
variable (φ : M.toPP.Hom N.toPP) (h : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A)
theorem isometry_mapFiltration₃ : Isometry (FiniteLengthSystem.mapFiltration₂ φ h) := FiniteLengthSystem.isometry_mapFiltration₂ φ h
theorem inner_mapFiltration₂ (x y) : ip (FiniteLengthSystem.mapFiltration₂ φ h x) (FiniteLengthSystem.mapFiltration₂ φ h y) = ip x y := FiniteLengthSystem.inner_mapFiltration₃ φ h x y
theorem norm_mapFiltration₂ (x) : nrm (FiniteLengthSystem.mapFiltration₂ φ h x) = nrm x := (Fil.inner_le_mapVal _ _ _ x x).2
theorem mapFiltration_box₂ (x y) : FiniteLengthSystem.mapFiltration₂ φ h (x ⊞₂ y) = FiniteLengthSystem.mapFiltration₂ φ h x ⊞₂ FiniteLengthSystem.mapFiltration₂ φ h y := FiniteLengthSystem.mapFiltration_box φ h x y
theorem mapFiltration_smul₃ (t : ℝ≥0) (x) : FiniteLengthSystem.mapFiltration₂ φ h (t • x) = t • FiniteLengthSystem.mapFiltration₂ φ h x := Fil.mapVal_smul _ _ _ t x
theorem mapFiltration_zero₃ : FiniteLengthSystem.mapFiltration₂ φ h 0 = 0 := FiniteLengthSystem.mapFiltration_zero₂ φ h
theorem mean_mapFiltration₂ (x) : (FiniteLengthSystem.mapFiltration₂ φ h x).mean = x.mean := FiniteLengthSystem.mean_mapFiltration₃ φ h x
theorem mapFiltration_ind (S) : FiniteLengthSystem.mapFiltration₂ φ h (Fil.ind S) = Fil.ind (φ.app Unit S) := Fil.mapVal_ind _ _ _ S
theorem mapFiltration_clip₂ (A x) : FiniteLengthSystem.mapFiltration₂ φ h (Fil.clip A x) = Fil.clip A (FiniteLengthSystem.mapFiltration₂ φ h x) :=
  Fil.mapVal_clip_comm _ _ _ A x
theorem opp_mapFiltration_iff {x y} : Fil.Opp (FiniteLengthSystem.mapFiltration₂ φ h x) (FiniteLengthSystem.mapFiltration₂ φ h y) ↔ Fil.Opp x y := FiniteLengthSystem.mapFiltration_opp_iff φ h
theorem keeps_mapFiltration_iff {x y z} :
    Fil.Keeps (FiniteLengthSystem.mapFiltration₂ φ h x) (FiniteLengthSystem.mapFiltration₂ φ h y) (FiniteLengthSystem.mapFiltration₂ φ h z) ↔ Fil.Keeps x y z := by
  refine forall_congr' fun t => ?_
  rw [Fil.KeepsSub, Fil.KeepsSub, FiniteLengthSystem.mapFiltration_step, ← mapFiltration_ind φ h, inner_mapFiltration₂, inner_mapFiltration₂]
end MapF
section DegenLaws
variable (d : FiniteLengthSystem.Degen M N)
theorem inner_le_inner_degen (x y) : ip x y ≤ ip (d.fil x) (d.fil y) := (Fil.inner_le_mapVal _ _ _ x y).1
theorem degen_nrm (x) : nrm (d.fil x) = nrm x := (Fil.inner_le_mapVal _ _ _ x x).2
theorem degen_lip : LipschitzWith 1 d.fil := Fil.mapVal_lip _ (d.lengthGr Unit) (d.gr_top Unit)
theorem degen_smul (t : ℝ≥0) (x) : d.fil (t • x) = t • d.fil x := Fil.mapVal_smul _ _ _ t x
theorem degen_mean (x) : (d.fil x).mean = x.mean := Fil.mean_mapVal _ _ _ x
theorem degen_law (x) : (d.fil x).law = x.law := Fil.law_mapVal _ _ _ x
theorem degen_box {x y} (h : ip (d.fil x) (d.fil y) ≤ ip x y) : d.fil (x ⊞₂ y) = d.fil x ⊞₂ d.fil y :=
  Fil.mapVal_box _ _ _ x y (h.antisymm (inner_le_inner_degen d x y))
theorem opp_of_degen {x y} (h : Fil.Opp (d.fil x) (d.fil y)) : Fil.Opp x y := by
  obtain ⟨hn, hi, -⟩ := opp_nrm h
  rw [degen_nrm, degen_nrm] at hn
  rw [degen_nrm] at hi
  exact box_eq_zero_of_ip_le hn (hi ▸ inner_le_inner_degen d x y)
theorem degen_keeps {x x' z} (h : Fil.Opp (d.fil x) (d.fil x')) (hz : Fil.Keeps x x' z) :
    Fil.Keeps (d.fil x) (d.fil x') (d.fil z) ∧ ip (d.fil z) (d.fil x) = ip z x ∧
      ip (d.fil z) (d.fil x') = ip z x' := by
  have h₀ := ((opp_of_degen d h).keeps_iff z).1 hz
  have h₁ := h.ip_add_ip_nonpos (d.fil z)
  have h₂ := inner_le_inner_degen d z x
  have h₃ := inner_le_inner_degen d z x'
  exact ⟨(h.keeps_iff _).2 (by linarith), by linarith, by linarith⟩
end DegenLaws
theorem keeps_symm {L : Type*} [RkLat L] {x x' n n' : Fil L} (hx : Fil.Opp x x') (hn : Fil.Opp n n')
    (h : Fil.Keeps n n' x) (h' : Fil.Keeps n n' x') : Fil.Keeps x x' n ∧ Fil.Keeps x x' n' := by
  have h₁ := (hn.keeps_iff x).1 h
  have h₂ := (hn.keeps_iff x').1 h'
  have h₃ := hx.ip_add_ip_nonpos n
  have h₄ := hx.ip_add_ip_nonpos n'
  rw [coneInner_comm x, coneInner_comm x] at h₁
  rw [coneInner_comm x', coneInner_comm x'] at h₂
  exact ⟨(hx.keeps_iff n).2 (by linarith), (hx.keeps_iff n').2 (by linarith)⟩

structure Obj (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : FiniteLengthSystem.{0} K
  a : Act G M
  one : M.mass = 1
@[reducible] def Obj.res (O : Obj K G) (ρ : G' →* G) : Obj K G' := ⟨O.M, O.a.comp ρ, O.one⟩
structure Stage (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : Obj K G
  tgt : Obj K G
  d : EDegen src.a tgt.a
@[reducible] def Stage.res (S : Stage K G) (ρ : G' →* G) : Stage K G' := ⟨S.src.res ρ, S.tgt.res ρ, S.d.res ρ⟩
@[reducible] def Obj.stage (O : Obj K G) : Stage K G := ⟨O, O, (EquivariantHom.refl O.a).degen⟩
structure Ext (S T : Stage K G) where
  i : EquivariantHom S.src.a T.src.a
  i' : EquivariantHom S.tgt.a T.tgt.a
  comm : ∀ x, T.d.fil (i.fil x) = i'.fil (S.d.fil x)
def Ext.refl (S : Stage K G) : Ext S S := ⟨EquivariantHom.refl _, EquivariantHom.refl _, fun _ => rfl⟩
def Ext.trans {S T U : Stage K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.res {S T : Stage K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.res ρ) (T.res ρ) :=
  ⟨E.i.res ρ, E.i'.res ρ, E.comm⟩
def Central (a : Act G M) : Prop :=
  ∀ u : M.F, (∀ g, a.fil g u = u) → ∃ (N : FiniteLengthSystem.{0} K) (φ : M.toPP.Hom N.toPP)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteLengthSystem.lg (M := N) (φ.app ι A) = FiniteLengthSystem.lg A) (u' : N.F),
    Fil.Opp (FiniteLengthSystem.mapFiltration₂ φ (h Unit) u) u' ∧ ∀ x, Fil.Keeps (FiniteLengthSystem.mapFiltration₂ φ (h Unit) u) u' (FiniteLengthSystem.mapFiltration₂ φ (h Unit) x)

end AbcFoundations.JetTheory
