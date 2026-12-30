module

public import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def kronOne (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def flatMod : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem mem_flatMod {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ flatMod A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem act_kronOne (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => act W (kronOne κ t) x (j, k)) = act (κ → W) t fun i k => x (i, k) := by
  classical
  funext j k
  simp [act_apply, kronOne, Fintype.sum_prod_type, Finset.sum_apply]

theorem flatMod_comap (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    flatMod (B.comap (act (κ → W) t)) = (flatMod B).comap (act W (kronOne κ t)) := by
  ext x
  rw [mem_flatMod, Submodule.mem_comap, Submodule.mem_comap, mem_flatMod, act_kronOne]

theorem flatMod_map (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    flatMod (A.map (act (κ → W) t)) = (flatMod A).map (act W (kronOne κ t)) := by
  ext y
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨fun p => x p.1 p.2, hx, funext fun p => ?_⟩
    exact (congrFun₂ (act_kronOne t fun p => x p.1 p.2) p.1 p.2).trans (congrFun₂ e p.1 p.2)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (act_kronOne t x).symm⟩
end Module

namespace PP
variable (M : PP.{u} R) (κ : Type) [Fintype κ]

theorem isDefinableSystem_power : IsPositivePrimitiveSystem R (κ → M.W) fun ι => {A | flatMod A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by
    rw [Set.mem_ofPred_eq, OrderIso.map_bot]; exact M.bot_mem _
  inf_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_inf]; exact M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_sup]; exact M.sup_mem hA hB
  map_mem t _ hA := by
    rw [Set.mem_ofPred_eq, flatMod_map]; exact M.map_mem _ hA
  comap_mem t _ hB := by
    rw [Set.mem_ofPred_eq, flatMod_comap]; exact M.comap_mem _ hB

def power : PP.{u} R := of (κ → M.W) (fun ι => {A | flatMod A ∈ M.D (ι × κ)}) (isDefinableSystem_power M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.power κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨flatMod (W := M.W) A.1, A.2⟩
  invFun B := ⟨(flatMod (W := M.W)).symm B.1, (congrArg (· ∈ M.D _) (flatMod.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext ((flatMod (W := M.W)).symm_apply_apply A.1)
  right_inv B := Subtype.ext ((flatMod (W := M.W)).apply_symm_apply B.1)
  map_rel_iff' := (flatMod (W := M.W)).le_iff_le

theorem mem_flat {A : (M.power κ).Sub ι} {x : ι × κ → M.W} : x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 :=
  Iff.rfl

theorem mem_flat_symm {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.power κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  rw [← flat.apply_symm_apply B, mem_flat, flat.symm_apply_apply]

theorem flat_map (t : Matrix ι' ι R) (A : (M.power κ).Sub ι) : flat (A.map t) = (flat A).map (kronOne κ t) :=
  Subtype.ext (flatMod_map (W := M.W) t A.1)

theorem flat_comap (t : Matrix ι' ι R) (B : (M.power κ).Sub ι') :
    flat (B.comap t) = (flat B).comap (kronOne κ t) := Subtype.ext (flatMod_comap (W := M.W) t B.1)

def powerSub (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.power κ).Sub ι := flat.symm (Sub.pi fun _ : κ => A)

theorem flat_powerSub (A : M.Sub ι) : flat (powerSub κ A) = Sub.pi fun _ : κ => A := flat.apply_symm_apply _

theorem mem_powerSub {A : M.Sub ι} {x : ι → κ → M.W} : x ∈ (powerSub κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 :=
  mem_flat_symm.trans Sub.mem_pi

omit [Fintype κ] [Fintype ι'] in
theorem act_power (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => act (κ → M.W) t x j k) = act M.W t fun i => x i k := by
  funext j
  simp [act_apply, Finset.sum_apply]

theorem powerSub_comap (t : Matrix ι' ι R) (B : M.Sub ι') : powerSub κ (B.comap t) = (powerSub κ B).comap t :=
  Sub.ext fun x => mem_powerSub.trans <| Iff.symm <| mem_powerSub.trans <| forall_congr' fun k =>
    iff_of_eq (congrArg (· ∈ B.1) (act_power t x k))

theorem powerSub_map (t : Matrix ι' ι R) (A : M.Sub ι) : powerSub κ (A.map t) = (powerSub κ A).map t := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun k => Sub.mem_map.1 (mem_powerSub.1 hy k)
    exact ⟨fun i k => x k i, mem_powerSub.2 hx,
      funext fun j => funext fun k => congrFun ((act_power t (fun i k => x k i) k).trans (e k)) j⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_powerSub.2 fun k => ⟨_, mem_powerSub.1 hx k, (act_power t x k).symm⟩

def toPower (M : PP.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.power κ) where
  app _ _ :=
    { toFun := powerSub κ
      map_sup' A B := by rw [powerSub, Sub.pi_sup, OrderIso.map_sup]; rfl
      map_inf' A B := by rw [powerSub, Sub.pi_inf, OrderIso.map_inf]; rfl
      map_top' := by rw [powerSub, Sub.pi_top, OrderIso.map_top]
      map_bot' := by rw [powerSub, Sub.pi_bot, OrderIso.map_bot] }
  app_map := powerSub_map
  app_comap := powerSub_comap
end PP

namespace FiniteLengthSystem
variable (M : FiniteLengthSystem.{u} R) (κ : Type) [Fintype κ]
open PP

theorem isPreLen_power : IsPreLen (M.toPP.power κ) fun A B => M.rel (flat A) (flat B) where
  rel_of_le h := M.rel_of_le (flat.monotone h)
  rel_inf A B := by rw [OrderIso.map_inf, M.rel_inf]
  rel_add h h' := M.rel_add (flat.monotone h) (flat.monotone h')
  rel_map t A B := by rw [OrderIso.map_sup, flat_map, flat_comap, M.rel_map]

theorem isFLen_power :
    IsFLen (PreLen.of (M.toPP.power κ) (fun A B => M.rel (flat A) (flat B)) (isPreLen_power M κ)) where
  strict h := flat.le_iff_le.1 (M.strict h)
  complete :=
    { up A mono fin := by
        obtain ⟨B, hB⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp mono) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩
      down A anti fin := by
        obtain ⟨B, hB⟩ := M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone anti) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩ }
  fin := rel_ne_top _ _

def power : FiniteLengthSystem.{u} R :=
  FiniteLengthSystem.of (PreLen.of (M.toPP.power κ) (fun A B => M.rel (flat A) (flat B)) (isPreLen_power M κ)) (isFLen_power M κ)

variable {M κ} [Fintype ι]

theorem length_power (A : (M.toPP.power κ).Sub ι) : lg (M := M.power κ) A = lg (M := M) (flat A) := by
  change (M.rel (flat A) (flat ⊥)).toReal = _
  rw [OrderIso.map_bot, lg]
end FiniteLengthSystem
end AbcFoundations
