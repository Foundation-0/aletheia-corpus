module

public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic
public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Extension

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations.ScalarExt
open ValLat PP FiniteLengthSystem
universe u

section Lattice
variable {L L' : Type*} [Lattice L] [ValLat L] [Lattice L'] [ValLat L'] {P : L → L' → Prop}

theorem exists_limit_of_correspondence (iso : ∀ {a a' b b'}, P a a' → P b b' → d1 a' b' = d1 a b)
    (dense : ∀ a, a ∈ cl {b | ∃ b', P b b'}) (a : L) : ∃ c : L', ∀ x x', P x x' → d1 c x' ≤ d1 a x := by
  choose b hb near using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_lim b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hb' m) (hb' n)]
    linarith [d1_triangle (b m) a (b n), d1_comm (b m) a, near m, near n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (d1 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [iso (hb' n) hx, d1_triangle c (b' n) x', d1_comm c (b' n), d1_triangle (b n) a x, d1_comm (b n) a, near n]

theorem exists_extend_sup (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b')) (dense : ∀ a, a ∈ cl {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have iso : ∀ {a a' b b'}, P a a' → P b b' → d1 a' b' = d1 a b := fun {a a' b b'} ha hb => by
    simp only [d1]
    linarith [modular a b, modular a' b', val_eq ha, val_eq hb, val_eq (sup ha hb)]
  choose f hf using exists_limit_of_correspondence iso dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq_of_d1 (le_antisymm ((hf a a a' h).trans_eq (d1_self a)) (d1_nonneg _ _))
  have lip : ∀ a b, d1 (f a) (f b) ≤ d1 a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, near⟩ := dense b (ε / 2) (half_pos hε)
    linarith [d1_triangle (f a) x' (f b), d1_comm x' (f b), hf a x x' hx, hf b x x' hx, d1_triangle a b x]
  have hval : ∀ a, val (f a) = val a := fun a => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, near⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_sub_le (f a) x')
    have h₂ := abs_le.1 (abs_val_sub_le a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  have hsup : ∀ a b, f (a ⊔ b) = f a ⊔ f b := fun a b => by
    refine eq_of_dense dense (f := fun a => f (a ⊔ b)) (g := fun a => f a ⊔ f b)
      (fun _ _ => (lip _ _).trans (d1_sup_le ..)) (fun _ _ => (d1_sup_le ..).trans (lip _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [sup_comm a, sup_comm (f a)]
    refine eq_of_dense dense (f := fun b => f (b ⊔ a)) (g := fun b => f b ⊔ f a)
      (fun _ _ => (lip _ _).trans (d1_sup_le ..)) (fun _ _ => (d1_sup_le ..).trans (lip _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (sup hb ha), ext _ _ ha, ext _ _ hb]
  have mono : Monotone f := OrderHomClass.mono (⟨f, hsup⟩ : SupHom L L')
  refine ⟨⟨⟨f, hsup⟩, fun a b => eq_of_le_of_val_le (mono.map_inf_le a b) ?_⟩, ext, hval⟩
  have h := modular (f a) (f b)
  rw [← hsup, hval, hval, hval] at h
  change val (f a ⊓ f b) ≤ val (f (a ⊓ b))
  linarith [hval (a ⊓ b), modular a b]
end Lattice

variable {R : Type} [CommRing R] {N N' : FiniteLengthSystem.{u} R}

theorem length_comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    lg (B.comap t : N.Sub ι) = lg (⊤ : N.Sub ι) + lg B - lg ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have e := congrArg ENNReal.toReal (N.rel_map t ⊤ B)
  rw [toReal_rel_of_le le_sup_right, toReal_rel_of_le le_top] at e
  linarith

theorem exists_hom_of_dense_correspondence {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (lg_eq : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → lg A' = lg A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'}, P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ cl {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toPP.Hom N'.toPP, PreservesLength χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  choose f ext hlg using fun (ι : Type) [Fintype ι] =>
    exists_extend_sup (L := N.Sub ι) (L' := N'.Sub ι) (P := P ι) lg_eq sup (dense ι)
  replace hlg : ∀ ι [Fintype ι] (A : N.Sub ι), lg (f ι A) = lg A := hlg
  have lip : ∀ ι [Fintype ι] (A B : N.Sub ι), d1 (f ι A) (f ι B) ≤ d1 A B := fun ι _ =>
    d1_map_le (OrderHomClass.mono (f ι)) (hlg ι)
  have hmap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      f κ (A.map t) = (f ι A).map t := fun {ι κ} _ _ t => by
    refine eq_of_dense (L := N.Sub ι) (L' := N'.Sub κ) (dense ι) (fun A B => ?_) (fun A B => ?_) ?_
    · exact (lip κ (A.map t) (B.map t)).trans (d1_map t A B)
    · exact (d1_map t (f ι A) (f ι B)).trans (lip ι A B)
    · rintro A ⟨A', h⟩
      rw [ext κ _ _ (map t h), ext ι _ _ h]
  have htop : ∀ ι [Fintype ι], f ι ⊤ = ⊤ := fun ι _ => ext ι _ _ (top ι)
  have hbot : ∀ ι [Fintype ι], f ι ⊥ = ⊥ := fun ι _ => RkLat.eq_bot_of_val ((hlg ι ⊥).trans length_bot₂).le
  have hcomap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      f ι (B.comap t) = (f κ B).comap t := fun {ι κ} _ _ t B => by
    refine eq_of_le_of_length_le₂ (Sub.map_le_iff.1 ?_) (le_of_eq ?_)
    · rw [← hmap]
      exact OrderHomClass.mono (f κ) (Sub.map_comap_le t B)
    · have e : f κ ((⊤ : N.Sub ι).map t ⊔ B) = (⊤ : N'.Sub ι).map t ⊔ f κ B := by
        rw [← htop, ← hmap]
        exact SupHomClass.map_sup (f κ) _ B
      rw [length_comap, ← e, ← htop, hlg, hlg, hlg, hlg, length_comap]
  exact ⟨⟨fun ι _ => ⟨f ι, htop ι, hbot ι⟩, hmap, hcomap⟩, hlg, ext⟩

end AbcFoundations.ScalarExt
