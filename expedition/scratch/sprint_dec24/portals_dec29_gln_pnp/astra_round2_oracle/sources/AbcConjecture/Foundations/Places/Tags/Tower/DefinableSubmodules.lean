module

public import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLengthLemmas
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AbcFoundations.TagTower
open PP PP.Sub
universe u
variable {R : Type} [CommRing R] {M : PP.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def ker (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev Prod : Type u := ∀ q, M.W ⧸ ker P q

def down (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → Prod P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem down_surjective : Function.Surjective (down P ι) := fun x => by
  choose y hy using fun q k => Submodule.Quotient.mk_surjective (ker P q) (x k q)
  exact ⟨y, funext fun k => funext fun q => hy q k⟩

def toSub (A : ℕ → M.Sub ι) : Submodule R (ι → Prod P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (down P ι)

theorem down_mem_of {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : down P ι y ∈ toSub P A :=
  ⟨y, fun q _ => h q, rfl⟩

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem act_down (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    act (Prod P) t (down P ι y) = down P κ fun q => act M.W t (y q) := by
  funext k q
  simp only [act_apply, Finset.sum_apply, Pi.smul_apply]
  exact (map_sum (ker P q).mkQ (fun i => t k i • y q i) Finset.univ).symm

theorem down_eq_iff {y z : ℕ → ι → M.W} : down P ι y = down P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  simp only [funext_iff, mem_pow]
  exact forall_comm.trans (forall₂_congr fun q k => Submodule.Quotient.eq _)

theorem down_mem {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    down P ι y ∈ toSub P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  constructor
  · rintro ⟨z, hz, e⟩ q
    exact mem_sup.2 ⟨z q, hz q trivial, _, (down_eq_iff P).1 e.symm q, add_sub_cancel _ _⟩
  · intro h
    choose a ha p hp e using fun q => mem_sup.1 (h q)
    refine ⟨a, fun q _ => ha q, ((down_eq_iff P).2 fun q => ?_).symm⟩
    rw [← e, add_sub_cancel_left]
    exact hp q

theorem toSub_le_iff {A B : ℕ → M.Sub ι} : toSub P A ≤ toSub P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q y hy
    have hA : ∀ q', (Pi.single q y : ℕ → ι → M.W) q' ∈ (A q').1 := fun q' => by
      by_cases e : q' = q
      · rwa [e, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne e]
        exact (A q').1.zero_mem
    simpa only [Pi.single_eq_same] using (down_mem P).1 (h (down_mem_of P hA)) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (down_mem P).2 fun q => h q (hy q trivial)

theorem toSub_sup_pow (A : ℕ → M.Sub ι) : toSub P (fun q => A q ⊔ (P q).pow ι) = toSub P A :=
  le_antisymm ((toSub_le_iff P).2 fun _ => le_rfl) ((toSub_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)

theorem toSub_bot : toSub P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [show y = 0 from funext fun q => Sub.mem_bot.1 (hy q trivial), map_zero]
  exact Submodule.zero_mem _

theorem toSub_sup (A B : ℕ → M.Sub ι) : toSub P (fun q => A q ⊔ B q) = toSub P A ⊔ toSub P B := by
  refine le_antisymm ?_ (sup_le ((toSub_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)
    ((toSub_le_iff P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => mem_sup.1 (hy q trivial)
  rw [show y = a + b from funext fun q => (e q).symm, map_add]
  exact Submodule.add_mem_sup (down_mem_of P ha) (down_mem_of P hb)

theorem toSub_map (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    toSub P (fun q => (A q).map t) = (toSub P A).map (act (Prod P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose a ha e using fun q => mem_map.1 (hy q trivial)
    exact ⟨_, down_mem_of P ha, by rw [act_down, funext e]⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [act_down]
    exact down_mem_of P fun q => ⟨_, hy q trivial, rfl⟩

structure IsTow (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem IsTow.sup_pow (hA : IsTow P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)

theorem IsTow.inf (hA : IsTow P A) (hB : IsTow P B) : IsTow P fun q => A q ⊓ B q :=
  ⟨hA.anti.inf hB.anti, fun q => le_inf (hA.ge q) (hB.ge q)⟩

theorem IsTow.comap (t : Matrix κ ι R) (hC : IsTow P C) : IsTow P fun q => (C q).comap t :=
  ⟨fun _ _ h => comap_mono t (hC.anti h), fun q => map_le_iff.1 ((map_pow_le t _).trans (hC.ge q))⟩

theorem isTow_sup_pow (hP : Antitone P) (hA : Antitone A) : IsTow P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (pow_mono (hP h)), fun _ => le_sup_right⟩

theorem toSub_inf (hA : IsTow P A) (hB : IsTow P B) :
    toSub P (fun q => A q ⊓ B q) = toSub P A ⊓ toSub P B := by
  ext x
  obtain ⟨y, rfl⟩ := down_surjective P x
  simp only [Submodule.mem_inf, down_mem, (hA.inf hB).sup_pow, hA.sup_pow, hB.sup_pow, mem_inf, forall_and]

theorem toSub_comap (t : Matrix κ ι R) (hC : IsTow P C) :
    toSub P (fun q => (C q).comap t) = (toSub P C).comap (act (Prod P) t) := by
  ext x
  obtain ⟨y, rfl⟩ := down_surjective P x
  simp only [Submodule.mem_comap, act_down, down_mem, (hC.comap t).sup_pow, hC.sup_pow, mem_comap]

variable (P) in
def Def (ι : Type) : Set (Submodule R (ι → Prod P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ toSub P A = S}

theorem exists_isTow (hP : Antitone P) {S : Submodule R (ι → Prod P)} (h : S ∈ Def P ι) :
    ∃ A, IsTow P A ∧ toSub P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, isTow_sup_pow hP hA, toSub_sup_pow P A⟩

theorem isPP_prod_def (hP : Antitone P) : IsPositivePrimitiveSystem R (Prod P) (Def P) where
  bot_mem _ _ := ⟨fun _ => ⊥, antitone_const, toSub_bot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := exists_isTow hP hS
    obtain ⟨B, hB, rfl⟩ := exists_isTow hP hT
    exact ⟨_, (hA.inf hB).anti, toSub_inf hA hB⟩
  sup_mem := by
    rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, hA.sup hB, toSub_sup P A B⟩
  map_mem t := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => map_mono t (hA h), toSub_map P t A⟩
  comap_mem t _ hT := by
    obtain ⟨B, hB, rfl⟩ := exists_isTow hP hT
    exact ⟨_, (hB.comap t).anti, toSub_comap t hB⟩

abbrev sys (hP : Antitone P) : PP.{u} R := PP.of (Prod P) (Def P) (isPP_prod_def hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (sys hP).Sub ι := ⟨toSub P A, A, hA, rfl⟩

def tow (S : (sys hP).Sub ι) : ℕ → M.Sub ι := (exists_isTow hP S.2).choose

theorem isTow_tow (S : (sys hP).Sub ι) : IsTow P (tow hP S) := (exists_isTow hP S.2).choose_spec.1

theorem toSub_tow (S : (sys hP).Sub ι) : toSub P (tow hP S) = S.1 := (exists_isTow hP S.2).choose_spec.2

theorem tow_eq {S : (sys hP).Sub ι} (h : toSub P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  rw [← toSub_tow] at h
  refine le_antisymm ((toSub_le_iff P).1 h.ge q) (sup_le ?_ ((isTow_tow hP S).ge q))
  exact ((toSub_le_iff P).1 h.le q).trans ((isTow_tow hP S).sup_pow q).le

theorem tow_mono {S T : (sys hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  have h' : toSub P (tow hP S) ≤ toSub P (tow hP T) := by rwa [toSub_tow, toSub_tow]
  exact ((toSub_le_iff P).1 h' q).trans ((isTow_tow hP T).sup_pow q).le

theorem tow_inf (S T : (sys hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q := by
  have hS := isTow_tow hP S
  have hT := isTow_tow hP T
  rw [tow_eq hP (A := fun q => tow hP S q ⊓ tow hP T q) (by rw [toSub_inf hS hT, toSub_tow, toSub_tow]; rfl),
    (hS.inf hT).sup_pow]

theorem tow_comap (t : Matrix κ ι R) (T : (sys hP).Sub κ) (q : ℕ) :
    tow hP (T.comap t) q = (tow hP T q).comap t := by
  have hT := isTow_tow hP T
  rw [tow_eq hP (A := fun q => (tow hP T q).comap t) (by rw [toSub_comap t hT, toSub_tow]; rfl),
    (hT.comap t).sup_pow]

theorem tow_map_sup (t : Matrix κ ι R) (S : (sys hP).Sub ι) (T : (sys hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [tow_eq hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [toSub_sup, toSub_map, toSub_tow, toSub_tow]; rfl), sup_assoc, (isTow_tow hP T).sup_pow]

end AbcFoundations.TagTower
