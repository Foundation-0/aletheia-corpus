module

public import AbcConjecture.Foundations.Places.Tags.Tower.Length
public import AbcConjecture.Foundations.Places.Tags.Tower.SpanCalculus

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations.TagTower
open PP PP.Sub
universe u
variable {R : Type} [CommRing R] {N : NormSys.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def base (q : ℕ) : N.toPP.Sub Unit := N.shiftedStandardLattice q Unit

theorem base_anti : Antitone (base N) := fun _ _ h => antitone_piPowO (Nat.cast_le.2 h)

@[simp] theorem base_pow (q : ℕ) : (base N q).pow ι = N.shiftedStandardLattice q ι := piPowO_pow q

def Tail (B : N.toPP.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.shiftedStandardLattice q ι) B) atTop (𝓝 0)

theorem tail_of_mem (h : N.Tame) {B : N.toPP.Sub ι} (hB : B ∈ N.L ι) : Tail B :=
  PreLen.Near.of_rel_le ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (.of_forall fun _ => le_add_self)

theorem Tail.comap {B : N.toPP.Sub κ} (hB : Tail B) (t : Matrix κ ι R) : Tail (B.comap t) :=
  PreLen.Near.of_rel_le hB (.of_forall fun q => by
    rw [← N.rel_map_left]
    exact N.rel_mono_left (map_piPowO_le t q) B)

theorem Tail.near {B : N.toPP.Sub ι} (hB : Tail B) : N.Near atTop (fun q : ℕ => B ⊔ N.shiftedStandardLattice q ι) fun _ => B :=
  (PreLen.Near.of_le (.of_forall fun _ => le_rfl)).sup_le hB

variable (r : Rep N.toPreLen (base N)) {A B : N.toPP.Sub ι} {C : N.toPP.Sub κ}

def emb (A : N.toPP.Sub ι) : r.N.toPP.Sub ι := r.lim fun _ => A

theorem emb_bot : emb r (⊥ : N.toPP.Sub ι) = ⊥ := r.bot ι

theorem emb_sup (A B : N.toPP.Sub ι) : emb r (A ⊔ B) = emb r A ⊔ emb r B := r.sup antitone_const antitone_const

theorem emb_map (t : Matrix κ ι R) (A : N.toPP.Sub ι) : emb r (A.map t) = (emb r A).map t := r.map t antitone_const

theorem emb_mono (h : A ≤ B) : emb r A ≤ emb r B := r.mono antitone_const antitone_const fun _ => h

theorem emb_pow (U : N.toPP.Sub Unit) : emb r (U.pow ι) = (emb r U).pow ι := by
  rw [pow_eq_sup, pow_eq_sup, Finset.apply_sup_eq_sup_comp (emb r) (emb_sup r) (emb_bot r)]
  exact Finset.sup_congr rfl fun j _ => emb_map r _ U

theorem emb_oplus (A : N.toPP.Sub ι) (C : N.toPP.Sub κ) : emb r (A.oplus C) = (emb r A).oplus (emb r C) := by
  classical
  rw [oplus_eq_sup, oplus_eq_sup, emb_sup, emb_map, emb_map]

theorem isTower_sup_base_pow (A : N.toPP.Sub ι) : IsTow (base N) fun q => A ⊔ (base N q).pow ι :=
  isTow_sup_pow base_anti antitone_const

theorem emb_eq_lim_sup_base_pow (A : N.toPP.Sub ι) : emb r A = r.lim fun q => A ⊔ (base N q).pow ι :=
  (r.sup_pow base_anti antitone_const).symm

theorem rel_emb (A : N.toPP.Sub ι) (hB : Tail B) : r.N.rel (emb r A) (emb r B) = N.rel A B := by
  rw [emb, emb, r.rel antitone_const antitone_const, len]
  simp only [iInf_const, base_pow]
  refine le_antisymm (iSup_le fun q => N.rel_anti_right A le_sup_left) ?_
  have lim := Tendsto.const_add (⨆ q : ℕ, N.rel A (B ⊔ N.shiftedStandardLattice q ι)) hB.near
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun q => (N.rel_triangle A (B ⊔ N.shiftedStandardLattice q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.shiftedStandardLattice q ι)) q) le_rfl)

theorem emb_le_iff (hB : Tail B) : emb r A ≤ emb r B ↔ A ≤ B :=
  ⟨fun h => N.strict ((rel_emb r A hB).symm.trans (r.N.rel_of_le h)), emb_mono r⟩

theorem emb_inf (hA : Tail A) (hB : Tail B) : emb r (A ⊓ B) = emb r A ⊓ emb r B := by
  refine le_antisymm (le_inf (emb_mono r inf_le_left) (emb_mono r inf_le_right)) ?_
  rw [emb_eq_lim_sup_base_pow r A, emb_eq_lim_sup_base_pow r B, ← r.inf (isTower_sup_base_pow A) (isTower_sup_base_pow B)]
  refine r.le_of_tendsto ((isTower_sup_base_pow A).inf (isTower_sup_base_pow B)).anti antitone_const fun q => ?_
  simp only [base_pow]
  exact (hA.near.inf hB.near).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem emb_comap (t : Matrix κ ι R) (hC : Tail C) : emb r (C.comap t) = (emb r C).comap t := by
  refine le_antisymm (map_le_iff.1 ((emb_map r t _).ge.trans (emb_mono r (map_comap_le t C)))) ?_
  rw [emb_eq_lim_sup_base_pow r C, ← r.comap t (isTower_sup_base_pow C)]
  refine r.le_of_tendsto ((isTower_sup_base_pow C).comap t).anti antitone_const fun q => ?_
  simp only [base_pow]
  exact PreLen.Near.of_rel_le hC.near
    (.of_forall fun _ => (N.rel_anti_right _ le_sup_left).trans (N.rel_comap_le t _ _))

variable (h : N.Tame)
include h

theorem emb_inf_comap (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    emb r (A ⊓ C.comap t) = emb r A ⊓ (emb r C).comap t := by
  rw [emb_inf r (tail_of_mem h hA) ((tail_of_mem h hC).comap t), emb_comap r t (tail_of_mem h hC)]

omit h in
theorem supClosed_image : SupClosed (emb r '' (N.L ι : Set (N.toPP.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).supClosed hA hB, emb_sup r A B⟩

theorem infClosed_image : InfClosed (emb r '' (N.L ι : Set (N.toPP.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).infClosed hA hB, emb_inf r (tail_of_mem h hA) (tail_of_mem h hB)⟩

def imL (ι : Type) [Fintype ι] : Sublattice (r.N.toPP.Sub ι) :=
  ⟨emb r '' (N.L ι : Set (N.toPP.Sub ι)), supClosed_image r, infClosed_image r h⟩

theorem emb_mem (hA : A ∈ N.L ι) : emb r A ∈ imL r h ι := ⟨A, hA, rfl⟩

theorem surjective_emb : Function.Surjective fun A : N.L ι => (⟨_, emb_mem r h A.2⟩ : imL r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def embL (ι : Type) [Fintype ι] : N.L ι ≃o imL r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun A : N.L ι => (⟨_, emb_mem r h A.2⟩ : imL r h ι))
    fun _ B => emb_le_iff r (tail_of_mem h B.2)) (surjective_emb r h)

@[simp] theorem coe_embFinite (A : N.L ι) : (embL r h ι A).1 = emb r A.1 := rfl

def shiftL (s : ℝ) (ι : Type) [Fintype ι] : imL r h ι ≃o imL r h ι :=
  ((embL r h ι).symm.trans (N.shift s ι)).trans (embL r h ι)

theorem shift_embFinite (s : ℝ) (A : N.L ι) : shiftL r h s ι (embL r h ι A) = embL r h ι (N.shift s ι A) := by
  simp only [shiftL, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem coe_shiftL (s : ℝ) {S : imL r h ι} (A : N.L ι) (e : S.1 = emb r A.1) :
    (shiftL r h s ι S).1 = emb r (N.shift s ι A).1 := by
  rw [show S = embL r h ι A from Subtype.ext e, shift_embFinite, coe_embFinite]

theorem closed_imL (S : ℕ → r.N.toPP.Sub ι) (T : r.N.toPP.Sub ι) (hS : ∀ n, S n ∈ imL r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ imL r h ι := by
  choose a ha e using hS
  have fwd : r.N.Near atTop S fun _ => T := .of_rel_le lim (.of_forall fun _ => le_self_add)
  have fro : r.N.Near atTop (fun _ => T) S := .of_rel_le lim (.of_forall fun _ => le_add_self)
  obtain ⟨b, hb⟩ := exists_lim (fun n => (⟨a n, ha n⟩ : N.L ι)) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [← rel_emb r _ (tail_of_mem h (ha n)), ← rel_emb r _ (tail_of_mem h (ha m)), e, e, ← ENNReal.add_halves ε]
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_add (hk m hm) (hk n hn))
    refine (add_le_add (r.N.rel_triangle _ T _) (r.N.rel_triangle _ T _)).trans_eq ?_
    ac_rfl
  have fwd' : r.N.Near atTop S fun _ => emb r b.1 := .of_rel_le hb (.of_forall fun n => by
    rw [← e, rel_emb r _ (tail_of_mem h b.2)]
    exact le_self_add)
  have fro' : r.N.Near atTop (fun _ => emb r b.1) S := .of_rel_le hb (.of_forall fun n => by
    rw [← e, rel_emb r _ (tail_of_mem h (ha n))]
    exact le_add_self)
  exact ⟨b.1, b.2, le_antisymm (r.N.le_of_near (fro'.trans fwd)) (r.N.le_of_near (fro.trans fwd'))⟩

def norm : NormSys.{u} R where
  toLen := r.N
  o := emb r N.o
  L ι _ := imL r h ι
  o_mem ι _ := ⟨_, N.o_mem ι, emb_pow r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← emb_pow, rel_emb r _ (tail_of_mem h hA), rel_emb r _ (tail_of_mem h (N.o_mem ι))]
    exact N.fin A hA
  inf_comap_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.inf_comap_mem t A hA B hB, emb_inf_comap r h t hA hB⟩
  map_sup_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.map_sup_mem t A hA B hB, by rw [emb_sup, emb_map]⟩
  map_mem' t s hts := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s hts).1 A hA, emb_map r t A⟩,
      ⟨_, (N.map_mem' t s hts).2 A hA, emb_comap r s (tail_of_mem h hA)⟩]
  oplus_mem' := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.oplus_mem' A hA B hB, emb_oplus r A B⟩
  closed := closed_imL r h
  shift s ι _ := shiftL r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (embL r h ι).surjective S
    rw [shift_embFinite, shift_embFinite, shift_embFinite, N.shift_add]
  shift_rel s ι _ S T := by
    obtain ⟨A, rfl⟩ := (embL r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embL r h ι).surjective T
    simp only [shift_embFinite, coe_embFinite]
    rw [rel_emb r _ (tail_of_mem h B.2), rel_emb r _ (tail_of_mem h (N.shift s ι B).2), N.shift_rel]
  shift_o s ι _ hs := by
    rw [coe_shiftL r h s ⟨_, N.o_mem ι⟩ (emb_pow r N.o).symm, ← emb_pow, rel_emb r _ (tail_of_mem h (N.o_mem ι))]
    exact ⟨emb_mono r (N.shift_o s ι hs).1, (N.shift_o s ι hs).2⟩
  shift_map s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (embL r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embL r h κ).surjective T
    rw [coe_shiftL r h s ⟨_, N.map_sup_mem t A.1 A.2 B.1 B.2⟩ (by rw [emb_sup, emb_map]; rfl), N.shift_map,
      emb_sup, emb_map, shift_embFinite, shift_embFinite, coe_embFinite, coe_embFinite]
  shift_comap s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (embL r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embL r h κ).surjective T
    rw [coe_shiftL r h s ⟨_, N.inf_comap_mem t A.1 A.2 B.1 B.2⟩ (emb_inf_comap r h t A.2 B.2).symm, N.shift_comap,
      emb_inf_comap r h t (N.shift s ι A).2 (N.shift s κ B).2, shift_embFinite, shift_embFinite, coe_embFinite, coe_embFinite]
  shift_split s ι κ _ _ _ t t' htt S := by
    obtain ⟨A, rfl⟩ := (embL r h ι).surjective S
    rw [coe_shiftL r h s ⟨_, (N.map_mem' t t' htt).1 A.1 A.2⟩ (emb_map r t A.1).symm,
      coe_shiftL r h s ⟨_, (N.map_mem' t t' htt).2 A.1 A.2⟩ (emb_comap r t' (tail_of_mem h A.2)).symm,
      (N.shift_split s t t' htt A).1, (N.shift_split s t t' htt A).2, emb_map,
      emb_comap r t' (tail_of_mem h (N.shift s ι A).2), shift_embFinite, coe_embFinite]
    exact ⟨rfl, rfl⟩
  shift_oplus s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (embL r h ι).surjective S
    obtain ⟨B, rfl⟩ := (embL r h κ).surjective T
    rw [coe_shiftL r h s ⟨_, N.oplus_mem' A.1 A.2 B.1 B.2⟩ (emb_oplus r A.1 B.1).symm, N.shift_oplus, emb_oplus,
      shift_embFinite, shift_embFinite, coe_embFinite, coe_embFinite]

def iso : N.Iso (norm r h) where
  e ι _ := embL r h ι
  rel _ _ A B := rel_emb r A.1 (tail_of_mem h B.2)
  o _ _ := Subtype.ext (emb_pow r N.o)
  shift s _ _ A := (shift_embFinite r h s A).symm
  map t A _ _ := emb_map r t A.1
  inf_comap t A B := emb_inf_comap r h t A.2 B.2
  oplus A B := emb_oplus r A.1 B.1

end AbcFoundations.TagTower
