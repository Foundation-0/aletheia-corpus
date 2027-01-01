import Foundations.ClubCode

/-! A set in M of all supported ordinal-valued functions with a
fixed ordinal bound. Supports run through the whole indicated rank. -/
namespace UniversalDet.Foundations.GHCode
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M A B Y p : Z} {δ : Ord} {ι : Type}

def label (f : Probe M Y δ) := pair f.support f.graph

def IsProbe (M w A Y p : Z) :=
  ∃ X ∈ A, ∃ F ∈ M, p = pair X F ∧ ∃ V ∈ M, ClubCode.Space M w X V ∧ IsFunc V Y F

def Space (M w A Y B : Z) := ∀ p ∈ M, p ∈ B ↔ IsProbe M w A Y p

theorem probe_code (w a y p : ι) :
    Expressible (fun M r => IsProbe M (r w) (r a) (r y) (r p)) := by
  unfold IsProbe
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj (ClubCode.space_code _ _ _)
  firstOrder

theorem space_code (w a y b : ι) :
    Expressible (fun M r => Space M (r w) (r a) (r y) (r b)) := by
  unfold Space
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply probe_code

theorem is_probe (m : ModelsZF M) :
    IsProbe M omegaZ (rankIn M δ) Y p ↔
      ∃ f : Probe M Y δ, f.Visible M ∧ p = label f := by
  constructor
  · rintro ⟨X,hx,F,hf,rfl,V,hv,e,u⟩
    obtain rfl := ClubCode.unique m hv e
    obtain ⟨k,l⟩ := rankIn_iff.mp hx
    exact ⟨⟨X,F,k,l,u⟩,hf,rfl⟩
  rintro ⟨f,hf,rfl⟩
  exact ⟨_,rankIn_iff.mpr ⟨f.inside,f.small⟩,_,hf,rfl,_,countable_in m f.inside,
    ClubCode.space M _,f.fn⟩

theorem make_space (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (hy : Y ∈ M) :
    ∃ B ∈ M, Space M omegaZ (rankIn M δ) Y B := by
  let A := rankIn M δ
  let V := A.powerset ∩ M
  let T := (prod V Y).powerset ∩ M
  have ha := m.rank_mem hd
  have hv : V ∈ M := m.power _ ha
  have ht : T ∈ M := m.power _ (m.product hv hy)
  let B := (prod A T).sep (IsProbe M omegaZ A Y)
  have hb : B ∈ M := (probe_code (ι := Option (Fin 3)) (some 0) (some 1) (some 2) none).sep
    m (m.product ha ht) ![omegaZ,A,Y] (by intro i; fin_cases i; exact m.omega_mem; exact ha; exact hy)
  refine ⟨B,hb,?_⟩
  intro p _
  refine ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨?_,h⟩⟩
  obtain ⟨f,hf,rfl⟩ := (is_probe m).mp h
  have hx : f.support ∈ A := rankIn_iff.mpr ⟨f.inside,f.small⟩
  refine pair_mem_prod.mpr ⟨hx,mem_inter.mpr ⟨mem_powerset.mpr ?_,hf⟩⟩
  intro z hz
  obtain ⟨a,ah,y,k,rfl⟩ := mem_prod.mp (f.fn.1 hz)
  obtain ⟨am,sub⟩ := countable_parts ah
  exact pair_mem_prod.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr
    (fun _ l => rankIn_trans m.trans δ _ hx (sub l)),am⟩,k⟩

theorem Space.mem (m : ModelsZF M) (hb : B ∈ M) (h : Space M omegaZ (rankIn M δ) Y B) :
    p ∈ B ↔ ∃ f : Probe M Y δ, f.Visible M ∧ p = label f := by
  constructor
  · exact fun k => (is_probe m).mp ((h _ (m.trans _ hb k)).mp k)
  rintro ⟨f,hf,rfl⟩
  exact (h _ (m.ordered f.inside hf)).mpr ((is_probe m).mpr ⟨f,hf,rfl⟩)

theorem visible {f : Probe M Y δ} (m : ModelsZF M) (hb : B ∈ M)
    (h : Space M omegaZ (rankIn M δ) Y B) (hf : f.Visible M) : label f ∈ B :=
  (h.mem m hb).mpr ⟨f,hf,rfl⟩

end
end UniversalDet.Foundations.GHCode
