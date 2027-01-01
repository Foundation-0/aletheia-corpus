import UniversalDet.SetLift

/-! Transport the actual orders under elementary embeddings. The
smaller rank is elementary by inclusion as well as admitting the
moving embedding. -/
namespace UniversalDet
open ZFSet Forcing Iteration Search.Code.Collapse
noncomputable section
variable {M N A X x P y p : Z} {γ δ μ θ : Ord} {j : Z → Z}

theorem absolute_subsets (m : ModelsZF M) (n : ModelsZF N)
    (e : Elementary (fun _ => False) M N id) (ha : A ∈ M) (hx : x ∈ N) (s : x ⊆ A) :
    x ∈ M := by
  have hi := m.rankOrdinal (m.sing ha)
  have eq := map_rankIn e m n.trans hi
  simp only [id_eq,Ordinal.rank_toZFSet] at eq
  have h : x ∈ rankIn N ({A} : Z).rank :=
    rankIn_iff.mpr ⟨hx,(rank_mono s).trans_lt (rank_lt_of_mem (mem_singleton.mpr rfl))⟩
  rw [← eq] at h
  exact (rankIn_iff.mp h).1

namespace Columns

def Spec (M O K D P : Z) := ∀ p ∈ M, p ∈ P ↔ Test M O K D p

theorem spec_code {α : Type} (o k d p : α) :
    Expressible (fun M v => Spec M (v o) (v k) (v d) (v p)) := by
  unfold Spec
  apply Expressible.univ
  apply Expressible.iff
  · apply Expressible.member
  · apply test_formula

theorem Ground.spec (r : Ground M γ δ) :
    Spec M omegaZ γ.toZFSet δ.toZFSet (order M γ δ) := by
  intro p hp
  exact r.mem.trans (good_iff r.model r.row r.height hp)

theorem Ground.map (r : Ground M γ δ) (s : Ground N μ θ)
    (e : Elementary (fun _ => False) M N j) (fix : j omegaZ = omegaZ)
    (row : j γ.toZFSet = μ.toZFSet) (high : j δ.toZFSet = θ.toZFSet) :
    j (order M γ δ) = order N μ θ := by
  let v := ![omegaZ,γ.toZFSet,δ.toZFSet,order M γ δ]
  have hv : InModel M v := by
    intro i; fin_cases i; exact r.model.omega_mem; exact r.row; exact r.height; exact r.internal
  have h : Spec N (j omegaZ) (j γ.toZFSet) (j δ.toZFSet) (j (order M γ δ)) :=
    ((spec_code 0 1 2 3).transfer e r.model.trans s.model.trans v hv).mp r.spec
  rw [fix,row,high] at h
  ext p
  constructor
  · intro hp
    have hm := s.model.trans _ (e.maps r.internal) hp
    exact (s.spec _ hm).mpr ((h p hm).mp hp)
  · intro hp
    have hm := s.model.trans _ s.internal hp
    exact (h _ hm).mpr ((s.spec _ hm).mp hp)

def ReverseSpec (M P R : Z) :=
  ∀ x ∈ M, x ∈ R ↔ ∃ p ∈ P, ∃ q ∈ P, x = pair p q ∧ ∀ z ∈ q, z ∈ p

theorem rev_spec (M P : Z) : ReverseSpec M P (reverse P) := by
  intro x _
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,k,le⟩ := (mem_sep.mp h).2
    exact ⟨p,hp,q,hq,k,fun _ hz => le hz⟩
  · rintro ⟨p,hp,q,hq,rfl,le⟩
    exact reverse_mem.mpr ⟨hp,hq,fun _ hz => le _ hz⟩

theorem map_reverse (m : ModelsZF M) (n : ModelsZF N)
    (e : Elementary (fun _ => False) M N j) (hp : P ∈ M) :
    j (reverse P) = reverse (j P) := by
  have h := (reverse_order m hp).order
  have ht := (reverse_order n (e.maps hp)).order
  have code : Expressible (fun W (v : Fin 2 → Z) => ReverseSpec W (v 0) (v 1)) := by
    unfold ReverseSpec
    firstOrder
  have k : ReverseSpec N (j P) (j (reverse P)) :=
    (code.transfer e m.trans n.trans ![P,reverse P] (by intro i; fin_cases i; exact hp; exact h)).mp
      (rev_spec M P)
  ext x
  constructor
  · intro hx
    have hn := n.trans _ (e.maps h) hx
    exact (rev_spec _ _ x hn).mpr ((k x hn).mp hx)
  · intro hx
    have hn := n.trans _ ht hx
    exact (k x hn).mpr ((rev_spec _ _ x hn).mp hx)

end Columns
end
end UniversalDet
