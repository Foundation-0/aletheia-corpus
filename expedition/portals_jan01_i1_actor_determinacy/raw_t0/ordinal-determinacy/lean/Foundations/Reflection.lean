import UniversalDet.SearchAbsorption
import UniversalDet.LimitPacking
import UniversalDet.LimitHeight

/-!
An internal extendible reflects a whole family of dense relations on a
rank-bounded order. The order itself need not have rank strictly below
the critical point. No antichain enumeration or choice is used.
-/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Order Limit Limit.Hierarchy Search.Code.Bounds
variable {M X Q D H : Z} {δ α : Ord}

def DenseRows (X Q D A : Z) : Prop :=
  ∀ x ∈ X, ∀ p ∈ A, p ∈ Q → ∃ q ∈ A, q ∈ Q ∧ (∀ u ∈ p, u ∈ q) ∧ pair x q ∈ D

def HasCut (W d w H X Q D : Z) : Prop :=
  ∃ a ∈ d, w ∈ a ∧ NoLast a ∧ ∃ A ∈ W, pair a A ∈ H ∧ DenseRows X Q D A

theorem cut_code :
    Expressible (fun W (v : Fin 6 → Z) => HasCut W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  unfold HasCut NoLast DenseRows
  firstOrder

/-- Every row remains dense on a common smaller rank. -/
theorem reflect_dense (m : ModelsZF M) (large : ExtendibleIn M δ)
    (hx : X ∈ M) (small : X.rank < δ) (hq : Q ∈ M) (bound : Q.rank ≤ δ)
    (hd : D ∈ M) (dense : ∀ x ∈ X, ∀ p ∈ Q, ∃ q ∈ Q, p ⊆ q ∧ pair x q ∈ D) :
    ∃ α < δ, Ordinal.omega0 < α ∧ IsSuccLimit α ∧ DenseRows X Q D (rankIn M α) := by
  have hδ := large.2.1.1
  obtain ⟨H,hh,hist⟩ := entries m hδ
    (fun _ hb => built m (m.trans _ hδ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)))
  let B := insert δ.toZFSet (insert H (insert X (insert Q (insert D (∅ : Z)))))
  have hb : B ∈ M := m.adjoin hδ (m.adjoin hh (m.adjoin hx (m.adjoin hq (m.adjoin hd m.empty))))
  let η := B.rank
  have inside {z : Z} (hz : z ∈ B) : z ∈ rankIn M η :=
    rankIn_iff.mpr ⟨m.trans _ hb hz,rank_lt_of_mem hz⟩
  have ds := inside (show δ.toZFSet ∈ B by simp [B])
  have hs := inside (show H ∈ B by simp [B])
  have xs := inside (show X ∈ B by simp [B])
  have qs := inside (show Q ∈ B by simp [B])
  have rs := inside (show D ∈ B by simp [B])
  have lt : δ < η := (Ordinal.rank_toZFSet δ).symm.trans_lt (rankIn_iff.mp ds).2
  obtain ⟨ζ,j,_,_,e,jump⟩ := large.2.2 η lt (m.rankOrdinal hb)
  have src := rankIn_trans m.trans η
  have dst := rankIn_trans m.trans ζ
  have ord := Iteration.maps_ordinal e src dst ds (isOrdinal_toZFSet _)
  have mov : δ.toZFSet ∈ j δ.toZFSet :=
    ord.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) jump.2
  have hδ' : δ < (j δ.toZFSet).rank :=
    (Ordinal.rank_toZFSet δ).symm.trans_lt (rank_lt_of_mem mov)
  have tall := hδ'.trans (rankIn_iff.mp (e.maps ds)).2
  have hh' : History (rankIn M ζ) (j H) (j δ.toZFSet).rank.toZFSet := by
    rw [ord.toZFSet_rank_eq]
    have hv : InModel (rankIn M η) ![H,δ.toZFSet] := by
      intro i; fin_cases i; exact hs; exact ds
    exact ((code_history 0 1).transfer e src dst _ hv).mp
      (history src (restrict_correct hist lt))
  obtain ⟨hi,hG⟩ := correct dst hh' δ hδ'
  have eq : rankIn (rankIn M ζ) δ = rankIn M δ := by
    ext z
    simp only [rankIn_iff]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans tall⟩,a.2⟩⟩
  rw [eq] at hi hG
  have fixed {z : Z} (hz : z ∈ M) (l : z.rank < δ) : j z = z :=
    fixed_points m hist lt ds hs e jump hz l
  have low {q : Z} (h : q ∈ Q) : q ∈ rankIn M δ :=
    rankIn_iff.mpr ⟨m.trans _ hq h,(rank_lt_of_mem h).trans_le bound⟩
  have imageRows : DenseRows (j X) (j Q) (j D) (rankIn M δ) := by
    rw [fixed hx small]
    intro x xX p hp pj
    obtain ⟨pm,pr⟩ := rankIn_iff.mp hp
    have ps := rankIn_iff.mpr ⟨pm,pr.trans lt⟩
    have pq := (e.mem ps qs).mpr (by rwa [fixed pm pr])
    obtain ⟨q,qQ,sub,hD⟩ := dense _ xX _ pq
    obtain ⟨qm,qr⟩ := rankIn_iff.mp (low qQ)
    have qj := (e.mem (src _ qs qQ) qs).mp qQ
    have rj := e.entry src dst rs hD
    rw [fixed qm qr] at qj rj
    rw [fixed (m.trans _ hx xX) ((rank_lt_of_mem xX).trans small)] at rj
    exact ⟨q,low qQ,qj,fun _ k => sub k,rj⟩
  have ws := src _ ds (Ordinal.toZFSet_mem_toZFSet_iff.mpr large.1)
  have hv : InModel (rankIn M η) ![δ.toZFSet,omegaZ,H,X,Q,D] := by
    intro i; fin_cases i; exact ds; exact ws; exact hs; exact xs; exact qs; exact rs
  have wj : j omegaZ ∈ δ.toZFSet := by
    rw [show j omegaZ = omegaZ from jump.1 _ large.1]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr large.1
  have witness : HasCut (rankIn M ζ) (j δ.toZFSet) (j omegaZ) (j H) (j X) (j Q) (j D) :=
    ⟨_,mov,wj,(noLast_iff δ).mpr (large.2.1.limit m large.1.le),_,hi,(hG _ hi).mpr rfl,imageRows⟩
  have cut : HasCut (rankIn M η) δ.toZFSet omegaZ H X Q D :=
    (cut_code.transfer e src dst _ hv).mpr witness
  obtain ⟨a,ha,wa,lim,A,hA,haA,rows⟩ := cut
  obtain ⟨α,hα,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  obtain rfl := ((hist α hα).2 _ (rankIn_iff.mp hA).1).mp haA
  exact ⟨α,hα,Ordinal.toZFSet_mem_toZFSet_iff.mp wa,(noLast_iff _).mp lim,rows⟩

end
end UniversalDet.Foundations
