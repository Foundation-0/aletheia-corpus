import CommonBase.Rank

namespace VerificationMaster.CommonBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

open Literature.Game Literature.CodesAD Literature.Pullback
def read (D K T P Q x : Z) :=
  readHeight D K T (ev P (col D (natZ 0) x)) (ev Q (col D (natZ 1) x))

theorem read_fn (m : ModelsZF D) (k : K ∈ D) (t : T ∈ D)
    (v : P ∈ D) (w : Q ∈ D) : Fn D (read D K T P Q) := by
  have a := names_old m k
  have c := col_fn m (natZ_mem m 0)
  have d := col_fn m (natZ_mem m 1)
  unfold read readHeight Chart Lower
  generalize col D (natZ 0) = g at c ⊢
  generalize col D (natZ 1) = f at d ⊢
  zf

theorem not_real (m : ModelsZF D) (ad : AD D) (t : Theta D T)
    (k : K ∈ T) (c : Initial D K)
    (tall : ∀ L ∈ T, ∃ N J B, OrdinalPower D K N J B ∧ L ∈ J) :
    ¬ ImageOf D (Cantor D) (measures D K) := by
  rintro ⟨P,v,_,p⟩
  obtain ⟨Q,w,_,q⟩ := box m t ad k k c.1
  have emb : Emb D T T :=
    emb_of_fn m t.1 (q := fun x => x) (by model) (fun _ x => x) fun _ _ _ _ j => j
  obtain ⟨A,d,rp⟩ := emb
  apply Coding.no_cover m t d rp (read_fn m (m.trans _ t.1 k) t.1 v w)
  intro y b
  have e := rp.1 _ b
  obtain ⟨M,J,B,j,l⟩ := tall _ e
  obtain ⟨g,a,eq⟩ := p _ (measures_iff.mpr j.base)
  obtain ⟨F,u,qf⟩ := j.onto _ l
  have val := ev_eq (isFunc_iff.mp j.fn).2.1 qf
  obtain ⟨f,c,z⟩ := q F (mem_sep.mp u).1
  obtain ⟨p₀,p₁,_⟩ := find_cols m a c a
  refine ⟨_,triple_old m (mem_powers.mp a).1 (mem_powers.mp c).1 (mem_powers.mp a).1,?_⟩
  rw [read,p₀,p₁,eq,z,height_eq j u (by rwa [val]),val]

theorem failure (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (k : K ∈ T) (c : Initial D K) (e : Sample.Fits D T K) :
    ¬ CutTree.Available D K :=
  fun g => not_real lr.1.1 ad t k c (high w lr ad t k c e)
    (CutRanks.real_index_lr w lr (lr.1.1.trans _ t.1 k) ⟨_,c.1⟩ g)

def First (D K : Z) := (∀ i ∈ K, CutTree.Available D i) ∧ ¬ CutTree.Available D K

theorem unique (o : I.IsOrdinal) (h : K.IsOrdinal) (u : First D I) (v : First D K) :
    I = K := ZFSet.ext fun _ =>
  ⟨fun x => (h.notMem_iff_subset o).mp (fun b => v.2 (u.1 _ b)) x,
   fun x => (o.notMem_iff_subset h).mp (fun b => u.2 (v.1 _ b)) x⟩

end
end VerificationMaster.CommonBase
