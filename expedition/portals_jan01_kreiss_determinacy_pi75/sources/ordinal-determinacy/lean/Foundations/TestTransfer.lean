import Foundations.SmallTests

/-! Transfer the local test across an elementary embedding and its
restriction to the canonical hierarchy. -/
namespace UniversalDet.Foundations.Transfer
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley
variable {M D V J L W X Y K B A F Q S C G : Z} {δ θ α : Ord} {i : Z → Z}

theorem pure {U R : Expanded} (e : ExpandedMap U R i)
    (j : ModelsZF U.carrier) (l : ModelsZF R.carrier) :
    Elementary (fun _ => False) U.carrier R.carrier i := by
  refine ⟨e.1,?_⟩
  intro n p v hv
  obtain ⟨φ,h⟩ := Forcing.pure_expr p id
  have w : InModel R.carrier (i ∘ v) := fun t => e.1 _ (hv t)
  exact (h _ j.trans U.predicate v hv).symm.trans
    ((e.2 n φ v hv).trans (h _ l.trans R.predicate _ w))

def innerImage (d : ModelsZF D) (v : ModelsZF V) (u : Image D) (eq : u.target = V)
    (j : ModelsZF (N D).carrier) (l : ModelsZF (N V).carrier) : Image (N D).carrier :=
  ⟨(N V).carrier,l.trans,u.map,
    pure (by rw [← eq]; exact expanded_map (i := u) (describes d) (by rw [eq]; exact describes v)) j l,
    u.nat,u.omega⟩

theorem transfer_test (d : ModelsZF D) (u : Image D) (j : ModelsZF J) (v : Image J)
    (l : ModelsZF v.target) (eq : v.map = u.map) (sub : J ⊆ D)
    (hd : δ.toZFSet ∈ J) (hb : B ∈ J) (ha : A ∈ D) (h : Test J δ B A) :
    Test v.target (v.map δ.toZFSet).rank (v.map B) (v.map A) := by
  let K := rankIn J δ
  have hk := j.rank_mem hd
  have hp := j.product hk hb
  have hf := j.power _ hp
  have hq := j.power _ hb
  let w := ![K,B,(prod K B).powerset ∩ J,B.powerset ∩ J,A]
  have hw : InModel D w := by
    intro a; fin_cases a; exact sub hk; exact sub hb; exact sub hf; exact sub hq; exact ha
  have w' : Agrees (v.map K) (v.map B) (v.map ((prod K B).powerset ∩ J))
      (v.map (B.powerset ∩ J)) (v.map A) := by
    rw [eq]
    exact (agrees_code.transfer u.elem d.trans u.trans w hw).mp h
  rw [Persist.map_power j v hp,Persist.map_power j v hb,product_map v.elem j l hk hb] at w'
  unfold K at w'
  rw [map_rankIn v.elem j l.trans hd] at w'
  exact w'

end
end UniversalDet.Foundations.Transfer
