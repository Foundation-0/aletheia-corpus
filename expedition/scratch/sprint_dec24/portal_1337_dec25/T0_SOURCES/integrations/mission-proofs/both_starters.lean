-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeBuilderBlockerGeneralPosition.Proof_both_starters.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeBuilderBlockerGeneralPosition

open Prove2MeBuilderBlockerGeneralPosition

open scoped BigOperators

/-!
# Builder–Blocker general position game: PSPACE-complete for both starters

Written proof: `results/builder-blocker-general-position-complexity/PROOF.md`. Steps in file order:

1. Node Kayles score game (`zN`). On the gadget graph `HV` of a CNF formula, the maximizer forces
   size at least `L` when the quantified formula `QT` is true, and the minimizer forces less when it
   is false (`zbL`).
2. The written proof's host graphs `BH` (Builder starts) and `KH` (Blocker starts); the forcing
   threshold moves from `L` to `M + L` on `BH` and to `L + 1` on `KH` (`jT`, `jU`).
3. Hardness: acceptance by a space-bounded machine becomes a quantified CNF formula by repeated
   squaring, and `zbb` computes the host graph in polynomial time (`jF`, `j5`, `j6`).
4. Membership: a machine checks the input and runs a depth-first minimax search (`dfs`).

The written proof cites PSPACE-hardness of Node Kayles; this file proves it for `HV` instead.
-/

namespace Prove2MeBuilderBlockerGeneralPosition.Proof_both_starters

/-! ## Short aliases for Mathlib lemmas used below -/

open Turing
alias Qa:=Iff.rfl
alias Qb:=Function.iterate_succ_apply'
alias Qc:=List.not_mem_nil
alias Qd:=or_false
alias Qe:=List.mem_cons
alias Qf:=Finset.card_insert_of_notMem
alias Qg:=Tape.nth_zero
alias Qh:=Finset.mem_insert_of_mem
alias Qi:=Function.iterate_add_apply
alias Qj:=Or.inr
alias Qk:=Nat.mul_le_mul_left
alias Ql:=Nat.mul_le_mul_right
alias Qm:=Equiv.apply_symm_apply
alias Qn:=if_neg
alias Qo:=Function.iterate_succ_apply
alias Qp:=if_pos
alias Qq:=Or.inl
alias Qr:=decide_eq_true_eq
alias Qs:=List.getElem?_append_left
alias Qt:=true_and
alias Qu:=List.map_map
alias Qv:=false_and
alias Qw:=and_false
alias Qx:=Finset.insert_nonempty
alias Qy:=not_false_iff
alias Qz:=and_congr_right
alias QA:=Nat.succ_mul
alias QB:=List.map_append
alias QC:=List.length_append
alias QD:=false_or
alias QE:=Nat.zero_le
alias QF:=Nat.mod_eq_of_lt
alias QG:=Nat.exists_eq_add_of_le
alias QH:=Fin.ext
alias QI:=lt_of_lt_of_le
alias QJ:=Nat.add_comm
alias QK:=Finset.mem_insert
alias QL:=List.length_cons
alias QM:=Bool.false_eq_true
alias QN:=List.map_cons
alias QO:=not_congr
alias QP:=List.mem_append
alias QR:=Finite.of_injective
alias QS:=List.mem_map
alias QU:=List.getElem?_append_right
alias QV:=List.getElem?_eq_some_iff
alias QW:=Nat.zero_add
alias QX:=Nat.pow_pos
alias QY:=Nat.lt_or_ge
alias QZ:=Nat.div_lt_of_lt_mul
alias Q0:=lt_trichotomy
alias Q1:=Finset.exists_mem_insert
alias Q2:=List.map_congr_left
alias Q3:=Function.comp_apply
alias Q4:=if_false
alias Q5:=Nat.div_eq_of_lt
alias Q6:=List.mem_range
alias Q7:=le_rfl
alias Q8:=Nat.mod_lt
alias Q9:=not_true
alias Wa:=List.length_map
alias Wb:=List.foldl_cons
alias Wc:=List.getElem?_eq_none
alias We:=not_false_eq_true
alias Wf:=List.mem_range'_1
alias Wg:=ListBlank.nth_mk
alias Wh:=Nat.add_eq_zero_iff
alias Wi:=List.getElem?_eq_getElem
alias Wj:=Option.map_some
alias Wk:=Nat.le_self_pow
alias Wl:=List.nil_append
alias Wm:=List.mem_singleton
alias Wn:=iff_of_false
alias Wo:=Option.map_eq_some_iff
alias Wp:=Nat.div_div_eq_div_mul
alias Wq:=List.flatMap_cons
alias Wr:=List.append_assoc
alias Ws:=Nat.add_mul_div_right
alias Wt:=List.length_singleton
alias Wu:=List.mem_of_getElem?
alias Wv:=List.filterMap_congr
alias Ww:=Nat.div_add_mod
alias Wx:=List.append_nil
alias Wy:=Nat.succ_eq_add_one
alias Wz:=Nat.pow_le_pow_left
alias WA:=List.replicate_succ
alias WB:=List.length_pos_iff
alias WC:=if_true
alias WD:=eq_comm
alias WE:=and_congr
alias WF:=lt_of_le_of_lt
alias WG:=Nat.mod_two_eq_zero_or_one
alias WH:=Nat.eq_or_lt_of_le
alias WI:=iff_of_true
alias WJ:=List.getElem?_map
alias WK:=forall_congr'
alias WL:=Nat.card_eq_fintype_card
alias WM:=and_assoc
alias WN:=List.range'_succ
alias WO:=Finset.map_empty
alias WP:=Bool.and_eq_true
alias WQ:=dif_pos
alias WR:=dif_neg
alias WS:=decide_false
alias WT:=Nat.sub_lt
alias WU:=Nat.card_fin
alias WV:=Bool.not_not
alias WW:=Bool.or_eq_true
alias WX:=List.length_replicate
alias WY:=List.filterMap_append
alias WZ:=pow_succ
alias W0:=or_congr
alias W1:=one_ne_zero
alias W2:=Tape.write_nth
alias W3:=Nat.pow_le_pow_right
alias W4:=Nat.mul_pos
alias W5:=Nat.card_congr
alias W6:=List.mem_append_left
alias W7:=List.getI_eq_default
alias W8:=Fin.ext_iff
alias W9:=List.filterMap_cons
alias Xa:=Finset.card_le_univ
alias Xb:=Finset.card_le_card
alias Xc:=Nat.sub_add_cancel
alias Xd:=Nat.pos_of_ne_zero
alias Xe:=List.mem_filterMap
alias Xf:=List.flatMap_congr
alias Xg:=List.nodup_append
alias Xh:=Fin.val_succ
alias Xi:=Fintype.card_fin
alias Xj:=Finset.card_image_of_injective
alias Xk:=List.range_succ
alias Xl:=List.length_nil
alias Xm:=one_pos
alias Xn:=List.toFinset_card_of_nodup
alias Xo:=not_exists
alias Xp:=and_true
alias Xq:=Nat.mul_le_mul
alias Xr:=List.nodup_nil
alias Xs:=List.getI_eq_getElem?_getD
alias Xt:=List.getElem?_eq_none_iff
alias Xu:=List.filterMap_eq_nil_iff
alias Xv:=List.length_filterMap_le
alias Xx:=Nat.dvd_div_iff_mul_dvd
alias Xy:=List.getElem?_replicate
alias Xz:=List.flatMap_eq_nil_iff
alias XA:=Nat.succ_div
alias XB:=Nat.mod_eq_zero_of_dvd
alias XC:=Nat.le_mul_of_pos_left
alias XD:=List.range_succ_eq_map
alias XE:=Function.iterate_fixed
alias XF:=Finset.mem_insert_self
alias XG:=Finset.inr_mem_disjSum
alias XH:=Finset.inl_mem_disjSum
alias XI:=Nat.div_lt_iff_lt_mul
alias XJ:=Function.update_of_ne
alias XK:=Finset.card_singleton
alias XN:=Nat.mod_mod
alias XO:=Nat.div_one
alias XP:=Nat.add_mod
alias XQ:=List.range_eq_range'
alias XR:=Function.update_self
alias XS:=List.flatMap_append
alias XT:=Finset.card_disjSum
/-! ## Basic lemmas: walks, the unary code and single machine steps -/

lemma j3 {n:ℕ}(E:Fin n→Fin n→Prop){u v w:Fin n}{a b:ℕ}(h1:Walk E u v a)(h2:Walk E v w b):Walk E u w (a+b):=by
 obtain⟨p,he,ha,hp⟩:=h1;obtain⟨q,hc,hd,hq⟩:=h2
 refine⟨λ i↦if h:i.val≤ a then p ⟨i.val,by omega⟩ else q ⟨i.val - a,by omega⟩,
  ?_,?_,?_⟩
 ·simp only[Fin.val_zero,QE,dite_true];rw[←he];rfl
 ·simp only[Fin.val_last];split_ifs with h
  ·have hb:b=0:=by omega
   subst hb;have e:p ⟨a+0,by omega⟩=p (Fin.last a):=by congr 1
   rw[e,ha,←hc,←hd];rfl
  ·rw[←hd];congr 1;ext;simp
 ·intro i;simp only[Fin.val_castSucc,Xh];by_cases h1:i.val+1≤ a
  ·rw[WQ (by omega),WQ h1]
   exact hp ⟨i.val,by omega⟩
  ·by_cases h2:i.val≤ a
   ·have hf:i.val=a:=by omega
    rw[WQ h2,WR h1]
    have e1:p ⟨i.val,by omega⟩=q 0:=by
     rw[hc,←ha];congr 1;ext;simp[hf]
    rw[e1]
    have e2:(⟨i.val+1-a,by omega⟩:Fin (b+1))=(⟨0,by omega⟩:Fin b).succ:=
     QH (by simp only[Xh];omega)
    rw[e2]
    exact hq ⟨0,by omega⟩
   ·rw[WR h2,WR h1]
    have e2:(⟨i.val+1-a,by omega⟩:Fin (b+1))=(⟨i.val - a,by omega⟩:Fin b).succ:=
     QH (by simp only[Xh];omega)
    have e3:(⟨i.val-a,by omega⟩:Fin (b+1))=(⟨i.val - a,by omega⟩:Fin b).castSucc:=
     QH (by simp only[Fin.val_castSucc])
    rw[e2,e3]
    exact hq _
lemma jA {n:ℕ}(E:Fin n→Fin n→Prop){u v:Fin n}:Walk E u v 0↔u=v:=by
 constructor
 ·rintro⟨p,h0,hl,-⟩;rw[←h0,←hl];rfl
 ·rintro rfl;exact⟨λ _↦u,rfl,rfl,λ i↦i.elim0⟩
lemma zG {n:ℕ}(E:Fin n→Fin n→Prop){u v:Fin n}:Walk E u v 1↔E u v:=by
 constructor
 ·rintro⟨p,h0,hl,h⟩;have:=h 0;rw[←h0,←hl];exact this
 ·intro h;refine⟨λ i↦if i.val=0 then u else v,by simp,by simp,?_⟩
  intro i;have:i=0:=Subsingleton.elim _ _;subst this;simpa using h
lemma Yg {n:ℕ}(E:Fin n→Fin n→Prop){u v:Fin n}{a:ℕ}(h:Walk E u v a)(huv:u≠v):1≤ a:=by
 rcases Nat.eq_zero_or_pos a with rfl|ha
 ·exact absurd ((jA E).1 h) huv
 ·exact ha
lemma yl {n:ℕ}(G:SimpleGraph (Fin n))(hG:DiameterTwo G)(S:Finset (Fin n)): GeneralPosition G.Adj S↔∀u∈S,∀v∈S,∀w∈S,u≠v→ u≠w→ v≠w →¬(G.Adj u v∧G.Adj v w∧¬G.Adj u w):=by
 constructor
 ·intro h u hu v hv w hw he hc hf ⟨h1,h2,h3⟩;apply h u hu v hv w hw he hc hf;refine⟨1,1,(zG _).2 h1,(zG _).2 h2,?_⟩;intro d hd;rcases d with _|_|d
  ·exact absurd ((jA _).1 hd) hc
  ·exact absurd ((zG _).1 hd) h3
  ·omega
 ·intro h u hu v hv w hw he hc hf ⟨a,b,ha,hb,hg⟩;have hl:=Yg _ ha he;have hm:=Yg _ hb hf;rcases hG.2 u w with e|e|⟨x,hh,hi⟩
  ·exact hc e
  ·have:=hg 1 ((zG _).2 e);omega
  ·have:=hg 2 (j3 _ ((zG _).2 hh) ((zG _).2 hi));have hj:a=1:=by omega
   have hk:b=1:=by omega
   subst hj hk;refine h u hu v hv w hw he hc hf ⟨(zG _).1 ha,(zG _).1 hb,?_⟩;intro e;have:=hg 1 ((zG _).2 e);omega
lemma zn {n:ℕ}(G:SimpleGraph (Fin n))(k f:ℕ):∀(b:Bool)(S:Finset (Fin n)),n≤ S.card+ f →(Force G k (f+1) b S↔Force G k f b S):=by
 induction f with
 | zero=>
  intro b S hS
  have hb:S=Finset.univ:=by
   apply Finset.eq_univ_of_card;have:=Xa S;simp at this ⊢;omega
  have ha:¬∃v,Legal G S v:=by
   rintro⟨v,hv,-⟩;exact hv (hb▸Finset.mem_univ v)
  simp only[Force]
  constructor
  ·rintro(⟨-,h⟩|⟨h,-⟩)
   ·exact h
   ·exact absurd h ha
  ·intro h;exact Qq ⟨ha,h⟩
 | succ f ih=>
  intro b S hS
  have key:∀v,Legal G S v→∀b',(Force G k (f+1) b' (insert v S)↔Force G k f b' (insert v S)):=by
   intro v hv b';apply ih;rw[Qf hv.1];omega
  rw[Force,Force]
  cases b with
  | true=>
   simp only[WC];constructor
   ·rintro(h|⟨h1,v,hv,hf⟩)
    ·exact Qq h
    ·exact Qj ⟨h1,v,hv,(key v hv _).1 hf⟩
   ·rintro(h|⟨h1,v,hv,hf⟩)
    ·exact Qq h
    ·exact Qj ⟨h1,v,hv,(key v hv _).2 hf⟩
  | false=>
   simp only[QM,Q4];constructor
   ·rintro(h|⟨h1,hf⟩)
    ·exact Qq h
    ·exact Qj ⟨h1,λ v hv↦(key v hv _).1 (hf v hv)⟩
   ·rintro(h|⟨h1,hf⟩)
    ·exact Qq h
    ·exact Qj ⟨h1,λ v hv↦(key v hv _).2 (hf v hv)⟩
lemma zE : ∀(n m:ℕ)(x y:List Bool),unary n ++ x=unary m ++ y→ n=m∧x=y:=by
 intro n
 induction n with
 | zero=>
  intro m x y h;cases m with
  | zero=>simpa [unary]using h
  | succ m=>simp[unary,WA]at h
 | succ n ih=>
  intro m x y h;cases m with
  | zero=>simp[unary,WA]at h
  | succ m=>
   have h':unary n ++ x=unary m ++ y:=by
    simpa [unary,WA]using h
   obtain⟨h1,h2⟩:=ih m x y h'
   exact⟨by omega,h2⟩
lemma YI {n m:ℕ}(h:unary n=unary m): n=m:=by
 have:=zE n m [] [] (by simpa using h)
 exact this.1
lemma zB (n:ℕ)(f:Fin n→Fin n→Bool): (List.ofFn (λ u↦List.ofFn (f u))).flatten=List.ofFn (λ i:Fin (n*n)↦ f ⟨i/n,QZ i.2⟩ ⟨i%n,Q8 _ (Xd (by rintro rfl;simp at i;exact i.elim0))⟩):=by
 rw[List.ofFn_mul];congr 2;funext u;congr 1;funext v;have hn:0<n:=Nat.lt_of_le_of_lt (QE _) u.2;congr 1
 ·ext;simp;rw[QJ,Ws _ _ hn,Q5 v.2];simp
 ·ext;simp[QF v.2]
lemma yI (n:ℕ)(f g:Fin n→Fin n→Bool)(h:(List.ofFn (λ u↦List.ofFn (f u))).flatten=(List.ofFn (λ u↦List.ofFn (g u))).flatten):f=g:=by
 rw[zB,zB]at h;have h2:=List.ofFn_injective h;funext u v;have hn:0<n:=Nat.lt_of_le_of_lt (QE _) u.2;have:=congrFun h2 ⟨u.val*n+ v.val,by nlinarith [u.2,v.2]⟩
 convert this using 2<;>ext<;>simp[QJ,Ws _ _ hn,Q5 v.2,QF v.2]
lemma zw (n:ℕ)(f:Fin n→Fin n→Bool): (List.ofFn (λ u↦List.ofFn (f u))).flatten.length=n*n:=by
 rw[zB];simp
lemma yf {n:ℕ}(G G':SimpleGraph (Fin n))(k k':ℕ)(h:graphCode G ++ unary k=graphCode G' ++ unary k'): G=G'∧k=k':=by
 classical
 unfold graphCode at h;simp only[Wr]at h;obtain⟨-,h⟩:=zE _ _ _ _ h;have h3:=List.append_inj h (by rw[zw,zw])
 refine⟨?_,YI h3.2⟩;have h4:=yI n _ _ h3.1;ext u v;have:=congrFun (congrFun h4 u) v;simpa using this
lemma zF {n:ℕ}(G:SimpleGraph (Fin n))(k:ℕ)(b:Bool): graphCode G ++ unary k∈language b↔DiameterTwo G∧Force G k n b ∅:=by
 constructor
 ·rintro⟨n',k',G',hw,hD,hF⟩
  have hn:n=n':=by
   classical
   unfold graphCode at hw;simp only[Wr]at hw;exact(zE _ _ _ _ hw).1
  subst hn
  obtain⟨rfl,rfl⟩:=yf G G' k k' hw;exact⟨hD,hF⟩
 ·rintro⟨hD,hF⟩;exact⟨n,k,G,rfl,hD,hF⟩
lemma yF (M:Machine)(c:Configuration M)(h:M.δ c.1.q c.1.Tape.head=none):next M (some c)=none:=by
 obtain⟨c,hd⟩:=c;simp[next,h]
lemma zU {n:ℕ}(G:SimpleGraph (Fin n))(hG:DiameterTwo G)(S:Finset (Fin n))(hS:GeneralPosition G.Adj S)(v:Fin n)(hv:v∉S): GeneralPosition G.Adj (insert v S)↔∀u∈S,∀w∈S,u≠w→ G.Adj v u→(G.Adj v w↔G.Adj u w):=by
 rw[yl G hG]at hS ⊢;constructor
 ·intro h u hu w hw hi hj;have hk:v≠u:=λ e↦hv (e▸hu)
  have hl:v≠w:=λ e↦hv (e▸hw)
  constructor
  ·intro he;by_contra hf
   exact h u (Qh hu) v (XF _ _) w
    (Qh hw) hk.symm hi hl ⟨hj.symm,he,hf⟩
  ·intro hf;by_contra he
   exact h v (XF _ _) u (Qh hu) w
    (Qh hw) hk hl hi ⟨hj,hf,he⟩
 ·intro h a ha b hb c hc hd hg hh ⟨h1,h2,h3⟩;rw[QK]at ha hb hc;rcases ha with rfl|ha<;>rcases hb with rfl|hb<;>rcases hc with rfl|hc
  ·exact hd rfl
  ·exact hd rfl
  ·exact hg rfl
  ·exact h3 ((h b hb c hc hh h1).2 h2)
  ·exact hh rfl
  ·exact h3 ((h a ha c hc hg h1.symm).1 h2)
  ·exact h3 ((h b hb a ha hd.symm h2.symm).2 h1.symm).symm
  ·exact hS a ha b hb c hc hd hg hh ⟨h1,h2,h3⟩
lemma YU (M:Machine)(c:Configuration M)
  (q':Fin (M.states+1))(a:TM0.Stmt (Alphabet M.extra))
  (h:M.δ c.1.q c.1.Tape.head=some (q',a)):
  next M (some c)=some (⟨q',match a with
   | .move d=>c.1.Tape.move d
   | .write s=>c.1.Tape.write s⟩,headAfter a c.2):=by
 obtain⟨⟨q,T⟩,hd⟩:=c
 simp only at h;cases a<;>simp[next,TM0.step,h]
/-! ## Wrapping a finite-state `TM0` machine as a `Machine` (`yc`) and composing machines (`yQ`) -/

noncomputable def zH (Λ:Type)[Fintype Λ][Inhabited Λ]: {e:Λ≃ Fin (Fintype.card Λ - 1+1) // e default=0}:=by
 classical
 have hc:Fintype.card Λ - 1+1=Fintype.card Λ:=by
  have:=Fintype.card_pos (α:=Λ);omega
 let e0:Λ≃ Fin (Fintype.card Λ - 1+1):=(Fintype.equivFin Λ).trans (finCongr hc.symm)
 exact⟨e0.trans (Equiv.swap (e0 default) 0),by simp⟩
noncomputable def yc (extra:ℕ)(Λ:Type) [Fintype Λ] [Inhabited Λ]
  (δ':TM0.Machine (Alphabet extra) Λ)(acc:Λ→Bool):Machine where
 extra:=extra
 states:=Fintype.card Λ - 1
 δ:=λ q a↦(δ' ((zH Λ).1.symm q) a).map (λ p↦((zH Λ).1 p.1,p.2))
 accept:=λ q↦acc ((zH Λ).1.symm q)
def zf {Γ Λ:Type}[Inhabited Γ][Inhabited Λ](δ':TM0.Machine Γ Λ)(s:Option (TM0.Cfg Γ Λ×ℤ)):Option (TM0.Cfg Γ Λ×ℤ):=do
 let (c,ha) ←s;let (_,a) ←δ' c.q c.Tape.head;let c' ←TM0.step δ' c
 return (c',match a with
  | .move .left=>ha-1
  | .move .right=>ha+1
  | .write _=>ha)
noncomputable def zu (extra:ℕ)(Λ:Type)[Fintype Λ][Inhabited Λ](δ':TM0.Machine (Alphabet extra) Λ)(acc:Λ→Bool)(c:TM0.Cfg (Alphabet extra) Λ×ℤ):Configuration (yc extra Λ δ' acc):=
 (⟨(zH Λ).1 c.1.q,c.1.Tape⟩,c.2)
lemma Yv (extra:ℕ)(Λ:Type)[Fintype Λ][Inhabited Λ](δ':TM0.Machine (Alphabet extra) Λ)(acc:Λ→Bool)(s:Option (TM0.Cfg (Alphabet extra) Λ×ℤ)): next (yc extra Λ δ' acc) (s.map (zu extra Λ δ' acc))=(zf δ' s).map (zu extra Λ δ' acc):=by
 rcases s with _|⟨⟨q,T⟩,h⟩
 ·rfl
 ·rw[Wj];rcases hd:δ' q T.head with _|⟨q',a⟩
  ·have h1:(yc extra Λ δ' acc).δ ((zu extra Λ δ' acc (⟨q,T⟩,h)).1.q)
     (zu extra Λ δ' acc (⟨q,T⟩,h)).1.Tape.head=none:=by
    simp[yc,zu,hd]
   rw[yF _ _ h1]
   simp[zf,hd]
  ·have h1:(yc extra Λ δ' acc).δ ((zu extra Λ δ' acc (⟨q,T⟩,h)).1.q)
     (zu extra Λ δ' acc (⟨q,T⟩,h)).1.Tape.head=some ((zH Λ).1 q',a):=by
    simp[yc,zu,hd]
   rw[YU _ _ _ _ h1]
   cases a with
   | move d=>cases d<;>simp[zf,hd,TM0.step,headAfter,zu]<;>rfl
   | write s=>simp[zf,hd,TM0.step,headAfter,zu]<;>rfl
lemma jr (extra:ℕ)(Λ:Type)[Fintype Λ][Inhabited Λ](δ':TM0.Machine (Alphabet extra) Λ)(acc:Λ→Bool)(t:ℕ)(s:Option (TM0.Cfg (Alphabet extra) Λ×ℤ)): (next (yc extra Λ δ' acc))^[t] (s.map (zu extra Λ δ' acc)) = ((zf δ')^[t] s).map (zu extra Λ δ' acc):=by
 induction t generalizing s with
 | zero=>rfl
 | succ t ih=>
  rw[Qo,Qo,Yv,ih]
lemma jD (extra:ℕ)(Λ:Type)[Fintype Λ][Inhabited Λ](δ':TM0.Machine (Alphabet extra) Λ)(acc:Λ→Bool)(w:List Bool)(t:ℕ): run (yc extra Λ δ' acc) w t = ((zf δ')^[t] (some (TM0.init (w.map (symbol extra)),0))).map (zu extra Λ δ' acc):=by
 rw[←jr];unfold run;congr 2;simp only[Wj,zu,TM0.init];congr 2;exact(zH Λ).2.symm
lemma jJ (extra:ℕ)(Λ:Type)[Fintype Λ][Inhabited Λ](δ':TM0.Machine (Alphabet extra) Λ)(acc:Λ→Bool)(c:TM0.Cfg (Alphabet extra) Λ×ℤ): (yc extra Λ δ' acc).accept (zu extra Λ δ' acc c).1.q=acc c.1.q:=by
 simp[yc,zu]
lemma y8 (extra:ℕ)(Λ:Type)[Fintype Λ][Inhabited Λ](δ':TM0.Machine (Alphabet extra) Λ)(acc:Λ→Bool)(c:TM0.Cfg (Alphabet extra) Λ×ℤ): (yc extra Λ δ' acc).δ (zu extra Λ δ' acc c).1.q (zu extra Λ δ' acc c).1.Tape.head=none↔δ' c.1.q c.1.Tape.head=none:=by
 simp[yc,zu]
lemma yE (extra:ℕ)(Λ:Type)[Fintype Λ][Inhabited Λ](δ':TM0.Machine (Alphabet extra) Λ)(acc:Λ→Bool)(w:List Bool)(t:ℕ)(c:TM0.Cfg (Alphabet extra) Λ×ℤ)(h1:(zf δ')^[t] (some (TM0.init (w.map (symbol extra)),0))=some c)(h2:δ' c.1.q c.1.Tape.head=none): Halted (yc extra Λ δ' acc) w t (zu extra Λ δ' acc c):=by
 refine⟨?_,(y8 extra Λ δ' acc c).2 h2⟩;rw[jD,h1];rfl
lemma jI (extra:ℕ)(Λ:Type)[Fintype Λ][Inhabited Λ](δ':TM0.Machine (Alphabet extra) Λ)(acc:Λ→Bool)(c:TM0.Cfg (Alphabet extra) Λ×ℤ)(w:List Bool)(h:∀i:ℕ,c.1.Tape.right₀.nth i=(w[i]?.map (symbol extra)).getD none): Output (yc extra Λ δ' acc) (zu extra Λ δ' acc c) w:=by
 intro i;have:=h i;change (Option.bind (c.1.Tape.right₀.nth i) λ a↦some (some a))=_
 rw[this];cases w[i]?<;>rfl
def yQ {Γ Λ₁ Λ₂:Type} [Inhabited Γ] [Inhabited Λ₁] [Inhabited Λ₂]
  (δ₁:TM0.Machine Γ Λ₁) (δ₂:TM0.Machine Γ Λ₂):TM0.Machine Γ (Λ₂ ⊕ Λ₁)
 | .inr q,a=>match δ₁ q a with
  | some (q',s)=>some (.inr q',s)
  | none=>some (.inl default,.write a)
 | .inl q,a=>(δ₂ q a).map (λ p↦(.inl p.1,p.2))
def y9 {Γ Λ₁ Λ₂:Type}[Inhabited Γ](c:TM0.Cfg Γ Λ₁×ℤ):TM0.Cfg Γ (Λ₂ ⊕ Λ₁)×ℤ:=
 (⟨.inr c.1.q,c.1.Tape⟩,c.2)
def yd {Γ Λ₁ Λ₂:Type}[Inhabited Γ](c:TM0.Cfg Γ Λ₂×ℤ):TM0.Cfg Γ (Λ₂ ⊕ Λ₁)×ℤ:=
 (⟨.inl c.1.q,c.1.Tape⟩,c.2)
lemma j9 {Γ Λ₁ Λ₂:Type}[Inhabited Γ][Inhabited Λ₁][Inhabited Λ₂](δ₁:TM0.Machine Γ Λ₁)(δ₂:TM0.Machine Γ Λ₂)(c:TM0.Cfg Γ Λ₁×ℤ)(h:δ₁ c.1.q c.1.Tape.head≠none): zf (yQ δ₁ δ₂) (some (y9 c))=(zf δ₁ (some c)).map y9:=by
 obtain⟨⟨q,T⟩,hd⟩:=c;rcases hδ:δ₁ q T.head with _|⟨q',s⟩
 ·exact absurd hδ h
 ·cases s with
  | move d=>cases d<;>simp[zf,yQ,y9,hδ,TM0.step]
  | write a=>simp[zf,yQ,y9,hδ,TM0.step]
lemma yG {Γ Λ₁ Λ₂:Type}[Inhabited Γ][Inhabited Λ₁][Inhabited Λ₂](δ₁:TM0.Machine Γ Λ₁)(δ₂:TM0.Machine Γ Λ₂)(c:TM0.Cfg Γ Λ₁×ℤ)(h:δ₁ c.1.q c.1.Tape.head=none): zf (yQ δ₁ δ₂) (some (y9 c))=some (yd (⟨default,c.1.Tape⟩,c.2)):=by
 obtain⟨⟨q,T⟩,hd⟩:=c;simp at h;simp[zf,yQ,y9,yd,h,TM0.step,Tape.write_self]
lemma j8 {Γ Λ₁ Λ₂:Type}[Inhabited Γ][Inhabited Λ₁][Inhabited Λ₂](δ₁:TM0.Machine Γ Λ₁)(δ₂:TM0.Machine Γ Λ₂)(s:Option (TM0.Cfg Γ Λ₂×ℤ)): zf (yQ δ₁ δ₂) (s.map yd)=(zf δ₂ s).map yd:=by
 rcases s with _|⟨⟨q,T⟩,hd⟩
 ·rfl
 rcases hδ:δ₂ q T.head with _|⟨q',s⟩
 ·simp[zf,yQ,yd,hδ,TM0.step]
 ·cases s with
  | move d=>cases d<;>simp[zf,yQ,yd,hδ,TM0.step]
  | write a=>simp[zf,yQ,yd,hδ,TM0.step]
lemma yp {Γ Λ:Type}[Inhabited Γ][Inhabited Λ](δ:TM0.Machine Γ Λ)(t:ℕ):(zf δ)^[t] none=none:=by
 induction t with
 | zero=>rfl
 | succ t ih=>rw[Qo];exact ih
lemma jn {Γ Λ:Type}[Inhabited Γ][Inhabited Λ](δ:TM0.Machine Γ Λ)(c:TM0.Cfg Γ Λ×ℤ)(h:zf δ (some c)≠none):δ c.1.q c.1.Tape.head≠none:=by
 intro h';apply h;obtain⟨⟨q,T⟩,hd⟩:=c;simp only at h';simp[zf,h']
lemma jp {Γ Λ₁ Λ₂:Type}[Inhabited Γ][Inhabited Λ₁][Inhabited Λ₂](δ₁:TM0.Machine Γ Λ₁)(δ₂:TM0.Machine Γ Λ₂)(t:ℕ)(s:Option (TM0.Cfg Γ Λ₂×ℤ)): (zf (yQ δ₁ δ₂))^[t] (s.map yd)=((zf δ₂)^[t] s).map yd:=by
 induction t generalizing s with
 | zero=>rfl
 | succ t ih=>rw[Qo,Qo,j8,ih]
lemma jq {Γ Λ₁ Λ₂:Type}[Inhabited Γ][Inhabited Λ₁][Inhabited Λ₂](δ₁:TM0.Machine Γ Λ₁)(δ₂:TM0.Machine Γ Λ₂)(t:ℕ): ∀(c c':TM0.Cfg Γ Λ₁×ℤ),(zf δ₁)^[t] (some c)=some c' →(zf (yQ δ₁ δ₂))^[t] (some (y9 c))=some (y9 c'):=by
 induction t with
 | zero=>intro c c' h;cases h;rfl
 | succ t ih=>
  intro c c' h;rw[Qo]at h ⊢;rcases h1:zf δ₁ (some c) with _|c1
  ·rw[h1,yp]at h;cases h
  ·rw[h1]at h;have ha:δ₁ c.1.q c.1.Tape.head≠none:=jn δ₁ c (by rw[h1];simp)
   rw[j9 δ₁ δ₂ c ha,h1,Wj];exact ih c1 c' h
lemma yi {Γ Λ₁ Λ₂:Type}[Inhabited Γ][Inhabited Λ₁][Inhabited Λ₂](δ₁:TM0.Machine Γ Λ₁)(δ₂:TM0.Machine Γ Λ₂)(t₁ t₂:ℕ)(c c₁:TM0.Cfg Γ Λ₁×ℤ)(h1:(zf δ₁)^[t₁] (some c)=some c₁)(hh:δ₁ c₁.1.q c₁.1.Tape.head=none): (zf (yQ δ₁ δ₂))^[t₁+1+ t₂] (some (y9 c)) = ((zf δ₂)^[t₂] (some (⟨default,c₁.1.Tape⟩,c₁.2))).map yd:=by
 rw[QJ,Qi,QJ,Qi,
  jq δ₁ δ₂ t₁ c c₁ h1,Function.iterate_one,yG δ₁ δ₂ c₁ hh,
  ←jp]
 rfl
lemma ja {Γ Λ₁ Λ₂:Type}[Inhabited Γ][Inhabited Λ₁][Inhabited Λ₂](δ₁:TM0.Machine Γ Λ₁)(δ₂:TM0.Machine Γ Λ₂)(q:Λ₂)(a:Γ):yQ δ₁ δ₂ (.inl q) a=none↔δ₂ q a=none:=by
 simp[yQ]
lemma yh (f:List Bool→ List Bool)(extra:ℕ)(Λ:Type)[Fintype Λ][Inhabited Λ](δ':TM0.Machine (Alphabet extra) Λ)(C d:ℕ)(h:∀w:List Bool,∃t,t≤ polynomial C d w.length∧∃c:TM0.Cfg (Alphabet extra) Λ×ℤ,(zf δ')^[t] (some (TM0.init (w.map (symbol extra)),0))=some c∧δ' c.1.q c.1.Tape.head=none∧∀i:ℕ,c.1.Tape.right₀.nth i=((f w)[i]?.map (symbol extra)).getD none):TimeComputed f:=by
 refine⟨yc extra Λ δ' (λ _↦false),C,d,λ w↦?_⟩
 obtain⟨t,ht,c,h1,h2,h3⟩:=h w
 exact⟨t,ht,zu extra Λ δ' _ c,yE extra Λ δ' _ w t c h1 h2,
  jI extra Λ δ' _ c (f w) h3⟩
lemma yY (L:Set (List Bool))(extra:ℕ)(Λ:Type)[Fintype Λ][Inhabited Λ](δ':TM0.Machine (Alphabet extra) Λ)(acc:Λ→Bool)(C d:ℕ)(h:∀w:List Bool,∃t,∃c:TM0.Cfg (Alphabet extra) Λ×ℤ,(zf δ')^[t] (some (TM0.init (w.map (symbol extra)),0))=some c∧δ' c.1.q c.1.Tape.head=none∧(acc c.1.q=true↔w∈L)∧∀s≤ t,∀c':TM0.Cfg (Alphabet extra) Λ×ℤ,(zf δ')^[s] (some (TM0.init (w.map (symbol extra)),0))=some c' → c'.2.natAbs≤ polynomial C d w.length):InPSPACE L:=by
 refine⟨yc extra Λ δ' acc,C,d,λ w↦?_⟩
 obtain⟨t,c,h1,h2,h3,h4⟩:=h w;refine⟨t,zu extra Λ δ' acc c,yE extra Λ δ' acc w t c h1 h2,?_,?_⟩
 ·rw[jJ];exact h3
 ·intro s hs c'' ha;rw[jD]at ha;rcases e:(zf δ')^[s] (some (TM0.init (w.map (symbol extra)),0)) with _|c'
  ·rw[e]at ha;cases ha
  ·rw[e,Wj]at ha;cases ha;exact h4 s hs c' e
lemma Yw {Γ Λ:Type}[Inhabited Γ][Inhabited Λ](δ:TM0.Machine Γ Λ)(c c':TM0.Cfg Γ Λ×ℤ)(h:zf δ (some c)=some c'): (c'.2 - c.2).natAbs≤1:=by
 obtain⟨⟨q,T⟩,hd⟩:=c;rcases hδ:δ q T.head with _|⟨q',a⟩
 ·simp[zf,hδ]at h
 ·cases a with
  | move d=>cases d<;>simp[zf,hδ,TM0.step]at h<;>(subst h;simp)
  | write s=>simp[zf,hδ,TM0.step]at h;subst h;simp
lemma zO {Γ Λ:Type}[Inhabited Γ][Inhabited Λ](δ:TM0.Machine Γ Λ)(t:ℕ): ∀(c c':TM0.Cfg Γ Λ×ℤ),(zf δ)^[t] (some c)=some c'→(c'.2 - c.2).natAbs≤ t:=by
 induction t with
 | zero=>intro c c' h;cases h;simp
 | succ t ih=>
  intro c c' h;rw[Qb]at h;rcases e:(zf δ)^[t] (some c) with _|c1
  ·rw[e]at h;cases h
  ·rw[e]at h;have h1:=ih c c1 e;have h2:=Yw δ c1 c' h;omega
lemma js (extra:ℕ)(Λ:Type)[Inhabited Λ](w:List Bool)(i:ℕ): (TM0.init (w.map (symbol extra)):TM0.Cfg (Alphabet extra) Λ).Tape.nth i = (w[i]?.map (symbol extra)).getD none:=by
 rw[←Tape.right₀_nth];simp only[TM0.init,Tape.mk₁,Tape.mk₂];rw[Tape.mk'_right₀,Wg,Xs,WJ];rfl
/-! ## The Node Kayles score game and the formula gadget graph `HV`

`zN L good p b S`: from the set `S` with `b` to move, player `p` can force a final
size satisfying `good`. `zg` is the independent-set move rule. -/

inductive zN {α:Type} [DecidableEq α] (L:Finset α→α→Prop)(good:ℕ→Prop)(p:Bool):
  Bool→Finset α→Prop
 | done {b:Bool}{S:Finset α}:(∀v,¬L S v)→ good S.card→zN L good p b S
 | move {b:Bool}{S:Finset α}(v:α):b=p→ L S v→zN L good p (!b) (insert v S) →
   zN L good p b S
 | wait {b:Bool}{S:Finset α}:b≠p→(∃v,L S v) →
   (∀v,L S v→zN L good p (!b) (insert v S))→zN L good p b S
lemma zN.of_inv {α:Type}[DecidableEq α][Finite α]{L:Finset α→α→Prop}{good:ℕ→Prop}{p:Bool}(hL:∀S v,L S v→ v∉S)(Inv:Finset α→Prop)(hstep:∀S v,Inv S→ L S v→ Inv (insert v S))(hend:∀S,Inv S→(∀v,¬L S v)→ good S.card): ∀(S:Finset α)(b:Bool),Inv S→zN L good p b S:=by
 haveI:=Fintype.ofFinite α
 have key:∀(m:ℕ)(S:Finset α)(b:Bool),Sᶜ.card=m→ Inv S→zN L good p b S:=by
  intro m;induction m using Nat.strong_induction_on with
  | _ m ih=>
   intro S b hm hS;by_cases h:∃v,L S v
   ·have hlt:∀v,L S v→(insert v S)ᶜ.card< m:=by
     intro v hv;rw[←hm];apply Finset.card_lt_card;rw[Finset.ssubset_iff_of_subset]
     ·exact⟨v,by simpa using hL S v hv,by simp⟩
     ·intro x hx;simp only[Finset.mem_compl,QK,not_or]at hx ⊢;exact hx.2
    by_cases hb:b=p
    ·obtain⟨v,hv⟩:=h;exact .move v hb hv (ih _ (hlt v hv) _ _ rfl (hstep S v hS hv))
    ·exact .wait hb h (λ v hv↦ih _ (hlt v hv) _ _ rfl (hstep S v hS hv))
   ·push Not at h
    exact .done h (hend S hS h)
 intro S b h
 exact key _ S b rfl h
def zg {α:Type}(A:α→α→Prop)(S:Finset α)(v:α):Prop:=
 v∉S∧∀u∈S,¬A u v
inductive HV (N L:ℕ)(C:Type):Type
 | lit (j:Fin N)(b:Bool)
 | cl (c:C)
 | bon (s:Option (Fin N))(l:Fin L)
 | kap (j:Fin N)(s:Option (Fin N))(l:Fin L)
 | mu (i j:Fin N)(h:i<j)
 | nu (i j:Fin N)(h:i<j)
def HR {N L:ℕ}{C:Type}(inc:C→Fin N→Bool→Prop):HV N L C→ HV N L C→Prop
 | .lit j b,.lit j' b'=>j=j'∧b≠b'
 | .lit j b,.cl c=>inc c j b
 | .lit j _,.bon s _=>s=some j
 | .lit j _,.kap t s _=>t=j∨s=some j
 | .lit j _,.mu i _ _=>i=j
 | .lit j _,.nu i _ _=>i=j
 | .cl c,.cl c'=>c≠c'
 | .cl _,.bon s _=>∀j:Fin N,s=some j→ j.val+1≠N
 | .cl _,.kap _ _ _=>True
 | .cl _,.mu _ _ _=>True
 | .cl _,.nu _ _ _=>True
 | .bon s _,.bon s' _=>s≠s'
 | .bon s l,.kap _ s' l'=>s=s'∧l≠l'
 | .bon s _,.mu _ j _=>s≠some j
 | .bon s _,.nu _ _ _=>s≠none
 | .kap j s l,.kap j' s' l'=>¬(j=j'∧s=s'∧l=l')
 | .kap _ _ _,.mu _ _ _=>True
 | .kap t s _,.nu _ j _=>¬(t=j∧s=none)
 | .mu i j _,.mu i' j' _=>¬(i=i'∧j=j')
 | .mu _ _ _,.nu _ _ _=>True
 | .nu i j _,.nu i' j' _=>¬(i=i'∧j=j')
 | _,_=>False
def HA {N L:ℕ}{C:Type}(inc:C→Fin N→Bool→Prop)(u v:HV N L C):Prop:=
 HR inc u v∨HR inc v u
lemma y4 {N L:ℕ}{C:Type}(inc:C→Fin N→Bool→Prop){u v:HV N L C}(h:HA inc u v):HA inc v u:=h.symm
lemma z5 {N L:ℕ}{C:Type}(inc:C→Fin N→Bool→Prop)(u:HV N L C): ¬HA inc u u:=by
 cases u<;>simp[HA,HR]
lemma yv (N L:ℕ)(C:Type)[Finite C]:Finite (HV N L C):=by
 let f:HV N L C→(Fin N×Bool) ⊕ C ⊕ (Option (Fin N)× Fin L) ⊕
   (Fin N× Option (Fin N)× Fin L) ⊕ (Fin N× Fin N) ⊕ (Fin N× Fin N):=λ v↦
  match v with
  | .lit j b => .inl (j,b)
  | .cl c => .inr (.inl c)
  | .bon s l => .inr (.inr (.inl (s,l)))
  | .kap j s l => .inr (.inr (.inr (.inl (j,s,l))))
  | .mu i j _ => .inr (.inr (.inr (.inr (.inl (i,j)))))
  | .nu i j _ => .inr (.inr (.inr (.inr (.inr (i,j)))))
 apply QR f
 intro u v h;cases u<;>cases v<;>simp_all[f]
def zD {α:Type}(A:α→α→Prop)(S:Finset α):Prop:=∀u∈S,∀v∈S,¬A u v
lemma zD.insert {N L:ℕ}{C:Type}[DecidableEq (HV N L C)]{inc:C→Fin N→Bool→Prop}{S:Finset (HV N L C)}(h:zD (HA inc) S){v:HV N L C}(hv:zg (HA inc) S v): zD (HA inc) (insert v S):=by
 intro a ha b hb;rw[QK]at ha hb;rcases ha with rfl|ha<;>rcases hb with rfl|hb
 ·exact z5 inc _
 ·exact λ h'↦hv.2 b hb (y4 inc h')
 ·exact hv.2 a ha
 ·exact h a ha b hb
lemma Yf {N L:ℕ}{C:Type}[Finite C][DecidableEq (HV N L C)]{inc:C→Fin N→Bool→Prop}(S:Finset (HV N L C))(s:Option (Fin N))(b:Bool)(hI:zD (HA inc) S)(hs:∀l v,HA inc v (.bon s l)→∃u∈S,HA inc u v): zN (zg (HA inc)) (λ n↦L≤n) true b S:=by
 haveI:=yv N L C
 refine zN.of_inv (λ S v h↦h.1)
  (λ S↦zD (HA inc) S∧∀l v,HA inc v (.bon s l)→∃u∈S,HA inc u v) ?_ ?_ S b
  ⟨hI,hs⟩
 ·rintro S v ⟨h1,h2⟩ hv;refine⟨h1.insert hv,λ l w hw↦?_⟩
  obtain⟨u,hu,hh⟩:=h2 l w hw;exact⟨u,Qh hu,hh⟩
 ·rintro S ⟨h1,h2⟩ hb
  have hc:∀l,HV.bon s l∈S:=by
   intro l;by_contra hn;apply hb (.bon s l);refine⟨hn,λ u hu ha↦?_⟩
   obtain⟨w,hw,hd⟩:=h2 l u ha;exact h1 w hw u hu hd
  have:(Finset.univ.image (λ l:Fin L↦(HV.bon s l:HV N L C))).card=L:=by
   rw[Xj]
   ·simp
   ·intro a b h;simpa using h
  show L≤ S.card
  calc L=_:=this.symm
   _≤ S.card:=Xb (by intro x;simp only[Finset.mem_image];rintro⟨l,-,rfl⟩;exact hc l)
lemma jz {N L:ℕ}{C:Type}[Finite C][DecidableEq (HV N L C)]{inc:C→Fin N→Bool→Prop}(hNL:N+5<L)(S:Finset (HV N L C))(b:Bool)(s0:Option (Fin N))(l0:Fin L)(hI:zD (HA inc) S)(hs:∀s l,¬(s=s0∧l=l0)→∃u∈S,HA inc u (.bon s l)): zN (zg (HA inc)) (λ n↦n<L) false b S:=by
 haveI:=yv N L C
 refine zN.of_inv (λ S v h↦h.1)
  (λ S↦zD (HA inc) S∧
   ∀s l,¬(s=s0∧l=l0)→∃u∈S,HA inc u (.bon s l)) ?_ ?_ S b ⟨hI,hs⟩
 ·rintro S v ⟨h1,h2⟩ hv;refine⟨h1.insert hv,λ s l hw↦?_⟩
  obtain⟨u,hu,hh⟩:=h2 s l hw;exact⟨u,Qh hu,hh⟩
 ·rintro S ⟨h1,h2⟩ -
  let f:HV N L C→Option (Fin N) ⊕ Fin 4:=λ v↦
   match v with
   | .lit j _ => .inl (some j)
   | .bon _ _ => .inl none
   | .cl _ => .inr 0
   | .kap _ _ _ => .inr 1
   | .mu _ _ _ => .inr 2
   | .nu _ _ _ => .inr 3
  have hd:Set.InjOn f S:=by
   intro u hu v hv ha;have h3:=h1 u hu v hv
   have hb:∀s l,HV.bon s l∈S→ s=s0∧l=l0:=by
    intro s l hm;by_contra hc;obtain⟨w,hw,he⟩:=h2 s l hc;exact h1 w hw _ hm he
   cases u<;>cases v<;>simp[f]at ha<;>try (simp[HA,HR,ha]at h3 ⊢;try tauto)
   ·rename_i s l s' l';obtain⟨rfl,rfl⟩:=hb _ _ hu;obtain⟨rfl,rfl⟩:=hb _ _ hv;exact⟨rfl,rfl⟩
  have:=Finset.card_le_card_of_injOn f (s:=S) (t:=Finset.univ) (by intro x _;simp) hd
  simp at this;show S.card<L;omega
def yu {N L:ℕ}{C:Type}[DecidableEq (HV N L C)](i:ℕ)(a:ℕ→Bool):Finset (HV N L C):=
 (Finset.univ.filter (λ j:Fin N↦j.val< i)).image (λ j↦HV.lit j (a j))
lemma yn {N L:ℕ}{C:Type}[DecidableEq (HV N L C)](i:ℕ)(a:ℕ→Bool)(v:HV N L C):v∈yu i a↔∃j:Fin N,j.val< i∧v = .lit j (a j):=by
 simp[yu,WD]
-- `QT N Φ r a`: `Φ` with its last `r` of `N` variables quantified alternately (∃ innermost), the rest from `a`.

def QT (N:ℕ)(Φ:(ℕ→Bool)→Prop):ℕ→(ℕ→Bool)→Prop
 | 0,a=>Φ a
 | r+1,a=>if r%2=0 then ∃b,QT N Φ r (Function.update a (N-(r+1)) b)
   else ∀b,QT N Φ r (Function.update a (N-(r+1)) b)
lemma zac {N L:ℕ}{C:Type}[DecidableEq (HV N L C)](i:Fin N)(a:ℕ→Bool)(b:Bool): (yu (i.val+1) (Function.update a i.val b):Finset (HV N L C)) = insert (.lit i b) (yu i.val a):=by
 ext v;rw[QK,yn,yn];constructor
 ·rintro⟨j,hj,rfl⟩;by_cases h:j=i
  ·subst h;left;simp
  ·right;have:j.val≠i.val:=λ h'↦h (QH h')
   exact⟨j,by omega,by simp[this]⟩
 ·rintro(rfl|⟨j,hj,rfl⟩)
  ·exact⟨i,by omega,by simp⟩
  ·have:j.val≠i.val:=by omega
   exact⟨j,by omega,by simp[this]⟩
lemma ya {N L:ℕ}{C:Type}[DecidableEq (HV N L C)](inc:C→Fin N→Bool→Prop)(i:ℕ)(a:ℕ→Bool): zD (HA inc) (yu i a:Finset (HV N L C)):=by
 intro u hu v hv;rw[yn]at hu hv;obtain⟨j,hj,rfl⟩:=hu;obtain⟨j',ha,rfl⟩:=hv;simp only[HA,HR];rintro(⟨rfl,h⟩|⟨rfl,h⟩)<;>exact h rfl
lemma zN.two {α:Type}[DecidableEq α]{A:α→α→Prop}{good:ℕ→Prop}{p b:Bool}{S:Finset α}(hb:b≠p)(w:α)(hl:zg A S w)(h:zN (zg A) good p b (insert w S)): zN (zg A) good p (!b) S:=by
 refine .move w ?_ hl (by simpa using h)
 cases b<;>cases p<;>simp_all
lemma exP {N L:ℕ}{C:Type}[DecidableEq (HV N L C)](inc:C→Fin N→Bool→Prop)(i:ℕ)(a:ℕ→Bool)(x:HV N L C): (∃u∈yu i a,HA inc u x)↔∃j:Fin N,j.val< i∧HA inc (.lit j (a j)) x:=by
 simp only[yn];constructor
 ·rintro⟨u,⟨j,hj,rfl⟩,h⟩;exact⟨j,hj,h⟩
 ·rintro⟨j,hj,h⟩;exact⟨_,⟨j,hj,rfl⟩,h⟩
lemma jP {N L:ℕ}{C:Type}[DecidableEq (HV N L C)](inc:C→Fin N→Bool→Prop)(i:ℕ)(a:ℕ→Bool)(x:HV N L C): zg (HA inc) (yu i a) x↔∀j:Fin N,j.val< i→ x ≠ .lit j (a j)∧¬HA inc (.lit j (a j)) x:=by
 simp only[zg,yn];constructor
 ·rintro⟨h1,h2⟩ j hj;exact⟨λ h↦h1 ⟨j,hj,h⟩,h2 _ ⟨j,hj,rfl⟩⟩
 ·intro h;refine⟨?_,?_⟩
  ·rintro⟨j,hj,h'⟩;exact(h j hj).1 h'
  ·rintro u ⟨j,hj,rfl⟩;exact(h j hj).2
lemma zcf {N L:ℕ}{C:Type}[DecidableEq (HV N L C)]{inc:C→Fin N→Bool→Prop}{S:Finset (HV N L C)}{v w:HV N L C}: zg (HA inc) (insert v S) w↔w≠v∧¬HA inc v w∧zg (HA inc) S w:=by
 simp only[zg,QK,not_or];constructor
 ·rintro⟨⟨a1,a2⟩,a3⟩;exact⟨a1,a3 v (.inl rfl),a2,λ u hu↦a3 u (.inr hu)⟩
 ·rintro⟨a1,a2,a3,a4⟩;refine⟨⟨a1,a3⟩,?_⟩;rintro u (rfl|hu)
  ·exact a2
  ·exact a4 u hu
lemma zJ {N L:ℕ}{C:Type}[Finite C][DecidableEq (HV N L C)]{inc:C→Fin N→Bool→Prop}{i:ℕ}{a:ℕ→Bool}{v:HV N L C}{b:Bool}(hb:b≠true)(hv:zg (HA inc) (yu i a:Finset (HV N L C)) v)(w:HV N L C)(s:Option (Fin N))(h1:w≠v)(h2:¬HA inc v w)(h3:zg (HA inc) (yu i a:Finset (HV N L C)) w)(hs:∀l x,HA inc x (.bon s l)→ HA inc w x∨HA inc v x ∨∃j:Fin N,j.val< i∧HA inc (.lit j (a j)) x): zN (zg (HA inc)) (λ n↦L≤n) true (!b) (insert v (yu i a:Finset (HV N L C))):=by
 have hw:zg (HA inc) (insert v (yu i a)) w:=zcf.2 ⟨h1,h2,h3⟩;refine zN.two hb w hw (Yf _ s _ (((ya inc i a).insert hv).insert hw) ?_);intro l x hx;rw[Q1,Q1,exP];exact hs l x hx
lemma zI {N L:ℕ}{C:Type}[Finite C][DecidableEq (HV N L C)]{inc:C→Fin N→Bool→Prop}(hNL:N+5<L){i:ℕ}{a:ℕ→Bool}{v:HV N L C}{b:Bool}(hb:b≠false)(hv:zg (HA inc) (yu i a:Finset (HV N L C)) v)(w:HV N L C)(s0:Option (Fin N))(l0:Fin L)(h1:w≠v)(h2:¬HA inc v w)(h3:zg (HA inc) (yu i a:Finset (HV N L C)) w)(hs:∀s l,¬(s=s0∧l=l0)→ HA inc w (.bon s l)∨HA inc v (.bon s l) ∨∃j:Fin N,j.val< i∧HA inc (.lit j (a j)) (.bon s l)): zN (zg (HA inc)) (λ n↦n<L) false (!b) (insert v (yu i a:Finset (HV N L C))):=by
 have hw:zg (HA inc) (insert v (yu i a)) w:=zcf.2 ⟨h1,h2,h3⟩;refine zN.two hb w hw (jz hNL _ _ s0 l0 (((ya inc i a).insert hv).insert hw) ?_);intro s l hx;rw[Q1,Q1,exP];exact hs s l hx
lemma jN {N L:ℕ}{C:Type}[Finite C][DecidableEq (HV N L C)]{inc:C→Fin N→Bool→Prop}(hNL:N+5<L)(i:Fin N)(hi:i.val+1< N)(a:ℕ→Bool)(v:HV N L C)(hv:zg (HA inc) (yu i.val a:Finset (HV N L C)) v)(hne:∀b,v ≠ .lit i b){b:Bool}(hb:b≠true): zN (zg (HA inc)) (λ n↦L≤n) true (!b) (insert v (yu i.val a:Finset (HV N L C))):=by
 have ha:=(jP inc _ _ _).1 hv;let la:Fin N:=⟨N-1,by omega⟩
 have hk:la.val+1=N:=by simp only[la];omega
 have hl:i< la:=by rw[Fin.lt_def];omega
 have hd:0<L:=by omega
 have he:1<L:=by omega
 cases v with
 | lit j c=>
  have hj:i<j:=by
   rcases Q0 i j with h|h|h
   ·exact h
   ·subst h;exact absurd rfl (hne c)
   ·have:=ha j h;simp only[HA,HR]at this;grind
  refine zJ hb hv (.nu i j hj) none ?_ ?_ ?_ ?_
  ·simp
  ·simp only[HA,HR];grind
  ·rw[jP];intro t ht;simp only[HA,HR];grind
  ·intro l x hx;cases x<;>simp only[HA,HR]at hx ⊢<;>grind
 | cl c=>
  refine zJ hb hv (.bon (some la) ⟨0,hd⟩) (some la) ?_ ?_ ?_ ?_
  ·simp
  ·simp only[HA,HR];grind
  ·rw[jP];intro t ht;simp only[HA,HR];grind
  ·intro l x hx;cases x<;>simp only[HA,HR]at hx ⊢<;>grind
 | bon s l=>
  have hf:∃l':Fin L,l'≠l:=by
   by_cases h:l=⟨0,hd⟩
   ·exact⟨⟨1,he⟩,by rw[h];simp⟩
   ·exact⟨⟨0,hd⟩,λ h'↦h h'.symm⟩
  obtain⟨l',hg⟩:=hf
  simp only[HA,HR]at ha;refine zJ hb hv (.bon s l') s ?_ ?_ ?_ ?_
  ·simpa using hg
  ·simp only[HA,HR];grind
  ·rw[jP];intro t ht;simp only[HA,HR];grind
  ·intro l x hx;cases x<;>simp only[HA,HR]at hx ⊢<;>grind
 | kap t s l=>
  by_cases hs:s=none
  ·refine zJ hb hv (.bon (some la) ⟨0,hd⟩) (some la) ?_ ?_ ?_ ?_
   ·simp
   ·simp only[HA,HR];grind
   ·rw[jP];intro t ht;simp only[HA,HR];grind
   ·intro l x hx;cases x<;>simp only[HA,HR]at hx ⊢<;>grind
  ·refine zJ hb hv (.bon none ⟨0,hd⟩) none ?_ ?_ ?_ ?_
   ·simp
   ·simp only[HA,HR];grind
   ·rw[jP];intro t ht;simp only[HA,HR];grind
   ·intro l x hx;cases x<;>simp only[HA,HR]at hx ⊢<;>grind
 | mu t j h=>
  simp only[HA,HR]at ha
  have hh:i≤ t:=by
   by_contra hc;have:=ha t (by simpa using hc)
   grind
  refine zJ hb hv (.bon (some j) ⟨0,hd⟩) (some j) ?_ ?_ ?_ ?_
  ·simp
  ·simp only[HA,HR];grind
  ·rw[jP];intro t ht;simp only[HA,HR];grind
  ·intro l x hx;cases x<;>simp only[HA,HR]at hx ⊢<;>grind
 | nu t j h=>
  simp only[HA,HR]at ha
  have hh:i≤ t:=by
   by_contra hc;have:=ha t (by simpa using hc)
   grind
  refine zJ hb hv (.lit j true) none ?_ ?_ ?_ ?_
  ·simp
  ·simp only[HA,HR];grind
  ·rw[jP];intro t ht;simp only[HA,HR];grind
  ·intro l x hx;cases x<;>simp only[HA,HR]at hx ⊢<;>grind
lemma jO {N L:ℕ}{C:Type}[Finite C][DecidableEq (HV N L C)]{inc:C→Fin N→Bool→Prop}(hNL:N+5<L)(ht:∀c (j:Fin N),j.val+1=N→¬(inc c j true∧inc c j false))(i:Fin N)(a:ℕ→Bool)(v:HV N L C)(hv:zg (HA inc) (yu i.val a:Finset (HV N L C)) v)(hne:∀b,v ≠ .lit i b){b:Bool}(hb:b≠false): zN (zg (HA inc)) (λ n↦n<L) false (!b) (insert v (yu i.val a:Finset (HV N L C))):=by
 have ha:=(jP inc _ _ _).1 hv;have hh:=i.isLt;let la:Fin N:=⟨N-1,by omega⟩
 have hf:la.val+1=N:=by simp only[la];omega
 have hi:i≤ la:=by rw[Fin.le_def];omega
 have hd:0<L:=by omega
 cases v with
 | lit j c=>
  have hj:i<j:=by
   rcases Q0 i j with h|h|h
   ·exact h
   ·subst h;exact absurd rfl (hne c)
   ·have:=ha j h;simp only[HA,HR]at this;grind
  refine zI hNL hb hv (.mu i j hj) none ⟨0,hd⟩ ?_ ?_ ?_ ?_
  ·simp
  ·simp only[HA,HR];grind
  ·rw[jP];intro t ht;simp only[HA,HR];grind
  ·intro s l hx;simp only[HA,HR];grind
 | cl c=>
  have:∃e,¬inc c la e:=by
   have:=ht c la hf;by_cases h:inc c la true
   ·exact⟨false,λ h'↦this ⟨h,h'⟩⟩
   ·exact⟨true,h⟩
  obtain⟨e,he⟩:=this
  have hs:∀j:Fin N,j.val+1=N→ j=la:=λ j hj↦QH (by omega)
  refine zI hNL hb hv (.lit la e) none ⟨0,hd⟩ ?_ ?_ ?_ ?_
  ·simp
  ·simp only[HA,HR];grind
  ·rw[jP];intro t ht;simp only[HA,HR];grind
  ·intro s l hx;simp only[HA,HR];grind
 | bon s l=>
  simp only[HA,HR]at ha;refine zI hNL hb hv (.kap i s l) s l ?_ ?_ ?_ ?_
  ·simp
  ·simp only[HA,HR];grind
  ·rw[jP];intro t ht;simp only[HA,HR];grind
  ·intro s l hx;simp only[HA,HR];grind
 | kap t s l=>
  simp only[HA,HR]at ha;refine zI hNL hb hv (.bon s l) s l ?_ ?_ ?_ ?_
  ·simp
  ·simp only[HA,HR];grind
  ·rw[jP];intro t ht;simp only[HA,HR];grind
  ·intro s l hx;simp only[HA,HR];grind
 | mu t j h=>
  simp only[HA,HR]at ha
  have hg:i≤ t:=by
   by_contra hc;have:=ha t (by simpa using hc)
   grind
  refine zI hNL hb hv (.lit j true) none ⟨0,hd⟩ ?_ ?_ ?_ ?_
  ·simp
  ·simp only[HA,HR];grind
  ·rw[jP];intro t ht;simp only[HA,HR];grind
  ·intro s l hx;simp only[HA,HR];grind
 | nu t j h=>
  simp only[HA,HR]at ha
  have hg:i≤ t:=by
   by_contra hc;have:=ha t (by simpa using hc)
   grind
  refine zI hNL hb hv (.kap j none ⟨0,hd⟩) none ⟨0,hd⟩ ?_ ?_ ?_ ?_
  ·simp
  ·simp only[HA,HR];grind
  ·rw[jP];intro t ht;simp only[HA,HR];grind
  ·intro s l hx;simp only[HA,HR];grind
-- `zbL`: a true quantified CNF formula lets the maximizer force size at least `L` on `HV`; a false one lets the minimizer force less.

def zbB {N:ℕ}{C:Type}(inc:C→Fin N→Bool→Prop)(a:ℕ→Bool):Prop:=
 ∀c,∃j:Fin N,inc c j (a j)
lemma YX {N L:ℕ}{C:Type}[DecidableEq (HV N L C)](inc:C→Fin N→Bool→Prop)(i:Fin N)(a:ℕ→Bool)(b:Bool): zg (HA inc) (yu i.val a:Finset (HV N L C)) (.lit i b):=by
 rw[jP];intro t ht;simp only[HA,HR];grind
lemma zbL {N L:ℕ}{C:Type}[Finite C][DecidableEq (HV N L C)]{inc:C→Fin N→Bool→Prop}(hNL:N+5<L)(ht:∀c (j:Fin N),j.val+1=N→¬(inc c j true∧inc c j false)): ∀(r:ℕ)(a:ℕ→Bool),r≤ N →(QT N (zbB inc) r a→zN (zg (HA inc)) (λ n↦L≤n) true (decide (r%2=1)) (yu (N-r) a:Finset (HV N L C)))∧(¬QT N (zbB inc) r a→zN (zg (HA inc)) (λ n↦n<L) false (decide (r%2=1)) (yu (N-r) a:Finset (HV N L C))):=by
 intro r
 induction r with
 | zero=>
  intro a _;constructor
  ·intro h;refine Yf _ none _ (ya inc _ a) ?_;intro l x hx;rw[exP];cases x with
   | cl c=>obtain⟨j,hj⟩:=h c;exact⟨j,by omega,.inl hj⟩
   | lit j b=>simp[HA,HR]at hx
   | bon s l'=>
    simp only[HA,HR]at hx;cases s with
    | none=>simp at hx
    | some j=>exact⟨j,by omega,.inl rfl⟩
   | kap t s l'=>exact⟨t,by omega,.inl (.inl rfl)⟩
   | mu t j h'=>exact⟨t,by omega,.inl rfl⟩
   | nu t j h'=>exact⟨t,by omega,.inl rfl⟩
  ·intro h;simp only[QT,zbB,not_forall,Xo]at h;obtain⟨c,hc⟩:=h
   have ha:zg (HA inc) (yu (N-0) a:Finset (HV N L C)) (.cl c):=by
    rw[jP];intro t ht;simp only[HA,HR];have:=hc t;grind
   refine .move (.cl c) (by simp) ha
    (jz hNL _ _ none ⟨0,by omega⟩ ((ya inc _ a).insert ha) ?_)
   intro s l hx
   rw[Q1,exP];cases s with
   | none=>left;left;intro j hj;cases hj
   | some j=>right;exact⟨j,by omega,.inl rfl⟩
 | succ r ih=>
  intro a hr;let i:Fin N:=⟨N-(r+1),by omega⟩
  have hi:N - r=i.val+1:=by simp only[i];omega
  have hh:N - (r+1)=i.val:=rfl
  have hf:∀b:Bool,b=decide ((r+1)%2=1)→(!b)=decide (r%2=1):=by
   rintro b rfl;rcases WG r with h|h<;>simp[XP,h]
  have hg:∀b,(insert (.lit i b) (yu (N-(r+1)) a):Finset (HV N L C)) =
    yu (N-r) (Function.update a (N-(r+1)) b):=by
   intro b;rw[hi,hh,zac]
  have ha:=λ b↦YX (L:=L) inc i a b
  constructor
  ·intro h;by_cases hp:r%2=0
   ·rw[QT,Qp hp]at h;obtain⟨b,hb⟩:=h;refine .move (.lit i b) (by simp;omega) (ha b) ?_
    rw[hg,hf _ rfl];exact(ih _ (by omega)).1 hb
   ·rw[QT,Qn hp]at h;have he:decide ((r+1)%2=1)≠true:=by simp;omega
    refine .wait he ⟨_,ha true⟩ (λ v hv↦?_)
    by_cases hd:∃b,v = .lit i b
    ·obtain⟨b,rfl⟩:=hd;rw[hg,hf _ rfl];exact(ih _ (by omega)).1 (h b)
    ·push Not at hd
     exact jN hNL i (by rw[←hi];omega) a v hv hd he
  ·intro h;by_cases hp:r%2=0
   ·rw[QT,Qp hp]at h
    push Not at h
    have he:decide ((r+1)%2=1)≠false:=by simp;omega
    refine .wait he ⟨_,ha true⟩ (λ v hv↦?_)
    by_cases hd:∃b,v = .lit i b
    ·obtain⟨b,rfl⟩:=hd;rw[hg,hf _ rfl];exact(ih _ (by omega)).2 (h b)
    ·push Not at hd
     exact jO hNL ht i a v hv hd he
   ·rw[QT,Qn hp]at h
    push Not at h
    obtain⟨b,hb⟩:=h;refine .move (.lit i b) (by simp;omega) (ha b) ?_
    rw[hg,hf _ rfl];exact(ih _ (by omega)).2 hb
/-! ## The host graphs `BH` (`K_M` joined with the complement) and `KH` (one vertex `none` joined to everything, `M` leaves)

`CL` is the general position move rule on a graph of diameter two (`zp`). -/

def CL {W:Type}(G:W→ W→Prop)(S:Finset W)(v:W):Prop:=
 v∉S∧∀u∈S,∀w∈S,u≠w→ G v u→(G v w↔G u w)
def BH {V:Type}(M:ℕ)(A:V→V→Prop):Fin M ⊕ V→Fin M ⊕ V→Prop
 | .inl i,.inl j=>i≠j
 | .inl _,.inr _=>True
 | .inr _,.inl _=>True
 | .inr u,.inr v=>u≠v∧¬A u v
lemma zj {V:Type}{M:ℕ}{A:V→V→Prop}{U:Finset (Fin M)}{S:Finset V}(hS:zD A S)(i:Fin M):CL (BH M A) (Finset.disjSum U S) (.inl i)↔i∉U:=by
 constructor
 ·intro h hi;exact h.1 (by simpa using hi)
 ·intro hi;refine⟨by simpa using hi,?_⟩
  rintro(u|u) hu (w|w) hw ha -<;>simp only[XH,XG]at hu hw
  ·have h1:i≠w:=λ h↦hi (h▸hw)
   have h2:u≠w:=λ h↦ha (by rw[h])
   simp[BH,h1,h2]
  ·simp[BH]
  ·have h1:i≠w:=λ h↦hi (h▸hw)
   simp[BH,h1]
  ·have h2:u≠w:=λ h↦ha (by rw[h])
   simp[BH,h2,hS u hu w hw]
lemma zq {V:Type}{M:ℕ}{A:V→V→Prop}(hsym:∀u v,A u v→A v u){U:Finset (Fin M)}{S:Finset V}(hS:zD A S)(hU:U.Nonempty)(v:V): CL (BH M A) (Finset.disjSum U S) (.inr v)↔zg A S v:=by
 constructor
 ·intro h;have hv:v∉S:=λ hv↦h.1 (by simpa using hv)
  refine⟨hv,λ u hu ha↦?_⟩
  obtain⟨i,hi⟩:=hU;have h3:=(h.2 (.inl i) (by simpa using hi) (.inr u) (by simpa using hu) (by simp) trivial).2 trivial
  exact h3.2 (hsym _ _ ha)
 ·rintro⟨hv,hc⟩;refine⟨by simpa using hv,?_⟩
  have key:∀w∈S,BH M A (.inr v) (.inr w):=by
   intro w hw;exact⟨λ h↦hv (h▸hw),λ h↦hc w hw (hsym _ _ h)⟩
  rintro(u|u) hu (w|w) hw hb -<;>simp only[XH,XG]at hu hw
  ·have h2:u≠w:=λ h↦hb (by rw[h])
   simp[BH,h2]
  ·exact⟨λ _↦trivial,λ _↦key w hw⟩
  ·simp[BH]
  ·have h2:u≠w:=λ h↦hb (by rw[h])
   exact⟨λ _↦⟨h2,hS u hu w hw⟩,λ _↦key w hw⟩
lemma zi {V:Type}{M:ℕ}[DecidableEq V](U:Finset (Fin M))(S:Finset V)(i:Fin M):insert (Sum.inl i) (Finset.disjSum U S)=Finset.disjSum (insert i U) S:=by
 ext (x|x)<;>simp
lemma zA {V:Type}{M:ℕ}[DecidableEq V](U:Finset (Fin M))(S:Finset V)(v:V):insert (Sum.inr v) (Finset.disjSum U S)=Finset.disjSum U (insert v S):=by
 ext (x|x)<;>simp
lemma zD.ins {V:Type}[DecidableEq V]{A:V→V→Prop}(hsym:∀u v,A u v→A v u)(hirr:∀u,¬A u u){S:Finset V}(h:zD A S){v:V}(hv:zg A S v): zD A (Insert.insert v S):=by
 intro a ha b hb;rw[QK]at ha hb;rcases ha with rfl|ha<;>rcases hb with rfl|hb
 ·exact hirr _
 ·exact λ h'↦hv.2 b hb (hsym _ _ h')
 ·exact hv.2 a ha
 ·exact h a ha b hb
lemma jC {M m:ℕ}{U:Finset (Fin M)}(h:M - U.card=2*(m+1)): (∃i,i∉U)∧∀i,i∉U→ M - (insert i U).card=2*m+1∧∃j,j∉insert i U∧(M - (insert j (insert i U)).card=2*m):=by
 have ex:∀T:Finset (Fin M),T.card< M→∃i,i∉T:=by
  intro T hT;by_contra hc
  push Not at hc
  have:T=Finset.univ:=Finset.eq_univ_iff_forall.2 hc;rw[this]at hT;simp at hT
 refine⟨ex U (by omega),λ i hi↦?_⟩
 have h1:=Qf hi;refine⟨by omega,?_⟩
 obtain⟨j,hj⟩:=ex (insert i U) (by omega)
 have h2:=Qf hj;exact⟨j,hj,by omega⟩
lemma YR {V:Type}[DecidableEq V]{M:ℕ}{A:V→V→Prop}(hsym:∀u v,A u v→A v u)(hirr:∀u,¬A u u){good good':ℕ→Prop}(hg:∀n,good n→ good' (M+n)){p b:Bool}{S:Finset V}(h:zN (zg A) good p b S):zD A S→∀(m:ℕ)(U:Finset (Fin M)),U.Nonempty → M - U.card=2*m→zN (CL (BH M A)) good' p b (Finset.disjSum U S):=by
 induction h with
 | @done b S hS hh=>
  intro hI m;induction m with
  | zero=>
   intro U hU hm;have hi:U.card≤ M:=by simpa using Xa U
   have he:U=Finset.univ:=by
    rw[←Finset.card_eq_iff_eq_univ];simp;omega
   refine .done ?_ ?_
   ·rintro(i|v)
    ·rw[zj hI,he];simp
    ·rw[zq hsym hI hU];exact hS v
   ·rw[XT,he];simpa using hg _ hh
  | succ m ih=>
   intro U hU hm;obtain⟨⟨i0,hd⟩,ha⟩:=jC hm;by_cases hb:b=p
   ·refine .move (.inl i0) hb ((zj hI _).2 hd) ?_;rw[zi];obtain⟨-,j,hj,-⟩:=ha i0 hd;refine .wait (by subst hb;simp) ⟨.inl j,(zj hI _).2 hj⟩ ?_
    rintro(x|v) hx
    ·rw[zj hI]at hx;rw[zi,WV];have:=(ha i0 hd).1;have h2:=Qf hx;exact ih _ (Qx _ _) (by omega)
    ·rw[zq hsym hI (Qx _ _)]at hx;exact absurd hx (hS v)
   ·refine .wait hb ⟨.inl i0,(zj hI _).2 hd⟩ ?_;rintro(x|v) hx
    ·rw[zj hI]at hx;obtain⟨-,j,hj,hc⟩:=ha x hx;rw[zi];refine .move (.inl j) (by cases b<;>cases p<;>simp_all) ((zj hI _).2 hj) ?_
     rw[zi,WV];exact ih _ (Qx _ _) hc
    ·rw[zq hsym hI hU]at hx;exact absurd hx (hS v)
 | @move b S v hb hv _ ih=>
  intro hI m U hU hm;refine .move (.inr v) hb ((zq hsym hI hU v).2 hv) ?_;rw[zA];exact ih (hI.ins hsym hirr hv) m U hU hm
 | @wait b S hb hf _ ih=>
  intro hI m;induction m with
  | zero=>
   intro U hU hm;obtain⟨v,hv⟩:=hf;refine .wait hb ⟨.inr v,(zq hsym hI hU v).2 hv⟩ ?_;rintro(x|w) hx
   ·rw[zj hI]at hx;have h2:=Qf hx;have h3:=Xa (insert x U);simp at h3;omega
   ·rw[zq hsym hI hU]at hx;rw[zA];exact ih w hx (hI.ins hsym hirr hx) 0 U hU hm
  | succ m ihm=>
   intro U hU hm;obtain⟨v,hv⟩:=hf;refine .wait hb ⟨.inr v,(zq hsym hI hU v).2 hv⟩ ?_;obtain⟨-,ha⟩:=jC hm;rintro(x|w) hx
   ·rw[zj hI]at hx;obtain⟨-,j,hj,hc⟩:=ha x hx;rw[zi];refine .move (.inl j) (by cases b<;>cases p<;>simp_all) ((zj hI _).2 hj) ?_
    rw[zi,WV];exact ihm _ (Qx _ _) hc
   ·rw[zq hsym hI hU]at hx;rw[zA];exact ih w hx (hI.ins hsym hirr hx) (m+1) U hU hm
lemma zbx {V:Type}[DecidableEq V]{M L:ℕ}{A:V→V→Prop}(hsym:∀u v,A u v→A v u)(hirr:∀u,¬A u u)(hM:M%2=1)(h:zN (zg A) (λ n↦L≤n) true false ∅): zN (CL (BH M A)) (λ n↦M+ L≤n) true true ∅:=by
 let i0:Fin M:=⟨0,by omega⟩
 refine .move (.inl i0) rfl ⟨by simp,by simp⟩ ?_
 have e:insert (Sum.inl i0) (∅:Finset (Fin M ⊕ V))=Finset.disjSum {i0} ∅:=by
  ext (x|x)<;>simp
 rw[e]
 refine YR hsym hirr (λ n hn↦?_) h ?_ ((M-1)/2) _ (by simp) ?_
 ·exact Nat.add_le_add_left hn M
 ·intro u hu;simp at hu
 ·rw[XK];omega
lemma zaA {V:Type}[DecidableEq V][Fintype V]{M L:ℕ}{A:V→V→Prop}(hsym:∀u v,A u v→A v u)(hirr:∀u,¬A u u)(hM:M%2=1)(hiso:∀v,∃w,A v w)(hc:Fintype.card V< M+ L)(h:zN (zg A) (λ n↦n<L) false false ∅): zN (CL (BH M A)) (λ n↦n< M+ L) false true ∅:=by
 refine .wait (by simp) ⟨.inl ⟨0,by omega⟩,by simp,by simp⟩ ?_
 rintro(i|x) -
 ·have e:insert (Sum.inl i) (∅:Finset (Fin M ⊕ V))=Finset.disjSum {i} ∅:=by
   ext (x|x)<;>simp
  rw[e]
  refine YR hsym hirr (λ n hn↦?_) h ?_ ((M-1)/2) _ (by simp) ?_
  ·exact Nat.add_lt_add_left hn M
  ·intro u hu;simp at hu
  ·rw[XK];omega
 ·obtain⟨y,hy⟩:=hiso x;have ha:x≠y:=λ e↦hirr y (by rw[e]at hy;exact hy)
  refine .move (.inr y) rfl ⟨by simpa using ha.symm,?_⟩ ?_
  ·intro u hu w hw hb;simp only[QK,Finset.notMem_empty,Qd]at hu hw;exact absurd (hu.trans hw.symm) hb
  ·refine zN.of_inv (λ S v h↦h.1)
    (λ S↦Sum.inr x∈S∧Sum.inr y∈S∧∀i,Sum.inl i∉S) ?_ ?_ _ _ ?_
   ·rintro S v ⟨h1,h2,h3⟩ hv;refine⟨Qh h1,Qh h2,λ i hi↦?_⟩
    rw[QK]at hi;rcases hi with hi|hi
    ·subst hi;have:=(hv.2 _ h1 _ h2 (by simpa using ha) trivial).1 trivial
     exact this.2 hy
    ·exact h3 i hi
   ·rintro S ⟨-,-,h3⟩ -
    have:S ⊆ Finset.univ.image (Sum.inr:V→Fin M ⊕ V):=by
     rintro(i|v) hv
     ·exact absurd hv (h3 i)
     ·simp
    have h4:=(Xb this).trans Finset.card_image_le
    rw[Finset.card_univ]at h4;exact WF h4 hc
   ·simp
def KH {V:Type}(M:ℕ)(A:V→V→Prop):Option (Fin M ⊕ V)→Option (Fin M ⊕ V)→Prop
 | none,some _=>True
 | some _,none=>True
 | some (.inr u),some (.inr v)=>u≠v∧¬A u v
 | _,_=>False
lemma jR {V:Type}{M:ℕ}[DecidableEq V](S:Finset V)(v:V): insert (some (Sum.inr v)) (Finset.insertNone (Finset.disjSum (∅:Finset (Fin M)) S)) = Finset.insertNone (Finset.disjSum ∅ (insert v S)):=by
 ext (_|x|x)<;>simp
lemma yM {V:Type}{M:ℕ}{A:V→V→Prop}(hsym:∀u v,A u v→A v u){S:Finset V}(hS:zD A S)(hne:S.Nonempty)(x:Option (Fin M ⊕ V)): CL (KH M A) (Finset.insertNone (Finset.disjSum (∅:Finset (Fin M)) S)) x↔∃v,x=some (.inr v)∧zg A S v:=by
 obtain⟨y,hy⟩:=hne;constructor
 ·rintro⟨h1,h2⟩;rcases x with _|l|v
  ·simp at h1
  ·have:=(h2 none (by simp) (some (.inr y)) (by simpa using hy) (by simp) trivial).2 trivial
   exact this.elim
  ·refine⟨v,rfl,by simpa using h1,λ u hu ha↦?_⟩
   have:=(h2 none (by simp) (some (.inr u)) (by simpa using hu) (by simp) trivial).2 trivial
   exact this.2 (hsym _ _ ha)
 ·rintro⟨v,rfl,hv,hb⟩
  have key:∀w∈S,KH M A (some (.inr v)) (some (.inr w)):=by
   intro w hw;exact⟨λ h↦hv (h▸hw),λ h↦hb w hw (hsym _ _ h)⟩
  refine⟨by simpa using hv,?_⟩
  rintro(_|l|u) hu (_|l'|w) hw hne -<;>simp at hu hw hne
  ·exact⟨λ _↦trivial,λ _↦key w hw⟩
  ·exact⟨λ _↦trivial,λ _↦trivial⟩
  ·exact⟨λ _↦⟨hne,hS u hu w hw⟩,λ _↦key w hw⟩
lemma y3 {V:Type}[DecidableEq V]{M:ℕ}{A:V→V→Prop}(hsym:∀u v,A u v→A v u)(hirr:∀u,¬A u u){good good':ℕ→Prop}(hg:∀n,good n→ good' (n+1)){p b:Bool}{S:Finset V}(h:zN (zg A) good p b S):zD A S→ S.Nonempty →zN (CL (KH M A)) good' p b (Finset.insertNone (Finset.disjSum (∅:Finset (Fin M)) S)):=by
 induction h with
 | done hS ha=>
  intro hI hn;refine .done ?_ ?_
  ·intro x hx;obtain⟨v,-,hv⟩:=(yM hsym hI hn x).1 hx;exact hS v hv
  ·rw[Finset.card_insertNone,XT];simpa using hg _ ha
 | move v hb hv _ ih=>
  intro hI hn;refine .move (some (.inr v)) hb ((yM hsym hI hn _).2 ⟨v,rfl,hv⟩) ?_;rw[jR];exact ih (hI.ins hsym hirr hv) (Qx _ _)
 | wait hb hc _ ih=>
  intro hI hn;obtain⟨v,hv⟩:=hc;refine .wait hb ⟨_,(yM hsym hI hn _).2 ⟨v,rfl,hv⟩⟩ ?_;intro x hx;obtain⟨v,rfl,hv⟩:=(yM hsym hI hn x).1 hx;rw[jR];exact ih v hv (hI.ins hsym hirr hv) (Qx _ _)
lemma yb {W:Type}{G:W→ W→Prop}{S:Finset W}(hS:S.card≤1){v:W}(hv:v∉S):CL G S v:=by
 refine⟨hv,λ u hu w hw ha↦?_⟩
 exact absurd (Finset.card_le_one.1 hS u hu w hw) ha
lemma YS {V:Type}{M:ℕ}[DecidableEq V](v:V): insert (some (Sum.inr v)) (insert none (∅:Finset (Option (Fin M ⊕ V)))) = Finset.insertNone (Finset.disjSum ∅ (insert v ∅)):=by
 ext (_|x|x)<;>simp
lemma yW {V:Type}(A:V→V→Prop):zD A ∅:=by
 intro u hu;simp at hu
lemma zbw {V:Type}[DecidableEq V][Finite V][Nonempty V]{M L:ℕ}{A:V→V→Prop}(hsym:∀u v,A u v→A v u)(hirr:∀u,¬A u u)(hM:L+1≤ M)(h:zN (zg A) (λ n↦L≤n) true true ∅): zN (CL (KH M A)) (λ n↦L+1≤n) true false ∅:=by
 have big:∀(l:Fin M)(x:V)(b:Bool)(S:Finset (Option (Fin M ⊕ V))),
   some (.inl l)∈S→ some (.inr x)∈S→ none∉S →
   zN (CL (KH M A)) (λ n↦L+1≤n) true b S:=by
  intro l x b S h1 h2 h3
  refine zN.of_inv (λ S v h↦h.1)
   (λ S↦some (Sum.inl l)∈S∧some (Sum.inr x)∈S∧none∉S) ?_ ?_ _ _ ⟨h1,h2,h3⟩
  ·rintro S v ⟨h1,h2,h3⟩ hv;refine⟨Qh h1,Qh h2,λ hi↦?_⟩
   rw[QK]at hi;rcases hi with hi|hi
   ·subst hi;exact(hv.2 _ h1 _ h2 (by simp) trivial).1 trivial
   ·exact h3 hi
  ·rintro S ⟨h1,h2,h3⟩ hd
   have he:∀m:Fin M,some (Sum.inl m)∈S:=by
    intro m;by_contra hm;refine hd _ ⟨hm,?_⟩;rintro(_|u|u) hu w hw hg ha
    ·exact absurd hu h3
    ·exact ha.elim
    ·exact ha.elim
   have hf:Finset.univ.image (λ m:Fin M↦(some (Sum.inl m):Option (Fin M ⊕ V))) ⊆ S:=by
    intro y;simp only[Finset.mem_image];rintro⟨m,-,rfl⟩;exact he m
   have hc:=Xb hf
   rw[Xj _ (by intro a b h;simpa using h)]at hc
   simp at hc;exact hM.trans hc
 let x0:V:=Classical.arbitrary V
 let l0:Fin M:=⟨0,by omega⟩
 refine .wait (by simp) ⟨none,yb (by simp) (by simp)⟩ ?_
 rintro(_|l|x) -
 ·cases h with
  | done h1 _=>exact absurd ⟨by simp,by simp⟩ (h1 x0)
  | wait hb _ _=>exact absurd rfl hb
  | move v _ hv hw=>
   refine .move (some (.inr v)) rfl (yb (by simp) (by simp)) ?_
   rw[YS]
   exact y3 hsym hirr (λ n hn↦Nat.succ_le_succ hn) hw
    ((yW A).ins hsym hirr hv) (Qx _ _)
 ·refine .move (some (.inr x0)) rfl (yb (by simp) (by simp)) ?_
  exact big l x0 _ _ (by simp) (by simp) (by simp)
 ·refine .move (some (.inl l0)) rfl (yb (by simp) (by simp)) ?_
  exact big l0 x _ _ (by simp) (by simp) (by simp)
lemma zaz {V:Type}[DecidableEq V][Nonempty V]{M L:ℕ}{A:V→V→Prop}(hsym:∀u v,A u v→A v u)(hirr:∀u,¬A u u)(hL:2≤ L)(h:zN (zg A) (λ n↦n<L) false true ∅): zN (CL (KH M A)) (λ n↦n<L+1) false false ∅:=by
 let x0:V:=Classical.arbitrary V;refine .move none rfl (yb (by simp) (by simp)) ?_
 refine .wait (by simp) ⟨some (.inr x0),yb (by simp) (by simp)⟩ ?_
 rintro(_|l|x) hx
 ·exact absurd (by simp) hx.1
 ·refine .done ?_ ?_
  ·rintro(_|m|y) hv
   ·exact absurd (by simp) hv.1
   ·have hc:m≠l:=λ e↦hv.1 (by simp[e])
    exact((hv.2 none (by simp) (some (.inl l)) (by simp) (by simp) trivial).2 trivial).elim
   ·exact((hv.2 none (by simp) (some (.inl l)) (by simp) (by simp) trivial).2 trivial).elim
  ·refine WF (Finset.card_insert_le _ _) ?_;simp;omega
 ·cases h with
  | done h1 _=>exact absurd ⟨by simp,by simp⟩ (h1 x0)
  | move v hb _ _=>exact absurd hb (by simp)
  | wait _ _ ha=>
   have hv:zg A ∅ x:=⟨by simp,by simp⟩
   rw[YS]
   exact y3 (good:=λ n↦n<L) (good':=λ n↦n<L+1) hsym hirr
    (λ n hn↦Nat.succ_lt_succ hn) (ha x hv)
    ((yW A).ins hsym hirr hv) (Qx _ _)
lemma zN.map_equiv {W W':Type}[DecidableEq W][DecidableEq W'](e:W≃ W'){A:W→ W→Prop}{B:W'→ W'→Prop}(hAB:∀x y,B (e x) (e y)↔A x y){good:ℕ→Prop}{p b:Bool}{S:Finset W}(h:zN (CL A) good p b S): zN (CL B) good p b (S.map e.toEmbedding):=by
 have hl:∀(S:Finset W)(v:W),CL B (S.map e.toEmbedding) (e v)↔CL A S v:=by
  intro S v;have hm:∀u,e u∈S.map e.toEmbedding↔u∈S:=by intro u;simp
  constructor
  ·rintro⟨h1,h2⟩;refine⟨λ h↦h1 ((hm v).2 h),λ u hu w hw hc ha↦?_⟩
   have:=h2 (e u) ((hm u).2 hu) (e w) ((hm w).2 hw) (by simpa using hc) ((hAB _ _).2 ha)
   rwa [hAB,hAB]at this
  ·rintro⟨h1,h2⟩;refine⟨λ h↦h1 ((hm v).1 h),λ u hu w hw hc ha↦?_⟩
   obtain⟨u,rfl⟩:=e.surjective u;obtain⟨w,rfl⟩:=e.surjective w;rw[hAB,hAB];exact h2 u ((hm u).1 hu) w ((hm w).1 hw) (λ h↦hc (by rw[h])) ((hAB _ _).1 ha)
 have hd:∀(S:Finset W)(v:W),insert (e v) (S.map e.toEmbedding) =
   (insert v S).map e.toEmbedding:=by
  intro S v;simp[Finset.map_insert]
 induction h with
 | done hS he=>
  refine .done (λ v hv↦?_) (by simpa using he)
  obtain⟨w,rfl⟩:=e.surjective v;exact hS w ((hl _ _).1 hv)
 | move v hb hv _ ih=>
  refine .move (e v) hb ((hl _ _).2 hv) ?_;rw[hd];exact ih
 | wait hb hf _ ih=>
  obtain⟨v,hv⟩:=hf;refine .wait hb ⟨e v,(hl _ _).2 hv⟩ (λ w hw↦?_)
  obtain⟨w,rfl⟩:=e.surjective w;rw[hd];exact ih w ((hl _ _).1 hw)
/-! ## From the move rule `CL` to the definitions' `Legal` and `Force`; the two starter cases `jT` and `jU` -/

lemma zp {n:ℕ}(G:SimpleGraph (Fin n))(hG:DiameterTwo G)(S:Finset (Fin n))(hS:GeneralPosition G.Adj S)(v:Fin n):Legal G S v↔CL G.Adj S v:=by
 constructor
 ·rintro⟨h1,h2⟩;exact⟨h1,(zU G hG S hS v h1).1 h2⟩
 ·rintro⟨h1,h2⟩;exact⟨h1,(zU G hG S hS v h1).2 h2⟩
lemma jf {n:ℕ}(G:SimpleGraph (Fin n))(hG:DiameterTwo G)(k:ℕ){b:Bool}{S:Finset (Fin n)}(h:zN (CL G.Adj) (λ m↦k≤ m) true b S): GeneralPosition G.Adj S→∀f,n≤ S.card+ f→Force G k f b S:=by
 induction h with
 | done hS hc=>
  intro hP f hf;rw[←zn G k f _ _ hf];exact .inl ⟨λ ⟨v,hv⟩↦hS v ((zp G hG _ hP v).1 hv),hc⟩
 | move v hb hv _ ih=>
  intro hP f hf;rw[←zn G k f _ _ hf];have ha:=(zp G hG _ hP v).2 hv;subst hb;refine .inr ⟨⟨v,ha⟩,?_⟩;rw[Qp rfl];exact⟨v,ha,ih ha.2 f (by rw[Qf hv.1];omega)⟩
 | @wait b S hb hd _ ih=>
  intro hP f hf;rw[←zn G k f _ _ hf];have he:b=false:=by simpa using hb
  subst he;obtain⟨v,hv⟩:=hd;refine .inr ⟨⟨v,(zp G hG _ hP v).2 hv⟩,?_⟩;rw[Qn (by simp)]
  intro w hw;have hg:=(zp G hG _ hP w).1 hw;exact ih w hg hw.2 f (by rw[Qf hw.1];omega)
lemma yg {n:ℕ}(G:SimpleGraph (Fin n))(hG:DiameterTwo G)(k:ℕ){b:Bool}{S:Finset (Fin n)}(h:zN (CL G.Adj) (λ m↦m< k) false b S): GeneralPosition G.Adj S→∀f,n≤ S.card+ f→¬Force G k f b S:=by
 induction h with
 | done hS hc=>
  intro hP f hf;rw[←zn G k f _ _ hf];rintro(⟨-,h⟩|⟨⟨v,hv⟩,-⟩)
  ·exact absurd h (not_le.2 hc)
  ·exact hS v ((zp G hG _ hP v).1 hv)
 | move v hb hv _ ih=>
  intro hP f hf;rw[←zn G k f _ _ hf];have ha:=(zp G hG _ hP v).2 hv;subst hb;rintro(⟨h,-⟩|⟨-,h⟩)
  ·exact h ⟨v,ha⟩
  ·rw[Qn (by simp)]at h
   exact ih ha.2 f (by rw[Qf hv.1];omega) (h v ha)
 | @wait b S hb hd _ ih=>
  intro hP f hf;rw[←zn G k f _ _ hf];have he:b=true:=by simpa using hb
  subst he;obtain⟨v,hv⟩:=hd;rintro(⟨h,-⟩|⟨-,h⟩)
  ·exact h ⟨v,(zp G hG _ hP v).2 hv⟩
  ·rw[Qp rfl]at h;obtain⟨w,hw,hF⟩:=h;have hg:=(zp G hG _ hP w).1 hw;exact ih w hg hw.2 f (by rw[Qf hw.1];omega) hF
lemma zaE {N L:ℕ}{C:Type}(inc:C→Fin N→Bool→Prop)(hN:0< N)(hL:0<L)(v:HV N L C):∃w,HA inc v w:=by
 cases v with
 | lit j b=>exact⟨.lit j (!b),.inl ⟨rfl,by simp⟩⟩
 | cl c=>exact⟨.kap ⟨0,hN⟩ none ⟨0,hL⟩,.inl trivial⟩
 | bon s l=>
  cases s with
  | none=>exact⟨.bon (some ⟨0,hN⟩) l,.inl (by simp[HR])⟩
  | some j=>exact⟨.lit j true,.inr rfl⟩
 | kap t s l=>exact⟨.lit t true,.inr (.inl rfl)⟩
 | mu i j h=>exact⟨.lit i true,.inr rfl⟩
 | nu i j h=>exact⟨.lit i true,.inr rfl⟩
lemma yr {n:ℕ}(G:SimpleGraph (Fin n)):GeneralPosition G.Adj ∅:=by
 intro u hu;simp at hu
lemma jT {N L M:ℕ}{C:Type}[Finite C]{inc:C→Fin N→Bool→Prop}(hNL:N+5<L)(ht:∀c (j:Fin N),j.val+1=N→¬(inc c j true∧inc c j false))(hN:N%2=0)(hN0:0< N)(hM:M%2=1)(hc:Nat.card (HV N L C)< M+ L){n:ℕ}(G:SimpleGraph (Fin n))(e:(Fin M ⊕ HV N L C)≃ Fin n)(hG:∀x y,G.Adj (e x) (e y)↔BH M (HA inc) x y)(a:ℕ→Bool): DiameterTwo G∧(Force G (M+ L) n true ∅↔QT N (zbB inc) N a):=by
 classical
 haveI:=yv N L C;haveI:=Fintype.ofFinite (HV N L C);rw[WL]at hc;have ha:∀u v:HV N L C,HA inc u v→ HA inc v u:=λ u v h↦y4 inc h
 have hD:DiameterTwo G:=by
  constructor
  ·refine⟨e (.inr (.lit ⟨0,hN0⟩ true)),e (.inr (.lit ⟨0,hN0⟩ false)),by simp,?_⟩
   rw[hG];rintro⟨-,h⟩;exact h (.inl ⟨rfl,by simp⟩)
  ·intro u v;obtain⟨u,rfl⟩:=e.surjective u;obtain⟨v,rfl⟩:=e.surjective v;by_cases hb:u=v
   ·exact .inl (by rw[hb])
   ·rw[hG];right;rcases u with i|x<;>rcases v with j|y
    ·left;intro h;exact hb (by rw[h])
    ·left;trivial
    ·left;trivial
    ·right;exact⟨e (.inl ⟨0,by omega⟩),by rw[hG];trivial,by rw[hG];trivial⟩
 refine⟨hD,?_⟩
 have hg:=zbL (L:=L) hNL ht N a Q7;have h0:(yu (N-N) a:Finset (HV N L C))=∅:=by simp[yu]
 have hp:decide (N%2=1)=false:=by simp;omega
 rw[h0,hp]at hg;constructor
 ·intro hF;by_contra hq
  have:=zN.map_equiv e hG (zaA ha (z5 inc) hM
   (zaE inc hN0 (by omega)) hc (hg.2 hq))
  rw[WO]at this
  exact yg G hD _ this (yr G) n (by simp) hF
 ·intro hq;have:=zN.map_equiv e hG (zbx ha (z5 inc) hM (hg.1 hq));rw[WO]at this;exact jf G hD _ this (yr G) n (by simp)
lemma jU {N L M:ℕ}{C:Type}[Finite C]{inc:C→Fin N→Bool→Prop}(hNL:N+5<L)(ht:∀c (j:Fin N),j.val+1=N→¬(inc c j true∧inc c j false))(hN:N%2=1)(hM:L+1≤ M){n:ℕ}(G:SimpleGraph (Fin n))(e:Option (Fin M ⊕ HV N L C)≃ Fin n)(hG:∀x y,G.Adj (e x) (e y)↔KH M (HA inc) x y)(a:ℕ→Bool): DiameterTwo G∧(Force G (L+1) n false ∅↔QT N (zbB inc) N a):=by
 classical
 haveI:=yv N L C;haveI:Nonempty (HV N L C):=⟨.lit ⟨0,by omega⟩ true⟩
 have ha:∀u v:HV N L C,HA inc u v→ HA inc v u:=λ u v h↦y4 inc h
 have hD:DiameterTwo G:=by
  constructor
  ·refine⟨e (some (.inl ⟨0,by omega⟩)),e (some (.inl ⟨1,by omega⟩)),by simp,?_⟩
   rw[hG];exact λ h↦h
  ·intro u v;obtain⟨u,rfl⟩:=e.surjective u;obtain⟨v,rfl⟩:=e.surjective v;by_cases hb:u=v
   ·exact .inl (by rw[hb])
   ·right;rcases u with _|u<;>rcases v with _|v
    ·exact absurd rfl hb
    ·left;rw[hG];trivial
    ·left;rw[hG];trivial
    ·right;exact⟨e none,by rw[hG];trivial,by rw[hG];trivial⟩
 refine⟨hD,?_⟩
 have hg:=zbL (L:=L) hNL ht N a Q7;have h0:(yu (N-N) a:Finset (HV N L C))=∅:=by simp[yu]
 have hp:decide (N%2=1)=true:=by simpa using hN
 rw[h0,hp]at hg;constructor
 ·intro hF;by_contra hq;have:=zN.map_equiv e hG (zaz (M:=M) ha (z5 inc) (by omega) (hg.2 hq))
  rw[WO]at this;exact yg G hD _ this (yr G) n (by simp) hF
 ·intro hq;have:=zN.map_equiv e hG (zbw ha (z5 inc) hM (hg.1 hq));rw[WO]at this;exact jf G hD _ this (yr G) n (by simp)
/-! ## Rearranging blocks of quantifiers in `QT` -/

lemma zcd (N:ℕ)(Φ:(ℕ→Bool)→Prop)(r:ℕ)(x:ℕ→Bool):∀(q:ℕ)(a:ℕ→Bool),r+ q≤ N →(∀a',(∀j,(j< N-(r+q)∨N-r≤j)→ a' j=a j) →(∀j,N-(r+q)≤j→ j< N-r→(N-1-j)%2=0→ a' j=x j)→ QT N Φ r a') → QT N Φ (r+q) a:=by
 intro q
 induction q with
 | zero=>intro a _ h;exact h a (λ _ _↦rfl) (λ j h1 h2 _↦by omega)
 | succ q ih=>
  intro a hd h
  have step:∀b,((r+q)%2=0→ b=x (N-(r+q+1))) →
    QT N Φ (r+q) (Function.update a (N-(r+q+1)) b):=by
   intro b hb
   refine ih _ (by omega) (λ a' h1 h2↦h a' (λ j hj↦?_) (λ j he ha hc↦?_))
   ·rw[h1 j (by omega),XJ (by omega)]
   ·by_cases hj:j=N-(r+q+1)
    ·rw[h1 j (by omega),hj,XR]
     exact hb (by omega)
    ·exact h2 j (by omega) ha hc
  show QT N Φ ((r+q)+1) a
  rw[QT];split_ifs with hp
  ·exact⟨_,step _ (λ _↦rfl)⟩
  ·exact λ b↦step b (λ h↦absurd h hp)
lemma zbz (N:ℕ)(Φ:(ℕ→Bool)→Prop)(r:ℕ)(y:ℕ→Bool):∀(q:ℕ)(a:ℕ→Bool),r+ q≤ N→ QT N Φ (r+q) a →∃a',(∀j,(j< N-(r+q)∨N-r≤j)→ a' j=a j)∧(∀j,N-(r+q)≤j→ j< N-r→(N-1-j)%2=1→ a' j=y j)∧QT N Φ r a':=by
 intro q
 induction q with
 | zero=>intro a _ h;exact⟨a,λ _ _↦rfl,λ j h1 h2 _↦by omega,h⟩
 | succ q ih=>
  intro a hd h
  have step:∃b,((r+q)%2=1→ b=y (N-(r+q+1)))∧
    QT N Φ (r+q) (Function.update a (N-(r+q+1)) b):=by
   change QT N Φ ((r+q)+1) a at h
   rw[QT]at h;split_ifs at h with hp
   ·obtain⟨b,hb⟩:=h;exact⟨b,λ h↦by omega,hb⟩
   ·exact⟨_,λ _↦rfl,h _⟩
  obtain⟨b,hb,hq⟩:=step
  obtain⟨a',h1,h2,h3⟩:=ih _ (by omega) hq
  refine⟨a',λ j hj↦?_,λ j he ha hc↦?_,h3⟩
  ·rw[h1 j (by omega),XJ (by omega)]
  ·by_cases hj:j=N-(r+q+1)
   ·rw[h1 j (by omega),hj,XR]
    exact hb (by omega)
   ·exact h2 j (by omega) ha hc
lemma zaD {N:ℕ}{Φ:(ℕ→Bool)→Prop}{s s':ℕ}(h:s≤ s')(h':s'≤ N)(x a:ℕ→Bool)(H:∀a',(∀j,(j< s∨s'≤j)→ a' j=a j) →(∀j,s≤j→ j< s'→(N-1-j)%2=0→ a' j=x j)→ QT N Φ (N-s') a'): QT N Φ (N-s) a:=by
 have e:N - s=(N-s')+(s'-s):=by omega
 have e1:N - ((N-s')+(s'-s))=s:=by omega
 have e2:N - (N-s')=s':=by omega
 rw[e];apply zcd N Φ (N-s') x (s'-s) a (by omega)
 rw[e1,e2];exact H
lemma jw {N:ℕ}{Φ:(ℕ→Bool)→Prop}{s s':ℕ}(h:s≤ s')(h':s'≤ N)(y a:ℕ→Bool)(H:QT N Φ (N-s) a): ∃a',(∀j,(j< s∨s'≤j)→ a' j=a j)∧(∀j,s≤j→ j< s'→(N-1-j)%2=1→ a' j=y j)∧QT N Φ (N-s') a':=by
 have e:N - s=(N-s')+(s'-s):=by omega
 have e1:N - ((N-s')+(s'-s))=s:=by omega
 have e2:N - (N-s')=s':=by omega
 rw[e]at H;have:=zbz N Φ (N-s') y (s'-s) a (by omega) H
 rwa [e1,e2]at this
/-! ## Acceptance by a space-bounded machine as a quantified CNF formula

`SqR` is reachability by repeated squaring (`zby`); `yK` is the local update of one tape cell;
`Cls` and `zr` are the clauses (`zay`). -/

structure zC (Q:Type)(N m:ℕ) where
 s1:ℕ→ℕ
 s2:ℕ→ℕ
 s3:ℕ→ℕ
 vM:ℕ→ Q→ℕ
 vb:ℕ→ℕ
 vA:ℕ→ Q→ℕ
 vB:ℕ→ Q→ℕ
 h0:s1 0=0
 hm:s1 m=N
 h12:∀i,s1 i≤ s2 i
 h23:∀i,s2 i≤ s3 i
 h31:∀i,s3 i≤ s1 (i+1)
 bM:∀i q,s1 i≤ vM i q∧vM i q< s2 i
 bb:∀i,s2 i≤ vb i∧vb i< s3 i
 bA:∀i q,s3 i≤ vA i q∧vA i q< s1 (i+1)
 bB:∀i q,s3 i≤ vB i q∧vB i q< s1 (i+1)
 pM:∀i q,i< m→(N-1-vM i q)%2=0
 pb:∀i,i< m→(N-1-vb i)%2=1
 pA:∀i q,i< m→(N-1-vA i q)%2=0
 pB:∀i q,i< m→(N-1-vB i q)%2=0
 iM:∀i,Function.Injective (vM i)
 iA:∀i,Function.Injective (vA i)
 iB:∀i,Function.Injective (vB i)
 iAB:∀i q q',vA i q≠vB i q'
def SqR {X:Type}(R0:X→ X→Prop):ℕ→ X→ X→Prop
 | 0,x,y=>R0 x y
 | j+1,x,y=>∃z,SqR R0 j x z∧SqR R0 j z y
def zah {Q:Type}{N m:ℕ}(l:zC Q N m)(Init Acc:(Q→Bool)→Prop)(k:ℕ)(a:ℕ→Bool):Prop:=
 Init (λ q↦a (l.vA 0 q))∧Acc (λ q↦a (l.vB 0 q))∧
 ∀i,i+1< k→∀q,
  a (l.vA (i+1) q)=(if a (l.vb (i+1)) then a (l.vM (i+1) q) else a (l.vA i q))∧
  a (l.vB (i+1) q)=(if a (l.vb (i+1)) then a (l.vB i q) else a (l.vM (i+1) q))
lemma zC.mono {Q:Type}{N m:ℕ}(l:zC Q N m):Monotone l.s1:=
 monotone_nat_of_le_succ (λ i↦(l.h12 i).trans ((l.h23 i).trans (l.h31 i)))
lemma z8 {Q:Type}{N m:ℕ}(l:zC Q N m)(Init Acc:(Q→Bool)→Prop){k:ℕ}(hk:0< k){a a':ℕ→Bool}(h:∀j,j< l.s1 k→ a' j=a j): zah l Init Acc k a'↔zah l Init Acc k a:=by
 have hlt:∀i,i< k→ l.s1 (i+1)≤ l.s1 k:=λ i hi↦l.mono hi
 have eA:∀i,i< k→∀q,a' (l.vA i q)=a (l.vA i q):=λ i hi q↦
  h _ (QI (l.bA i q).2 (hlt i hi))
 have eB:∀i,i< k→∀q,a' (l.vB i q)=a (l.vB i q):=λ i hi q↦
  h _ (QI (l.bB i q).2 (hlt i hi))
 have eM:∀i,i< k→∀q,a' (l.vM i q)=a (l.vM i q):=λ i hi q↦
  h _ (by have:=(l.bM i q).2;have:=hlt i hi;have:=l.h23 i;have:=l.h31 i;omega)
 have eb:∀i,i< k→ a' (l.vb i)=a (l.vb i):=λ i hi↦
  h _ (by have:=(l.bb i).2;have:=hlt i hi;have:=l.h31 i;omega)
 unfold zah
 simp only[eA 0 hk,eB 0 hk];refine Qz λ _↦Qz λ _↦?_
 refine WK λ i↦WK λ hi↦WK λ q↦?_
 rw[eA (i+1) hi,eB (i+1) hi,eM (i+1) hi,eb (i+1) hi,eA i (by omega),eB i (by omega)]
lemma y6 {Q:Type}{N m:ℕ}(l:zC Q N m)(Init Acc:(Q→Bool)→Prop)(R0:(Q→Bool)→(Q→Bool)→Prop)(Φ:(ℕ→Bool)→Prop)(hΦ:∀a,Φ a↔zah l Init Acc m a∧ R0 (λ q↦a (l.vA (m-1) q)) (λ q↦a (l.vB (m-1) q))): ∀(d k:ℕ)(a:ℕ→Bool),k+1+ d=m →(QT N Φ (N - l.s1 (k+1)) a↔zah l Init Acc (k+1) a∧ SqR R0 d (λ q↦a (l.vA k q)) (λ q↦a (l.vB k q))):=by
 classical
 intro d;induction d with
 | zero=>
  intro k a hk;obtain rfl:m=k+1:=by omega
  have e:N - l.s1 (k+1)=0:=by
   have:=l.hm;omega
  rw[e]
  exact hΦ a
 | succ d ih=>
  intro k a hk;have hN:l.s1 (k+1+1)≤ N:=(l.mono (by omega)).trans_eq l.hm
  have hd:=l.h12 (k+1);have he:=l.h23 (k+1);have hf:=l.h31 (k+1);have hg:=λ q↦(l.bA k q).2
  have hh:=λ q↦(l.bB k q).2
  have hl:=l.bM (k+1);have hm:=l.bb (k+1);have hn:=l.bA (k+1);have ho:=l.bB (k+1);constructor
  ·intro H;obtain⟨a1,h1,-,H1⟩:=jw hd (by omega) (λ _↦false) a H
   have main:∀c:Bool,zah l Init Acc (k+1) a∧
     SqR R0 d (λ q↦if c then a1 (l.vM (k+1) q) else a (l.vA k q))
      (λ q↦if c then a (l.vB k q) else a1 (l.vM (k+1) q)):=by
    intro c
    obtain⟨a2,h2,hr,H2⟩:=jw he (by omega) (λ _↦c) a1 H1
    obtain⟨a3,h3,-,H3⟩:=jw hf hN (λ _↦false) a2 H2
    obtain⟨hP,hR⟩:=(ih (k+1) a3 (by omega)).1 H3
    have old:∀j,j< l.s1 (k+1)→ a3 j=a j:=λ j hj↦by
     rw[h3 j (by omega),h2 j (by omega),h1 j (by omega)]
    have hM:∀q,a3 (l.vM (k+1) q)=a1 (l.vM (k+1) q):=λ q↦by
     have:=hl q;rw[h3 _ (by omega),h2 _ (by omega)]
    have hb:a3 (l.vb (k+1))=c:=by
     rw[h3 _ (by omega),hr _ hm.1 hm.2 (l.pb _ (by omega))]
    have hs:zah l Init Acc (k+1) a3:=⟨hP.1,hP.2.1,λ i hi↦hP.2.2 i (by omega)⟩
    refine⟨(z8 l Init Acc (by omega) old).1 hs,?_⟩
    have hp:=hP.2.2 k (by omega)
    have e1:(λ q↦a3 (l.vA (k+1) q)) =
      (λ q↦if c then a1 (l.vM (k+1) q) else a (l.vA k q)):=by
     funext q;rw[(hp q).1,hb,hM,old _ (hg q)]
    have e2:(λ q↦a3 (l.vB (k+1) q)) =
      (λ q↦if c then a (l.vB k q) else a1 (l.vM (k+1) q)):=by
     funext q;rw[(hp q).2,hb,hM,old _ (hh q)]
    rw[e1,e2]at hR
    exact hR
   refine⟨(main true).1,(λ q↦a1 (l.vM (k+1) q)),?_,?_⟩
   ·simpa using (main false).2
   ·simpa using (main true).2
  ·rintro⟨hP,z,ht,hu⟩;refine zaD hd (by omega) (λ j↦decide (∃q,l.vM (k+1) q=j∧z q=true)) a ?_
   intro a1 h1 hv;refine zaD he (by omega) (λ _↦false) a1 ?_
   intro a2 h2 _;let c:=a2 (l.vb (k+1));let nA:Q→Bool:=λ q↦if c then z q else a (l.vA k q)
   let nB:Q→Bool:=λ q↦if c then a (l.vB k q) else z q
   refine zaD hf hN (λ j↦decide ((∃q,l.vA (k+1) q=j∧nA q=true) ∨
    (∃q,l.vB (k+1) q=j∧nB q=true))) a2 ?_
   intro a3 h3 hq
   have old:∀j,j< l.s1 (k+1)→ a3 j=a j:=λ j hj↦by
    rw[h3 j (by omega),h2 j (by omega),h1 j (by omega)]
   have hM:∀q,a3 (l.vM (k+1) q)=z q:=λ q↦by
    have:=hl q;rw[h3 _ (by omega),h2 _ (by omega),hv _ this.1 this.2 (l.pM _ _ (by omega))]
    by_cases ha:z q=true
    ·rw[ha];simp only[Qr];exact⟨q,rfl,ha⟩
    ·have:¬∃q',l.vM (k+1) q'=l.vM (k+1) q∧z q'=true:=by
      rintro⟨q',e,h⟩;exact ha (l.iM _ e▸h)
     simp only[this,WS];simpa using ha
   have hb:a3 (l.vb (k+1))=c:=h3 _ (by omega)
   have hA:∀q,a3 (l.vA (k+1) q)=nA q:=λ q↦by
    rw[hq _ (hn q).1 (hn q).2 (l.pA _ _ (by omega))]
    by_cases ha:nA q=true
    ·rw[ha];simp only[Qr];exact .inl ⟨q,rfl,ha⟩
    ·have:¬((∃q',l.vA (k+1) q'=l.vA (k+1) q∧nA q'=true) ∨
       ∃q',l.vB (k+1) q'=l.vA (k+1) q∧nB q'=true):=by
      rintro(⟨q',e,h⟩|⟨q',e,h⟩)
      ·exact ha (l.iA _ e▸h)
      ·exact l.iAB _ _ _ e.symm
     simp only[this,WS];simpa using ha
   have hB:∀q,a3 (l.vB (k+1) q)=nB q:=λ q↦by
    rw[hq _ (ho q).1 (ho q).2 (l.pB _ _ (by omega))]
    by_cases ha:nB q=true
    ·rw[ha];simp only[Qr];exact .inr ⟨q,rfl,ha⟩
    ·have:¬((∃q',l.vA (k+1) q'=l.vB (k+1) q∧nA q'=true) ∨
       ∃q',l.vB (k+1) q'=l.vB (k+1) q∧nB q'=true):=by
      rintro(⟨q',e,h⟩|⟨q',e,h⟩)
      ·exact l.iAB _ _ _ e
      ·exact ha (l.iB _ e▸h)
     simp only[this,WS];simpa using ha
   refine(ih (k+1) a3 (by omega)).2 ⟨⟨?_,?_,?_⟩,?_⟩
   ·exact((z8 l Init Acc (by omega) old).2 hP).1
   ·exact((z8 l Init Acc (by omega) old).2 hP).2.1
   ·intro i hi q;by_cases hw:i=k
    ·subst hw;rw[hA,hB,hb,hM,old _ (hg q),old _ (hh q)];exact⟨rfl,rfl⟩
    ·exact((z8 l Init Acc (by omega) old).2 hP).2.2 i (by omega) q
   ·have e1:(λ q↦a3 (l.vA (k+1) q))=nA:=funext hA
    have e2:(λ q↦a3 (l.vB (k+1) q))=nB:=funext hB
    rw[e1,e2];by_cases hc:c=true
    ·have f1:nA=z:=by funext q;simp[nA,hc]
     have f2:nB=λ q↦a (l.vB k q):=by funext q;simp[nB,hc]
     rw[f1,f2];exact hu
    ·have f1:nA=λ q↦a (l.vA k q):=by funext q;simp[nA,hc]
     have f2:nB=z:=by funext q;simp[nB,hc]
     rw[f1,f2];exact ht
lemma jm {Q:Type}{N m:ℕ}(l:zC Q N m)(hm:0< m)(Init Acc:(Q→Bool)→Prop)(R0:(Q→Bool)→(Q→Bool)→Prop)(Φ:(ℕ→Bool)→Prop)(hΦ:∀a,Φ a↔zah l Init Acc m a∧ R0 (λ q↦a (l.vA (m-1) q)) (λ q↦a (l.vB (m-1) q)))(a:ℕ→Bool): QT N Φ N a↔∃x y,Init x∧Acc y∧SqR R0 (m-1) x y:=by
 classical
 have key:=y6 l Init Acc R0 Φ hΦ (m-1) 0;have hN:l.s1 1≤ N:=(l.mono hm).trans_eq l.hm;constructor
 ·intro H;obtain⟨a',-,-,H'⟩:=jw (QE (l.s1 1)) hN (λ _↦false) a (by simpa using H)
  obtain⟨⟨h1,h2,-⟩,h3⟩:=(key a' (by omega)).1 H'
  exact⟨_,_,h1,h2,h3⟩
 ·rintro⟨x,y,hx,hy,hR⟩
  have:=zaD (Φ:=Φ) (QE (l.s1 1)) hN
   (λ j↦decide ((∃q,l.vA 0 q=j∧x q=true)∨(∃q,l.vB 0 q=j∧y q=true))) a ?_
  ·simpa using this
  intro a3 _ hb
  have hA:(λ q↦a3 (l.vA 0 q))=x:=by
   funext q;rw[hb _ (QE _) (l.bA 0 q).2 (l.pA _ _ hm)];by_cases ha:x q=true
   ·rw[ha];simp only[Qr];exact .inl ⟨q,rfl,ha⟩
   ·have:¬((∃q',l.vA 0 q'=l.vA 0 q∧x q'=true) ∨
      ∃q',l.vB 0 q'=l.vA 0 q∧y q'=true):=by
     rintro(⟨q',e,h⟩|⟨q',e,h⟩)
     ·exact ha (l.iA _ e▸h)
     ·exact l.iAB _ _ _ e.symm
    simp only[this,WS];simpa using ha
  have hB:(λ q↦a3 (l.vB 0 q))=y:=by
   funext q;rw[hb _ (QE _) (l.bB 0 q).2 (l.pB _ _ hm)];by_cases ha:y q=true
   ·rw[ha];simp only[Qr];exact .inr ⟨q,rfl,ha⟩
   ·have:¬((∃q',l.vA 0 q'=l.vB 0 q∧x q'=true) ∨
      ∃q',l.vB 0 q'=l.vB 0 q∧y q'=true):=by
     rintro(⟨q',e,h⟩|⟨q',e,h⟩)
     ·exact l.iAB _ _ _ e
     ·exact ha (l.iB _ e▸h)
    simp only[this,WS];simpa using ha
  refine(key a3 (by omega)).2 ⟨⟨?_,?_,λ i hi↦by omega⟩,?_⟩
  ·rw[hA];exact hx
  ·rw[hB];exact hy
  ·rw[hA,hB];exact hR
lemma zby {X Y:Type}(R0:X→ X→Prop)(enc:Y→ X)(f:Y→ Y)(h:∀c x,R0 (enc c) x↔x=enc (f c)): ∀(j:ℕ)(c:Y)(x:X),SqR R0 j (enc c) x↔x=enc (f^[2^j] c):=by
 intro j
 induction j with
 | zero=>intro c x;simpa [SqR]using h c x
 | succ j ih=>
  intro c x
  have e:f^[2^(j+1)] c=f^[2^j] (f^[2^j] c):=by
   rw[←Qi];congr 1;ring
  simp only[SqR]
  constructor
  ·rintro⟨z,h1,h2⟩;rw[ih]at h1;subst h1;rw[ih]at h2;rw[e];exact h2
  ·intro hx;exact⟨_,(ih c _).2 rfl,(ih _ _).2 (by rw[←e];exact hx)⟩
abbrev zb (M:Machine):Type:=Alphabet M.extra× Option (Fin (M.states+1))
def ze (M:Machine)(c:Configuration M)(z:ℤ):zb M:=
 (c.1.Tape.nth (z - c.2),if z=c.2 then some c.1.q else none)
def yK (M:Machine)(l m r:zb M):zb M:=
 (match m.2 with
  | some q=>(match M.δ q m.1 with
   | some (_,.write a)=>a
   | _=>m.1)
  | none=>m.1,
 match m.2 with
  | some q=>(match M.δ q m.1 with
   | none=>some q
   | some (q',.write _)=>some q'
   | some (_,.move _)=>none)
  | none=>(match l.2 with
   | some q=>(match M.δ q l.1 with
    | some (q',.move .right)=>some q'
    | _=>none)
   | none=>(match r.2 with
    | some q=>(match M.δ q r.1 with
     | some (q',.move .left)=>some q'
     | _=>none)
    | none=>none)))
def zX (M:Machine)(u:ℤ→zb M)(z:ℤ):zb M:=yK M (u (z-1)) (u z) (u (z+1))
lemma jh (M:Machine)(c:Configuration M)(h:M.δ c.1.q c.1.Tape.head=none): zX M (ze M c)=ze M c:=by
 funext z;have f1:¬c.2=c.2 - 1:=by omega
 have f2:¬c.2 - 1 - 1=c.2:=by omega
 have f3:¬c.2=c.2+1:=by omega
 have f4:¬c.2+1+1=c.2:=by omega
 have h0:M.δ c.1.q (c.1.Tape.nth 0)=none:=by rw[Qg];exact h
 by_cases h1:z=c.2
 ·subst h1;simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h0]
 ·by_cases h2:z - 1=c.2
  ·have e:z - 1 - c.2=0:=by omega
   simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h1,h2,h0]
  ·by_cases h3:z+1=c.2
   ·simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h1,h2,h3,h0]
   ·simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h1,h2,h3]
lemma zbh (M:Machine)(c:Configuration M)(q':Fin (M.states+1))
  (a:TM0.Stmt (Alphabet M.extra))(h:M.δ c.1.q c.1.Tape.head=some (q',a)):
  next M (some c)=some (⟨q',match a with
   | .move d=>c.1.Tape.move d
   | .write b=>c.1.Tape.write b⟩,headAfter a c.2):=by
 obtain⟨⟨q,T⟩,hd⟩:=c
 simp only at h;cases a<;>simp[next,TM0.step,h]
lemma YB (M:Machine)(c:Configuration M)(q':Fin (M.states+1))
  (a:TM0.Stmt (Alphabet M.extra))(h:M.δ c.1.q c.1.Tape.head=some (q',a)):
  zX M (ze M c)=ze M (⟨q',match a with
   | .move d=>c.1.Tape.move d
   | .write b=>c.1.Tape.write b⟩,headAfter a c.2):=by
 funext z
 have f1:¬c.2=c.2 - 1:=by omega
 have f2:¬c.2 - 1 - 1=c.2:=by omega
 have f3:¬c.2=c.2+1:=by omega
 have f4:¬c.2+1+1=c.2:=by omega
 have h0:M.δ c.1.q (c.1.Tape.nth 0)=some (q',a):=by rw[Qg];exact h
 rcases a with (_|_)|b
 ·have e:∀x:ℤ,x - (c.2 - 1) - 1=x - c.2:=λ x↦by ring
  by_cases h1:z=c.2
  ·subst h1;simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h0,headAfter]
  ·by_cases h2:z - 1=c.2
   ·have h4:¬z=c.2 - 1:=by omega
    simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h1,h2,h4,h0,headAfter,e]
   ·by_cases h3:z+1=c.2
    ·have h4:z=c.2 - 1:=by omega
     simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h4,h0,headAfter]
    ·have h4:¬z=c.2 - 1:=by omega
     simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h1,h2,h3,h4,headAfter,e]
 ·have e:∀x:ℤ,x - (c.2+1)+1=x - c.2:=λ x↦by ring
  by_cases h1:z=c.2
  ·subst h1;simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h0,headAfter]
  ·by_cases h2:z - 1=c.2
   ·have h4:z=c.2+1:=by omega
    simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h4,h0,headAfter]
   ·by_cases h3:z+1=c.2
    ·have h4:¬z=c.2+1:=by omega
     simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h1,h2,h3,h4,h0,headAfter,e]
    ·have h4:¬z=c.2+1:=by omega
     simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h1,h2,h3,h4,headAfter,e]
 ·by_cases h1:z=c.2
  ·subst h1;simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h0,headAfter]
  ·have h5:¬z - c.2=0:=by omega
   by_cases h2:z - 1=c.2
   ·simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h1,h2,h0,headAfter,h5,W2]
   ·by_cases h3:z+1=c.2
    ·simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h1,h2,h3,h0,headAfter,h5,W2]
    ·simp[-Tape.nth_zero,zX,ze,yK,f1,f2,f3,f4,h1,h2,h3,headAfter,h5,W2]
def zd (M:Machine)(w:List Bool):ℤ→zb M:=
 ze M (TM0.init (w.map (symbol M.extra)),0)
lemma jE (M:Machine)(w:List Bool):∀(s:ℕ)(c:Configuration M),run M w s=some c→(zX M)^[s] (zd M w)=ze M c:=by
 intro s
 induction s with
 | zero=>
  intro c h;have h':some ((TM0.init (w.map (symbol M.extra)),0):Configuration M)=some c:=h;rw[Option.some.injEq]at h';subst h';rfl
 | succ s ih=>
  intro c h
  have h':next M (run M w s)=some c:=by
   unfold run at h ⊢;rwa [Qb]at h
  rw[Qb]
  cases hr:run M w s with
  | none=>rw[hr]at h';simp[next]at h'
  | some c0=>
   rw[hr]at h';rw[ih c0 hr];cases hd:M.δ c0.1.q c0.1.Tape.head with
   | none=>
    exfalso;obtain⟨⟨q,T⟩,hh⟩:=c0;simp only at hd;simp[next,hd]at h'
   | some qa=>
    obtain⟨q',a⟩:=qa;rw[zbh M c0 q' a hd,Option.some.injEq]at h';rw[YB M c0 q' a hd,h']
lemma Yz (M:Machine)(u:ℤ→zb M)(z:ℤ)(h1:u z=(none,none))(h2:(zX M u z).2=none):zX M u z=(none,none):=by
 refine Prod.ext ?_ h2;simp[zX,yK,h1]
lemma j4 (M:Machine)(w:List Bool){t:ℕ}{c:Configuration M}(h:run M w t=some c):∀s,s≤ t→∃c',run M w s=some c':=by
 intro s hs;obtain⟨j,rfl⟩:=QG hs;clear hs;induction j generalizing c with
 | zero=>exact⟨c,h⟩
 | succ j ih=>
  have h':next M (run M w (s+j))=some c:=by
   unfold run at h ⊢;rw[show s+(j+1)=(s+j)+1 by omega,Qb]at h
   exact h
  cases hr:run M w (s+j) with
  | none=>rw[hr]at h';simp[next]at h'
  | some c0=>exact ih hr
lemma yP (M:Machine)(w:List Bool)(z:ℤ)(h:z<0∨(w.length:ℤ)≤ z)(h0:z≠0):zd M w z=(none,none):=by
 unfold zd ze;refine Prod.ext ?_ (by simp[h0])
 simp only[sub_zero];rcases z with n|n
 ·cases n with
  | zero=>exact absurd rfl h0
  | succ n=>
   have hn:w.length≤n+1:=by
    rcases h with h|h
    ·simp at h;omega
    ·simp at h;omega
   show(Tape.mk₁ (w.map (symbol M.extra))).right.nth n=none
   simp only[Tape.mk₁,Tape.mk₂,Tape.mk'];rw[←ListBlank.nth_succ,Wg,W7]
   ·rfl
   ·simpa using hn
 ·show(Tape.mk₁ (w.map (symbol M.extra))).left.nth n=none;simp only[Tape.mk₁,Tape.mk₂,Tape.mk'];rw[Wg,W7]
  ·rfl
  ·simp
lemma y2 (M:Machine){w:List Bool}{t:ℕ}{c:Configuration M}(h:Halted M w t c)(s:ℕ)(hs:t≤ s): (zX M)^[s] (zd M w)=ze M c:=by
 obtain⟨j,rfl⟩:=QG hs;rw[QJ,Qi,jE M w t c h.1];exact XE (jh M c h.2) j
lemma zV (M:Machine){w:List Bool}{t S:ℕ}{c:Configuration M}(h:Halted M w t c)(hb:∀s,s≤ t→∀c':Configuration M,run M w s=some c'→ c'.2.natAbs≤ S)(z:ℤ)(hz:z< -(S:ℤ)∨((S:ℤ)< z∧(w.length:ℤ)≤ z)): ∀s,(zX M)^[s] (zd M w) z=(none,none):=by
 have hc:∀s,((zX M)^[s] (zd M w) z).2=none:=by
  intro s
  have:∃c':Configuration M,c'.2.natAbs≤ S∧
    (zX M)^[s] (zd M w)=ze M c':=by
   rcases le_total s t with hs|hs
   ·obtain⟨c',ha⟩:=j4 M w h.1 s hs;exact⟨c',hb s hs c' ha,jE M w s c' ha⟩
   ·exact⟨c,hb t Q7 c h.1,y2 M h s hs⟩
  obtain⟨c',h1,h2⟩:=this
  rw[h2];have:z≠c'.2:=by omega
  simp[ze,this]
 intro s
 induction s with
 | zero=>exact yP M w z (by omega) (by omega)
 | succ s ih=>
  have h2:=hc (s+1);rw[Qb]at h2 ⊢;exact Yz M _ z ih h2
lemma zar {Z W:Type}[Fintype W](F:Z→ Z)(z0:Z)(t:ℕ)(hfix:F (F^[t] z0)=F^[t] z0)(φ:Z→ W)(hφ:∀s s',φ (F^[s] z0)=φ (F^[s'] z0)→F^[s] z0=F^[s'] z0)(N:ℕ)(hN:Fintype.card W≤ N):F^[N] z0=F^[t] z0:=by
 classical
 have ha:∃t,F (F^[t] z0)=F^[t] z0:=⟨t,hfix⟩;let t0:=Nat.find ha;have h0:F (F^[t0] z0)=F^[t0] z0:=Nat.find_spec ha;have hd:t0≤ t:=Nat.find_min' ha hfix
 have hb:∀n,t0≤n→F^[n] z0=F^[t0] z0:=by
  intro n hn;obtain⟨j,rfl⟩:=QG hn;rw[QJ,Qi];exact XE h0 j
 have hc:∀s s',s< s'→ s'≤ t0→F^[s] z0≠F^[s'] z0:=by
  intro s s' hs hg he
  have e1:F^[t0 - (s'-s)] z0=F^[t0] z0:=by
   have a1:t0 - (s'-s)=(t0-s')+ s:=by omega
   have a2:t0=(t0-s')+ s':=by omega
   rw[a1,Qi,he,←Qi,←a2]
  have:F (F^[t0 - (s'-s)] z0)=F^[t0 - (s'-s)] z0:=by rw[e1];exact h0
  exact Nat.find_min ha (show t0 - (s'-s)< Nat.find ha by omega) this
 have hf:Function.Injective (λ s:Fin (t0+1)↦φ (F^[s.val] z0)):=by
  intro s s' h;have h1:=hφ _ _ h;rcases Q0 s.val s'.val with h2|h2|h2
  ·exact absurd h1 (hc _ _ h2 (by omega))
  ·exact QH h2
  ·exact absurd h1.symm (hc _ _ h2 (by omega))
 have:=Fintype.card_le_of_injective _ hf
 rw[Xi]at this;rw[hb N (by omega),hb t hd]
lemma Yc (M:Machine){w:List Bool}{t S:ℕ}{c:Configuration M}(h:Halted M w t c)(hb:∀s,s≤ t→∀c':Configuration M,run M w s=some c'→ c'.2.natAbs≤ S)(T:ℕ)(hT:Fintype.card (zb M)*(2*S+ w.length+1)≤ T): (zX M)^[2^T] (zd M w)=ze M c:=by
 have h1:=y2 M h t Q7;rw[←h1]
 refine zar (W:=Fin (2*S+ w.length+1)→zb M) (zX M) (zd M w) t
  (by rw[h1];exact jh M c h.2) (λ u i↦u ((i.val:ℤ) - S)) ?_ _ ?_
 ·intro s s' he;funext z;by_cases hz:z< -(S:ℤ)∨((S:ℤ)< z∧(w.length:ℤ)≤ z)
  ·rw[zV M h hb z hz,zV M h hb z hz]
  ·have:=congrFun he ⟨(z+ S).toNat,by omega⟩
   have e:(((z+ S).toNat:ℕ):ℤ) - S=z:=by omega
   simpa only[e]using this
 ·rw[Fintype.card_fun,Xi]
  calc Fintype.card (zb M) ^ (2*S+ w.length+1)
    ≤(2 ^ Fintype.card (zb M)) ^ (2*S+ w.length+1):=
     Wz (Nat.lt_two_pow_self).le _
   _=2 ^ (Fintype.card (zb M)*(2*S+ w.length+1)):=(pow_mul _ _ _).symm
   _≤2 ^ T:=W3 (by norm_num) hT
def zh (W m δ:ℕ)(hW:0< W)(hm0:0< m):zC (Fin W) (8*(W*m)+δ) m where
 s1 i:=if i=0 then 0 else 8*(W*i)+δ
 s2 i:=8*(W*i)+2*W+δ
 s3 i:=8*(W*i)+4*W+δ
 vM i q:=8*(W*i)+2*q.val+1+δ
 vb i:=8*(W*i)+2*W+δ
 vA i q:=8*(W*i)+4*W+2*q.val+1+δ
 vB i q:=8*(W*i)+6*W+2*q.val+1+δ
 h0:=by simp
 hm:=by
  have h:m≠0:=by omega
  simp[h]
 h12 i:=by split_ifs<;>omega
 h23 i:=by omega
 h31 i:=by
  have:W*(i+1)=W*i+ W:=by ring
  simp only[Wh,W1,Qw,Q4];omega
 bM i q:=by have:=q.isLt;constructor<;>[split_ifs<;>omega;omega]
 bb i:=by constructor<;>omega
 bA i q:=by
  have:=q.isLt;have:W*(i+1)=W*i+ W:=by ring
  simp only[Wh,W1,Qw,Q4];constructor<;>omega
 bB i q:=by
  have:=q.isLt;have:W*(i+1)=W*i+ W:=by ring
  simp only[Wh,W1,Qw,Q4];constructor<;>omega
 pM i q hi:=by
  have:=q.isLt;have h1:W*(i+1)≤ W*m:=Qk W hi;have:W*(i+1)=W*i+ W:=by ring
  omega
 pb i hi:=by
  have h1:W*(i+1)≤ W*m:=Qk W hi;have:W*(i+1)=W*i+ W:=by ring
  omega
 pA i q hi:=by
  have:=q.isLt;have h1:W*(i+1)≤ W*m:=Qk W hi;have:W*(i+1)=W*i+ W:=by ring
  omega
 pB i q hi:=by
  have:=q.isLt;have h1:W*(i+1)≤ W*m:=Qk W hi;have:W*(i+1)=W*i+ W:=by ring
  omega
 iM i q q' h:=QH (by simp only at h;omega)
 iA i q q' h:=QH (by simp only at h;omega)
 iB i q q' h:=QH (by simp only at h;omega)
 iAB i q q':=by
  have:=q.isLt;show 8*(W*i)+4*W+2*q.val+1+δ≠8*(W*i)+6*W+2*q'.val+1+δ;omega
def zS (M:Machine):zb M:=(none,none)
def y0 (M:Machine){W m:ℕ}(e:Fin W≃ Fin m× zb M)(o:ℕ)(u:ℤ→zb M)(q:Fin W):Bool:=decide (u (((e q).1.val:ℤ) - o)=(e q).2)
def atL (M:Machine){W m:ℕ}(e:Fin W≃ Fin m× zb M)(x:Fin W→Bool)(p:Fin m)(s:zb M):Prop:=
 if h:0< p.val then x (e.symm (⟨p.val-1,by omega⟩,s))=true else s=zS M
def atR (M:Machine){W m:ℕ}(e:Fin W≃ Fin m× zb M)(x:Fin W→Bool)(p:Fin m)(s:zb M):Prop:=
 if h:p.val+1< m then x (e.symm (⟨p.val+1,h⟩,s))=true else s=zS M
def zab (M:Machine){W m:ℕ}(e:Fin W≃ Fin m× zb M)(x y:Fin W→Bool):Prop:=
 ∀(p:Fin m)(s1 s2 s3 τ:zb M),atL M e x p s1→ x (e.symm (p,s2))=true →
  atR M e x p s3→ y (e.symm (p,τ))=decide (yK M s1 s2 s3=τ)
lemma zaa (M:Machine){W m:ℕ}(e:Fin W≃ Fin m× zb M)(o:ℕ)(u:ℤ→zb M)(hu1:∀z:ℤ,z< -(o:ℤ)→ u z=zS M)(hu2:∀z:ℤ,(m:ℤ) - o≤ z→ u z=zS M)(x:Fin W→Bool): zab M e (y0 M e o u) x↔x=y0 M e o (zX M u):=by
 have hL:∀p s,atL M e (y0 M e o u) p s↔u ((p.val:ℤ) - o - 1)=s:=by
  intro p s;unfold atL;split_ifs with h
  ·have:(((p.val - 1:ℕ):ℤ) - o)=(p.val:ℤ) - o - 1:=by omega
   simp[y0,this]
  ·rw[hu1 _ (by omega)];exact WD
 have hR:∀p s,atR M e (y0 M e o u) p s↔u ((p.val:ℤ) - o+1)=s:=by
  intro p s;unfold atR;split_ifs with h
  ·have:(((p.val+1:ℕ):ℤ) - o)=(p.val:ℤ) - o+1:=by omega
   simp only[y0,Qm,this,Qr]
  ·rw[hu2 _ (by have:=p.isLt;omega)];exact WD
 constructor
 ·intro H;funext q;obtain⟨⟨p,τ⟩,rfl⟩:=e.symm.surjective q;rw[H p _ _ _ τ ((hL p _).2 rfl) (by simp[y0];rfl) ((hR p _).2 rfl)]
  simp[y0,zX]
 ·rintro rfl p s1 s2 s3 τ h1 h2 h3;rw[hL]at h1;rw[hR]at h3;simp only[y0,Qm,Qr]at h2;subst h1;subst h2;subst h3;simp[y0,zX]
def zbE (M:Machine)(s:zb M):Prop:=∃q,s.2=some q∧M.accept q≠true
lemma Yr (M:Machine){w:List Bool}{t S:ℕ}{c:Configuration M}(h:Halted M w t c)(hb:∀s,s≤ t→∀c':Configuration M,run M w s=some c'→ c'.2.natAbs≤ S){W m o N:ℕ}(e:Fin W≃ Fin m× zb M)(ho:S≤ o)(hm:o+ S+ w.length< m)(hT:Fintype.card (zb M)*(2*S+ w.length+1)≤ m - 1)(l:zC (Fin W) N m)(Φ:(ℕ→Bool)→Prop)(hΦ:∀a,Φ a↔zah l (λ x↦x=y0 M e o (zd M w)) (λ y↦∀q,zbE M (e q).2→ y q=false) m a∧ zab M e (λ q↦a (l.vA (m-1) q)) (λ q↦a (l.vB (m-1) q)))(a:ℕ→Bool): QT N Φ N a↔M.accept c.1.q=true:=by
 rw[jm l (by omega) _ _ _ Φ hΦ a]
 have ha:=zby (Y:={u:ℤ→zb M // ∃s,u=(zX M)^[s] (zd M w)})
  (zab M e) (λ u↦y0 M e o u.1)
  (λ u↦⟨zX M u.1,by
   obtain⟨s,hs⟩:=u.2;exact⟨s+1,by rw[Qb,←hs]⟩⟩)
  (by
   rintro⟨u,s,rfl⟩ x
   exact zaa M e o _ (λ z hz↦zV M h hb z (.inl (by omega)) s)
    (λ z hz↦zV M h hb z (.inr (by omega)) s) x) (m-1) ⟨zd M w,0,rfl⟩
 have hf:∀(j:ℕ)(u:{u:ℤ→zb M // ∃s,u=(zX M)^[s] (zd M w)}),
   ((fun u:{u:ℤ→zb M // ∃s,u=(zX M)^[s] (zd M w)}=>
    (⟨zX M u.1,by
     obtain⟨s,hs⟩:=u.2;exact⟨s+1,by rw[Qb,←hs]⟩⟩:
     {u:ℤ→zb M // ∃s,u=(zX M)^[s] (zd M w)}))^[j] u).1 =
    (zX M)^[j] u.1:=by
  intro j
  induction j with
  | zero=>intro u;rfl
  | succ j ih=>intro u;rw[Qo,Qo,ih]
 simp only[hf]at ha
 rw[Yc M h hb (m-1) hT]at ha;have hh:c.2.natAbs≤ S:=hb t Q7 c h.1;constructor
 ·rintro⟨x,y,rfl,hy,hR⟩;have hg:=(ha y).1 hR;subst hg;by_contra hc;let p:Fin m:=⟨(c.2+ o).toNat,by omega⟩
  have hp:((p.val:ℕ):ℤ) - o=c.2:=by simp only[p];omega
  have:=hy (e.symm (p,ze M c c.2)) ⟨c.1.q,by simp[ze],hc⟩
  simp only[y0,Qm,hp]at this;simp at this
 ·intro hc;refine⟨_,_,rfl,?_,(ha _).2 rfl⟩;rintro q ⟨s,hs,hd⟩;simp only[y0,decide_eq_false_iff_not];intro he;rw[←he]at hs;simp only[ze]at hs;split_ifs at hs with hz
  ·rw[Option.some.injEq]at hs;rw[←hs]at hd;exact hd hc
inductive Cls (M:Machine)(W m:ℕ):Type
 | cpA (i:Fin m)(q:Fin W)(c s:Bool)
 | cpB (i:Fin m)(q:Fin W)(c s:Bool)
 | ini (q:Fin W)
 | acc (q:Fin W)
 | stp (p:Fin m)(s1 s2 s3 τ:zb M)
open Classical in
noncomputable def zr (M:Machine) {W m N:ℕ}(e:Fin W≃ Fin m× zb M)
  (l:zC (Fin W) N m)(z0:Fin W→Bool):Cls M W m→ List (ℕ×Bool)
 | .cpA i q c s=>if i.val+1< m then
   [(l.vb (i.val+1),!c),(if c then l.vM (i.val+1) q else l.vA i.val q,!s),(l.vA (i.val+1) q,s)]
   else [(l.vb 0,true),(l.vb 0,false)]
 | .cpB i q c s=>if i.val+1< m then
   [(l.vb (i.val+1),!c),(if c then l.vB i.val q else l.vM (i.val+1) q,!s),(l.vB (i.val+1) q,s)]
   else [(l.vb 0,true),(l.vb 0,false)]
 | .ini q=>[(l.vA 0 q,z0 q)]
 | .acc q=>if zbE M (e q).2 then [(l.vB 0 q,false)] else [(l.vb 0,true),(l.vb 0,false)]
 | .stp p s1 s2 s3 τ=>
   (if h:0< p.val then [(l.vA (m-1) (e.symm (⟨p.val-1,by omega⟩,s1)),false)]
    else if s1=zS M then [] else [(l.vb 0,true),(l.vb 0,false)]) ++
   (if h:p.val+1< m then [(l.vA (m-1) (e.symm (⟨p.val+1,h⟩,s3)),false)]
    else if s3=zS M then [] else [(l.vb 0,true),(l.vb 0,false)]) ++
   [(l.vA (m-1) (e.symm (p,s2)),false),
   (l.vB (m-1) (e.symm (p,τ)),decide (yK M s1 s2 s3=τ))]
lemma z6 (a:ℕ→Bool)(v1 i1 i2 v3:ℕ)(c s:Bool): (∃x∈[(v1,!c),(if c=true then i1 else i2,!s),(v3,s)],a x.1=x.2)↔(a v1=(!c)∨(if c=true then a i1 else a i2)=(!s)∨a v3=s):=by
 cases c<;>simp
lemma jl : ∀(b x y z:Bool),(∀c s:Bool,b=(!c)∨(if c=true then x else y)=(!s)∨z=s)↔ z=(if b=true then x else y):=by decide
lemma zbR (M:Machine){W m N:ℕ}(e:Fin W≃ Fin m× zb M)(l:zC (Fin W) N m)(z0:Fin W→Bool)(a:ℕ→Bool)(p:Fin m)(s1 s2 s3 τ:zb M)(h:∃x∈zr M e l z0 (.stp p s1 s2 s3 τ),a x.1=x.2)(h1:atL M e (λ q↦a (l.vA (m-1) q)) p s1)(h2:a (l.vA (m-1) (e.symm (p,s2)))=true)(h3:atR M e (λ q↦a (l.vA (m-1) q)) p s3): a (l.vB (m-1) (e.symm (p,τ)))=decide (yK M s1 s2 s3=τ):=by
 obtain⟨x,hx,ha⟩:=h;simp only[zr,QP]at hx;rcases hx with (hx|hx)|hx
 ·clear h3 h2;unfold atL at h1;split_ifs at h1 hx<;>simp_all
 ·clear h1 h2;unfold atR at h3;split_ifs at h3 hx<;>simp_all
 ·simp only[Qe,Qc,Qd]at hx;rcases hx with rfl|rfl
  ·exact absurd (h2.symm.trans ha) (by simp)
  ·exact ha
lemma zbS (M:Machine){W m N:ℕ}(e:Fin W≃ Fin m× zb M)(l:zC (Fin W) N m)(z0:Fin W→Bool)(a:ℕ→Bool)(h4:zab M e (λ q↦a (l.vA (m-1) q)) (λ q↦a (l.vB (m-1) q)))(p:Fin m)(s1 s2 s3 τ:zb M): ∃x∈zr M e l z0 (.stp p s1 s2 s3 τ),a x.1=x.2:=by
 have taut:∃x∈[(l.vb 0,true),(l.vb 0,false)],a x.1=x.2:=by
  cases h:a (l.vb 0)<;>simp[h]
 by_contra hc
 push Not at hc
 have hs:=h4 p s1 s2 s3 τ
 have g1:atL M e (λ q↦a (l.vA (m-1) q)) p s1:=by
  unfold atL;split_ifs with h
  ·have:=hc (l.vA (m-1) (e.symm (⟨p.val-1,by omega⟩,s1)),false) (by simp[zr,h])
   simpa using this
  ·by_contra hb;obtain⟨x,hx,ha⟩:=taut;exact hc x (by simp only[zr,h,hb,WR,Qn,We];simp at hx ⊢;tauto) ha
 have g3:atR M e (λ q↦a (l.vA (m-1) q)) p s3:=by
  unfold atR;split_ifs with h
  ·have:=hc (l.vA (m-1) (e.symm (⟨p.val+1,h⟩,s3)),false) (by simp[zr,h])
   simpa using this
  ·by_contra hb;obtain⟨x,hx,ha⟩:=taut;exact hc x (by simp only[zr,h,hb,WR,Qn,We];simp at hx ⊢;tauto) ha
 have g2:a (l.vA (m-1) (e.symm (p,s2)))=true:=by
  have:=hc (l.vA (m-1) (e.symm (p,s2)),false) (by simp[zr])
  simpa using this
 exact hc (l.vB (m-1) (e.symm (p,τ)),decide (yK M s1 s2 s3=τ)) (by simp[zr])
  (hs g1 g2 g3)
lemma zay (M:Machine){W m N:ℕ}(e:Fin W≃ Fin m× zb M)(l:zC (Fin W) N m)(z0:Fin W→Bool)(a:ℕ→Bool): (∀c:Cls M W m,∃x∈zr M e l z0 c,a x.1=x.2)↔ zah l (λ x↦x=z0) (λ y↦∀q,zbE M (e q).2→ y q=false) m a∧ zab M e (λ q↦a (l.vA (m-1) q)) (λ q↦a (l.vB (m-1) q)):=by
 have taut:∃x∈[(l.vb 0,true),(l.vb 0,false)],a x.1=x.2:=by
  cases h:a (l.vb 0)<;>simp[h]
 constructor
 ·intro H;refine⟨⟨?_,?_,?_⟩,?_⟩
  ·funext q;simpa [zr]using H (.ini q)
  ·intro q hq;simpa [zr,hq]using H (.acc q)
  ·intro i hi q;constructor
   ·have h:=λ c s↦H (.cpA ⟨i,by omega⟩ q c s)
    simp only[zr,hi,WC]at h;simp only[z6]at h;exact(jl _ _ _ _).1 h
   ·have h:=λ c s↦H (.cpB ⟨i,by omega⟩ q c s)
    simp only[zr,hi,WC]at h;simp only[z6]at h;exact(jl _ _ _ _).1 h
  ·intro p s1 s2 s3 τ h1 h2 h3;exact zbR M e l z0 a p s1 s2 s3 τ (H _) h1 h2 h3
 ·rintro⟨⟨h1,h2,h3⟩,h4⟩ c;cases c with
  | ini q=>simpa [zr]using congrFun h1 q
  | acc q=>
   simp only[zr];split_ifs with h
   ·simpa using h2 q h
   ·exact taut
  | cpA i q c s=>
   simp only[zr];by_cases h:i.val+1< m
   ·rw[Qp h,z6];exact(jl _ _ _ _).2 (h3 i.val h q).1 c s
   ·rw[Qn h];exact taut
  | cpB i q c s=>
   simp only[zr];by_cases h:i.val+1< m
   ·rw[Qp h,z6];exact(jl _ _ _ _).2 (h3 i.val h q).2 c s
   ·rw[Qn h];exact taut
  | stp p s1 s2 s3 τ=>
   exact zbS M e l z0 a h4 p s1 s2 s3 τ
/-! ## Polynomial-time computation: a machine that streams over the input with pointer registers

`za P`: the property `P` is decided by a finite automaton reading the input with pointer positions marked. -/

def zQ {Γ Λ:Type}[Inhabited Γ][Inhabited Λ](δ:TM0.Machine Γ Λ)(T:ℕ)(q:Λ)(tp:Tape Γ)(q':Λ)(tp':Tape Γ):Prop:=
 ∀h:ℤ,∃h':ℤ,∃t≤ T,(zf δ)^[t] (some (⟨q,tp⟩,h))=some (⟨q',tp'⟩,h')
lemma zQ.refl {Γ Λ:Type}[Inhabited Γ][Inhabited Λ](δ:TM0.Machine Γ Λ)(q:Λ)(tp:Tape Γ):zQ δ 0 q tp q tp:=λ h↦⟨h,0,Q7,rfl⟩
lemma zQ.trans {Γ Λ:Type}[Inhabited Γ][Inhabited Λ]{δ:TM0.Machine Γ Λ}{T T':ℕ}{q q' q'':Λ}{tp tp' tp'':Tape Γ}(h1:zQ δ T q tp q' tp')(h2:zQ δ T' q' tp' q'' tp''):zQ δ (T+ T') q tp q'' tp'':=by
 intro h;obtain⟨h',t,ht,e⟩:=h1 h;obtain⟨ha,t',hb,e'⟩:=h2 h';exact⟨ha,t'+ t,by omega,by rw[Qi,e,e']⟩
lemma zQ.mono {Γ Λ:Type}[Inhabited Γ][Inhabited Λ]{δ:TM0.Machine Γ Λ}{T T':ℕ}{q q':Λ}{tp tp':Tape Γ}(h1:zQ δ T q tp q' tp')(hT:T≤ T'): zQ δ T' q tp q' tp':=by
 intro h;obtain⟨h',t,ht,e⟩:=h1 h;exact⟨h',t,by omega,e⟩
def tpL {Γ:Type}[Inhabited Γ](L:ListBlank Γ)(R:List Γ):Tape Γ:=
 Tape.mk' L (ListBlank.mk R)
lemma z1 {Γ Λ:Type}[Inhabited Γ][Inhabited Λ]{δ:TM0.Machine Γ Λ}{q q':Λ}{a:Γ}(h:δ q a=some (q',.move .right))(L:ListBlank Γ)(R:List Γ): zQ δ 1 q (tpL L (a :: R)) q' (tpL (L.cons a) R):=by
 intro hd;refine⟨hd+1,1,Q7,?_⟩;have e:(tpL L (a :: R)).head=a:=rfl
 have e2:(tpL L (a :: R)).move .right=tpL (L.cons a) R:=by
  unfold tpL;rw[Tape.move_right_mk'];rfl
 simp[zf,TM0.step,e,h,e2]
lemma Yu {Γ Λ:Type}[Inhabited Γ][Inhabited Λ]{δ:TM0.Machine Γ Λ}{q q':Λ}{a:Γ}(h:δ q a=some (q',.move .left))(L:ListBlank Γ)(b:Γ)(R:List Γ): zQ δ 1 q (tpL (L.cons b) (a :: R)) q' (tpL L (b :: a :: R)):=by
 intro hd;refine⟨hd-1,1,Q7,?_⟩;have e:(tpL (L.cons b) (a :: R)).head=a:=rfl
 have e2:(tpL (L.cons b) (a :: R)).move .left=tpL L (b :: a :: R):=by
  unfold tpL;rw[Tape.move_left_mk'];simp
 simp[zf,TM0.step,e,h,e2]
lemma ym {Γ Λ:Type}[Inhabited Γ][Inhabited Λ]{δ:TM0.Machine Γ Λ}{q q':Λ}{a b:Γ}(h:δ q a=some (q',.write b))(L:ListBlank Γ)(R:List Γ): zQ δ 1 q (tpL L (a :: R)) q' (tpL L (b :: R)):=by
 intro hd;refine⟨hd,1,Q7,?_⟩;have e:(tpL L (a :: R)).head=a:=rfl
 have e2:(tpL L (a :: R)).write b=tpL L (b :: R):=by
  unfold tpL;rw[Tape.write_mk'];rfl
 simp[zf,TM0.step,e,h,e2]
lemma zk {Γ:Type}[Inhabited Γ](L:ListBlank Γ)(R:List Γ): tpL L (R ++ [default])=tpL L R:=by
 unfold tpL;congr 1;symm;exact Quotient.sound' (Qq ⟨1,rfl⟩)
def zm {Γ:Type} [Inhabited Γ] (L:ListBlank Γ):List Γ→ ListBlank Γ
 | []=>L
 | a :: l=>zm (L.cons a) l
lemma z7 {Γ:Type}[Inhabited Γ](l:List Γ)(a:Γ):∀L:ListBlank Γ,zm L (l ++ [a])=(zm L l).cons a:=by
 induction l with
 | nil=>intro L;rfl
 | cons b l ih=>intro L;exact ih _
lemma zaI {Γ Λ:Type}[Inhabited Γ][Inhabited Λ]{δ:TM0.Machine Γ Λ}{q:Λ}(l R:List Γ)(h:∀a∈l,δ q a=some (q,.move .right)):∀L:ListBlank Γ,zQ δ l.length q (tpL L (l ++ R)) q (tpL (zm L l) R):=by
 induction l with
 | nil=>intro L;exact zQ.refl _ _ _
 | cons a l ih=>
  intro L
  exact((z1 (h a (by simp)) L (l ++ R)).trans
   (ih (λ b hb↦h b (by simp[hb])) (L.cons a))).mono (by simp;omega)
lemma yA {Γ Λ:Type}[Inhabited Γ][Inhabited Λ]{δ:TM0.Machine Γ Λ}{q:Λ}(L:ListBlank Γ)(z:Γ)(l:List Γ):(∀a∈l,δ q a=some (q,.move .left)) →∀(q0:Λ)(c:Γ)(R:List Γ),δ q0 c=some (q,.move .left) →zQ δ (l.length+1) q0 (tpL (zm (L.cons z) l) (c :: R)) q (tpL L (z :: (l ++ c :: R))):=by
 induction l using List.reverseRecOn with
 | nil=>intro _ q0 c R hc;exact Yu hc L z R
 | append_singleton l a ih=>
  intro h q0 c R hc;rw[z7];have h1:=Yu hc (zm (L.cons z) l) a R;have h2:=ih (λ b hb↦h b (by simp[hb])) q a (c :: R) (h a (by simp))
  have:=(h1.trans h2).mono (T':=(l ++ [a]).length+1) (by simp;omega)
  simpa using this
inductive ESt (Γ σ:Type)(R:ℕ):Type
 | fwd (s:σ)(E:Fin R→Bool)
 | outp (d:Γ)(E:Fin R→Bool)
 | back1 (E:Fin R→Bool)
 | back2 (E:Fin R→Bool)
 | adv (E prev:Fin R→Bool)(first:Bool)
 | advm (E b:Fin R→Bool)
 | rew
 | fin
lemma ji (Γ σ:Type)(R:ℕ)[Finite Γ][Finite σ]:Finite (ESt Γ σ R):=by
 let f:ESt Γ σ R→(σ×(Fin R→Bool)) ⊕ (Γ×(Fin R→Bool)) ⊕ (Fin R→Bool) ⊕ (Fin R→Bool) ⊕
   ((Fin R→Bool)×(Fin R→Bool)×Bool) ⊕ ((Fin R→Bool)×(Fin R→Bool)) ⊕ Bool:=λ v↦
  match v with
  | .fwd s E => .inl (s,E)
  | .outp d E => .inr (.inl (d,E))
  | .back1 E => .inr (.inr (.inl E))
  | .back2 E => .inr (.inr (.inr (.inl E)))
  | .adv E p b => .inr (.inr (.inr (.inr (.inl (E,p,b)))))
  | .advm E b => .inr (.inr (.inr (.inr (.inr (.inl (E,b))))))
  | .rew => .inr (.inr (.inr (.inr (.inr (.inr true)))))
  | .fin => .inr (.inr (.inr (.inr (.inr (.inr false)))))
 apply QR f
 intro u v h;cases u<;>cases v<;>simp_all[f]
def nbM {R:ℕ}(E prev:Fin R→Bool)(first:Bool)(b:Fin R→Bool)(r:Fin R):Bool:=
 if ∀r':Fin R,r'< r→ E r'=true then(if E r then first else prev r) else b r
open Classical in noncomputable def zl {Γ A σ:Type}{R:ℕ}[Inhabited Γ][Inhabited (ESt Γ σ R)](enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool)))(s0:σ)(step:σ→A×(Fin R→Bool)→σ)(emit:σ→Option Γ): TM0.Machine Γ (ESt Γ σ R):=λ q c↦
 match q with
 | .fwd s E=>(match dec c with
  | some x=>some (.fwd (step s x) x.2,.move .right)
  | none=>(match emit s with
   | some d=>some (.outp d E,.write c)
   | none=>some (.back1 E,.write c)))
 | .outp d E=>if c=default then some (.back1 E,.write d) else some (.outp d E,.move .right)
 | .back1 E=>(match dec c with
  | some _=>some (.back2 E,.move .left)
  | none=>some (.back1 E,.move .left))
 | .back2 E=>(match dec c with
  | some _=>some (.back2 E,.move .left)
  | none=>if ∀r,E r=true then some (.fin,.move .right)
    else some (.adv E (λ _↦false) true,.move .right))
 | .adv E prev first=>(match dec c with
  | some x=>some (.advm E x.2,.write (enc (x.1,nbM E prev first x.2)))
  | none=>some (.rew,.move .left))
 | .advm E b=>some (.adv E b false,.move .right)
 | .rew=>(match dec c with
  | some _=>some (.rew,.move .left)
  | none=>some (.fwd s0 (λ _↦false),.move .right))
 | .fin=>(match dec c with
  | some _=>some (.fin,.move .right)
  | none=>none)
def zaC {A:Type}{R:ℕ}(E:Fin R→Bool):(Fin R→Bool)→Bool →
  List (A×(Fin R→Bool))→ List (A×(Fin R→Bool))
 | _,_,[]=>[]
 | prev,first,x :: t=>(x.1,nbM E prev first x.2) :: zaC E x.2 false t
def ye {A:Type}{R:ℕ}(E:Fin R→Bool):List (A×(Fin R→Bool))→(Fin R→Bool)
 | []=>E
 | x :: t=>ye x.2 t
lemma Ye {A:Type}{R:ℕ}(E:Fin R→Bool)(ar:List (A×(Fin R→Bool))): ∀p b,(zaC E p b ar).length=ar.length:=by
 induction ar with
 | nil=>intro p b;rfl
 | cons x t ih=>intro p b;simp[zaC,ih]
lemma zbO {Γ A σ:Type}{R:ℕ}[Inhabited Γ][Inhabited (ESt Γ σ R)](enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool)))(s0:σ)(step:σ→A×(Fin R→Bool)→σ)(emit:σ→Option Γ)(hde:∀x,dec (enc x)=some x)(ar:List (A×(Fin R→Bool)))(rest:List Γ): ∀(s:σ)(E:Fin R→Bool)(L:ListBlank Γ),zQ (zl enc dec s0 step emit) ar.length (.fwd s E) (tpL L (ar.map enc ++ rest)) (.fwd (ar.foldl step s) (ye E ar)) (tpL (zm L (ar.map enc)) rest):=by
 induction ar with
 | nil=>intro s E L;exact zQ.refl _ _ _
 | cons x t ih=>
  intro s E L
  exact((z1 (by simp[zl,hde]) L (t.map enc ++ rest)).trans
   (ih (step s x) x.2 (L.cons (enc x)))).mono (by simp;omega)
lemma zbP {Γ A σ:Type}{R:ℕ}[Inhabited Γ][Inhabited (ESt Γ σ R)](enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool)))(s0:σ)(step:σ→A×(Fin R→Bool)→σ)(emit:σ→Option Γ)(hde:∀x,dec (enc x)=some x)(E:Fin R→Bool)(ar:List (A×(Fin R→Bool)))(rest:List Γ): ∀(p:Fin R→Bool)(b:Bool)(L:ListBlank Γ),∃p' b',zQ (zl enc dec s0 step emit) (2*ar.length) (.adv E p b) (tpL L (ar.map enc ++ rest)) (.adv E p' b') (tpL (zm L ((zaC E p b ar).map enc)) rest):=by
 induction ar with
 | nil=>intro p b L;exact⟨p,b,zQ.refl _ _ _⟩
 | cons x t ih=>
  intro p b L;obtain⟨p',b',h⟩:=ih x.2 false (L.cons (enc (x.1,nbM E p b x.2)));refine⟨p',b',?_⟩
  have h1:=ym (δ:=zl enc dec s0 step emit) (q := .adv E p b) (q' := .advm E x.2)
   (a:=enc x) (b:=enc (x.1,nbM E p b x.2)) (by simp[zl,hde]) L (t.map enc ++ rest)
  have h2:=z1 (δ:=zl enc dec s0 step emit) (q := .advm E x.2) (q' := .adv E x.2 false)
   (a:=enc (x.1,nbM E p b x.2)) (by simp[zl]) L (t.map enc ++ rest)
  exact((h1.trans h2).trans h).mono (by simp;omega)
lemma Y5 {Γ A σ:Type}{R:ℕ}[Inhabited Γ][Inhabited (ESt Γ σ R)](enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool)))(s0:σ)(step:σ→A×(Fin R→Bool)→σ)(emit:σ→Option Γ)(hde:∀x,dec (enc x)=some x)(hd0:dec default=none)(hem:∀s d,emit s=some d→ dec d=none)(ar:List (A×(Fin R→Bool)))(hne:ar≠[])(out:List Γ)(hout:∀d∈out,dec d=none∧d≠default)(L:ListBlank Γ)(z:Γ)(E0:Fin R→Bool): zQ (zl enc dec s0 step emit) (2*ar.length+2*out.length+6) (.fwd s0 E0) (tpL (L.cons z) (ar.map enc ++ out)) (.back2 (ye E0 ar)) (tpL L (z :: (ar.map enc ++ (out ++ (emit (ar.foldl step s0)).toList)))):=by
 obtain⟨ar0,a,rfl⟩:∃ar0 a,ar=ar0 ++ [a]:=
  ⟨ar.dropLast,ar.getLast hne,(List.dropLast_append_getLast hne).symm⟩
 have h1:=zbO enc dec s0 step emit hde (ar0 ++ [a]) out s0 E0 (L.cons z)
 generalize ye E0 (ar0 ++ [a])=E at h1 ⊢;generalize (ar0 ++ [a]).foldl step s0=s at h1 ⊢
 have ha:∀rest:List Γ,zQ (zl enc dec s0 step emit) (ar0.length+1) (.back1 E)
   (tpL (zm (L.cons z) (ar0.map enc)) (enc a :: rest)) (.back2 E)
   (tpL L (z :: ((ar0 ++ [a]).map enc ++ rest))):=by
  intro rest
  have:=yA (δ:=zl enc dec s0 step emit) (q := .back2 E) L z (ar0.map enc)
   (by
    intro x hx;obtain⟨y,-,rfl⟩:=QS.1 hx;simp[zl,hde]) (.back1 E) (enc a) rest (by simp[zl,hde])
  simpa using this
 have hb:zm (L.cons z) ((ar0 ++ [a]).map enc) =
   (zm (L.cons z) (ar0.map enc)).cons (enc a):=by
  rw[QB];exact z7 _ _ _
 rw[hb]at h1
 cases he:emit s with
 | none=>
  obtain⟨c,rest,hc,hd,hf⟩:∃c rest,dec c=none∧
    (∀L',tpL L' out=tpL L' (c :: rest))∧
    (∀L',tpL L' (z :: ((ar0 ++ [a]).map enc ++ c :: rest)) =
     tpL L' (z :: ((ar0 ++ [a]).map enc ++ out))):=by
   cases out with
   | nil=>
    refine⟨default,[],hd0,λ L'↦(zk L' []).symm,λ L'↦?_⟩
    have:=zk L' (z :: ((ar0 ++ [a]).map enc));simpa using this
   | cons c t=>exact⟨c,t,(hout c (by simp)).1,λ _↦rfl,λ _↦rfl⟩
  rw[hd]at h1
  have h2:=ym (δ:=zl enc dec s0 step emit) (q := .fwd s E) (q' := .back1 E)
   (a:=c) (b:=c) (by simp[zl,hc,he]) ((zm (L.cons z) (ar0.map enc)).cons (enc a)) rest
  have h3:=Yu (δ:=zl enc dec s0 step emit) (q := .back1 E) (q' := .back1 E)
   (a:=c) (by simp[zl,hc]) (zm (L.cons z) (ar0.map enc)) (enc a) rest
  have h4:=ha (c :: rest)
  rw[hf]at h4
  have:=(((h1.trans h2).trans h3).trans h4).mono
   (T':=2*(ar0 ++ [a]).length+2*out.length+6) (by simp;omega)
  simpa using this
 | some d=>
  have hg:=hem s d he
  have h2:zQ (zl enc dec s0 step emit) 1 (.fwd s E)
    (tpL ((zm (L.cons z) (ar0.map enc)).cons (enc a)) out) (.outp d E)
    (tpL ((zm (L.cons z) (ar0.map enc)).cons (enc a)) out):=by
   cases out with
   | nil=>
    have:=ym (δ:=zl enc dec s0 step emit) (q := .fwd s E) (q' := .outp d E)
     (a:=default) (b:=default) (by simp[zl,hd0,he])
     ((zm (L.cons z) (ar0.map enc)).cons (enc a)) []
    have e:=zk ((zm (L.cons z) (ar0.map enc)).cons (enc a)) []
    simp only[Wl]at e;rwa [e]at this
   | cons c t=>
    exact ym (by simp[zl,(hout c (by simp)).1,he]) _ _
  have h3:=zaI (δ:=zl enc dec s0 step emit) (q := .outp d E) out [default]
   (λ x hx↦by simp[zl,(hout x hx).2])
   ((zm (L.cons z) (ar0.map enc)).cons (enc a))
  rw[zk]at h3
  have h4:=ym (δ:=zl enc dec s0 step emit) (q := .outp d E) (q' := .back1 E)
   (a:=default) (b:=d) (by simp[zl])
   (zm ((zm (L.cons z) (ar0.map enc)).cons (enc a)) out) []
  have h5:=yA (δ:=zl enc dec s0 step emit) (q := .back1 E)
   (zm (L.cons z) (ar0.map enc)) (enc a) out
   (λ x hx↦by simp[zl,(hout x hx).1]) (.back1 E) d [] (by simp[zl,hg])
  have h6:=ha (out ++ [d])
  have:=(((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).mono
   (T':=2*(ar0 ++ [a]).length+2*out.length+6) (by simp;omega)
  simpa using this
lemma zbs {Γ A σ:Type}{R:ℕ}[Inhabited Γ][Inhabited (ESt Γ σ R)](enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool)))(s0:σ)(step:σ→A×(Fin R→Bool)→σ)(emit:σ→Option Γ)(hde:∀x,dec (enc x)=some x)(hd0:dec default=none)(hem:∀s d,emit s=some d→ dec d=none)(ar:List (A×(Fin R→Bool)))(hne:ar≠[])(out:List Γ)(hout:∀d∈out,dec d=none∧d≠default)(L:ListBlank Γ)(z:Γ)(hz:dec z=none)(E0:Fin R→Bool)(hlast:¬∀r,ye E0 ar r=true): zQ (zl enc dec s0 step emit) (5*ar.length+2*out.length+9) (.fwd s0 E0) (tpL (L.cons z) (ar.map enc ++ out)) (.fwd s0 (λ _↦false)) (tpL (L.cons z) ((zaC (ye E0 ar) (λ _↦false) true ar).map enc ++ (out ++ (emit (ar.foldl step s0)).toList))):=by
 have h1:=Y5 enc dec s0 step emit hde hd0 hem ar hne out hout L z E0;generalize hb:out ++ (emit (ar.foldl step s0)).toList=out' at h1 ⊢;generalize ye E0 ar=E at h1 hlast ⊢
 have h2:=z1 (δ:=zl enc dec s0 step emit) (q := .back2 E)
  (q' := .adv E (λ _↦false) true) (a:=z) (by simp only[zl,hz,Qn hlast]) L
  (ar.map enc ++ out')
 obtain⟨p',b',h3⟩:=zbP enc dec s0 step emit hde E ar out' (λ _↦false) true (L.cons z)
 have ha:=Ye E ar (λ _↦false) true
 generalize zaC E (λ _↦false) true ar=ar' at h3 ha ⊢
 obtain⟨c,rest,hc,he,hf⟩:∃c rest,dec c=none∧
   (∀L',tpL L' out'=tpL L' (c :: rest))∧
   (∀L',tpL L' (z :: (ar'.map enc ++ c :: rest))=tpL L' (z :: (ar'.map enc ++ out'))):=by
  have hg:∀d∈out',dec d=none:=by
   intro d hd;rw[←hb,QP]at hd;rcases hd with hd|hd
   ·exact(hout d hd).1
   ·exact hem _ d (by simpa using hd)
  cases out' with
  | nil=>
   refine⟨default,[],hd0,λ L'↦(zk L' []).symm,λ L'↦?_⟩
   have:=zk L' (z :: (ar'.map enc));simpa using this
  | cons c t=>exact⟨c,t,hg c (by simp),λ _↦rfl,λ _↦rfl⟩
 rw[he]at h3
 have h4:=yA (δ:=zl enc dec s0 step emit) (q := .rew) L z (ar'.map enc)
  (by
   intro x hx;obtain⟨y,-,rfl⟩:=QS.1 hx;simp[zl,hde]) (.adv E p' b') c rest (by simp[zl,hc])
 rw[hf]at h4
 have h5:=z1 (δ:=zl enc dec s0 step emit) (q := .rew) (q' := .fwd s0 (λ _↦false))
  (a:=z) (by simp[zl,hz]) L (ar'.map enc ++ out')
 exact((((h1.trans h2).trans h3).trans h4).trans h5).mono (by simp[ha];omega)
lemma zbr {Γ A σ:Type}{R:ℕ}[Inhabited Γ][Inhabited (ESt Γ σ R)](enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool)))(s0:σ)(step:σ→A×(Fin R→Bool)→σ)(emit:σ→Option Γ)(hde:∀x,dec (enc x)=some x)(hd0:dec default=none)(hem:∀s d,emit s=some d→ dec d=none)(ar:List (A×(Fin R→Bool)))(hne:ar≠[])(out:List Γ)(hout:∀d∈out,dec d=none∧d≠default)(L:ListBlank Γ)(z:Γ)(hz:dec z=none)(E0:Fin R→Bool)(hlast:∀r,ye E0 ar r=true): zQ (zl enc dec s0 step emit) (3*ar.length+2*out.length+7) (.fwd s0 E0) (tpL (L.cons z) (ar.map enc ++ out)) .fin (tpL (zm (L.cons z) (ar.map enc)) (out ++ (emit (ar.foldl step s0)).toList)):=by
 have h1:=Y5 enc dec s0 step emit hde hd0 hem ar hne out hout L z E0
 have h2:=z1 (δ:=zl enc dec s0 step emit) (q := .back2 (ye E0 ar))
  (q' := .fin) (a:=z) (by simp only[zl,hz,Qp hlast]) L
  (ar.map enc ++ (out ++ (emit (ar.foldl step s0)).toList))
 have h3:=zaI (δ:=zl enc dec s0 step emit) (q := .fin) (ar.map enc)
  (out ++ (emit (ar.foldl step s0)).toList)
  (by
   intro x hx;obtain⟨y,-,rfl⟩:=QS.1 hx;simp[zl,hde]) (L.cons z)
 exact((h1.trans h2).trans h3).mono (by simp;omega)
def zc {A:Type}{R:ℕ}(p:Fin R→ℕ):ℕ→ List A→ List (A×(Fin R→Bool))
 | _,[]=>[]
 | i,a :: t=>(a,λ r↦decide (p r=i)) :: zc p (i+1) t
lemma zy {A:Type}{R:ℕ}(p:Fin R→ℕ)(x:List A): ∀i,(zc p i x).length=x.length:=by
 induction x with
 | nil=>intro i;rfl
 | cons a t ih=>intro i;simp[zc,ih]
lemma yD {A:Type}{R:ℕ}(p:Fin R→ℕ)(x:List A):∀(i:ℕ)(E0:Fin R→Bool),x≠[]→ ye E0 (zc p i x)=λ r↦decide (p r=i+ x.length - 1):=by
 induction x with
 | nil=>intro i E0 h;exact absurd rfl h
 | cons a t ih=>
  intro i E0 _;by_cases ht:t=[]
  ·subst ht;simp[zc,ye]
  ·have:=ih (i+1) (λ r↦decide (p r=i)) ht
   simp only[zc,ye,this,QL];funext r;congr 2;omega
lemma Yd {A:Type}{R:ℕ}(E:Fin R→Bool)(p:Fin R→ℕ)(x:List A): ∀(i:ℕ),zaC E (λ r↦decide (p r+1=i)) (decide (i=0)) (zc p i x) = zc (λ r↦if ∀r':Fin R,r'< r→ E r'=true then(if E r then 0 else p r+1) else p r) i x:=by
 induction x with
 | nil=>intro i;rfl
 | cons a t ih=>
  intro i;have h:=ih (i+1)
  have e1:(λ r↦decide (p r+1=i+1))=λ r↦decide (p r=i):=by
   funext r;simp
  have e2:decide (i+1=0)=false:=by simp
  rw[e1,e2]at h;simp only[zc,zaC,h];congr 2;funext r;unfold nbM;split_ifs<;>simp[WD]
def dig {R:ℕ}(m k:ℕ)(r:Fin R):ℕ:=k/m^r.val%m
lemma yx (m:ℕ)(hm:0< m)(k:ℕ):∀j,m^j ∣ k+1↔∀r,r<j→ k/m^r%m=m-1:=by
 have hq:∀q:ℕ,m ∣ q+1↔q%m=m-1:=by
  intro q;have h1:=Q8 q hm;rw[Nat.dvd_iff_mod_eq_zero,←Nat.mod_add_mod];by_cases h:q%m=m-1
  ·rw[h,show m - 1+1=m by omega];simp
  ·rw[QF (by omega)];constructor
   ·intro h';omega
   ·intro h';exact absurd h' h
 intro j
 induction j with
 | zero=>simp
 | succ j ih=>
  have ha:0< m^j:=QX hm;constructor
  ·intro h;have h1:m^j ∣ k+1:=(Dvd.intro _ (WZ m j).symm).trans h;intro r hr;rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr|rfl
   ·exact ih.1 h1 r hr
   ·rw[←hq];have h2:(k+1)/(m^r)=k/(m^r)+ if m^r ∣ k+1 then 1 else 0:=XA
    rw[Qp h1]at h2;rw[←h2];rw[WZ]at h;exact(Xx h1).2 h
  ·intro h;have h1:m^j ∣ k+1:=ih.2 (λ r hr↦h r (by omega))
   have h3:=(hq _).2 (h j (by omega))
   have h2:(k+1)/(m^j)=k/(m^j)+ if m^j ∣ k+1 then 1 else 0:=XA
   rw[Qp h1]at h2;rw[←h2]at h3;rw[WZ];exact(Xx h1).1 h3
lemma zax {R:ℕ}(m:ℕ)(hm:0< m)(k:ℕ)(r:Fin R): dig m (k+1) r=if ∀r':Fin R,r'< r→ dig m k r'=m-1 then (if dig m k r=m-1 then 0 else dig m k r+1) else dig m k r:=by
 have ha:(∀r':Fin R,r'< r→ dig m k r'=m-1)↔m^r.val ∣ k+1:=by
  rw[yx m hm];constructor
  ·intro h j hj;exact h ⟨j,by have:=r.isLt;omega⟩ (by rw[Fin.lt_def];exact hj)
  ·intro h r' hb;exact h r'.val hb
 unfold dig at ha ⊢
 have h2:(k+1)/(m^r.val)=k/(m^r.val)+ if m^r.val ∣ k+1 then 1 else 0:=XA
 by_cases h:m^r.val ∣ k+1
 ·rw[Qp (ha.2 h)];rw[Qp h]at h2;have h1:=Q8 (k/m^r.val) hm;rw[h2,←Nat.mod_add_mod];split_ifs with h3
  ·rw[h3,show m - 1+1=m by omega];simp
  ·exact QF (by omega)
 ·rw[Qn (λ h'↦h (ha.1 h'))]
  rw[Qn h]at h2;rw[h2];simp
lemma zbq {Γ A σ:Type}{R:ℕ}[Inhabited Γ][Inhabited (ESt Γ σ R)](enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool)))(s0:σ)(step:σ→A×(Fin R→Bool)→σ)(emit:σ→Option Γ)(hde:∀x,dec (enc x)=some x)(hd0:dec default=none)(hem:∀s d,emit s=some d→ dec d=none∧d≠default)(x:List A)(hx:x≠[])(L:ListBlank Γ)(z:Γ)(hz:dec z=none): ∀(n k:ℕ)(E0:Fin R→Bool),k+1+n=x.length^R→∃L',zQ (zl enc dec s0 step emit) ((n+1)*(5*x.length+2*x.length^R+9)) (.fwd s0 E0) (tpL (L.cons z) ((zc (dig x.length k) 0 x).map enc ++ (List.range k).filterMap (λ k↦emit ((zc (dig (R:=R) x.length k) 0 x).foldl step s0)))) .fin
   (tpL L' ((List.range (x.length^R)).filterMap
    (λ k↦emit ((zc (dig (R:=R) x.length k) 0 x).foldl step s0)))):=by
 have hm:0< x.length:=WB.2 hx
 intro n;induction n with
 | zero=>
  intro k E0 hk
  have hb:zc (dig (R:=R) x.length k) 0 x≠[]:=by
   intro h;have:=zy (dig (R:=R) x.length k) x 0;rw[h]at this;simp at this;omega
  have hc:=zy (dig (R:=R) x.length k) x 0
  have he:=Xv
   (λ k↦emit ((zc (dig (R:=R) x.length k) 0 x).foldl step s0)) (List.range k)
  rw[List.length_range]at he
  have hf:∀r,ye E0 (zc (dig (R:=R) x.length k) 0 x) r=true:=by
   intro r;rw[yD _ _ _ _ hx];have:=(yx x.length hm k R).1 (by rw[←hk]) r.val r.isLt
   simpa [dig]using this
  have:=zbr enc dec s0 step emit hde hd0 (λ s d h↦(hem s d h).1) _ hb
   ((List.range k).filterMap
    (λ k↦emit ((zc (dig (R:=R) x.length k) 0 x).foldl step s0)))
   (by
    intro d hd;obtain⟨a,-,ha⟩:=Xe.1 hd;exact hem _ _ ha) L z hz E0 hf
  refine⟨zm (L.cons z) ((zc (dig (R:=R) x.length k) 0 x).map enc),?_⟩
  rw[←hk,Nat.add_zero,Xk,WY]
  have e:∀g:ℕ→Option Γ,List.filterMap g [k]=(g k).toList:=by
   intro g;cases h:g k<;>simp[h]
  rw[e]
  exact this.mono (by rw[hc];omega)
 | succ n ih=>
  intro k E0 hk
  have hb:zc (dig (R:=R) x.length k) 0 x≠[]:=by
   intro h;have:=zy (dig (R:=R) x.length k) x 0;rw[h]at this;simp at this;omega
  have hc:=zy (dig (R:=R) x.length k) x 0
  have he:=Xv
   (λ k↦emit ((zc (dig (R:=R) x.length k) 0 x).foldl step s0)) (List.range k)
  rw[List.length_range]at he
  have hE:=yD (dig (R:=R) x.length k) x 0 E0 hx
  have hf:¬∀r,ye E0 (zc (dig (R:=R) x.length k) 0 x) r=true:=by
   intro h;rw[hE]at h;have:=(yx x.length hm k R).2 (λ r hr↦by simpa [dig]using h ⟨r,hr⟩)
   have:=Nat.le_of_dvd (by omega) this
   omega
  have h1:=zbs enc dec s0 step emit hde hd0 (λ s d h↦(hem s d h).1) _ hb
   ((List.range k).filterMap
    (λ k↦emit ((zc (dig (R:=R) x.length k) 0 x).foldl step s0)))
   (by
    intro d hd;obtain⟨a,-,ha⟩:=Xe.1 hd;exact hem _ _ ha) L z hz E0 hf
  have hg:zaC (ye E0 (zc (dig (R:=R) x.length k) 0 x)) (λ _↦false) true
    (zc (dig x.length k) 0 x)=zc (dig x.length (k+1)) 0 x:=by
   have h:=Yd (ye E0 (zc (dig (R:=R) x.length k) 0 x))
    (dig x.length k) x 0
   have e1:(λ r:Fin R↦decide (dig x.length k r+1=0))=λ _↦false:=by
    funext r;simp
   have e2:decide ((0:ℕ)=0)=true:=by simp
   rw[e1,e2]at h;rw[h];congr 1;funext r;rw[zax _ hm,hE];simp
  have e:∀g:ℕ→Option Γ,List.filterMap g [k]=(g k).toList:=by
   intro g;cases h:g k<;>simp[h]
  obtain⟨L',h2⟩:=ih (k+1) (λ _↦false) (by omega)
  refine⟨L',?_⟩;rw[hg]at h1;rw[Xk,WY,e]at h2;refine(h1.trans h2).mono ?_;rw[hc]
  have:(n+1+1)*(5*x.length+2*x.length^R+9) =
   (5*x.length+2*x.length^R+9)+(n+1)*(5*x.length+2*x.length^R+9):=by ring
  rw[this]
  omega
lemma Y6 {Γ A σ:Type}{R:ℕ}[Inhabited Γ][Inhabited (ESt Γ σ R)](enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool)))(s0:σ)(step:σ→A×(Fin R→Bool)→σ)(emit:σ→Option Γ)(hd0:dec default=none)(L:ListBlank Γ)(out:List Γ)(hout:∀d∈out,dec d=none): zl enc dec s0 step emit .fin (tpL L out).head=none:=by
 have:dec (tpL L out).head=none:=by
  cases out with
  | nil=>exact hd0
  | cons a t=>exact hout a (by simp)
 simp[zl,this]
def za {A:Type}{R:ℕ}(P:List A→(Fin R→ℕ)→Prop):Prop:=
 ∃(σ:Type)(_:Finite σ)(s0:σ)(step:σ→A×(Fin R→Bool)→σ)(acc:σ→Bool),
  ∀x p,(∀r,p r< x.length)→(acc ((zc p 0 x).foldl step s0)=true↔P x p)
lemma za.congr {A:Type}{R:ℕ}{P P':List A→(Fin R→ℕ)→Prop}(h:za P)(he:∀x p,(∀r,p r< x.length)→(P x p↔P' x p)):za P':=by
 obtain⟨σ,i1,s0,st,acc,H⟩:=h;exact⟨σ,i1,s0,st,acc,λ x p hp↦(H x p hp).trans (he x p hp)⟩
lemma za.not {A:Type}{R:ℕ}{P:List A→(Fin R→ℕ)→Prop}(h:za P): za (λ x p↦¬P x p):=by
 obtain⟨σ,i1,s0,st,acc,H⟩:=h;refine⟨σ,i1,s0,st,λ s↦!acc s,λ x p hp↦?_⟩
 show(!acc _)=true↔¬P x p;rw[←H x p hp];simp
lemma YA {A σ τ:Type}(f:σ→A→σ)(g:τ→A→τ)(l:List A):∀(s:σ)(t:τ),l.foldl (λ (u:σ×τ) a↦(f u.1 a,g u.2 a)) (s,t)=(l.foldl f s,l.foldl g t):=by
 induction l with
 | nil=>intro s t;rfl
 | cons a l ih=>intro s t;simp[ih]
lemma za.and {A:Type}{R:ℕ}{P P':List A→(Fin R→ℕ)→Prop}(h:za P)(h':za P'):za (λ x p↦P x p∧P' x p):=by
 obtain⟨σ,i1,s0,st,acc,H⟩:=h;obtain⟨σ',i1',s0',st',acc',H'⟩:=h'
 refine⟨σ×σ',inferInstance,(s0,s0'),λ u a↦(st u.1 a,st' u.2 a),
  λ u↦acc u.1 && acc' u.2,λ x p hp↦?_⟩
 rw[YA]
 show(acc _ && acc' _)=true↔(P x p∧P' x p);rw[←H x p hp,←H' x p hp];simp
lemma za.or {A:Type}{R:ℕ}{P P':List A→(Fin R→ℕ)→Prop}(h:za P)(h':za P'):za (λ x p↦P x p∨P' x p):=
 ((h.not.and h'.not).not).congr (λ x p _↦by tauto)
lemma za.const {A:Type}{R:ℕ}(b:Prop):za (λ (_:List A)(_:Fin R→ℕ)↦b):=by
 classical
 exact⟨Unit,inferInstance,(),λ _ _↦(),λ _↦decide b,λ x p _↦by simp⟩
lemma za.ex {A:Type}{R:ℕ}{ι:Type}[Finite ι]{P:ι→ List A→(Fin R→ℕ)→Prop}(h:∀i,za (P i)):za (λ x p↦∃i,P i x p):=by
 haveI:=Fintype.ofFinite ι
 have key:∀s:Finset ι,za (λ x p↦∃i∈s,P i x p):=by
  classical
  intro s;induction s using Finset.induction_on with
  | empty=>exact(za.const False).congr (λ x p _↦by simp)
  | insert i s _ ih=>exact((h i).or ih).congr (λ x p _↦by simp)
 exact(key Finset.univ).congr (λ x p _↦by simp)
lemma za.letter {A:Type}{R:ℕ}(r:Fin R)(f:A→Bool): za (λ (x:List A) p↦∃a,x[p r]?=some a∧f a=true):=by
 refine⟨Bool,inferInstance,false,λ s a↦s || (a.2 r && f a.1),id,λ x p _↦?_⟩
 have key:∀(x:List A)(i:ℕ)(s:Bool),
   ((zc p i x).foldl (λ s a↦s || (a.2 r && f a.1)) s=true↔
    s=true∨(i≤ p r∧∃a,x[p r - i]?=some a∧f a=true)):=by
  intro x
  induction x with
  | nil=>intro i s;simp[zc]
  | cons a t ih=>
   intro i s;simp only[zc,Wb,ih,WW,WP,Qr];by_cases h:p r=i
   ·simp[h]
   ·by_cases h2:i≤ p r
    ·obtain⟨j,hj⟩:∃j,p r=i+1+j:=⟨p r - i - 1,by omega⟩
     have e1:p r - i=j+1:=by omega
     have e2:p r - (i+1)=j:=by omega
     have e3:i+1≤ p r:=by omega
     simp[h,e1,e2,e3,h2]
    ·have e3:¬i+1≤ p r:=by omega
     simp[h,e3,h2]
 simpa using key x 0 false
lemma za.lt {A:Type}{R:ℕ}(r s:Fin R): za (λ (_:List A) p↦p r< p s):=by
 refine⟨Bool×Bool,inferInstance,(false,false),
  λ u a↦(u.1 || a.2 r,u.2 || (u.1 && a.2 s)),λ u↦u.2,λ x p hp↦?_⟩
 have key:∀(x:List A)(i:ℕ)(u:Bool×Bool),
   (((zc p i x).foldl (λ u a↦(u.1 || a.2 r,u.2 || (u.1 && a.2 s))) u).2=true↔
    u.2=true∨(i≤ p s∧p s< i+ x.length∧(u.1=true∨(i≤ p r∧p r< p s)))):=by
  intro x
  induction x with
  | nil=>intro i u;simp[zc];intro h1 h2;omega
  | cons a t ih=>
   rintro i ⟨u1,u2⟩
   simp only[zc,Wb,ih,WW,WP,Qr,
    QL]
   cases u1<;>cases u2<;>simp<;>omega
 have h:=key x 0 (false,false)
 have h2:=hp s;simp only[QM,QD,QE,Qt,QW]at h;rw[h];exact⟨λ h↦h.2,λ h↦⟨h2,h⟩⟩
lemma za.succ {A:Type}{R:ℕ}(r s:Fin R): za (λ (_:List A) p↦p r+1=p s):=by
 refine⟨Bool×Bool,inferInstance,(false,false),
  λ u a↦(a.2 r,u.2 || (u.1 && a.2 s)),λ u↦u.2,λ x p hp↦?_⟩
 have key:∀(x:List A)(i:ℕ)(u:Bool×Bool),
   (((zc p i x).foldl (λ u a↦(a.2 r,u.2 || (u.1 && a.2 s))) u).2=true↔
    u.2=true∨(u.1=true∧p s=i∧0< x.length) ∨
     (i≤ p r∧p r+1=p s∧p s< i+ x.length)):=by
  intro x
  induction x with
  | nil=>intro i u;simp[zc];intro h1 h2;omega
  | cons a t ih=>
   rintro i ⟨u1,u2⟩
   simp only[zc,Wb,ih,WW,WP,Qr,
    QL]
   cases u1<;>cases u2<;>simp<;>omega
 have h:=key x 0 (false,false)
 have h2:=hp s;simp only[QM,QD,QE,Qt,QW,Qv]at h;rw[h];exact⟨λ h↦h.1,λ h↦⟨h,h2⟩⟩
lemma za.eq {A:Type}{R:ℕ}(r s:Fin R): za (λ (_:List A) p↦p r=p s):=
 ((za.lt r s).not.and (za.lt s r).not).congr (λ x p _↦by omega)
lemma za.at {A:Type}{R:ℕ}(r:Fin R)(c:ℕ): za (λ (_:List A) p↦p r=c):=by
 refine⟨Fin (c+2)×Bool,inferInstance,(0,false),
  λ u a↦(if h:u.1.val+1<c+2 then⟨u.1.val+1,h⟩ else u.1,
   u.2 || (decide (u.1.val=c) && a.2 r)),λ u↦u.2,λ x p hp↦?_⟩
 have key:∀(x:List A)(i:ℕ)(u:Fin (c+2)×Bool),u.1.val=min i (c+1) →
   (((zc p i x).foldl (λ u a↦(if h:u.1.val+1<c+2 then
    (⟨u.1.val+1,h⟩:Fin (c+2)) else u.1,u.2 || (decide (u.1.val=c) && a.2 r))) u).2=true↔
    u.2=true∨(i≤ c∧p r=c∧c< i+ x.length)):=by
  intro x
  induction x with
  | nil=>intro i u _;simp[zc];intro h1 h2;omega
  | cons a t ih=>
   rintro i ⟨u1,u2⟩ hu;simp only at hu;simp only[zc,Wb];rw[ih (i+1) _ (by split_ifs<;>simp only<;>omega)]
   simp only[WW,WP,Qr,QL];cases u2<;>simp<;>omega
 have h:=key x 0 (0,false) (by simp)
 have h2:=hp r;simp only[QM,QD,QE,Qt,QW]at h;rw[h];exact⟨λ h↦h.1,λ h↦⟨h,by omega⟩⟩
lemma za.last {A:Type}{R:ℕ}(r:Fin R): za (λ (x:List A) p↦p r+1=x.length):=by
 refine⟨Bool,inferInstance,false,λ _ a↦a.2 r,id,λ x p hp↦?_⟩
 have key:∀(x:List A)(i:ℕ)(u:Bool),x≠[] →
   ((zc p i x).foldl (λ _ a↦a.2 r) u=true↔p r+1=i+ x.length):=by
  intro x
  induction x with
  | nil=>intro i u h;exact absurd rfl h
  | cons a t ih=>
   intro i u _;by_cases ht:t=[]
   ·subst ht;simp[zc]
   ·simp only[zc,Wb,ih (i+1) _ ht,QL];omega
 have ha:x≠[]:=by rintro rfl;exact absurd (hp r) (by simp)
 simpa using key x 0 false ha
lemma jj (M:Machine)(W m:ℕ):Finite (Cls M W m):=by
 let f:Cls M W m→(Fin m× Fin W×Bool×Bool) ⊕ (Fin m× Fin W×Bool×Bool) ⊕ Fin W ⊕ Fin W ⊕
   (Fin m× zb M× zb M× zb M× zb M):=λ v↦
  match v with
  | .cpA i q c s => .inl (i,q,c,s)
  | .cpB i q c s => .inr (.inl (i,q,c,s))
  | .ini q => .inr (.inr (.inl q))
  | .acc q => .inr (.inr (.inr (.inl q)))
  | .stp p a b c d => .inr (.inr (.inr (.inr (p,a,b,c,d))))
 apply QR f
 intro u v h;cases u<;>cases v<;>simp_all[f]
lemma zC.ltN {Q:Type}{N m:ℕ}(l:zC Q N m)(i:ℕ)(hi:i< m): l.s1 (i+1)≤ N:=(l.mono hi).trans_eq l.hm
lemma zbi (M:Machine){W m N:ℕ}(e:Fin W≃ Fin m× zb M)(hm:0< m)(l:zC (Fin W) N m)(z0:Fin W→Bool)(c:Cls M W m): ∀x∈zr M e l z0 c,x.1< N:=by
 have hA:∀i q,i< m→ l.vA i q< N:=λ i q hi↦(l.bA i q).2.trans_le (l.ltN i hi)
 have hB:∀i q,i< m→ l.vB i q< N:=λ i q hi↦(l.bB i q).2.trans_le (l.ltN i hi)
 have hM:∀i q,i< m→ l.vM i q< N:=λ i q hi↦by
  have:=(l.bM i q).2;have:=l.h23 i;have:=l.h31 i;have:=l.ltN i hi;omega
 have hb:∀i,i< m→ l.vb i< N:=λ i hi↦by
  have:=(l.bb i).2;have:=l.h31 i;have:=l.ltN i hi;omega
 have h1:m - 1< m:=by omega
 intro x hx;cases c with
 | cpA i q c s=>
  have hi:=i.isLt;simp only[zr]at hx
  split_ifs at hx<;>simp only[Qe,Qc,Qd]at hx <;>
   rcases hx with rfl|rfl|rfl<;>first|exact hb _ (by omega)|exact hM _ _ (by omega)|exact hA _ _ (by omega)
 | cpB i q c s=>
  have hi:=i.isLt;simp only[zr]at hx
  split_ifs at hx<;>simp only[Qe,Qc,Qd]at hx <;>
   rcases hx with rfl|rfl|rfl<;>first|exact hb _ (by omega)|exact hM _ _ (by omega)|exact hB _ _ (by omega)
 | ini q=>
  simp only[zr,Wm]at hx;subst hx;exact hA _ _ hm
 | acc q=>
  simp only[zr]at hx;split_ifs at hx<;>simp only[Qe,Qc,Qd]at hx
  ·subst hx;exact hB _ _ hm
  ·rcases hx with rfl|rfl<;>exact hb _ hm
 | stp p s1 s2 s3 τ=>
  simp only[zr,QP]at hx;rcases hx with (hx|hx)|hx
  ·split_ifs at hx<;>simp only[Qe,Qc,Qd]at hx
   ·subst hx;exact hA _ _ h1
   ·rcases hx with rfl|rfl<;>exact hb _ hm
  ·split_ifs at hx<;>simp only[Qe,Qc,Qd]at hx
   ·subst hx;exact hA _ _ h1
   ·rcases hx with rfl|rfl<;>exact hb _ hm
  ·simp only[Qe,Qc,Qd]at hx;rcases hx with rfl|rfl
   ·exact hA _ _ h1
   ·exact hB _ _ h1
lemma YW (M:Machine){W m N:ℕ}(e:Fin W≃ Fin m× zb M)(l:zC (Fin W) N m)(z0:Fin W→Bool)(c:Cls M W m)(j:ℕ)(h1:(j,true)∈zr M e l z0 c)(h2:(j,false)∈zr M e l z0 c):j=l.vb 0:=by
 cases c with
 | cpA i q c s=>
  have a1:=l.bb (i.val+1);have a2:=l.bM (i.val+1) q;have a3:=l.bA (i.val+1) q;have a4:=l.bA i.val q;have a5:=l.h12 (i.val+1);have a6:=l.h23 (i.val+1);simp only[zr]at h1 h2
  split_ifs at h1 h2<;>simp only[Qe,Qc,Qd,Prod.mk.injEq]at h1 h2 <;>
   rcases h1 with ⟨h1,ha⟩|⟨h1,ha⟩|⟨h1,ha⟩ <;>
   rcases h2 with ⟨h2,hb⟩|⟨h2,hb⟩|⟨h2,hb⟩ <;>
   first|exact h1|omega|exact absurd (ha.trans hb.symm) (by simp)
 | cpB i q c s=>
  have a1:=l.bb (i.val+1);have a2:=l.bM (i.val+1) q;have a3:=l.bB (i.val+1) q;have a4:=l.bB i.val q;have a5:=l.h12 (i.val+1);have a6:=l.h23 (i.val+1);simp only[zr]at h1 h2
  split_ifs at h1 h2<;>simp only[Qe,Qc,Qd,Prod.mk.injEq]at h1 h2 <;>
   rcases h1 with ⟨h1,ha⟩|⟨h1,ha⟩|⟨h1,ha⟩ <;>
   rcases h2 with ⟨h2,hb⟩|⟨h2,hb⟩|⟨h2,hb⟩ <;>
   first|exact h1|omega|exact absurd (ha.trans hb.symm) (by simp)
 | ini q=>simp[zr]at h1 h2;simp_all
 | acc q=>
  simp only[zr]at h1 h2;split_ifs at h1 h2<;>simp_all
 | stp p s1 s2 s3 τ=>
  simp only[zr,QP]at h1
  have he:j=l.vb 0∨(j=l.vB (m-1) (e.symm (p,τ))∧decide (yK M s1 s2 s3=τ)=true):=by
   rcases h1 with (h1|h1)|h1
   ·split_ifs at h1<;>simp at h1;exact .inl h1
   ·split_ifs at h1<;>simp at h1;exact .inl h1
   ·simp at h1;exact .inr (by simpa using h1)
  rcases he with h|⟨hj,hd⟩
  ·exact h
  simp only[zr,QP,hd]at h2;have hc:∀q,j≠l.vA (m-1) q:=λ q h↦l.iAB (m-1) q _ (h▸hj)
  rcases h2 with (h2|h2)|h2
  ·split_ifs at h2<;>simp only[Qe,Qc,Qd,Prod.mk.injEq]at h2
   ·exact absurd h2.1 (hc _)
   ·rcases h2 with h2|h2<;>exact h2.1
  ·split_ifs at h2<;>simp only[Qe,Qc,Qd,Prod.mk.injEq]at h2
   ·exact absurd h2.1 (hc _)
   ·rcases h2 with h2|h2<;>exact h2.1
  ·simp only[Qe,Qc,Qd,Prod.mk.injEq]at h2;rcases h2 with h2|h2
   ·exact absurd h2.1 (hc _)
   ·exact absurd h2.2 (by simp)
def YG (M:Machine){W m N:ℕ}(e:Fin W≃ Fin m× zb M)(l:zC (Fin W) N m)(z0:Fin W→Bool)(c:Cls M W m)(j:Fin N)(b:Bool):Prop:=
 (j.val,b)∈zr M e l z0 c
lemma jS (M:Machine){W m N:ℕ}(e:Fin W≃ Fin m× zb M)(hm:0< m)(hW:0< W)(l:zC (Fin W) N m)(z0:Fin W→Bool)(c:Cls M W m)(j:Fin N)(hj:j.val+1=N): ¬(YG M e l z0 c j true∧YG M e l z0 c j false):=by
 rintro⟨h1,h2⟩;have h:=YW M e l z0 c j.val h1 h2;have a1:=(l.bb 0).2;have a2:=l.bA 0 ⟨0,hW⟩;have a3:=l.ltN 0 hm;omega
lemma jG (M:Machine){w:List Bool}{t S:ℕ}{c:Configuration M}(h:Halted M w t c)(hb:∀s,s≤ t→∀c':Configuration M,run M w s=some c'→ c'.2.natAbs≤ S){W m o N:ℕ}(e:Fin W≃ Fin m× zb M)(ho:S≤ o)(hm:o+ S+ w.length< m)(hT:Fintype.card (zb M)*(2*S+ w.length+1)≤ m - 1)(l:zC (Fin W) N m)(a:ℕ→Bool): QT N (zbB (YG M e l (y0 M e o (zd M w)))) N a↔M.accept c.1.q=true:=by
 refine Yr M h hb e ho hm hT l _ (λ a↦?_) a
 rw[←zay];unfold zbB YG;refine WK λ c↦?_
 constructor
 ·rintro⟨j,hj⟩;exact⟨_,hj,rfl⟩
 ·rintro⟨⟨i,b⟩,hx,ha⟩;have hi:=zbi M e (by omega) l _ c _ hx
  refine⟨⟨i,hi⟩,?_⟩;simp only at ha;rw[ha];exact hx
lemma jV (M:Machine){w:List Bool}{t S:ℕ}{c:Configuration M}(h:Halted M w t c)(hb:∀s,s≤ t→∀c':Configuration M,run M w s=some c'→ c'.2.natAbs≤ S){W m o:ℕ}(e:Fin W≃ Fin m× zb M)(ho:S≤ o)(hm:o+ S+ w.length< m)(hT:Fintype.card (zb M)*(2*S+ w.length+1)≤ m - 1)(hW:0< W)(hm0:0< m){L U n:ℕ}(hL:8*(W*m)+0+5<L)(hU:U%2=1)(hc:Nat.card (HV (8*(W*m)+0) L (Cls M W m))< U+ L)(G:SimpleGraph (Fin n))(ev:(Fin U ⊕ HV (8*(W*m)+0) L (Cls M W m))≃ Fin n)(hG:∀x y,G.Adj (ev x) (ev y)↔ BH U (HA (YG M e (zh W m 0 hW hm0) (y0 M e o (zd M w)))) x y): graphCode G ++ unary (U+ L)∈language true↔M.accept c.1.q=true:=by
 haveI:=jj M W m;have ha:0< W*m:=W4 hW hm0
 have h1:=jT hL (jS M e hm0 hW (zh W m 0 hW hm0) _)
  (by omega) (by omega) hU hc G ev hG (λ _↦false)
 rw[zF,←jG M h hb e ho hm hT (zh W m 0 hW hm0) (λ _↦false)]
 exact⟨λ h2↦h1.2.1 h2.2,λ h2↦⟨h1.1,h1.2.2 h2⟩⟩
lemma jW (M:Machine){w:List Bool}{t S:ℕ}{c:Configuration M}(h:Halted M w t c)(hb:∀s,s≤ t→∀c':Configuration M,run M w s=some c'→ c'.2.natAbs≤ S){W m o:ℕ}(e:Fin W≃ Fin m× zb M)(ho:S≤ o)(hm:o+ S+ w.length< m)(hT:Fintype.card (zb M)*(2*S+ w.length+1)≤ m - 1)(hW:0< W)(hm0:0< m){L U n:ℕ}(hL:8*(W*m)+1+5<L)(hU:L+1≤ U)(G:SimpleGraph (Fin n))(ev:Option (Fin U ⊕ HV (8*(W*m)+1) L (Cls M W m))≃ Fin n)(hG:∀x y,G.Adj (ev x) (ev y)↔ KH U (HA (YG M e (zh W m 1 hW hm0) (y0 M e o (zd M w)))) x y): graphCode G ++ unary (L+1)∈language false↔M.accept c.1.q=true:=by
 haveI:=jj M W m
 have h1:=jU hL (jS M e hm0 hW (zh W m 1 hW hm0) _)
  (by omega) hU G ev hG (λ _↦false)
 rw[zF,←jG M h hb e ho hm hT (zh W m 1 hW hm0) (λ _↦false)]
 exact⟨λ h2↦h1.2.1 h2.2,λ h2↦⟨h1.1,h1.2.2 h2⟩⟩
lemma zau {ι A:Type}{σ:ι→ Type}(f:∀i,σ i→A→σ i)(l:List A): ∀(u:∀i,σ i),l.foldl (λ (u:∀i,σ i) a↦λ i↦f i (u i) a) u = λ i↦l.foldl (f i) (u i):=by
 induction l with
 | nil=>intro u;rfl
 | cons a l ih=>intro u;rw[Wb,ih];rfl
lemma za.toFun {A ι:Type}{R:ℕ}[Finite ι](f:List A→(Fin R→ℕ)→Option ι)(h:∀i,za (λ x p↦f x p=some i)): ∃(σ:Type)(_:Finite σ)(s0:σ)(step:σ→A×(Fin R→Bool)→σ)(out:σ→Option ι),∀x p,(∀r,p r< x.length)→ out ((zc p 0 x).foldl step s0)=f x p:=by
 classical
 choose σ i1 s0 st acc H using h
 haveI:=i1
 refine⟨∀i,σ i,inferInstance,s0,λ u a↦λ i↦st i (u i) a,
  λ u↦if hx:∃i,acc i (u i)=true then some hx.choose else none,λ x p hp↦?_⟩
 rw[zau]
 beta_reduce
 split_ifs with hx
 ·exact((H _ x p hp).1 hx.choose_spec).symm
 ·cases hf:f x p with
  | none=>rfl
  | some i=>exact absurd ⟨i,(H i x p hp).2 hf⟩ hx
lemma jX {R:ℕ}(m:ℕ)(hm:0< m)(k:ℕ)(r:Fin R):dig m k r< m:=
 Q8 _ hm
lemma yL (m:ℕ)(hm:0< m):∀(R:ℕ)(p:Fin R→ℕ),(∀r,p r< m) →∃k,k< m^R∧∀r,dig m k r=p r:=by
 intro R
 induction R with
 | zero=>intro p _;exact⟨0,by simp,λ r↦r.elim0⟩
 | succ R ih=>
  intro p hp;obtain⟨k,hk,hd⟩:=ih (λ r↦p r.succ) (λ r↦hp _)
  refine⟨p 0+ m* k,?_,?_⟩
  ·have h0:=hp 0
   calc p 0+ m* k< m+ m* k:=by omega
    _=m*(k+1):=by ring
    _≤ m* m^R:=Qk m hk
    _=m^(R+1):=by ring
  ·intro r;refine Fin.cases ?_ (λ r↦?_) r
   ·simp[dig,QF (hp 0)]
   ·rw[←hd r];unfold dig
    rw[Xh,pow_succ',←Wp,Nat.add_mul_div_left _ _ hm,
     Q5 (hp 0),QW]
lemma yz (m:ℕ)(hm:0< m):∀(R k k':ℕ),k< m^R→ k'< m^R →(∀r:Fin R,dig m k r=dig m k' r)→ k=k':=by
 intro R
 induction R with
 | zero=>intro k k' h h' _;simp at h h';omega
 | succ R ih=>
  intro k k' h h' hd;have h0:k%m=k'%m:=by simpa [dig]using hd 0
  have hq:k/m=k'/m:=by
   refine ih _ _ ?_ ?_ (λ r↦?_)
   ·rw[XI hm,←WZ];exact h
   ·rw[XI hm,←WZ];exact h'
   ·have:=hd r.succ;unfold dig at this ⊢;rw[Wp,Wp,←pow_succ'];simpa using this
  rw[←Ww k m,←Ww k' m,h0,hq]
lemma zK {β:Type}(f:ℕ→Option β)(a b:ℕ): (List.range (a*b)).filterMap f = (List.range a).flatMap (λ i↦(List.range b).filterMap (λ j↦f (i*b+j))):=by
 induction a with
 | zero=>simp
 | succ a ih=>
  rw[QA,List.range_add,WY,ih,Xk,
   XS,List.filterMap_map]
  simp
lemma jg {β:Type}(B:ℕ)(hB:0< B)(c:Prop)[Decidable c](b:β): (List.range B).filterMap (λ j↦if c∧j=0 then some b else none)=if c then [b] else []:=by
 obtain⟨B,rfl⟩:∃k,B=k+1:=⟨B-1,by omega⟩
 rw[XD,W9,List.filterMap_map]
 have:(List.range B).filterMap ((λ j↦if c∧j=0 then some b else none) ∘ Nat.succ)=[]:=by
  rw[Xu];intro a _;simp
 by_cases h:c<;>simp[h]at this ⊢
lemma Y4 {V:Type}(D:ℕ→Option V)(Thr:V→Prop)[DecidablePred Thr](l:List ℕ): l.flatMap (λ i↦if(∃x,D i=some x∧Thr x) then [true] else []) = List.replicate ((l.filterMap D).filter (λ x↦decide (Thr x))).length true:=by
 classical
 induction l with
 | nil=>rfl
 | cons a t ih=>
  rw[Wq,W9,ih];cases h:D a with
  | none=>simp
  | some x=>by_cases hx:Thr x<;>simp[hx,WA]
lemma zav {V:Type}(D:ℕ→Option V)(g:V→V→Bool)(l l':List ℕ):
  l.flatMap (λ i↦l'.filterMap (λ j↦match D i,D j with
   | some x,some y=>some (g x y)|_,_=>none)) =
   (l.filterMap D).flatMap (λ x↦(l'.filterMap D).map (g x)):=by
 induction l with
 | nil=>rfl
 | cons a t ih=>
  rw[Wq,W9,ih];cases h:D a with
  | none=>simp
  | some x=>
   simp only[Wq];congr 1;rw[List.map_filterMap];congr 1;funext j;cases D j<;>rfl
lemma zao {V:Type}(B:ℕ)(hB:0< B)(D:ℕ→Option V)(Adj:V→V→Prop)(Thr:V→Prop)(hD:∀i,B≤ i→ D i=none)(hinj:∀i j v,D i=some v→ D j=some v→ i=j)(hsurj:∀v,∃i,D i=some v)(hsymm:∀u v,Adj u v→ Adj v u)(hirr:∀u,¬Adj u u)(P:ℕ)(F:ℕ→ℕ→ℕ→Option Bool)(h0:∀i j,i< B→ j< B→(F 0 i j=some true↔(∃x,D i=some x)∧j=0))(h0':∀i j,i< B→ j< B→F 0 i j≠some false)(h1:∀i j,i< B→ j< B→(F 1 i j=some false↔i=0∧j=0))(h1':∀i j,i< B→ j< B→F 1 i j≠some true)(h2:∀i j,i< B→ j< B→(F 2 i j=some true↔∃x y,D i=some x∧D j=some y∧Adj x y))(h2':∀i j,i< B→ j< B→(F 2 i j=some false↔∃x y,D i=some x∧D j=some y∧¬Adj x y))(h3:∀i j,i< B→ j< B→(F 3 i j=some true↔(∃x,D i=some x∧Thr x)∧j=0))(h3':∀i j,i< B→ j< B→F 3 i j≠some false)(h4:∀i j,i< B→ j< B→(F 4 i j=some false↔i=0∧j=0))(h4':∀i j,i< B→ j< B→F 4 i j≠some true)(h5:∀ph i j,5≤ ph→ i< B→ j< B→F ph i j=none)(hP:5≤ P): ∃(n:ℕ)(G:SimpleGraph (Fin n))(ev:V≃ Fin n),(∀x y,G.Adj (ev x) (ev y)↔Adj x y)∧(List.range P).flatMap (λ ph↦(List.range B).flatMap (λ i↦(List.range B).filterMap (F ph i))) = graphCode G ++ unary (Nat.card {x // Thr x}):=by
 classical
 have opt:∀(o o':Option Bool),(o=some true↔o'=some true)→(o=some false↔o'=some false) →
   o=o':=by decide
 set vs:=(List.range B).filterMap D with hf
 have ha:vs.Nodup:=List.nodup_range.filterMap (λ a a' b h h'↦hinj a a' b h h')
 have hb:∀v,v∈vs:=by
  intro v;obtain⟨i,hi⟩:=hsurj v;refine Xe.2 ⟨i,Q6.2 ?_,hi⟩;by_contra h;rw[hD i (by omega)]at hi;cases hi
 let ev0:=List.Nodup.getEquivOfForallMemList vs ha hb
 let G:SimpleGraph (Fin vs.length):=
  { Adj:=λ u v↦Adj (ev0 u) (ev0 v),symm:=⟨λ u v h↦hsymm _ _ h⟩,loopless:=⟨λ u h↦hirr _ h⟩ }
 refine⟨vs.length,G,ev0.symm,λ x y↦by simp[G],?_⟩
 have cong:∀ph (g:ℕ→ℕ→Option Bool),(∀i j,i< B→ j< B→F ph i j=g i j) →
   (List.range B).flatMap (λ i↦(List.range B).filterMap (F ph i)) =
   (List.range B).flatMap (λ i↦(List.range B).filterMap (g i)):=by
  intro ph g hg
  refine Xf (λ i hi↦?_)
  exact Wv (λ j hj↦hg i j (Q6.1 hi) (Q6.1 hj))
 have tr:∀(T:V→Prop),(List.range B).flatMap (λ i↦(List.range B).filterMap
   (λ j↦if(∃x,D i=some x∧T x)∧j=0 then some true else none)) =
   List.replicate (vs.filter (λ x↦decide (T x))).length true:=by
  intro T
  simp only[jg B hB];exact Y4 D T _
 have fl:(List.range B).flatMap (λ i↦(List.range B).filterMap
   (λ j↦if i=0∧j=0 then some false else none))=[false]:=by
  simp only[jg B hB]
  obtain⟨B,rfl⟩:∃k,B=k+1:=⟨B-1,by omega⟩
  rw[XD,Wq,List.flatMap_map];simp
 have e0:(List.range B).flatMap (λ i↦(List.range B).filterMap (F 0 i)) =
   List.replicate vs.length true:=by
  refine((cong 0 _ ?_).trans (tr (λ _↦True))).trans (by congr 1;simp)
  intro i j hi hj;exact opt _ _ (by rw[h0 i j hi hj];simp) (by simp[h0' i j hi hj])
 have e1:=(cong 1 (λ i j↦if i=0∧j=0 then some false else none)
  (λ i j hi hj↦opt _ _ (by simp[h1' i j hi hj]) (by rw[h1 i j hi hj];simp))).trans fl
 have e4:=(cong 4 (λ i j↦if i=0∧j=0 then some false else none)
  (λ i j hi hj↦opt _ _ (by simp[h4' i j hi hj]) (by rw[h4 i j hi hj];simp))).trans fl
 have e3:=(cong 3 (λ i j↦if(∃x,D i=some x∧Thr x)∧j=0 then some true else none)
  (λ i j hi hj↦opt _ _ (by rw[h3 i j hi hj];exact⟨λ h↦Qp h,λ h↦by by_contra h';rw[Qn h']at h;cases h⟩) (by simp[h3' i j hi hj]))).trans (tr Thr)
 have e2:=(cong 2 (λ i j↦match D i,D j with
   | some x,some y=>some (decide (Adj x y))|_,_=>none)
  (λ i j hi hj↦opt _ _ (by rw[h2 i j hi hj];cases D i<;>cases D j<;>simp)
   (by rw[h2' i j hi hj];cases D i<;>cases D j<;>simp))).trans (zav D (λ x y↦decide (Adj x y)) _ _)
 obtain⟨P,rfl⟩:∃k,P=5+ k:=⟨P-5,by omega⟩
 have e5:(List.map (λ x↦5+ x) (List.range P)).flatMap (λ ph↦(List.range B).flatMap
    (λ i↦(List.range B).filterMap (F ph i)))=[]:=by
  rw[Xz];intro ph hc
  obtain⟨y,_,rfl⟩:=QS.1 hc;rw[Xz];intro i hi;rw[Xu];intro j hj;exact h5 _ _ _ (by omega) (Q6.1 hi) (Q6.1 hj)
 have hd:Nat.card {x // Thr x}=(vs.filter (λ x↦decide (Thr x))).length:=by
  have:Nat.card {x // Thr x}=Nat.card {x // x∈(vs.filter (λ x↦decide (Thr x))).toFinset}:=
   W5 (Equiv.subtypeEquivRight (λ x↦by simp[hb x]))
  rw[this,WL,Fintype.card_coe,Xn (ha.filter _)]
 have he:(List.ofFn (λ u:Fin vs.length↦List.ofFn (λ v:Fin vs.length↦decide (G.Adj u v)))).flatten
   = vs.flatMap (λ x↦vs.map (λ y↦decide (Adj x y))):=by
  have hm:∀{γ:Type}(g:V→γ),List.ofFn (λ v:Fin vs.length↦g (ev0 v))=vs.map g:=by
   intro γ g
   conv_rhs=>rw[←List.ofFn_getElem (xs:=vs),List.map_ofFn]
   rfl
  rw[List.flatMap_def,←hm]
  congr 2;funext u;rw[←hm]
 rw[List.range_add,XS,e5,Wx]
 have r5:List.range 5=[0,1,2,3,4]:=rfl;rw[r5];simp only[Wq,List.flatMap_nil,Wx];rw[e0,e1,e2,e3,e4,hd];unfold graphCode unary;rw[←he];simp only[Wr]
lemma zQ.seq {Γ Λ₁ Λ₂:Type}[Inhabited Γ][Inhabited Λ₁][Inhabited Λ₂]{δ₁:TM0.Machine Γ Λ₁}{δ₂:TM0.Machine Γ Λ₂}{T₁ T₂:ℕ}{tp tp₁ tp₂:Tape Γ}{q₁:Λ₁}{q₂:Λ₂}(h1:zQ δ₁ T₁ default tp q₁ tp₁)(hh:δ₁ q₁ tp₁.head=none)(h2:zQ δ₂ T₂ default tp₁ q₂ tp₂): zQ (yQ δ₁ δ₂) (T₁+1+ T₂) default tp (.inl q₂) tp₂:=by
 intro h;obtain⟨h',t₁,hb,e1⟩:=h1 h;obtain⟨ha,t₂,hc,e2⟩:=h2 h';refine⟨ha,t₁+1+ t₂,by omega,?_⟩
 have:=yi δ₁ δ₂ t₁ t₂ _ _ e1 hh;exact this.trans (congrArg (Option.map (yd (Λ₁:=Λ₁))) e2)
lemma jo {A:Type}{R:ℕ}(p:Fin R→ℕ)(a b:List A):∀i,zc p i (a ++ b)=zc p i a ++ zc p (i+ a.length) b:=by
 induction a with
 | nil=>intro i;rfl
 | cons x t ih=>intro i;simp[zc,ih,Nat.add_assoc,QJ 1]
lemma yC {Γ:Type}[Inhabited Γ](a b:List Γ):∀L:ListBlank Γ,zm L (a ++ b)=zm (zm L a) b:=by
 induction a with
 | nil=>intro L;rfl
 | cons x t ih=>intro L;exact ih _
/-! ## Padding the input (`zs`, `S0M`), the polynomial time bound (`Ys`) and two-stage maps (`zal`) -/

inductive S0 (c0:ℕ):Type
 | go (first odd:Bool)
 | mvgo (odd:Bool)
 | pad (first:Bool)(k:Fin (c0+2))
 | mvpad (k:Fin (c0+2))
 | back
 | done
lemma j0 (c0:ℕ):Finite (S0 c0):=by
 let f:S0 c0→(Bool×Bool) ⊕ Bool ⊕ (Bool× Fin (c0+2)) ⊕ (Fin (c0+2)) ⊕ Bool:=λ v↦
  match v with
  | .go a b => .inl (a,b)
  | .mvgo a => .inr (.inl a)
  | .pad a b => .inr (.inr (.inl (a,b)))
  | .mvpad a => .inr (.inr (.inr (.inl a)))
  | .back => .inr (.inr (.inr (.inr true)))
  | .done => .inr (.inr (.inr (.inr false)))
 apply QR f
 intro u v h;cases u<;>cases v<;>simp_all[f]
def zaf (c0:ℕ)(odd:Bool):Fin (c0+2):=
 if odd=decide (c0%2=1) then⟨c0+1,by omega⟩ else⟨c0,by omega⟩
def S0M {Γ A:Type}{R:ℕ}(c0:ℕ)[Inhabited Γ][Inhabited (S0 c0)](rd:Γ→Option A)(pd:A)(enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool))): TM0.Machine Γ (S0 c0):=λ q c↦
 match q with
 | .go first odd=>(match rd c with
  | some a=>some (.mvgo (!odd),.write (enc (a,λ _↦first)))
  | none=>some (.pad first (zaf c0 odd),.write c))
 | .mvgo odd=>some (.go false odd,.move .right)
 | .pad first k=>if k.val=0 then some (.back,.move .left)
   else some (.mvpad ⟨k.val-1,by omega⟩,.write (enc (pd,λ _↦first)))
 | .mvpad k=>some (.pad false k,.move .right)
 | .back=>(match dec c with
  | some _=>some (.back,.move .left)
  | none=>some (.done,.move .right))
 | .done=>none
lemma zca {Γ A:Type}{R:ℕ}(c0:ℕ)[Inhabited Γ][Inhabited (S0 c0)](rd:Γ→Option A)(pd:A)(enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool)))(hrd:rd default=none)(w:List Γ)(v:List A)(hw:w.map rd=v.map some):∀(i:ℕ)(odd:Bool)(L:ListBlank Γ),zQ (S0M c0 rd pd enc dec) (2*v.length+1) (.go (decide (0=i)) odd) (tpL L w) (.pad (decide (0=i+ v.length)) (zaf c0 (if v.length%2=0 then odd else !odd))) (tpL (zm L ((zc (λ _↦0) i v).map enc)) []):=by
 induction v generalizing w with
 | nil=>
  intro i odd L;have:w=[]:=by simpa using hw
  subst this
  have h:=ym (δ:=S0M c0 rd pd enc dec) (q := .go (decide (0=i)) odd)
   (q' := .pad (decide (0=i)) (zaf c0 odd)) (a:=default) (b:=default)
   (by simp[S0M,hrd]) L []
  have e:tpL L [default]=tpL L []:=zk L []
  rw[e]at h;simpa [zc,zm]using h
 | cons a v ih=>
  intro i odd L
  obtain⟨c,w,rfl⟩:∃c t,w=c :: t:=by
   cases w with
   | nil=>simp at hw
   | cons c t=>exact⟨c,t,rfl⟩
  simp only[QN,List.cons.injEq]at hw
  have h1:=ym (δ:=S0M c0 rd pd enc dec) (q := .go (decide (0=i)) odd)
   (q' := .mvgo (!odd)) (a:=c) (b:=enc (a,λ _↦decide (0=i)))
   (by simp[S0M,hw.1]) L w
  have h2:=z1 (δ:=S0M c0 rd pd enc dec) (q := .mvgo (!odd))
   (q' := .go false (!odd)) (a:=enc (a,λ _↦decide (0=i))) (by simp[S0M]) L w
  have h3:=ih w hw.2 (i+1) (!odd) (L.cons (enc (a,λ _↦decide (0=i))))
  have e:decide (0=i+1)=false:=by simp
  rw[e]at h3;have h4:=(h1.trans (h2.trans h3)).mono (T':=2*(a :: v).length+1) (by simp only[QL];omega)
  have e2:(if v.length%2=0 then !odd else !!odd)=(if(a::v).length%2=0 then odd else !odd):=by
   simp only[QL,WV];split_ifs<;>first|rfl|omega
  have e3:i+1+ v.length=i+(a::v).length:=by simp only[QL];omega
  rw[e2,e3]at h4;exact h4
lemma zbJ {Γ A:Type}{R:ℕ}(c0:ℕ)[Inhabited Γ][Inhabited (S0 c0)](rd:Γ→Option A)(pd:A)(enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool))): ∀(n:ℕ)(hn:n<c0+2)(i:ℕ)(L:ListBlank Γ),zQ (S0M c0 rd pd enc dec) (2*n) (.pad (decide (0=i)) ⟨n,hn⟩) (tpL L []) (.pad (decide (0=i+n)) ⟨0,by omega⟩) (tpL (zm L ((zc (λ _↦0) i (List.replicate n pd)).map enc)) []):=by
 intro n
 induction n with
 | zero=>intro hn i L;exact zQ.refl _ _ _
 | succ n ih=>
  intro hn i L
  have h1:=ym (δ:=S0M c0 rd pd enc dec) (q := .pad (decide (0=i)) ⟨n+1,hn⟩)
   (q' := .mvpad ⟨n,by omega⟩) (a:=default) (b:=enc (pd,λ _↦decide (0=i)))
   (by simp[S0M]) L []
  have h2:=z1 (δ:=S0M c0 rd pd enc dec) (q := .mvpad ⟨n,by omega⟩)
   (q' := .pad false ⟨n,by omega⟩) (a:=enc (pd,λ _↦decide (0=i))) (by simp[S0M]) L []
  have h3:=ih (by omega) (i+1) (L.cons (enc (pd,λ _↦decide (0=i))))
  have e:decide (0=i+1)=false:=by simp
  rw[e]at h3;have h4:=(h1.trans (h2.trans h3)).mono (T':=2*(n+1)) (by omega)
  have e3:i+1+n=i+(n+1):=by omega
  have e4:tpL L [default]=tpL L []:=zk L [];rw[e3,e4]at h4;exact h4
lemma yT {Γ:Type}[Inhabited Γ]: (ListBlank.mk ([]:List Γ)).cons default=ListBlank.mk []:=by
 rw[ListBlank.cons_mk];exact(Quotient.sound' (Qq ⟨1,rfl⟩):ListBlank.mk ([]:List Γ)=ListBlank.mk [default]).symm
lemma zaM {Γ A:Type}{R:ℕ}(c0:ℕ)[Inhabited Γ][Inhabited (S0 c0)](rd:Γ→Option A)(pd:A)(enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool)))(hrd:rd default=none)(hde:∀x,dec (enc x)=some x)(hd0:dec default=none)(w:List Γ)(v:List A)(hw:w.map rd=v.map some): zQ (S0M c0 rd pd enc dec) (4*v.length+4*c0+10) (.go true false) (tpL (ListBlank.mk []) w) .done (tpL ((ListBlank.mk []).cons default) ((zc (λ _↦0) 0 (v ++ List.replicate (zaf c0 (decide (v.length%2=1))).val pd)).map enc)):=by
 have h1:=zca c0 rd pd enc dec hrd w v hw 0 false (ListBlank.mk []);set k:=zaf c0 (decide (v.length%2=1)) with hk
 have ek:zaf c0 (if v.length%2=0 then false else !false)=k:=by
  rw[hk];congr 1;rcases WG v.length with h|h<;>simp[h]
 rw[ek]at h1
 have h2:=zbJ c0 rd pd enc dec k.val k.isLt (0+v.length)
  (zm (ListBlank.mk []) ((zc (λ _↦0) 0 v).map enc))
 rw[←yC,←QB,←jo]at h2
 set ar:=(zc (λ _↦0) 0 (v ++ List.replicate k.val pd)).map enc with hb
 have h3:=yA (δ:=S0M c0 rd pd enc dec) (q := .back) (ListBlank.mk []) default ar
  (by
   intro a ha;obtain⟨x,_,rfl⟩:=QS.1 ha;simp[S0M,hde])
  (.pad (decide (0=0+ v.length+ k.val)) ⟨0,by omega⟩) default [] (by simp[S0M])
 rw[yT,show tpL (zm (ListBlank.mk []) ar) [default]=tpL (zm (ListBlank.mk []) ar) []
  from zk _ []]at h3
 have h4:=z1 (δ:=S0M c0 rd pd enc dec) (q := .back) (q' := .done) (a:=default)
  (by simp[S0M,hd0]) (ListBlank.mk []) (ar ++ [default])
 rw[zk]at h4
 have hl:ar.length=v.length+ k.val:=by
  rw[hb,Wa,zy,QC,WX]
 have:=k.isLt
 exact(h1.trans (h2.trans (h3.trans h4))).mono (by omega)
def jy {Γ:Type}[Inhabited Γ]:TM0.Machine Γ (Fin 4):=λ q _↦
 if q=0 then some (1,.move .left) else if q=1 then some (2,.write default)
 else if q=2 then some (3,.move .right) else none
lemma zai {Γ:Type}[Inhabited Γ](L:ListBlank Γ)(a:Γ)(R:List Γ): zQ (jy (Γ:=Γ)) 3 default (tpL L (a :: R)) 3 (tpL (L.tail.cons default) (a :: R)):=by
 have h1:=Yu (δ:=jy (Γ:=Γ)) (q:=0) (q':=1) (a:=a) (by simp[jy]) L.tail L.head R
 rw[ListBlank.cons_head_tail]at h1
 have h2:=ym (δ:=jy (Γ:=Γ)) (q:=1) (q':=2) (a:=L.head) (b:=default) (by simp[jy])
  L.tail (a :: R)
 have h3:=z1 (δ:=jy (Γ:=Γ)) (q:=2) (q':=3) (a:=default) (by simp[jy])
  L.tail (a :: R)
 exact(h1.trans (h2.trans h3))
lemma jM {A:Type}{R:ℕ}(g:ℕ→A):∀(n i:ℕ),zc (R:=R) (λ _↦0) i ((List.range' i n).map g) =
   (List.range' i n).map (λ k↦(g k,λ _↦decide (0=k))):=by
 intro n
 induction n with
 | zero=>intro i;rfl
 | succ n ih=>intro i;simp[WN,zc,ih (i+1)]
lemma Yn {Γ A σ:Type}{R:ℕ}[Inhabited Γ][Inhabited (ESt Γ σ R)](enc:A×(Fin R→Bool)→Γ)(dec:Γ→Option (A×(Fin R→Bool)))(s0:σ)(step:σ→A×(Fin R→Bool)→σ)(emit:σ→Option Γ)(hde:∀x,dec (enc x)=some x)(hd0:dec default=none)(hem:∀s d,emit s=some d→ dec d=none∧d≠default)(x:List A)(hx:x≠[])(L:ListBlank Γ)(E0:Fin R→Bool):∃L',zQ (zl enc dec s0 step emit) ((x.length^R)*(5*x.length+2*x.length^R+9)) (.fwd s0 E0) (tpL (L.cons default) ((zc (λ _↦0) 0 x).map enc)) .fin (tpL L' ((List.range (x.length^R)).filterMap (λ k↦emit ((zc (dig (R:=R) x.length k) 0 x).foldl step s0)))):=by
 have hp:0< x.length^R:=QX (WB.2 hx);obtain⟨L',h⟩:=zbq enc dec s0 step emit hde hd0 hem x hx L default hd0 (x.length^R-1) 0 E0 (by omega)
 refine⟨L',?_⟩;have e:dig (R:=R) x.length 0=λ _↦0:=by funext r;simp[dig]
 rw[e,show x.length^R - 1+1=x.length^R by omega]at h
 simpa using h
def zs (c0:ℕ)(w:List Bool):List (Option Bool):=
 w.map some ++ List.replicate (zaf c0 (decide (w.length%2=1))).val none
def jk {A:Type}{R1:ℕ}(c0:ℕ)(f1:List (Option Bool)→(Fin R1→ℕ)→A)(w:List Bool):List A:=
 (List.range ((zs c0 w).length^R1)).map (λ k↦f1 (zs c0 w) (dig (zs c0 w).length k))
lemma zo (c0:ℕ)(w:List Bool):w.length+ c0≤(zs c0 w).length∧(zs c0 w).length≤ w.length+ c0+1∧(zs c0 w).length%2=1:=by
 unfold zs zaf;rw[QC,Wa,WX];split_ifs with h<;>(rw[decide_eq_decide]at h;simp only[];omega)
lemma Ys (c0 R1 R2 n l m T:ℕ)(hl:l≤n+ c0+1)(hm:m=l^R1)(hT:T≤(4*n+4*c0+10)+1+(l^R1*(5*l+2*l^R1+9)+1+(3+1+ m^R2*(5*m+2*m^R2+9)))): T≤ polynomial (60*(c0+10)^((R1+1)*(R2+1)*2)) ((R1+1)*(R2+1)*2) n:=by
 set y:=(c0+10)*(n+1) with hy
 have hc:l≤ y:=by rw[hy];nlinarith
 have hh:4*n+4*c0+10≤4*y:=by rw[hy];nlinarith
 have ha:1≤ y:=by rw[hy];nlinarith
 set z:=y^(R1+1) with hz
 have hb:1≤ z:=Nat.one_le_pow _ _ ha;have hi:y≤ z:=by rw[hz];exact Wk (by omega) _
 have hd:l^R1≤ z:=(Wz hc _).trans (W3 ha (by omega))
 set q:=z^(R2+1) with hq
 have he:z≤ q:=by rw[hq];exact Wk (by omega) _
 have hf:m^R2≤ q:=by
  rw[hm];exact(Wz hd _).trans (W3 hb (by omega))
 have hg:1≤ q:=hb.trans he
 have a1:l^R1*(5*l+2*l^R1+9)≤ q*(16*q):=Xq (by omega) (by omega)
 have a2:m^R2*(5*m+2*m^R2+9)≤ q*(16*q):=Xq hf (by omega)
 have a3:q≤ q*q:=XC _ hg
 have e:polynomial (60*(c0+10)^((R1+1)*(R2+1)*2)) ((R1+1)*(R2+1)*2) n=60*(q*q):=by
  unfold polynomial;rw[hq,hz,hy,←pow_mul,←pow_two,←pow_mul,mul_assoc,←mul_pow]
 rw[e]
 have:q*(16*q)=16*(q*q):=by ring
 omega
lemma zal {A2:Type}[Finite A2](c0:ℕ)(hc0:0<c0){R1 R2:ℕ}(f1:List (Option Bool)→(Fin R1→ℕ)→ A2)(h1:∀a,za (λ x p↦f1 x p=a))(f2:List A2→(Fin R2→ℕ)→Option Bool)(h2:∀b,za (λ x p↦f2 x p=some b)): TimeComputed (λ w↦(List.range ((jk c0 f1 w).length^R2)).filterMap (λ k↦f2 (jk c0 f1 w) (dig (jk c0 f1 w).length k))):=by
 classical
 have hr:∀i:A2×Bool,za (λ (x:List (Option Bool))(p:Fin R1→ℕ)↦
   some (f1 x p,decide (∀r,p r=0))=some i):=by
  rintro⟨a,b⟩
  have ha:za (λ (_:List (Option Bool))(p:Fin R1→ℕ)↦¬∃r,¬p r=0):=
   (za.ex (λ r↦(za.at r 0).not)).not
  cases b
  ·exact((h1 a).and ha.not).congr (λ x p _↦by simp)
  ·exact((h1 a).and ha).congr (λ x p _↦by simp)
 obtain⟨σ1,fσ1,s1,st1,out1,hj⟩:=za.toFun _ hr
 obtain⟨σ2,fσ2,s2,st2,out2,hl⟩:=za.toFun f2 h2;let Z:=(Option Bool×(Fin R1→Bool)) ⊕ (A2×(Fin R2→Bool))
 letI:Fintype Z:=Fintype.ofFinite Z
 let eZ:Z≃ Fin (Fintype.card Z):=Fintype.equivFin Z;let Γ:=Alphabet (Fintype.card Z);let enc1:Option Bool×(Fin R1→Bool)→Γ:=λ x↦some (.inr (eZ (.inl x)))
 let enc2:A2×(Fin R2→Bool)→Γ:=λ x↦some (.inr (eZ (.inr x)))
 let dec1:Γ→Option (Option Bool×(Fin R1→Bool)):=λ c↦match c with
  | some (.inr f)=>(match eZ.symm f with|.inl x=>some x|.inr _=>none)
  | _=>none
 let dec2:Γ→Option (A2×(Fin R2→Bool)):=λ c↦match c with
  | some (.inr f)=>(match eZ.symm f with|.inr x=>some x|.inl _=>none)
  | _=>none
 let rd:Γ→Option (Option Bool):=λ c↦match c with
  | some (.inl b)=>some (some b)
  | _=>none
 have hf:∀x,dec1 (enc1 x)=some x:=λ x↦by simp[dec1,enc1]
 have hm:∀x,dec2 (enc2 x)=some x:=λ x↦by simp[dec2,enc2]
 let em1:σ1→Option Γ:=λ s↦(out1 s).map (λ y↦enc2 (y.1,λ _↦y.2))
 let em2:σ2→Option Γ:=λ s↦(out2 s).map (symbol _)
 have hn:∀s d,em1 s=some d→ dec1 d=none∧d≠default:=by
  intro s d h;obtain⟨y,_,rfl⟩:=Wo.1 h;exact⟨by simp[dec1,enc2],by intro h;cases h⟩
 have ho:∀s d,em2 s=some d→ dec2 d=none∧d≠default:=by
  intro s d h;obtain⟨y,_,rfl⟩:=Wo.1 h;exact⟨rfl,by intro h;cases h⟩
 haveI:=j0 c0
 haveI:=ji Γ σ1 R1;haveI:=ji Γ σ2 R2
 letI i0:Inhabited (S0 c0):=⟨.go true false⟩
 letI i1:Inhabited (ESt Γ σ1 R1):=⟨.fwd s1 (λ _↦false)⟩
 letI i2:Inhabited (ESt Γ σ2 R2):=⟨.fwd s2 (λ _↦false)⟩
 letI:Fintype (S0 c0):=Fintype.ofFinite _
 letI:Fintype (ESt Γ σ1 R1):=Fintype.ofFinite _
 letI:Fintype (ESt Γ σ2 R2):=Fintype.ofFinite _
 refine yh _ (Fintype.card Z) _
  (yQ (S0M c0 rd none enc1 dec1) (yQ (zl enc1 dec1 s1 st1 em1)
   (yQ (jy (Γ:=Γ)) (zl enc2 dec2 s2 st2 em2))))
  (60*(c0+10)^((R1+1)*(R2+1)*2)) ((R1+1)*(R2+1)*2) (λ w↦?_)
 set x:=zs c0 w with hx
 set u:=jk c0 f1 w with hu
 obtain⟨hp,hg,hb⟩:=zo c0 w;rw[←hx]at hp hg hb;have hq:x≠[]:=by rintro h;rw[h]at hb;simp at hb
 have hc:u.length=x.length^R1:=by simp[hu,jk,hx]
 have he:0< x.length:=by omega
 have hs:0< x.length^R1:=QX he;have hi:u≠[]:=by rintro h;rw[h]at hc;simp at hc;omega
 have r0:=zaM c0 rd none enc1 dec1 rfl hf rfl (w.map (symbol _)) (w.map some)
  (by simp only[Qu];rfl)
 rw[Wa,←show x=w.map some ++ List.replicate (zaf c0 (decide (w.length%2=1))).val none from rfl]at r0
 obtain⟨L1,r1⟩:=Yn enc1 dec1 s1 st1 em1 hf rfl hn x hq (ListBlank.mk []) (λ _↦false)
 have o1:(List.range (x.length^R1)).filterMap
    (λ k↦em1 ((zc (dig (R:=R1) x.length k) 0 x).foldl st1 s1)) =
   (zc (λ _↦0) 0 u).map enc2:=by
  have:u=(List.range' 0 (x.length^R1)).map (λ k↦f1 x (dig x.length k)):=by
   rw[hu,←XQ];rfl
  rw[this,jM,Qu,←XQ,←List.filterMap_eq_map]
  refine Wv (λ k hk↦?_)
  have hk:=Q6.1 hk;simp only[em1,Q3];rw[hj x _ (λ r↦jX _ he k r)]
  have:decide (∀r:Fin R1,dig x.length k r=0)=decide (0=k):=by
   rw[decide_eq_decide];constructor
   ·intro h;exact yz x.length he R1 0 k hs hk (λ r↦by rw[h r];simp[dig])
   ·rintro rfl r;simp[dig]
  simp[this]
 rw[o1]at r1
 obtain⟨a,ur,hv⟩:∃a t,(zc (R:=R2) (λ _↦0) 0 u).map enc2=a :: t:=by
  cases hh:u with
  | nil=>exact absurd hh hi
  | cons a t=>exact⟨_,_,rfl⟩
 have hw:=Y6 enc1 dec1 s1 st1 em1 rfl L1 ((zc (R:=R2) (λ _↦0) 0 u).map enc2)
  (by intro d hd;obtain⟨y,_,rfl⟩:=QS.1 hd;simp[dec1,enc2])
 have rw1:=zai L1 a ur
 rw[←hv]at rw1;obtain⟨L2,r2⟩:=Yn enc2 dec2 s2 st2 em2 hm rfl ho u hi L1.tail (λ _↦false)
 have o2:(List.range (u.length^R2)).filterMap
    (λ k↦em2 ((zc (dig (R:=R2) u.length k) 0 u).foldl st2 s2)) =
   ((List.range (u.length^R2)).filterMap (λ k↦f2 u (dig u.length k))).map (symbol _):=by
  rw[List.map_filterMap]
  refine Wv (λ k hk↦?_)
  simp only[em2];rw[hl u _ (λ r↦jX _ (by omega) k r)]
 rw[o2]at r2
 set res:=(List.range (u.length^R2)).filterMap (λ k↦f2 u (dig u.length k)) with hz
 have hy:=Y6 enc2 dec2 s2 st2 em2 rfl L2 (res.map (symbol _))
  (by intro d hd;obtain⟨y,_,rfl⟩:=QS.1 hd;rfl)
 have tot:=zQ.seq r0 rfl (zQ.seq r1 hw (zQ.seq rw1 rfl r2))
 obtain⟨h',t,ht,e⟩:=tot 0;refine⟨t,Ys c0 R1 R2 w.length x.length u.length t hg hc ht,_,e,?_,?_⟩
 ·simp only[ja];exact hy
 ·intro i;show(tpL L2 (res.map (symbol _))).right₀.nth i=_;unfold tpL;rw[Tape.mk'_right₀,Wg,Xs,WJ];rfl
/-! ## Numbering the formula's variables (`je`, `sc`; injective by `zaL`) -/

abbrev JT (g:ℕ):=Option (Fin 4× Fin g×Bool)
def je (m g δ:ℕ)(t:JT g)(i p:ℕ):ℕ:=
 match t with
 | none=>0
 | some (β,c,r)=>8*(m*g*i)+2*(m*g)*β.val+2*(c.val+ g*p)+ r.toNat+ δ
def JV {g:ℕ}(m δ:ℕ)(t:JT g)(i p:ℕ):Prop:=
 match t with
 | none=>δ=1∧i=0∧p=0
 | some _=>i< m∧p< m
def jlt {g:ℕ}(t t':JT g)(i p i' p':ℕ):Prop:=
 match t,t' with
 | none,some _=>True
 | some (β,c,r),some (β',c',r')=>i< i'∨(i=i'∧(β.val<β'.val∨(β.val=β'.val∧
   (p< p'∨(p=p'∧(c.val<c'.val∨(c.val=c'.val∧(r=false∧r'=true))))))))
 | _,none=>False
lemma zch {m g:ℕ}(c:Fin g)(r:Bool){p:ℕ}(hp:p< m): 2*(c.val+ g*p)+ r.toNat<2*(m*g):=by
 have h1:g*(p+1)≤ g*m:=Qk g hp;have h2:g*(p+1)=g*p+g:=by ring
 have h3:g*m=m*g:=by ring
 have:=c.isLt;have:r.toNat≤1:=by cases r<;>simp
 omega
lemma zcg {m g:ℕ}(β:Fin 4)(c:Fin g)(r:Bool){p:ℕ}(hp:p< m): 2*(m*g)*β.val+(2*(c.val+ g*p)+ r.toNat)<8*(m*g):=by
 have h:=zch c r hp;have h1:2*(m*g)*β.val≤2*(m*g)*3:=Qk _ (by omega)
 omega
lemma zbk {m g δ:ℕ}(t:JT g)(i p:ℕ)(h:JV m δ t i p): je m g δ t i p<8*(m*g*m)+δ:=by
 match t,h with
 | none,h=>simp only[JV]at h;simp only[je];omega
 | some (β,c,r),h=>
  have h1:=zcg β c r h.2;have h2:m*g*(i+1)≤ m*g*m:=Qk _ h.1;have h3:m*g*(i+1)=m*g*i+ m*g:=by ring
  simp only[je];omega
lemma yo {m g δ:ℕ}(t t':JT g)(i p i' p':ℕ)(h:JV m δ t i p)(h':JV m δ t' i' p')(hl:jlt t t' i p i' p'):je m g δ t i p<je m g δ t' i' p':=by
 match t,t',h,h',hl with
 | none,some (β,c,r),h,h',hl=>simp only[JV]at h;simp only[je];omega
 | some (β,c,r),some (β',c',r'),h,h',hl=>
  have h1:=zcg β c r h.2;have h2:=zch c r h.2;simp only[je];rcases hl with hl|⟨rfl,hl|⟨hb,hl|⟨rfl,hl|⟨hc,rfl,rfl⟩⟩⟩⟩
  ·have h3:m*g*(i+1)≤ m*g*i':=Qk _ hl;have h4:m*g*(i+1)=m*g*i+ m*g:=by ring
   omega
  ·have h3:2*(m*g)*(β.val+1)≤2*(m*g)*β'.val:=Qk _ hl;have h4:2*(m*g)*(β.val+1)=2*(m*g)*β.val+2*(m*g):=by ring
   omega
  ·have h3:g*(p+1)≤ g*p':=Qk _ hl;have h4:g*(p+1)=g*p+g:=by ring
   have:=c.isLt;have:r.toNat≤1:=by cases r<;>simp
   rw[hb];omega
  ·have:r.toNat≤1:=by cases r<;>simp
   rw[hb];omega
  ·rw[hb,hc];simp
lemma Y1 {m g δ:ℕ}(t t':JT g)(i p i' p':ℕ)(h:JV m δ t i p)(h':JV m δ t' i' p'): jlt t t' i p i' p'∨(t=t'∧i=i'∧p=p')∨jlt t' t i' p' i p:=by
 match t,t',h,h' with
 | none,none,h,h'=>simp only[JV]at h h';right;left;exact⟨rfl,by omega,by omega⟩
 | none,some _,h,h'=>left;trivial
 | some _,none,h,h'=>right;right;trivial
 | some (β,c,r),some (β',c',r'),h,h'=>
  simp only[jlt];by_cases h1:i=i'
  ·by_cases h2:β.val=β'.val
   ·by_cases h3:p=p'
    ·by_cases h4:c.val=c'.val
     ·have e1:=QH h2;have e2:=QH h4;subst h1 e1 h3 e2;cases r<;>cases r'<;>simp
     ·omega
    ·omega
   ·omega
  ·omega
lemma yU {m g δ:ℕ}(t t':JT g)(i p i' p':ℕ)(h:JV m δ t i p)(h':JV m δ t' i' p'): je m g δ t i p<je m g δ t' i' p'↔jlt t t' i p i' p':=by
 constructor
 ·intro hl;rcases Y1 t t' i p i' p' h h' with h1|⟨rfl,rfl,rfl⟩|h1
  ·exact h1
  ·omega
  ·have:=yo _ _ _ _ _ _ h' h h1;omega
 ·exact yo _ _ _ _ _ _ h h'
lemma zaq {m g δ:ℕ}(t t':JT g)(i p i' p':ℕ)(h:JV m δ t i p)(h':JV m δ t' i' p'): je m g δ t i p=je m g δ t' i' p'↔t=t'∧i=i'∧p=p':=by
 constructor
 ·intro hl;rcases Y1 t t' i p i' p' h h' with h1|h1|h1
  ·have:=yo _ _ _ _ _ _ h h' h1;omega
  ·exact h1
  ·have:=yo _ _ _ _ _ _ h' h h1;omega
 ·rintro⟨rfl,rfl,rfl⟩;rfl
lemma Y0 {m g δ:ℕ}(hd:δ≤1)(j:ℕ)(hj:j<8*(m*g*m)+δ): ∃(c:JT g×ℕ×ℕ),JV m δ c.1 c.2.1 c.2.2∧je m g δ c.1 c.2.1 c.2.2=j:=by
 by_cases h0:j<δ
 ·exact⟨(none,0,0),⟨by omega,rfl,rfl⟩,by simp only[je];omega⟩
 ·obtain⟨k,rfl⟩:∃k,j=k+ δ:=⟨j-δ,by omega⟩
  have hW:0< m*g:=by
   rcases Nat.eq_zero_or_pos (m*g) with h|h
   ·rw[h]at hj;simp at hj
   ·exact h
  have hg:0< g:=Nat.pos_of_mul_pos_left hW
  set W:=m*g with ha
  have a1:=Ww k (8*W);have a2:=Q8 k (show 0<8*W by omega)
  set i:=k/(8*W);set k1:=k%(8*W);have b1:=Ww k1 (2*W);have b2:=Q8 k1 (show 0<2*W by omega)
  have b3:k1/(2*W)<4:=QZ (by omega)
  set β:=k1/(2*W);set k2:=k1%(2*W);have c1:=Ww (k2/2) g;have c2:=Q8 (k2/2) hg;have c3:k2/2/g< m:=QZ (by rw[Nat.mul_comm g m];omega)
  have hi:i< m:=QZ (by
   have:8*W*m=8*(W*m):=by ring
   omega)
  refine⟨(some (⟨β,b3⟩,⟨k2/2%g,c2⟩,decide (k2%2=1)),i,k2/2/g),⟨hi,c3⟩,?_⟩
  simp only[je]
  have e:(decide (k2%2=1)).toNat=k2%2:=by
   rcases WG k2 with h|h<;>simp[h]
  rw[e]
  have e1:8*W*i=8*(W*i):=by ring
  rw[←ha];have:k2%2+2*(k2/2)=k2:=by omega
  omega
open Classical in noncomputable def jc (m g δ j:ℕ):JT g×ℕ×ℕ:=
 if h:∃(c:JT g×ℕ×ℕ),JV m δ c.1 c.2.1 c.2.2∧je m g δ c.1 c.2.1 c.2.2=j then h.choose else(none,0,0)
lemma yV {m g δ:ℕ}(hd:δ≤1)(j:ℕ)(hj:j<8*(m*g*m)+δ): JV m δ (jc m g δ j).1 (jc m g δ j).2.1 (jc m g δ j).2.2∧ je m g δ (jc m g δ j).1 (jc m g δ j).2.1 (jc m g δ j).2.2=j:=by
 have h:=Y0 (m:=m) (g:=g) hd j hj;unfold jc;rw[WQ h];exact h.choose_spec
def JE {g:ℕ}(t:JT g)(i p:ℕ)(t':JT g)(i' p':ℕ):Prop:=t=t'∧i=i'∧p=p'
lemma jQ {m g δ:ℕ}(hd:δ≤1)(j:ℕ)(hj:j<8*(m*g*m)+δ)(t:JT g)(i p:ℕ)(h:JV m δ t i p):j=je m g δ t i p↔JE (jc m g δ j).1 (jc m g δ j).2.1 (jc m g δ j).2.2 t i p:=by
 obtain⟨h1,h2⟩:=yV (m:=m) (g:=g) hd j hj
 conv_lhs=>rw[←h2]
 exact zaq _ _ _ _ _ _ h1 h
lemma Y2 {m g δ:ℕ}(hd:δ≤1)(j j':ℕ)(hj:j<8*(m*g*m)+δ)(hj':j'<8*(m*g*m)+δ): JE (jc m g δ j).1 (jc m g δ j).2.1 (jc m g δ j).2.2 (jc m g δ j').1 (jc m g δ j').2.1 (jc m g δ j').2.2 ↔ j=j':=by
 obtain⟨h1,h2⟩:=yV (m:=m) (g:=g) hd j' hj';rw[←jQ hd j hj _ _ _ h1,h2]
noncomputable def sc (m g δ:ℕ){N:ℕ}(s:Option (Fin N)):Option (JT g)×ℕ×ℕ:=
 match s with
 | none=>(none,0,0)
 | some j=>(some (jc m g δ j).1,(jc m g δ j).2.1,(jc m g δ j).2.2)
def SE {g:ℕ}(t:Option (JT g))(i p:ℕ)(t':Option (JT g))(i' p':ℕ):Prop:=t=t'∧i=i'∧p=p'
lemma zaL {m g δ:ℕ}(hd:δ≤1)(s s':Option (Fin (8*(m*g*m)+δ))): SE (sc m g δ s).1 (sc m g δ s).2.1 (sc m g δ s).2.2 (sc m g δ s').1 (sc m g δ s').2.1 (sc m g δ s').2.2 ↔ s=s':=by
 cases s<;>cases s'
 ·simp[SE,sc]
 ·simp[SE,sc]
 ·simp[SE,sc]
 ·rename_i a b;have:=Y2 (m:=m) (g:=g) hd a b a.isLt b.isLt;simp only[SE,sc,Option.some.injEq];exact this.trans (W8.symm)
/-! ## Clause and vertex types of the output graph (`CT`, `VT`) and its adjacency (`HL`, `AA`) -/

inductive CT (M:Machine):Type
 | cpA (c:zb M)(a s:Bool)
 | cpB (c:zb M)(a s:Bool)
 | ini (c:zb M)
 | acc (c:zb M)
 | stp (s1 s2 s3 τ:zb M)
lemma zae (M:Machine):Finite (CT M):=by
 let f:CT M→(zb M×Bool×Bool) ⊕ (zb M×Bool×Bool) ⊕ (zb M) ⊕ (zb M) ⊕
   (zb M× zb M× zb M× zb M):=λ v↦
  match v with
  | .cpA a b c => .inl (a,b,c)
  | .cpB a b c => .inr (.inl (a,b,c))
  | .ini a => .inr (.inr (.inl a))
  | .acc a => .inr (.inr (.inr (.inl a)))
  | .stp a b c d => .inr (.inr (.inr (.inr (a,b,c,d))))
 apply QR f
 intro u v h;cases u<;>cases v<;>simp_all[f]
def CI (M:Machine){g:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(m:ℕ)(Lt:ℕ→zb M→Prop)(ct:CT M)(i p:ℕ)(t:JT g)(i' p':ℕ)(b:Bool):Prop:=
 match ct with
 | .cpA c a s=>(¬i+1=m∧((t=some (1,⟨0,hg⟩,false)∧i+1=i'∧p'=0∧b=!a) ∨
   (a=true∧t=some (0,κ c,true)∧i+1=i'∧p'=p∧b=!s) ∨
   (a=false∧t=some (2,κ c,true)∧i=i'∧p'=p∧b=!s) ∨
   (t=some (2,κ c,true)∧i+1=i'∧p'=p∧b=s))) ∨
   (i+1=m∧(t=some (1,⟨0,hg⟩,false)∧i'=0∧p'=0))
 | .cpB c a s=>(¬i+1=m∧((t=some (1,⟨0,hg⟩,false)∧i+1=i'∧p'=0∧b=!a) ∨
   (a=true∧t=some (3,κ c,true)∧i=i'∧p'=p∧b=!s) ∨
   (a=false∧t=some (0,κ c,true)∧i+1=i'∧p'=p∧b=!s) ∨
   (t=some (3,κ c,true)∧i+1=i'∧p'=p∧b=s))) ∨
   (i+1=m∧(t=some (1,⟨0,hg⟩,false)∧i'=0∧p'=0))
 | .ini c=>(t=some (2,κ c,true)∧i'=0∧p'=p)∧((b=true∧Lt p c)∨(b=false∧¬Lt p c))
 | .acc c=>(zbE M c∧t=some (3,κ c,true)∧i'=0∧p'=p∧b=false) ∨
   (¬zbE M c∧(t=some (1,⟨0,hg⟩,false)∧i'=0∧p'=0))
 | .stp s1 s2 s3 τ=>
   (¬p=0∧t=some (2,κ s1,true)∧i'+1=m∧p'+1=p∧b=false) ∨
   (p=0∧s1≠zS M∧(t=some (1,⟨0,hg⟩,false)∧i'=0∧p'=0)) ∨
   (¬p+1=m∧t=some (2,κ s3,true)∧i'+1=m∧p+1=p'∧b=false) ∨
   (p+1=m∧s3≠zS M∧(t=some (1,⟨0,hg⟩,false)∧i'=0∧p'=0)) ∨
   (t=some (2,κ s2,true)∧i'+1=m∧p'=p∧b=false) ∨
   (t=some (3,κ τ,true)∧i'+1=m∧p'=p∧b=decide (yK M s1 s2 s3=τ))
def eK {M:Machine}{g:ℕ}(κ:zb M≃ Fin g)(m:ℕ):Fin (m*g)≃ Fin m× zb M:=
 finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) κ.symm)
lemma Yb {M:Machine}{g:ℕ}(κ:zb M≃ Fin g)(m:ℕ)(p:Fin m)(c:zb M): ((eK κ m).symm (p,c)).val=(κ c).val+ g*p.val:=by
 simp[eK,finProdFinEquiv]
lemma zbQ {M:Machine}{g:ℕ}(κ:zb M≃ Fin g)(m:ℕ)(q:Fin (m*g)): q.val=(κ ((eK κ m) q).2).val+ g*((eK κ m) q).1.val:=by
 have:=Yb κ m ((eK κ m) q).1 ((eK κ m) q).2;rw[←this];simp
def cc {M:Machine}{g:ℕ}(κ:zb M≃ Fin g) {m:ℕ}:Cls M (m*g) m→ CT M×ℕ×ℕ
 | .cpA i q c s=>(.cpA ((eK κ m) q).2 c s,i.val,((eK κ m) q).1.val)
 | .cpB i q c s=>(.cpB ((eK κ m) q).2 c s,i.val,((eK κ m) q).1.val)
 | .ini q=>(.ini ((eK κ m) q).2,0,((eK κ m) q).1.val)
 | .acc q=>(.acc ((eK κ m) q).2,0,((eK κ m) q).1.val)
 | .stp p a b c d=>(.stp a b c d,0,p.val)
lemma zbu {M:Machine}{g:ℕ}(hg:0< g)(κ:zb M≃ Fin g){m δ:ℕ}(hd:δ≤1)(hW:0< m*g)(hm0:0< m)(o:ℕ)(u:ℤ→zb M)(c:Cls M (m*g) m)(j:Fin (8*(m*g*m)+δ))(b:Bool): YG M (eK κ m) (zh (m*g) m δ hW hm0) (y0 M (eK κ m) o u) c j b↔ CI M hg κ m (λ p s↦u ((p:ℤ) - o)=s) (cc κ c).1 (cc κ c).2.1 (cc κ c).2.2 (jc m g δ j).1 (jc m g δ j).2.1 (jc m g δ j).2.2 b:=by
 have key:∀(β:Fin 4)(i:ℕ)(hi:i< m)(q:Fin (m*g)),
   j.val=8*(m*g*i)+2*(m*g)*β.val+2*q.val+1+ δ↔
   ((jc m g δ j).1=some (β,κ ((eK κ m) q).2,true)∧(jc m g δ j).2.1=i∧
    (jc m g δ j).2.2=((eK κ m) q).1.val):=by
  intro β i hi q
  have:=jQ (m:=m) (g:=g) hd j.val j.isLt (some (β,κ ((eK κ m) q).2,true)) i ((eK κ m) q).1.val
   ⟨hi,((eK κ m) q).1.isLt⟩
  simp only[JE,je,←zbQ κ m q,Bool.toNat_true]at this
  exact this
 have kb:∀(i:ℕ)(hi:i< m),j.val=8*(m*g*i)+2*(m*g)+ δ↔
   ((jc m g δ j).1=some (1,⟨0,hg⟩,false)∧(jc m g δ j).2.1=i∧(jc m g δ j).2.2=0):=by
  intro i hi
  have:=jQ (m:=m) (g:=g) hd j.val j.isLt (some (1,⟨0,hg⟩,false)) i 0 ⟨hi,hm0⟩;simp only[JE,je,Bool.toNat_false]at this;rw[←this];constructor<;>intro h<;>rw[h]<;>simp
 have kM:∀(i:ℕ)(hi:i< m)(q:Fin (m*g)),j.val=8*(m*g*i)+2*q.val+1+δ↔
   ((jc m g δ j).1=some (0,κ ((eK κ m) q).2,true)∧(jc m g δ j).2.1=i∧
    (jc m g δ j).2.2=((eK κ m) q).1.val):=by
  intro i hi q
  rw[←key 0 i hi q,show((0:Fin 4).val)=0 from rfl];constructor<;>intro h<;>omega
 have kA:∀(i:ℕ)(hi:i< m)(q:Fin (m*g)),j.val=8*(m*g*i)+4*(m*g)+2*q.val+1+δ↔
   ((jc m g δ j).1=some (2,κ ((eK κ m) q).2,true)∧(jc m g δ j).2.1=i∧
    (jc m g δ j).2.2=((eK κ m) q).1.val):=by
  intro i hi q
  rw[←key 2 i hi q,show((2:Fin 4).val)=2 from rfl];constructor<;>intro h<;>omega
 have kB:∀(i:ℕ)(hi:i< m)(q:Fin (m*g)),j.val=8*(m*g*i)+6*(m*g)+2*q.val+1+δ↔
   ((jc m g δ j).1=some (3,κ ((eK κ m) q).2,true)∧(jc m g δ j).2.1=i∧
    (jc m g δ j).2.2=((eK κ m) q).1.val):=by
  intro i hi q
  rw[←key 3 i hi q,show((3:Fin 4).val)=3 from rfl];constructor<;>intro h<;>omega
 have bb:b=true∨b=false:=by cases b<;>simp
 unfold YG;cases c with
 | cpA i q c s=>
  have hi:=i.isLt;simp only[zr,cc,CI,zh];by_cases h:i.val+1< m
  ·have h':¬i.val+1=m:=by omega
   cases c<;>simp only[h,h',WC,Q4,QM,Qe,Prod.mk.injEq,Qc,Qd,
    kb _ h,kM _ h,kA _ h,kA _ hi]<;>simp[WD,WM]
  ·have h':i.val+1=m:=by omega
   simp only[h,Q4,Qe,Prod.mk.injEq,Qc,Qd,kb _ hm0];rcases bb with rfl|rfl<;>simp[h']
 | cpB i q c s=>
  have hi:=i.isLt;simp only[zr,cc,CI,zh];by_cases h:i.val+1< m
  ·have h':¬i.val+1=m:=by omega
   cases c<;>simp only[h,h',WC,Q4,QM,Qe,Prod.mk.injEq,Qc,Qd,
    kb _ h,kM _ h,kB _ h,kB _ hi]<;>simp[WD,WM]
  ·have h':i.val+1=m:=by omega
   simp only[h,Q4,Qe,Prod.mk.injEq,Qc,Qd,kb _ hm0];rcases bb with rfl|rfl<;>simp[h']
 | ini q=>
  simp only[zr,cc,CI,zh,Qe,Prod.mk.injEq,Qc,Qd,kA _ hm0,y0];rcases bb with rfl|rfl<;>simp[WD]
 | acc q=>
  simp only[zr,cc,CI,zh];by_cases h:zbE M ((eK κ m) q).2
  ·simp only[h,WC,Qe,Prod.mk.injEq,Qc,Qd,kB _ hm0];simp[WM]
  ·simp only[h,Q4,Qe,Prod.mk.injEq,Qc,Qd,kb _ hm0];rcases bb with rfl|rfl<;>simp
 | stp p s1 s2 s3 τ=>
  have hp:=p.isLt;have ha:m - 1< m:=by omega
  have e1:∀x,x=m - 1↔x+1=m:=by intro x;omega
  have assoc:∀a b c d e f:Prop,(a∨b∨c∨d∨e∨f)↔(((a∨b)∨(c∨d))∨(e∨f)):=by
   intro a b c d e f;simp only[or_assoc]
  simp only[zr,cc,CI,QP]
  rw[assoc];refine W0 (W0 ?_ ?_) ?_
  ·by_cases h:0< p.val
   ·have h0:¬p.val=0:=by omega
    have e2:∀x,x=p.val - 1↔x+1=p.val:=by intro x;omega
    simp only[h,WQ,zh,Qe,Prod.mk.injEq,Qc,Qd,kA _ ha,
     Qm,e1,e2]
    simp[h0,WM]
   ·have h0:p.val=0:=by omega
    by_cases hs:s1=zS M
    ·simp[h0,hs]
    ·simp only[h,hs,WR,We,Q4,zh,Qe,Prod.mk.injEq,
      Qc,Qd,kb _ hm0]
     rcases bb with rfl|rfl<;>simp[h0,hs]
  ·by_cases h:p.val+1< m
   ·have h0:¬p.val+1=m:=by omega
    simp only[h,WQ,zh,Qe,Prod.mk.injEq,Qc,Qd,kA _ ha,
     Qm,e1]
    simp[h0,WM,WD]
   ·have h0:p.val+1=m:=by omega
    by_cases hs:s3=zS M
    ·simp[h0,hs]
    ·simp only[h,hs,WR,We,Q4,zh,Qe,Prod.mk.injEq,
      Qc,Qd,kb _ hm0]
     rcases bb with rfl|rfl<;>simp[h0,hs]
  ·simp only[zh,Qe,Prod.mk.injEq,Qc,Qd,kA _ ha,kB _ ha,
    Qm,e1,WM]
inductive VT (M:Machine)(g:ℕ):Type
 | uu
 | u0
 | lit (t:JT g)(b:Bool)
 | cl (c:CT M)
 | bon (s:Option (JT g))
 | kap (t:JT g)(s:Option (JT g))
 | mu (t t':JT g)
 | nu (t t':JT g)
lemma yt (M:Machine)(g:ℕ):Finite (VT M g):=by
 haveI:=zae M
 let f:VT M g→Bool ⊕ (JT g×Bool) ⊕ CT M ⊕ Option (JT g) ⊕ (JT g× Option (JT g)) ⊕
   (JT g× JT g) ⊕ (JT g× JT g):=λ v↦
  match v with
  | .uu => .inl true
  | .u0 => .inl false
  | .lit a b => .inr (.inl (a,b))
  | .cl a => .inr (.inr (.inl a))
  | .bon a => .inr (.inr (.inr (.inl a)))
  | .kap a b => .inr (.inr (.inr (.inr (.inl (a,b)))))
  | .mu a b => .inr (.inr (.inr (.inr (.inr (.inl (a,b))))))
  | .nu a b => .inr (.inr (.inr (.inr (.inr (.inr (a,b))))))
 apply QR f
 intro u v h;cases u<;>cases v<;>simp_all[f]
def LE3 (q q':Fin 8→ℕ):Prop:=q 4=q' 4∧q 5=q' 5∧q 6=q' 6
def CE {M:Machine}(c:CT M)(i p:ℕ)(c':CT M)(i' p':ℕ):Prop:=c=c'∧i=i'∧p=p'
def HL (M:Machine){g:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(m:ℕ)(Lt:ℕ→zb M→Prop)(v:VT M g)(q:Fin 8→ℕ)(v':VT M g)(q':Fin 8→ℕ):Prop:=
 match v,v' with
 | .lit t b,.lit t' b'=>JE t (q 0) (q 1) t' (q' 0) (q' 1)∧b≠b'
 | .lit t b,.cl c=>CI M hg κ m Lt c (q' 0) (q' 1) t (q 0) (q 1) b
 | .lit t _,.bon s=>SE s (q' 0) (q' 1) (some t) (q 0) (q 1)
 | .lit t _,.kap t' s=>JE t' (q' 0) (q' 1) t (q 0) (q 1)∨SE s (q' 2) (q' 3) (some t) (q 0) (q 1)
 | .lit t _,.mu t' _=>JE t' (q' 0) (q' 1) t (q 0) (q 1)
 | .lit t _,.nu t' _=>JE t' (q' 0) (q' 1) t (q 0) (q 1)
 | .cl c,.cl c'=>¬CE c (q 0) (q 1) c' (q' 0) (q' 1)
 | .cl _,.bon s=>¬(s=some (some (3,⟨g-1,by omega⟩,true))∧q' 0+1=m∧q' 1+1=m)
 | .cl _,.kap _ _=>True
 | .cl _,.mu _ _=>True
 | .cl _,.nu _ _=>True
 | .bon s,.bon s'=>¬SE s (q 0) (q 1) s' (q' 0) (q' 1)
 | .bon s,.kap _ s'=>SE s (q 0) (q 1) s' (q' 2) (q' 3)∧¬LE3 q q'
 | .bon s,.mu _ t=>¬SE s (q 0) (q 1) (some t) (q' 2) (q' 3)
 | .bon s,.nu _ _=>s≠none
 | .kap t s,.kap t' s'=>¬(JE t (q 0) (q 1) t' (q' 0) (q' 1)∧SE s (q 2) (q 3) s' (q' 2) (q' 3)∧LE3 q q')
 | .kap _ _,.mu _ _=>True
 | .kap t s,.nu _ t'=>¬(JE t (q 0) (q 1) t' (q' 2) (q' 3)∧s=none)
 | .mu t t1,.mu t' t1'=>¬(JE t (q 0) (q 1) t' (q' 0) (q' 1)∧JE t1 (q 2) (q 3) t1' (q' 2) (q' 3))
 | .mu _ _,.nu _ _=>True
 | .nu t t1,.nu t' t1'=>¬(JE t (q 0) (q 1) t' (q' 0) (q' 1)∧JE t1 (q 2) (q 3) t1' (q' 2) (q' 3))
 | _,_=>False
def zaj (a b c d e f g h:ℕ):Fin 8→ℕ:=![a,b,c,d,e,f,g,h]
lemma Yh (q:Fin 8→ℕ):q=zaj (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7):=by
 funext r;fin_cases r<;>rfl
noncomputable def hvc {M:Machine}{g:ℕ}(κ:zb M≃ Fin g) {m δ:ℕ}:
  HV (8*(m*g*m)+δ) (m^3) (Cls M (m*g) m)→VT M g×(Fin 8→ℕ)
 | .lit j b=>(.lit (jc m g δ j).1 b,zaj (jc m g δ j).2.1 (jc m g δ j).2.2 0 0 0 0 0 0)
 | .cl c=>(.cl (cc κ c).1,zaj (cc κ c).2.1 (cc κ c).2.2 0 0 0 0 0 0)
 | .bon s l=>(.bon (sc m g δ s).1,zaj (sc m g δ s).2.1 (sc m g δ s).2.2 0 0
   (dig (R:=3) m l 0) (dig (R:=3) m l 1) (dig (R:=3) m l 2) 0)
 | .kap j s l=>(.kap (jc m g δ j).1 (sc m g δ s).1,zaj (jc m g δ j).2.1 (jc m g δ j).2.2
   (sc m g δ s).2.1 (sc m g δ s).2.2
   (dig (R:=3) m l 0) (dig (R:=3) m l 1) (dig (R:=3) m l 2) 0)
 | .mu i j _=>(.mu (jc m g δ i).1 (jc m g δ j).1,zaj (jc m g δ i).2.1 (jc m g δ i).2.2
   (jc m g δ j).2.1 (jc m g δ j).2.2 0 0 0 0)
 | .nu i j _=>(.nu (jc m g δ i).1 (jc m g δ j).1,zaj (jc m g δ i).2.1 (jc m g δ i).2.2
   (jc m g δ j).2.1 (jc m g δ j).2.2 0 0 0 0)
lemma zaP {M:Machine}{g:ℕ}(κ:zb M≃ Fin g){m:ℕ}(c c':Cls M (m*g) m): CE (cc κ c).1 (cc κ c).2.1 (cc κ c).2.2 (cc κ c').1 (cc κ c').2.1 (cc κ c').2.2↔c=c':=by
 have hq:∀q q':Fin (m*g),((eK κ m) q).2=((eK κ m) q').2→((eK κ m) q).1.val=((eK κ m) q').1.val →
   q=q':=λ q q' h1 h2↦(eK κ m).injective (Prod.ext (QH h2) h1)
 constructor
 ·intro h
  cases c<;>cases c'<;>simp only[CE,cc,CT.cpA.injEq,CT.cpB.injEq,CT.ini.injEq,CT.acc.injEq,
   CT.stp.injEq,reduceCtorEq,Qv]at h
  ·obtain⟨⟨h1,rfl,rfl⟩,h2,h3⟩:=h;rw[hq _ _ h1 h3,QH h2]
  ·obtain⟨⟨h1,rfl,rfl⟩,h2,h3⟩:=h;rw[hq _ _ h1 h3,QH h2]
  ·obtain⟨h1,_,h3⟩:=h;rw[hq _ _ h1 h3]
  ·obtain⟨h1,_,h3⟩:=h;rw[hq _ _ h1 h3]
  ·obtain⟨⟨rfl,rfl,rfl,rfl⟩,_,h3⟩:=h;rw[QH h3]
 ·rintro rfl;exact⟨rfl,rfl,rfl⟩
lemma Yo {m:ℕ}(hm:0< m)(l l':Fin (m^3)): (dig (R:=3) m l 0=dig (R:=3) m l' 0∧dig (R:=3) m l 1=dig (R:=3) m l' 1∧
   dig (R:=3) m l 2=dig (R:=3) m l' 2)↔l=l':=by
 constructor
 ·rintro⟨h0,h1,h2⟩;exact QH (yz m hm 3 _ _ l.isLt l'.isLt (λ r↦by fin_cases r<;>assumption))
 ·rintro rfl;exact⟨rfl,rfl,rfl⟩
lemma YZ {m g δ:ℕ}(hg:0< g)(hm:0< m)(hd:δ≤1)(s:Option (Fin (8*(m*g*m)+δ))): ((sc m g δ s).1=some (some (3,⟨g-1,by omega⟩,true))∧(sc m g δ s).2.1+1=m∧(sc m g δ s).2.2+1=m) ↔∃j,s=some j∧j.val+1=8*(m*g*m)+δ:=by
 cases s with
 | none=>simp[sc]
 | some j=>
  have h:=jQ (m:=m) (g:=g) hd j.val j.isLt (some (3,⟨g-1,by omega⟩,true)) (m-1) (m-1)
   ⟨by omega,by omega⟩
  simp only[JE,je,Bool.toNat_true,show((3:Fin 4).val)=3 from rfl]at h
  obtain⟨m,rfl⟩:∃k,m=k+1:=⟨m-1,by omega⟩
  obtain⟨g,rfl⟩:∃k,g=k+1:=⟨g-1,by omega⟩
  simp only[Nat.add_sub_cancel]at h;have e:8*((m+1)*(g+1)*m)+2*((m+1)*(g+1))*3+2*(g+(g+1)*m)+1+ δ+1=8*((m+1)*(g+1)*(m+1))+δ:=by ring
  have h2:j.val+1=8*((m+1)*(g+1)*(m+1))+δ↔
    j.val=8*((m+1)*(g+1)*m)+2*((m+1)*(g+1))*3+2*(g+(g+1)*m)+1+ δ:=by omega
  simp only[sc,Option.some.injEq,Nat.add_sub_cancel,Nat.add_right_cancel_iff,exists_eq_left',h2,h]
lemma zad {M:Machine}{g:ℕ}(hg:0< g)(κ:zb M≃ Fin g){m δ:ℕ}(hd:δ≤1)(hW:0< m*g)(hm0:0< m)(o:ℕ)(u:ℤ→zb M)(x y:HV (8*(m*g*m)+δ) (m^3) (Cls M (m*g) m)): HR (YG M (eK κ m) (zh (m*g) m δ hW hm0) (y0 M (eK κ m) o u)) x y↔ HL M hg κ m (λ p s↦u ((p:ℤ) - o)=s) (hvc κ x).1 (hvc κ x).2 (hvc κ y).1 (hvc κ y).2:=by
 have hj:=λ (a b:Fin (8*(m*g*m)+δ))↦(Y2 (m:=m) (g:=g) hd a b a.isLt b.isLt).trans W8.symm
 have hs:=zaL (m:=m) (g:=g) hd;have ha:=λ (s:Option (Fin (8*(m*g*m)+δ)))(j:Fin (8*(m*g*m)+δ))↦hs s (some j)
 have hf:=zbu hg κ hd hW hm0 o u;have hc:=zaP κ (m:=m);have hl:=Yo hm0;have hh:=YZ hg hm0 hd
 have hn:∀s:Option (Fin (8*(m*g*m)+δ)),(sc m g δ s).1=none↔s=none:=by
  intro s;cases s<;>simp[sc]
 cases x<;>cases y<;>simp only[HR,HL,hvc]
 ·exact and_congr_left' (hj _ _).symm
 ·exact hf _ _ _
 ·exact(ha _ _).symm
 ·exact W0 (hj _ _).symm (ha _ _).symm
 ·exact(hj _ _).symm
 ·exact(hj _ _).symm
 ·exact QO (hc _ _).symm
 ·rename_i s l;refine Iff.trans ?_ (QO (hh s)).symm;constructor
  ·rintro h ⟨j,hb,he⟩;exact h j hb he
  ·intro h j hb he;exact h ⟨j,hb,he⟩
 ·exact QO (hs _ _).symm
 ·exact WE (hs _ _).symm (QO (hl _ _).symm)
 ·exact QO (ha _ _).symm
 ·exact QO (hn _).symm
 ·exact QO (WE (hj _ _).symm (WE (hs _ _).symm (hl _ _).symm))
 ·exact QO (WE (hj _ _).symm (hn _).symm)
 ·exact QO (WE (hj _ _).symm (hj _ _).symm)
 ·exact QO (WE (hj _ _).symm (hj _ _).symm)
def SV {g:ℕ}(m δ:ℕ)(s:Option (JT g))(i p:ℕ):Prop:=
 match s with
 | none=>i=0∧p=0
 | some t=>JV m δ t i p
def CV {M:Machine}(c:CT M)(i:ℕ):Prop:=
 match c with
 | .cpA _ _ _=>True
 | .cpB _ _ _=>True
 | _=>i=0
def VV {M:Machine}{g:ℕ}(m δ:ℕ)(v:VT M g)(q:Fin 8→ℕ):Prop:=
 match v with
 | .uu=>True
 | .u0=>δ=1∧q 0=0∧q 1=0∧q 2=0∧q 3=0∧q 4=0∧q 5=0∧q 6=0∧q 7=0
 | .lit t _=>JV m δ t (q 0) (q 1)∧q 2=0∧q 3=0∧q 4=0∧q 5=0∧q 6=0∧q 7=0
 | .cl c=>CV c (q 0)∧q 2=0∧q 3=0∧q 4=0∧q 5=0∧q 6=0∧q 7=0
 | .bon s=>SV m δ s (q 0) (q 1)∧q 2=0∧q 3=0∧q 7=0
 | .kap t s=>JV m δ t (q 0) (q 1)∧SV m δ s (q 2) (q 3)∧q 7=0
 | .mu t t'=>JV m δ t (q 0) (q 1)∧JV m δ t' (q 2) (q 3)∧jlt t t' (q 0) (q 1) (q 2) (q 3)∧
   q 4=0∧q 5=0∧q 6=0∧q 7=0
 | .nu t t'=>JV m δ t (q 0) (q 1)∧JV m δ t' (q 2) (q 3)∧jlt t t' (q 0) (q 1) (q 2) (q 3)∧
   q 4=0∧q 5=0∧q 6=0∧q 7=0
lemma za.ltlen {A:Type}{R:ℕ}(r:Fin R):za (λ (x:List A) p↦p r< x.length):=
 (za.const True).congr (λ _ _ hp↦WI trivial (hp r))
lemma zaS {A:Type}{R g:ℕ}(δ:ℕ)(t:JT g)(a b:Fin R): za (λ (x:List A) p↦JV x.length δ t (p a) (p b)):=by
 cases t<;>simp only[JV]
 ·exact(za.const _).and ((za.at _ _).and (za.at _ _))
 ·exact(za.ltlen _).and (za.ltlen _)
lemma zbT {A:Type}{R g:ℕ}(δ:ℕ)(t:Option (JT g))(a b:Fin R): za (λ (x:List A) p↦SV x.length δ t (p a) (p b)):=by
 cases t<;>simp only[SV]
 ·exact(za.at _ _).and (za.at _ _)
 ·exact zaS _ _ _ _
lemma zbl {A:Type}{R g:ℕ}(t t':JT g)(a b c d:Fin R): za (λ (_:List A) p↦jlt t t' (p a) (p b) (p c) (p d)):=by
 rcases t with _|⟨β,c1,r⟩<;>rcases t' with _|⟨β',c1',r'⟩<;>simp only[jlt]
 all_goals repeat' first
  | exact za.const _|exact za.eq _ _|exact za.lt _ _
  | apply za.and|apply za.or
lemma zbW {M:Machine}{R g:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(ct:CT M)(t:JT g)(bb:Bool)(a b c d:Fin R): za (λ (x:List (zb M)) p↦CI M hg κ x.length (λ n s↦∃a,x[n]?=some a∧decide (a=s)=true) ct (p a) (p b) t (p c) (p d) bb):=by
 cases ct<;>simp only[CI]
 all_goals repeat' first
  | exact za.const _|exact za.eq _ _|exact za.succ _ _|exact za.last _|exact za.at _ _
  | exact za.letter _ _|apply za.and|apply za.or|apply za.not
lemma zaT {M:Machine}{R g:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(v v':VT M g)(a b:Fin 8→Fin R): za (λ (x:List (zb M)) p↦HL M hg κ x.length (λ n s↦∃a,x[n]?=some a∧decide (a=s)=true) v (λ r↦p (a r)) v' (λ r↦p (b r))):=by
 cases v<;>cases v'<;>simp only[HL,JE,SE,CE,LE3]
 all_goals repeat' first
  | exact za.const _|exact zbW _ _ _ _ _ _ _ _ _|exact za.eq _ _|exact za.last _|exact za.at _ _
  | apply za.and|apply za.or|apply za.not
lemma Yp {M:Machine}{A:Type}{R g:ℕ}(δ:ℕ)(v:VT M g)(a:Fin 8→Fin R): za (λ (x:List A) p↦VV x.length δ v (λ r↦p (a r))):=by
 have hC:∀(c:CT M),za (λ (_:List A) p↦CV c (p (a 0))):=by
  intro c;cases c<;>simp only[CV]<;>first|exact za.const _|exact za.at _ _
 cases v<;>simp only[VV]
 all_goals repeat' first
  | exact za.const _|exact zaS _ _ _ _|exact zbT _ _ _ _|exact zbl _ _ _ _ _ _|exact hC _
  | exact za.at _ _|apply za.and
lemma zR {M:Machine}{g:ℕ}(κ:zb M≃ Fin g){m δ:ℕ}(hd:δ≤1)(hm:1< m)(x:HV (8*(m*g*m)+δ) (m^3) (Cls M (m*g) m)): VV m δ (hvc κ x).1 (hvc κ x).2∧(hvc κ x).1 ≠ .uu∧(hvc κ x).1 ≠ .u0∧∀r,(hvc κ x).2 r< m:=by
 have hj:=λ (a:Fin (8*(m*g*m)+δ))↦(yV (m:=m) (g:=g) hd a a.isLt)
 have hJ:∀(t:JT g) i p,JV m δ t i p→ i< m∧p< m:=by
  intro t i p h;cases t
  ·simp only[JV]at h;omega
  ·exact h
 have hs:∀s:Option (Fin (8*(m*g*m)+δ)),SV m δ (sc m g δ s).1 (sc m g δ s).2.1 (sc m g δ s).2.2:=by
  intro s;cases s
  ·exact⟨rfl,rfl⟩
  ·exact(hj _).1
 have hS:∀(t:Option (JT g)) i p,SV m δ t i p→ i< m∧p< m:=by
  intro t i p h;cases t
  ·simp only[SV]at h;omega
  ·exact hJ _ _ _ h
 have ha:∀(l:ℕ)(r:Fin 3),dig m l r< m:=λ l r↦jX m (by omega) l r
 have h8:∀a b c d e f g h:ℕ,a< m→ b< m→ c< m→ d< m→ e< m→ f< m→ g< m→ h< m →
   ∀r,zaj a b c d e f g h r< m:=by
  intro a b c d e f g h _ _ _ _ _ _ _ _ r;fin_cases r<;>assumption
 have h0:0< m:=by omega
 have hlt:∀i j:Fin (8*(m*g*m)+δ),i<j→ jlt (jc m g δ i).1 (jc m g δ j).1 (jc m g δ i).2.1 (jc m g δ i).2.2
   (jc m g δ j).2.1 (jc m g δ j).2.2:=by
  intro i j h
  rw[←yU _ _ _ _ _ _ (hj i).1 (hj j).1,(hj i).2,(hj j).2];exact h
 cases x with
 | lit j b=>
  exact⟨⟨(hj j).1,rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp[hvc],by simp[hvc],
   h8 _ _ _ _ _ _ _ _ (hJ _ _ _ (hj j).1).1 (hJ _ _ _ (hj j).1).2 h0 h0 h0 h0 h0 h0⟩
 | cl c=>
  refine⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp[hvc],by simp[hvc],
   h8 _ _ _ _ _ _ _ _ ?_ ?_ h0 h0 h0 h0 h0 h0⟩
  ·cases c<;>first|exact trivial|exact rfl
  ·cases c<;>first|exact h0|exact Fin.isLt _
  ·cases c<;>exact Fin.isLt _
 | bon s l=>
  exact⟨⟨hs s,rfl,rfl,rfl⟩,by simp[hvc],by simp[hvc],
   h8 _ _ _ _ _ _ _ _ (hS _ _ _ (hs s)).1 (hS _ _ _ (hs s)).2 h0 h0 (ha _ _) (ha _ _) (ha _ _) h0⟩
 | kap j s l=>
  exact⟨⟨(hj j).1,hs s,rfl⟩,by simp[hvc],by simp[hvc],
   h8 _ _ _ _ _ _ _ _ (hJ _ _ _ (hj j).1).1 (hJ _ _ _ (hj j).1).2 (hS _ _ _ (hs s)).1 (hS _ _ _ (hs s)).2
    (ha _ _) (ha _ _) (ha _ _) h0⟩
 | mu i j h=>
  exact⟨⟨(hj i).1,(hj j).1,hlt i j h,rfl,rfl,rfl,rfl⟩,by simp[hvc],by simp[hvc],
   h8 _ _ _ _ _ _ _ _ (hJ _ _ _ (hj i).1).1 (hJ _ _ _ (hj i).1).2 (hJ _ _ _ (hj j).1).1 (hJ _ _ _ (hj j).1).2
    h0 h0 h0 h0⟩
 | nu i j h=>
  exact⟨⟨(hj i).1,(hj j).1,hlt i j h,rfl,rfl,rfl,rfl⟩,by simp[hvc],by simp[hvc],
   h8 _ _ _ _ _ _ _ _ (hJ _ _ _ (hj i).1).1 (hJ _ _ _ (hj i).1).2 (hJ _ _ _ (hj j).1).1 (hJ _ _ _ (hj j).1).2
    h0 h0 h0 h0⟩
lemma Yl {M:Machine}{g:ℕ}(κ:zb M≃ Fin g){m δ:ℕ}(hd:δ≤1)(hm:1< m)(v:VT M g)(q:Fin 8→ℕ)(hq:∀r,q r< m)(hv:VV m δ v q)(h1:v ≠ .uu)(h2:v ≠ .u0): ∃x:HV (8*(m*g*m)+δ) (m^3) (Cls M (m*g) m),hvc κ x=(v,q):=by
 have hJ:∀(t:JT g) i p,JV m δ t i p→∃j:Fin (8*(m*g*m)+δ),jc m g δ j=(t,i,p):=by
  intro t i p h;have hl:=zbk (m:=m) (g:=g) t i p h;obtain⟨a,b,c⟩:=(jQ (m:=m) (g:=g) hd _ hl t i p h).1 rfl;exact⟨⟨_,hl⟩,Prod.ext a (Prod.ext b c)⟩
 have hS:∀(t:Option (JT g)) i p,SV m δ t i p→∃s:Option (Fin (8*(m*g*m)+δ)),sc m g δ s=(t,i,p):=by
  intro t i p h;cases t with
  | none=>obtain⟨rfl,rfl⟩:=h;exact⟨none,rfl⟩
  | some t=>obtain⟨j,hj⟩:=hJ t i p h;exact⟨some j,by simp only[sc,hj]⟩
 have hL:∃l:Fin (m^3),dig (R:=3) m l 0=q 4∧dig (R:=3) m l 1=q 5∧dig (R:=3) m l 2=q 6:=by
  obtain⟨k,hk,h⟩:=yL m (by omega) 3 (λ r↦q ⟨r.val+4,by omega⟩) (λ r↦hq _)
  exact⟨⟨k,hk⟩,h 0,h 1,h 2⟩
 have hlt:∀i j:Fin (8*(m*g*m)+δ),jlt (jc m g δ i).1 (jc m g δ j).1 (jc m g δ i).2.1 (jc m g δ i).2.2
   (jc m g δ j).2.1 (jc m g δ j).2.2→ i<j:=by
  intro i j h
  have hi:=yV (m:=m) (g:=g) hd i i.isLt;have hj:=yV (m:=m) (g:=g) hd j j.isLt;rw[←yU _ _ _ _ _ _ hi.1 hj.1,hi.2,hj.2]at h;exact h
 have eta:=Yh q
 cases v with
 | uu=>exact absurd rfl h1
 | u0=>exact absurd rfl h2
 | lit t b=>
  obtain⟨a,a2,a3,a4,a5,a6,a7⟩:=hv;obtain⟨j,hj⟩:=hJ _ _ _ a;refine⟨.lit j b,?_⟩;rw[a2,a3,a4,a5,a6,a7]at eta;simp only[hvc,hj];rw[←eta]
 | cl c=>
  obtain⟨a,a2,a3,a4,a5,a6,a7⟩:=hv;rw[a2,a3,a4,a5,a6,a7]at eta;cases c with
  | cpA c x y=>
   refine⟨.cl (.cpA ⟨q 0,hq 0⟩ ((eK κ m).symm (⟨q 1,hq 1⟩,c)) x y),?_⟩;simp only[hvc,cc,Qm];rw[←eta]
  | cpB c x y=>
   refine⟨.cl (.cpB ⟨q 0,hq 0⟩ ((eK κ m).symm (⟨q 1,hq 1⟩,c)) x y),?_⟩;simp only[hvc,cc,Qm];rw[←eta]
  | ini c=>
   refine⟨.cl (.ini ((eK κ m).symm (⟨q 1,hq 1⟩,c))),?_⟩;simp only[CV]at a;rw[a]at eta;simp only[hvc,cc,Qm];rw[←eta]
  | acc c=>
   refine⟨.cl (.acc ((eK κ m).symm (⟨q 1,hq 1⟩,c))),?_⟩;simp only[CV]at a;rw[a]at eta;simp only[hvc,cc,Qm];rw[←eta]
  | stp x y z τ=>
   refine⟨.cl (.stp ⟨q 1,hq 1⟩ x y z τ),?_⟩;simp only[CV]at a;rw[a]at eta;simp only[hvc,cc];rw[←eta]
 | bon s=>
  obtain⟨a,a2,a3,a7⟩:=hv;obtain⟨s',hs⟩:=hS _ _ _ a;obtain⟨l,l1,l2,l3⟩:=hL;refine⟨.bon s' l,?_⟩;rw[a2,a3,a7]at eta;simp only[hvc,hs,l1,l2,l3];rw[←eta]
 | kap t s=>
  obtain⟨a,a2,a7⟩:=hv;obtain⟨j,hj⟩:=hJ _ _ _ a;obtain⟨s',hs⟩:=hS _ _ _ a2;obtain⟨l,l1,l2,l3⟩:=hL;refine⟨.kap j s' l,?_⟩;rw[a7]at eta;simp only[hvc,hj,hs,l1,l2,l3];rw[←eta]
 | mu t t'=>
  obtain⟨a,a2,a3,a4,a5,a6,a7⟩:=hv;obtain⟨i,hi⟩:=hJ _ _ _ a;obtain⟨j,hj⟩:=hJ _ _ _ a2;refine⟨.mu i j (hlt i j (by rw[hi,hj];exact a3)),?_⟩
  rw[a4,a5,a6,a7]at eta;simp only[hvc,hi,hj];rw[←eta]
 | nu t t'=>
  obtain⟨a,a2,a3,a4,a5,a6,a7⟩:=hv;obtain⟨i,hi⟩:=hJ _ _ _ a;obtain⟨j,hj⟩:=hJ _ _ _ a2;refine⟨.nu i j (hlt i j (by rw[hi,hj];exact a3)),?_⟩
  rw[a4,a5,a6,a7]at eta;simp only[hvc,hi,hj];rw[←eta]
lemma jt {M:Machine}{g:ℕ}(κ:zb M≃ Fin g){m δ:ℕ}(hd:δ≤1)(hm:0< m): Function.Injective (hvc (δ:=δ) κ (m:=m)):=by
 intro x y h;have hj:=λ (a b:Fin (8*(m*g*m)+δ))↦(Y2 (m:=m) (g:=g) hd a b a.isLt b.isLt).trans W8.symm
 have hs:=zaL (m:=m) (g:=g) hd;have hc:=zaP κ (m:=m);have hl:=Yo hm;have h1:=congrArg Prod.fst h;have hq:∀r,(hvc κ x).2 r=(hvc κ y).2 r:=λ r↦by rw[h]
 have q0:=hq 0;have q1:=hq 1;have q2:=hq 2;have q3:=hq 3;have q4:=hq 4;have q5:=hq 5;have q6:=hq 6
 cases x<;>cases y<;>simp only[hvc,VT.lit.injEq,VT.cl.injEq,VT.bon.injEq,VT.kap.injEq,VT.mu.injEq,
  VT.nu.injEq,reduceCtorEq]at h1
 ·have:=(hj _ _).1 ⟨h1.1,q0,q1⟩;rw[this,h1.2]
 ·have:=(hc _ _).1 ⟨h1,q0,q1⟩;rw[this]
 ·have:=(hs _ _).1 ⟨h1,q0,q1⟩;have e:=(hl _ _).1 ⟨q4,q5,q6⟩;rw[this,e]
 ·have e1:=(hj _ _).1 ⟨h1.1,q0,q1⟩;have:=(hs _ _).1 ⟨h1.2,q2,q3⟩;have e:=(hl _ _).1 ⟨q4,q5,q6⟩;rw[e1,this,e]
 ·have e1:=(hj _ _).1 ⟨h1.1,q0,q1⟩;have e2:=(hj _ _).1 ⟨h1.2,q2,q3⟩;subst e1 e2;rfl
 ·have e1:=(hj _ _).1 ⟨h1.1,q0,q1⟩;have e2:=(hj _ _).1 ⟨h1.2,q2,q3⟩;subst e1 e2;rfl
lemma jB (M:Machine)(w:List Bool)(z:ℕ):zd M w (z:ℤ) = ((w[z]?.map (symbol M.extra)).getD none,if z=0 then some 0 else none):=by
 unfold zd ze;simp only[sub_zero];rw[js];rcases z with _|z
 ·simp;rfl
 ·have:¬((z+1:ℕ):ℤ)=0:=by omega
  rw[Qn this,Qn (Nat.succ_ne_zero z)]
lemma jx (M:Machine)(c0:ℕ)(w:List Bool)(z:ℕ):
  (match (zs c0 w)[z]? with|some (some b)=>some (Sum.inl b)|_=>none:Alphabet M.extra) =
   (w[z]?.map (symbol M.extra)).getD none:=by
 unfold zs
 by_cases h:z< w.length
 ·rw[Qs (by simpa using h),WJ,Wi h];rfl
 ·rw[QU (by simp;omega),Xy,Wc (by omega:w.length≤ z)]
  split_ifs<;>rfl
def YD (M:Machine){d:ℕ}(x:List (Option Bool))(p:Fin (d+3)→ℕ):zb M:=
 if p (Fin.last _)=1∧∀r:Fin (d+3),r≠0→ r≠Fin.last _→ p r=0 then
  ((match x[p 0]? with|some (some b)=>some (.inl b)|_=>none),if p 0=0 then some 0 else none)
 else zS M
lemma Y9 (M:Machine){d:ℕ}(a:zb M): za (λ x (p:Fin (d+3)→ℕ)↦YD M x p=a):=by
 have h1:za (λ (x:List (Option Bool))(p:Fin (d+3)→ℕ)↦
   p (Fin.last _)=1∧¬∃r:Fin (d+3),(r≠0∧r≠Fin.last _)∧¬p r=0):=
  (za.at _ 1).and (za.ex (λ r↦(za.const _).and (za.at r 0).not)).not
 have hl:∀f:Option Bool→Bool,za (λ (x:List (Option Bool))(p:Fin (d+3)→ℕ)↦
   ∃a,x[p 0]?=some a∧f a=true):=λ f↦za.letter 0 f
 have h2:za (λ (x:List (Option Bool))(p:Fin (d+3)→ℕ)↦
   ∃a0,x[p 0]?=some a0∧decide ((match a0 with|some b=>some (Sum.inl b)|none=>none)=a.1)=true):=hl _
 have h3:za (λ (x:List (Option Bool))(p:Fin (d+3)→ℕ)↦
   (p 0=0∧a.2=some 0)∨(¬p 0=0∧a.2=none)):=
  ((za.at 0 0).and (za.const _)).or ((za.at 0 0).not.and (za.const _))
 refine((h1.and (h2.and h3)).or (h1.not.and (za.const (a=zS M)))).congr (λ x p hp↦?_)
 unfold YD
 have hc:(p (Fin.last _)=1∧¬∃r:Fin (d+3),(r≠0∧r≠Fin.last _)∧¬p r=0)↔
   (p (Fin.last _)=1∧∀r:Fin (d+3),r≠0→ r≠Fin.last _→ p r=0):=by
  simp only[Xo,not_and,not_not,and_imp]
 rw[hc]
 split_ifs with h h0
 ·rw[Wi (hp 0)];obtain⟨a1,a2⟩:=a;rw[eq_true h];cases x[p 0]'(hp 0)<;>simp[h0,Prod.ext_iff,WD]
 ·rw[Wi (hp 0)];obtain⟨a1,a2⟩:=a;rw[eq_true h];cases x[p 0]'(hp 0)<;>simp[h0,Prod.ext_iff,WD]
 ·simp only[h,Qv,We,Qt,QD];exact WD
lemma yy {l d k:ℕ}(hl:1< l)(hk:k< l^(d+3)): (dig (R:=d+3) l k (Fin.last _)=1∧∀r:Fin (d+3),r≠0→ r≠Fin.last _→ dig l k r=0)↔
   l^(d+2)≤ k∧k< l^(d+2)+ l:=by
 have hp:0< l:=by omega
 have e2:l^(d+3)=l^(d+2)*l:=WZ _ _;have e0:l^(d+2)=l*l^(d+1):=by ring
 have hc:0< l^(d+1):=QX hp
 have back:∀z,z< l→(dig (R:=d+3) l (l^(d+2)+z) (Fin.last _)=1∧
   ∀r:Fin (d+3),r≠0→ r≠Fin.last _→ dig l (l^(d+2)+z) r=0):=by
  intro z hz
  have ha:z< l^(d+2):=hz.trans_le (Wk (by omega) l)
  constructor
  ·show(l^(d+2)+z)/l^(d+2)%l=1;rw[Nat.add_div_left _ (QX hp),Q5 ha];exact QF hl
  ·intro r h0 h1;have hb:r.val≠0:=λ h↦h0 (QH h)
   have hd:r.val< d+2:=by
    have:=r.isLt;have:r.val≠d+2:=λ h↦h1 (QH h)
    omega
   obtain⟨s,hs⟩:∃s,d+2=r.val+(s+1):=⟨d+1-r.val,by omega⟩
   show(l^(d+2)+z)/l^r.val%l=0
   rw[hs,pow_add,Nat.mul_add_div (QX hp),Q5 (hz.trans_le (Wk hb l)),
    Nat.add_zero,WZ,Nat.mul_mod_left]
 constructor
 ·rintro⟨h1,h2⟩;have hz:=Q8 k hp
  have:k=l^(d+2)+ k%l:=by
   refine yz l hp (d+3) _ _ hk ?_ (λ r↦?_)
   ·rw[e2];nlinarith [Wk (n:=d+2) (by omega) l]
   ·obtain⟨b1,b2⟩:=back _ hz;by_cases h0:r=0
    ·subst h0;show k/l^0%l=(l^(d+2)+ k%l)/l^0%l;rw[pow_zero,XO,XO,e0,Nat.mul_add_mod,XN]
    ·by_cases h3:r=Fin.last _
     ·subst h3;rw[h1,b1]
     ·rw[h2 r h0 h3,b2 r h0 h3]
  omega
 ·rintro⟨h1,h2⟩;obtain⟨z,rfl⟩:=QG h1;exact back z (by omega)
lemma YC (M:Machine)(c0:ℕ)(hc0:1<c0)(d:ℕ)(w:List Bool)(k:ℕ)(hk:k<(zs c0 w).length^(d+3)): (jk c0 (YD M (d:=d)) w)[k]?=some (zd M w ((k:ℤ) - ((zs c0 w).length^(d+2):ℕ))):=by
 obtain⟨hd,he,hf⟩:=zo c0 w;unfold jk;rw[WJ,List.getElem?_range hk,Wj];congr 1;unfold YD;set l:=(zs c0 w).length with hl
 have hb:1< l:=by omega
 have ha:dig (R:=d+3) l k 0=k%l:=by show k/l^0%l=_;simp
 have hc:l ∣ l^(d+2):=Dvd.intro_left (l^(d+1)) (by ring)
 split_ifs with h h0
 ·rw[yy hb hk]at h;obtain⟨z,rfl⟩:=QG h.1
  have hz:(l^(d+2)+ z)%l=z:=by
   rw[XP,XB hc,QW,XN,QF (by omega)]
  rw[ha,hz]at h0
  have:((l^(d+2)+z:ℕ):ℤ) - (l^(d+2):ℕ)=z:=by push_cast;ring
  rw[this,jB,ha,hz,←jx M c0 w z,Qp h0]
 ·rw[yy hb hk]at h;obtain⟨z,rfl⟩:=QG h.1
  have hz:(l^(d+2)+ z)%l=z:=by
   rw[XP,XB hc,QW,XN,QF (by omega)]
  rw[ha,hz]at h0
  have:((l^(d+2)+z:ℕ):ℤ) - (l^(d+2):ℕ)=z:=by push_cast;ring
  rw[this,jB,ha,hz,←jx M c0 w z,Qn h0]
 ·rw[yy hb hk]at h;refine(yP M w _ ?_ ?_).symm
  ·by_cases h1:l^(d+2)≤ k
   ·right;have:l^(d+2)+ l≤ k:=by omega
    have h3:((l^(d+2)+ l:ℕ):ℤ)≤ k:=by exact_mod_cast this
    push_cast at h3 ⊢;omega
   ·left;have:k< l^(d+2):=by omega
    have h3:((k:ℕ):ℤ)<((l^(d+2):ℕ):ℤ):=by exact_mod_cast this
    omega
  ·intro h3;apply h;have:(k:ℤ)=((l^(d+2):ℕ):ℤ):=by omega
   have:k=l^(d+2):=by exact_mod_cast this
   omega
def AA (M:Machine){g:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(m δ:ℕ)(Lt:ℕ→zb M→Prop)(v:VT M g)(q:Fin 8→ℕ)(v':VT M g)(q':Fin 8→ℕ):Prop:=
 (v = .u0∧v' ≠ .u0)∨(v ≠ .u0∧v' = .u0) ∨
 (v = .uu∧v' = .uu∧δ=0∧∃r,¬q r=q' r) ∨
 (v = .uu∧(v' ≠ .uu∧v' ≠ .u0)∧δ=0)∨((v ≠ .uu∧v ≠ .u0)∧v' = .uu∧δ=0) ∨
 (((v ≠ .uu∧v ≠ .u0)∧(v' ≠ .uu∧v' ≠ .u0))∧¬(v=v'∧¬∃r,¬q r=q' r)∧
  ¬(HL M hg κ m Lt v q v' q'∨HL M hg κ m Lt v' q' v q))
lemma zaU {M:Machine}{R g:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(δ:ℕ)(v v':VT M g)(a b:Fin 8→Fin R): za (λ (x:List (zb M)) p↦AA M hg κ x.length δ (λ n s↦∃a,x[n]?=some a∧decide (a=s)=true) v (λ r↦p (a r)) v' (λ r↦p (b r))):=by
 have ha:za (λ (_:List (zb M))(p:Fin R→ℕ)↦∃r,¬p (a r)=p (b r)):=
  za.ex (λ r↦(za.eq _ _).not)
 unfold AA
 exact(za.const _).or ((za.const _).or
  (((za.const _).and ((za.const _).and ((za.const _).and ha))).or ((za.const _).or ((za.const _).or
   ((za.const _).and (((za.const _).and ha.not).not.and ((zaT hg κ v v' a b).or (zaT hg κ v' v b a)).not))))))
lemma Yq {M:Machine}{g:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(m:ℕ)(Lt Lt':ℕ→zb M→Prop)(h:∀n,n< m→∀s,(Lt n s↔Lt' n s))(v:VT M g)(q:Fin 8→ℕ)(v':VT M g)(q':Fin 8→ℕ)(hq':q' 1< m):HL M hg κ m Lt v q v' q'↔HL M hg κ m Lt' v q v' q':=by
 cases v<;>cases v'<;>simp only[HL]
 rename_i c;cases c<;>simp only[CI,h _ hq']
lemma zaF {M:Machine}{g:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(m δ:ℕ)(Lt Lt':ℕ→zb M→Prop)(h:∀n,n< m→∀s,(Lt n s↔Lt' n s))(v:VT M g)(q:Fin 8→ℕ)(v':VT M g)(q':Fin 8→ℕ)(hq:q 1< m)(hq':q' 1< m):AA M hg κ m δ Lt v q v' q'↔AA M hg κ m δ Lt' v q v' q':=by
 unfold AA;rw[Yq hg κ m Lt Lt' h v q v' q' hq',Yq hg κ m Lt Lt' h v' q' v q hq]
def TV {M:Machine}{g:ℕ}(δ:ℕ)(v:VT M g):Prop:=v = .bon none∨(δ=0∧v = .uu)∨v = .u0
def aq (r:Fin 8):Fin 19:=⟨r.val+9,by omega⟩
def bq (r:Fin 8):Fin 19:=⟨r.val,by omega⟩
def z9 (r:Fin 9):Fin 19:=⟨r.val,by omega⟩
def z18 (r:Fin 18):Fin 19:=⟨r.val,by omega⟩
def LA {M:Machine}{g K:ℕ}(τ:VT M g≃ Fin K)(m δ:ℕ)(p:Fin 19→ℕ)(v:VT M g):Prop:=
 p 17=(τ v).val∧VV m δ v (λ r↦p (aq r))
def LB {M:Machine}{g K:ℕ}(τ:VT M g≃ Fin K)(m δ:ℕ)(p:Fin 19→ℕ)(v:VT M g):Prop:=
 p 8=(τ v).val∧VV m δ v (λ r↦p (bq r))
def LtW {M:Machine}(x:List (zb M)):ℕ→zb M→Prop:=
 λ n s↦∃a,x[n]?=some a∧decide (a=s)=true
def Tt {M:Machine}{g K:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(τ:VT M g≃ Fin K)(δ:ℕ)(x:List (zb M))(p:Fin 19→ℕ):Prop:=
 (p 18=0∧(∃v,LA τ x.length δ p v)∧¬∃r,¬p (z9 r)=0) ∨
 (p 18=2∧∃v v',LA τ x.length δ p v∧LB τ x.length δ p v'∧
  AA M hg κ x.length δ (LtW x) v (λ r↦p (aq r)) v' (λ r↦p (bq r))) ∨
 (p 18=3∧(∃v,LA τ x.length δ p v∧TV δ v)∧¬∃r,¬p (z9 r)=0)
def Ff {M:Machine}{g K:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(τ:VT M g≃ Fin K)(δ:ℕ)(x:List (zb M))(p:Fin 19→ℕ):Prop:=
 (p 18=1∧¬∃r,¬p (z18 r)=0) ∨
 (p 18=2∧∃v v',LA τ x.length δ p v∧LB τ x.length δ p v'∧
  ¬AA M hg κ x.length δ (LtW x) v (λ r↦p (aq r)) v' (λ r↦p (bq r))) ∨
 (p 18=4∧¬∃r,¬p (z18 r)=0)
lemma zaQ {M:Machine}{g K:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(τ:VT M g≃ Fin K)(δ:ℕ): za (Tt hg κ τ δ):=by
 haveI:=yt M g
 have la:∀v,za (λ (x:List (zb M)) p↦LA τ x.length δ p v):=
  λ v↦(za.at 17 _).and (Yp δ v aq)
 have lb:∀v,za (λ (x:List (zb M)) p↦LB τ x.length δ p v):=
  λ v↦(za.at 8 _).and (Yp δ v bq)
 have hz:za (λ (_:List (zb M))(p:Fin 19→ℕ)↦¬∃r,¬p (z9 r)=0):=
  (za.ex (λ r↦(za.at _ _).not)).not
 exact((za.at 18 0).and ((za.ex la).and hz)).or
  (((za.at 18 2).and (za.ex (λ v↦za.ex (λ v'↦(la v).and ((lb v').and (zaU hg κ δ v v' aq bq)))))).or
  ((za.at 18 3).and ((za.ex (λ v↦(la v).and (za.const _))).and hz)))
lemma zbV {M:Machine}{g K:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(τ:VT M g≃ Fin K)(δ:ℕ): za (Ff hg κ τ δ):=by
 haveI:=yt M g
 have la:∀v,za (λ (x:List (zb M)) p↦LA τ x.length δ p v):=
  λ v↦(za.at 17 _).and (Yp δ v aq)
 have lb:∀v,za (λ (x:List (zb M)) p↦LB τ x.length δ p v):=
  λ v↦(za.at 8 _).and (Yp δ v bq)
 have hz:za (λ (_:List (zb M))(p:Fin 19→ℕ)↦¬∃r,¬p (z18 r)=0):=
  (za.ex (λ r↦(za.at _ _).not)).not
 exact((za.at 18 1).and hz).or
  (((za.at 18 2).and (za.ex (λ v↦za.ex (λ v'↦(la v).and ((lb v').and (zaU hg κ δ v v' aq bq).not))))).or
  ((za.at 18 4).and hz))
open Classical in noncomputable def f2 {M:Machine}{g K:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(τ:VT M g≃ Fin K)(δ:ℕ)(x:List (zb M))(p:Fin 19→ℕ):Option Bool:=
 if Tt hg κ τ δ x p then some true else if Ff hg κ τ δ x p then some false else none
lemma zbp {M:Machine}{g K:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(τ:VT M g≃ Fin K)(δ:ℕ)(x:List (zb M))(p:Fin 19→ℕ):f2 hg κ τ δ x p=some true↔Tt hg κ τ δ x p:=by
 unfold f2;by_cases h:Tt hg κ τ δ x p
 ·rw[Qp h];exact WI rfl h
 ·rw[Qn h];refine Wn ?_ h;split_ifs<;>simp
lemma zaw {M:Machine}{g K:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(τ:VT M g≃ Fin K)(δ:ℕ)(x:List (zb M))(p:Fin 19→ℕ): f2 hg κ τ δ x p=some false↔¬Tt hg κ τ δ x p∧Ff hg κ τ δ x p:=by
 unfold f2;by_cases h:Tt hg κ τ δ x p
 ·rw[Qp h];exact Wn (by simp) (λ h'↦h'.1 h)
 ·rw[Qn h];by_cases h':Ff hg κ τ δ x p
  ·rw[Qp h'];exact WI rfl ⟨h,h'⟩
  ·rw[Qn h'];exact Wn (by simp) (λ h2↦h' h2.2)
lemma zbM {M:Machine}{g K:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(τ:VT M g≃ Fin K)(δ:ℕ)(b:Bool): za (λ x p↦f2 hg κ τ δ x p=some b):=by
 cases b
 ·refine((zaQ hg κ τ δ).not.and (zbV hg κ τ δ)).congr (λ x p _↦?_)
  unfold f2;split_ifs<;>simp[*]
 ·refine(zaQ hg κ τ δ).congr (λ x p _↦?_)
  unfold f2;split_ifs<;>simp[*]
lemma zaO {m R r:ℕ}(hm:0< m)(a b:ℕ)(h:r< R):(a*m^R+ b)/m^r%m=b/m^r%m:=by
 obtain⟨s,rfl⟩:∃s,R=r+(s+1):=⟨R-r-1,by omega⟩
 have e:a*m^(r+(s+1))+ b=m^r*(m*(m^s*a))+ b:=by ring
 rw[e,Nat.mul_add_div (QX hm),Nat.mul_add_mod]
lemma Y7 {m R s:ℕ}(hm:0< m)(a b:ℕ)(h:b< m^R):(a*m^R+ b)/m^(R+s)%m=a/m^s%m:=by
 rw[pow_add,←Wp,QJ,Ws _ _ (QX hm),Q5 h,
  QW]
lemma yZ {M:Machine}{g K:ℕ}(hg:0< g)(κ:zb M≃ Fin g)(τ:VT M g≃ Fin K)(δ:ℕ)(u:List (zb M))(hm5:5≤ u.length)(hK:K≤ u.length){V:Type}(cd:V→VT M g×(Fin 8→ℕ))(Adj:V→V→Prop)(Thr:V→Prop)(hinj:Function.Injective cd)(hval:∀x,VV u.length δ (cd x).1 (cd x).2∧∀r,(cd x).2 r< u.length)(hsurj:∀v q,(∀r,q r< u.length)→VV u.length δ v q→∃x,cd x=(v,q))(hadj:∀x y,Adj x y↔AA M hg κ u.length δ (LtW u) (cd x).1 (cd x).2 (cd y).1 (cd y).2)(hthr:∀x,Thr x↔TV δ (cd x).1)(hsymm:∀u v,Adj u v→ Adj v u)(hirr:∀u,¬Adj u u): ∃(n:ℕ)(G:SimpleGraph (Fin n))(ev:V≃ Fin n),(∀x y,G.Adj (ev x) (ev y)↔Adj x y)∧(List.range (u.length^19)).filterMap (λ k↦f2 hg κ τ δ u (dig u.length k)) = graphCode G ++ unary (Nat.card {x // Thr x}):=by
 classical
 set m:=u.length with hm
 have ha:0< m:=by omega
 let DP:ℕ→V→Prop:=λ i x↦i< m^9∧(∀r:Fin 8,i/m^r.val%m=(cd x).2 r)∧
  i/m^8%m=(τ (cd x).1).val
 have DPu:∀i x y,DP i x→ DP i y→ x=y:=by
  rintro i x y ⟨_,a1,a2⟩ ⟨_,b1,b2⟩;exact hinj (Prod.ext (τ.injective (QH (a2.symm.trans b2))) (funext λ r↦(a1 r).symm.trans (b1 r)))
 let D:ℕ→Option V:=λ i↦if h:∃x,DP i x then some h.choose else none
 have hD:∀i x,D i=some x↔DP i x:=by
  intro i x;by_cases h:∃x,DP i x
  ·simp only[D,WQ h,Option.some.injEq];exact⟨λ e↦e▸h.choose_spec,λ e↦DPu i _ _ h.choose_spec e⟩
  ·simp only[D,WR h];exact⟨λ e↦(by cases e),λ e↦absurd ⟨x,e⟩ h⟩
 have r19:m^19=m*(m^9*m^9):=by ring
 let F:ℕ→ℕ→ℕ→Option Bool:=λ ph i j↦
  if ph< m then f2 hg κ τ δ u (dig m (ph*(m^9*m^9)+(i*m^9+j))) else none
 have out:(List.range (m^19)).filterMap (λ k↦f2 hg κ τ δ u (dig m k)) =
   (List.range m).flatMap (λ ph↦(List.range (m^9)).flatMap
    (λ i↦(List.range (m^9)).filterMap (F ph i))):=by
  rw[r19,zK]
  refine Xf (λ ph hb↦?_)
  rw[zK];refine Xf (λ i _↦?_)
  refine Wv (λ j _↦?_)
  simp only[F,Qp (Q6.1 hb)]
 rw[out]
 have dg:∀ph i j,ph< m→ i< m^9→ j< m^9→∀p:Fin 19→ℕ,p=dig m (ph*(m^9*m^9)+(i*m^9+j)) →
   p 18=ph∧p 17=i/m^8%m∧p 8=j/m^8%m∧(∀r,p (aq r)=i/m^r.val%m)∧
   (∀r,p (bq r)=j/m^r.val%m)∧(∀r,p (z9 r)=j/m^r.val%m):=by
  rintro ph i j hb hi hj p rfl
  have e:ph*(m^9*m^9)+(i*m^9+j)=(ph*m^9+i)*m^9+j:=by ring
  have lo:∀r,r<9→(ph*(m^9*m^9)+(i*m^9+j))/m^r%m=j/m^r%m:=λ r hr↦by
   rw[e];exact zaO ha _ _ hr
  have mid:∀r,r<9→(ph*(m^9*m^9)+(i*m^9+j))/m^(9+r)%m=i/m^r%m:=λ r hr↦by
   rw[e,Y7 ha _ _ hj];exact zaO ha _ _ hr
  refine⟨?_,mid 8 (by omega),lo 8 (by omega),λ r↦?_,λ r↦lo r.val (by have:=r.isLt;omega),λ r↦lo r.val r.isLt⟩
  ·show(ph*(m^9*m^9)+(i*m^9+j))/m^(9+(9+0))%m=ph;rw[e,Y7 ha _ _ hj,Y7 ha _ _ hi,pow_zero,XO,QF hb]
  ·show(ph*(m^9*m^9)+(i*m^9+j))/m^(r.val+9)%m=_;rw[QJ r.val 9];exact mid _ (by omega)
 have hd:∀i,i< m^9→∀(v:VT M g)(q:Fin 8→ℕ)(t:ℕ),(∀r,q r=i/m^r.val%m)→ t=i/m^8%m →
   ((t=(τ v).val∧VV m δ v q)↔∃x,D i=some x∧cd x=(v,q)):=by
  intro i hi v q t hq ht
  constructor
  ·rintro⟨h1,h2⟩;obtain⟨x,hx⟩:=hsurj v q (λ r↦by rw[hq];exact Q8 _ ha) h2
   exact⟨x,(hD i x).2 ⟨hi,λ r↦by rw[hx];exact(hq r).symm,by rw[hx,←ht,h1]⟩,hx⟩
  ·rintro⟨x,h1,h2⟩;obtain⟨_,_,h3⟩:=(hD i x).1 h1;have:=(hval x).1;rw[h2]at this h3;exact⟨ht.trans h3,this⟩
 have zero_iff:∀j,j< m^9→((¬∃r:Fin 9,¬j/m^r.val%m=0)↔j=0):=by
  intro j hj;constructor
  ·intro h;refine yz m ha 9 j 0 hj (QX ha) (λ r↦?_)
   by_contra h';exact h ⟨r,λ h2↦h' (h2.trans (by simp[dig]))⟩
  ·rintro rfl ⟨r,hr⟩;exact hr (by simp)
 have zero18:∀i j,i< m^9→ j< m^9→∀p:Fin 19→ℕ,(∀r,p (aq r)=i/m^r.val%m) →
   p 17=i/m^8%m→(∀r,p (z9 r)=j/m^r.val%m)→((¬∃r,¬p (z18 r)=0)↔i=0∧j=0):=by
  intro i j hi hj p h1 h2 h3
  constructor
  ·intro h;have h':∀r,p (z18 r)=0:=λ r↦by by_contra h';exact h ⟨r,h'⟩
   constructor
   ·refine(zero_iff i hi).1 ?_;rintro⟨r,hr⟩;by_cases h8:r.val<8
    ·exact hr ((h1 ⟨r.val,h8⟩).symm.trans (h' ⟨r.val+9,by omega⟩))
    ·have e8:r.val=8:=by omega
     rw[e8]at hr;exact hr (h2.symm.trans (h' 17))
   ·refine(zero_iff j hj).1 ?_;rintro⟨r,hr⟩;exact hr ((h3 r).symm.trans (h' ⟨r.val,by omega⟩))
  ·rintro⟨rfl,rfl⟩ ⟨r,hr⟩;apply hr;by_cases h9:r.val<9
   ·exact(h3 ⟨r.val,h9⟩).trans (by simp)
   ·by_cases hn:r.val<17
    ·have:=h1 ⟨r.val-9,by omega⟩
     have e:aq ⟨r.val-9,by omega⟩=z18 r:=QH (by simp only[aq,z18];omega)
     rw[e]at this;exact this.trans (by simp)
    ·have e:z18 r=17:=QH (by show r.val=17;omega)
     rw[e];exact h2.trans (by simp)
 have sem:∀ph i j,ph< m→ i< m^9→ j< m^9 →
   (Tt hg κ τ δ u (dig m (ph*(m^9*m^9)+(i*m^9+j)))↔(ph=0∧(∃x,D i=some x)∧j=0) ∨
    (ph=2∧∃x y,D i=some x∧D j=some y∧Adj x y) ∨
    (ph=3∧(∃x,D i=some x∧Thr x)∧j=0))∧
   (Ff hg κ τ δ u (dig m (ph*(m^9*m^9)+(i*m^9+j)))↔(ph=1∧i=0∧j=0) ∨
    (ph=2∧∃x y,D i=some x∧D j=some y∧¬Adj x y) ∨
    (ph=4∧i=0∧j=0)):=by
  intro ph i j hb hi hj
  obtain⟨p,hp⟩:∃p:Fin 19→ℕ,p=dig m (ph*(m^9*m^9)+(i*m^9+j)):=⟨_,rfl⟩;obtain⟨d1,d2,d3,d4,d5,d6⟩:=dg ph i j hb hi hj p hp;rw[←hp]
  have la:∀v,LA τ m δ p v↔∃x,D i=some x∧cd x=(v,λ r↦p (aq r)):=
   λ v↦hd i hi v _ _ d4 d2
  have lb:∀v,LB τ m δ p v↔∃x,D j=some x∧cd x=(v,λ r↦p (bq r)):=
   λ v↦hd j hj v _ _ d5 d3
  have lax:∀x,D i=some x→ cd x=((cd x).1,λ r↦p (aq r)):=λ x hx↦
   Prod.ext rfl (funext λ r↦(((hD i x).1 hx).2.1 r).symm.trans (d4 r).symm)
  have lbx:∀x,D j=some x→ cd x=((cd x).1,λ r↦p (bq r)):=λ x hx↦
   Prod.ext rfl (funext λ r↦(((hD j x).1 hx).2.1 r).symm.trans (d5 r).symm)
  have hz:(¬∃r,¬p (z9 r)=0)↔j=0:=by
   rw[←zero_iff j hj];simp only[d6]
  have hh:=zero18 i j hi hj p d4 d2 d6
  have e0:(∃v,LA τ m δ p v)↔∃x,D i=some x:=by
   constructor
   ·rintro⟨v,h⟩;obtain⟨x,hx,_⟩:=(la v).1 h;exact⟨x,hx⟩
   ·rintro⟨x,hx⟩;exact⟨_,(la _).2 ⟨x,hx,lax x hx⟩⟩
  have e3:(∃v,LA τ m δ p v∧TV δ v)↔∃x,D i=some x∧Thr x:=by
   constructor
   ·rintro⟨v,h,h'⟩;obtain⟨x,hx,hc⟩:=(la v).1 h;exact⟨x,hx,(hthr x).2 (by rw[hc];exact h')⟩
   ·rintro⟨x,hx,h'⟩;exact⟨_,(la _).2 ⟨x,hx,lax x hx⟩,(hthr x).1 h'⟩
  have e2:∀(f:Prop→Prop),(∃v v',LA τ m δ p v∧LB τ m δ p v'∧
    f (AA M hg κ m δ (LtW u) v (λ r↦p (aq r)) v' (λ r↦p (bq r))))↔
    ∃x y,D i=some x∧D j=some y∧f (Adj x y):=by
   intro f
   constructor
   ·rintro⟨v,v',h,h',hA⟩;obtain⟨x,hx,hc⟩:=(la v).1 h;obtain⟨y,hy,hk⟩:=(lb v').1 h';refine⟨x,y,hx,hy,?_⟩;rw[propext (hadj x y),hc,hk];exact hA
   ·rintro⟨x,y,hx,hy,hA⟩;refine⟨_,_,(la _).2 ⟨x,hx,lax x hx⟩,(lb _).2 ⟨y,hy,lbx y hy⟩,?_⟩;rw[propext (hadj x y)]at hA;have a1:=congrArg Prod.snd (lax x hx);have a2:=congrArg Prod.snd (lbx y hy);simp only at a1 a2;rw[←a1,←a2];exact hA
  unfold Tt Ff
  rw[←hm,d1,e0,e3,hz,hh]
  exact⟨W0 Qa (W0 (and_congr_right' (e2 id)) Qa),
   W0 Qa (W0 (and_congr_right' (e2 Not)) Qa)⟩
 have ft:∀ph i j,ph< m→ i< m^9→ j< m^9→(F ph i j=some true↔
   Tt hg κ τ δ u (dig m (ph*(m^9*m^9)+(i*m^9+j)))):=by
  intro ph i j h _ _
  simp only[F,Qp h];exact zbp _ _ _ _ _ _
 have ff:∀ph i j,ph< m→ i< m^9→ j< m^9→(F ph i j=some false↔
   ¬Tt hg κ τ δ u (dig m (ph*(m^9*m^9)+(i*m^9+j)))∧Ff hg κ τ δ u (dig m (ph*(m^9*m^9)+(i*m^9+j)))):=by
  intro ph i j h _ _
  simp only[F,Qp h];exact zaw _ _ _ _ _ _
 have ft':∀ph i j,ph< m→ i< m^9→ j< m^9→(F ph i j=some true↔_):=
  λ ph i j a b c↦(ft ph i j a b c).trans (sem ph i j a b c).1
 have ff':∀ph i j,ph< m→ i< m^9→ j< m^9→(F ph i j=some false↔_):=
  λ ph i j a b c↦(ff ph i j a b c).trans (WE (QO (sem ph i j a b c).1) (sem ph i j a b c).2)
 refine zao (m^9) (QX ha) D Adj Thr ?_ ?_ ?_ hsymm hirr m F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm5
 ·intro i hi;rcases h:D i with _|x
  ·rfl
  ·exact absurd ((hD i x).1 h).1 (by omega)
 ·intro i j x h1 h2;obtain⟨a1,a2,a3⟩:=(hD i x).1 h1;obtain⟨b1,b2,b3⟩:=(hD j x).1 h2;refine yz m ha 9 i j a1 b1 (λ r↦?_)
  by_cases h8:r.val<8
  ·exact(a2 ⟨r.val,h8⟩).trans (b2 ⟨r.val,h8⟩).symm
  ·have e8:r.val=8:=by omega
   show i/m^r.val%m=j/m^r.val%m;rw[e8,a3,b3]
 ·intro x
  obtain⟨i,hi,h⟩:=yL m ha 9 (λ r↦if h:r.val<8 then(cd x).2 ⟨r.val,h⟩ else(τ (cd x).1).val)
   (λ r↦by
    split_ifs
    ·exact(hval x).2 _
    ·exact(τ _).isLt.trans_le hK)
  refine⟨i,(hD i x).2 ⟨hi,λ r↦?_,?_⟩⟩
  ·have:=h ⟨r.val,by omega⟩
   rw[WQ r.isLt]at this;exact this
  ·have:=h ⟨8,by omega⟩
   rw[WR (by simp)]at this;exact this
 ·intro i j hi hj;rw[ft' 0 i j (by omega) hi hj];simp
 ·intro i j hi hj h;rw[ff' 0 i j (by omega) hi hj]at h;simp at h
 ·intro i j hi hj;rw[ff' 1 i j (by omega) hi hj];simp
 ·intro i j hi hj h;rw[ft' 1 i j (by omega) hi hj]at h;simp at h
 ·intro i j hi hj;rw[ft' 2 i j (by omega) hi hj];simp
 ·intro i j hi hj;rw[ff' 2 i j (by omega) hi hj]
  simp only[OfNat.ofNat_ne_zero,Qv,Qt,QD,Qd,OfNat.ofNat_ne_one,Nat.reduceEqDiff];constructor
  ·exact λ h↦h.2
  ·rintro⟨x,y,h1,h2,h3⟩;refine⟨?_,x,y,h1,h2,h3⟩;rintro⟨x',y',he,hf,hl⟩;rw[h1]at he;rw[h2]at hf;cases he;cases hf;exact h3 hl
 ·intro i j hi hj;rw[ft' 3 i j (by omega) hi hj];simp
 ·intro i j hi hj h;rw[ff' 3 i j (by omega) hi hj]at h;simp at h
 ·intro i j hi hj;rw[ff' 4 i j (by omega) hi hj];simp
 ·intro i j hi hj h;rw[ft' 4 i j (by omega) hi hj]at h;simp at h
 ·intro ph i j h5 hi hj;by_cases h:ph< m
  ·have a:=ft' ph i j h hi hj;have b:=ff' ph i j h hi hj;rcases hF:F ph i j with _|b'
   ·rfl
   ·exfalso;cases b'
    ·rcases (b.1 hF).2 with h|h|h<;>omega
    ·rcases a.1 hF with h|h|h<;>omega
  ·simp only[F,Qn h]
lemma zbZ (C d g K n l:ℕ)(hl:n+(C+8*g+ K+10)≤ l)(hodd:l%2=1): polynomial C d n≤ l^(d+2)∧l^(d+2)+ polynomial C d n+n< l^(d+3)∧ g*(2*polynomial C d n+n+1)≤ l^(d+3) - 1∧8*g+7≤ l^(d+3)∧K≤ l^(d+3)∧5≤ l^(d+3)∧ l^(d+3)%2=1:=by
 set a:=l^(d+1) with ha
 have e2:l^(d+2)=l*a:=by rw[ha];ring
 have e3:l^(d+3)=l*(l*a):=by rw[ha];ring
 have hb:l≤ a:=Wk (by omega) l
 have hS:polynomial C d n≤ a:=by
  have:a=l*l^d:=by rw[ha];ring
  rw[this];unfold polynomial;exact Xq (by omega) (Wz (by omega) _)
 have hc:a≤ l*a:=XC _ (by omega)
 have hd:10*(l*a)≤ l*(l*a):=Ql _ (by omega)
 have he:8*g*a≤ l*a:=Ql _ (by omega)
 have hf:g*(2*polynomial C d n+n+1)≤ g*(3*a):=Qk _ (by omega)
 have e4:g*(3*a)=3*(g*a):=by ring
 have e5:8*g*a=8*(g*a):=by ring
 refine⟨by rw[e2];omega,by rw[e2,e3];omega,by rw[e3];omega,by rw[e3];omega,by rw[e3];omega,
  by rw[e3];omega,?_⟩
 simp[Nat.pow_mod,hodd]
lemma zaK (m g δ:ℕ)(h:8*g+7≤ m)(hd:δ≤1):8*(m*g*m)+δ+5< m^3:=by
 have h1:(8*g+7)*(m*m)≤ m*(m*m):=Ql _ h;have e1:(8*g+7)*(m*m)=8*(m*g*m)+7*(m*m):=by ring
 have e2:m^3=m*(m*m):=by ring
 have h2:1≤ m*m:=W4 (by omega) (by omega)
 omega
lemma zbC {M:Machine}{g K:ℕ}(κ:zb M≃ Fin g)(τ:VT M g≃ Fin K){m δ:ℕ}(hd:δ≤1)(hm:1< m)(hK:K≤ m):Nat.card (HV (8*(m*g*m)+δ) (m^3) (Cls M (m*g) m))≤ m^8:=by
 haveI:=yt M g
 let f:HV (8*(m*g*m)+δ) (m^3) (Cls M (m*g) m)→VT M g×(Fin 7→Fin m):=λ x↦
  ((hvc κ x).1,λ r↦⟨(hvc κ x).2 r.castSucc,(zR κ hd hm x).2.2.2 _⟩)
 have h7:∀x:HV (8*(m*g*m)+δ) (m^3) (Cls M (m*g) m),(hvc κ x).2 (Fin.last 7)=0:=by
  intro x;cases x<;>rfl
 have hf:Function.Injective f:=by
  intro x y h;have h0:=congrArg Prod.fst h;have h1:(hvc κ x).1=(hvc κ y).1:=h0;refine jt κ hd (by omega) (Prod.ext h1 (funext λ r↦?_))
  refine Fin.lastCases ?_ (λ r↦?_) r
  ·rw[h7,h7]
  ·exact W8.1 (congrFun (congrArg Prod.snd h) r)
 refine(Nat.card_le_card_of_injective f hf).trans ?_
 rw[Nat.card_prod,W5 τ,Nat.card_fun,WU,WU,WU]
 calc K* m^7≤ m* m^7:=Ql _ hK
  _=m^8:=by ring
lemma zaV {M:Machine}{g:ℕ}(hg:0< g)(κ:zb M≃ Fin g){m δ:ℕ}(hd:δ≤1)(hm:1< m)(hW:0< m*g)(hm0:0< m)(o:ℕ)(u:ℤ→zb M)(Lt:ℕ→zb M→Prop)(hLt:∀n,n< m→∀s,(Lt n s↔u ((n:ℤ) - o)=s))(x y:HV (8*(m*g*m)+δ) (m^3) (Cls M (m*g) m)): (x≠y∧¬HA (YG M (eK κ m) (zh (m*g) m δ hW hm0) (y0 M (eK κ m) o u)) x y)↔ AA M hg κ m δ Lt (hvc κ x).1 (hvc κ x).2 (hvc κ y).1 (hvc κ y).2:=by
 obtain⟨_,a1,a2,a3⟩:=zR κ hd hm x;obtain⟨_,b1,b2,b3⟩:=zR κ hd hm y;rw[zaF hg κ m δ Lt _ hLt _ _ _ _ (a3 1) (b3 1)];unfold AA HA;rw[zad hg κ hd hW hm0 o u x y,zad hg κ hd hW hm0 o u y x]
 have he:((hvc κ x).1=(hvc κ y).1∧¬∃r,¬(hvc κ x).2 r=(hvc κ y).2 r)↔x=y:=by
  constructor
  ·rintro⟨h1,h2⟩;refine jt κ hd hm0 (Prod.ext h1 (funext λ r↦?_))
   by_contra h;exact h2 ⟨r,h⟩
  ·rintro rfl;exact⟨rfl,λ ⟨r,h⟩↦h rfl⟩
 rw[he]
 simp only[a1,a2,b1,b2,ne_eq,Qv,Qw,We,Qt,QD,and_self]
lemma YH {m:ℕ}(hm0:0< m)(i j:Fin (m^8)): (∃r:Fin 8,¬dig m i r=dig m j r)↔i≠j:=by
 constructor
 ·rintro⟨r,h⟩ rfl;exact h rfl
 ·intro h;by_contra h';exact h (QH (yz m hm0 8 _ _ i.isLt j.isLt (λ r↦by by_contra h2;exact h' ⟨r,h2⟩)))
lemma zaR {M:Machine}{g:ℕ}(κ:zb M≃ Fin g){m δ:ℕ}(hd:δ≤1)(hm:1< m)(x:HV (8*(m*g*m)+δ) (m^3) (Cls M (m*g) m)):(∃l,x = .bon none l)↔TV δ (hvc κ x).1:=by
 obtain⟨_,a1,a2,a3⟩:=zR κ hd hm x;unfold TV;simp only[a1,a2,Qw,Qd];cases x with
 | bon s l=>cases s<;>simp[hvc,sc]
 | _=>simp[hvc]
/-! ## The reduction `zbb`: polynomial time (`jF`) and correct for each starter (`j5`, `j6`) -/

noncomputable def gM (M:Machine):ℕ:=Fintype.card (zb M)
noncomputable def kM (M:Machine):zb M≃ Fin (gM M):=Fintype.equivFin _
noncomputable def KM (M:Machine):ℕ:=Nat.card (VT M (gM M))
noncomputable def tM (M:Machine):VT M (gM M)≃ Fin (KM M):=
 haveI:=yt M (gM M);Finite.equivFin _
lemma Ym (M:Machine):0< gM M:=Fintype.card_pos_iff.2 ⟨zS M⟩
noncomputable def cM (M:Machine)(C:ℕ):ℕ:=C+8*gM M+ KM M+10
noncomputable def j2 (M:Machine)(C d:ℕ)(w:List Bool):List (zb M):=
 jk (cM M C) (YD M (d:=d)) w
noncomputable def zbb (M:Machine)(C d δ:ℕ)(w:List Bool):List Bool:=
 (List.range ((j2 M C d w).length^19)).filterMap
  (λ k↦f2 (Ym M) (kM M) (tM M) δ (j2 M C d w) (dig (j2 M C d w).length k))
lemma jF (M:Machine)(C d δ:ℕ):TimeComputed (zbb M C d δ):=
 zal (cM M C) (by unfold cM;omega) (YD M (d:=d)) (λ a↦Y9 M a)
  (f2 (Ym M) (kM M) (tM M) δ) (λ b↦zbM _ _ _ _ b)
lemma jb (M:Machine)(C d:ℕ)(w:List Bool):∃o:ℕ,polynomial C d w.length≤ o∧o+ polynomial C d w.length+ w.length<(j2 M C d w).length∧ Fintype.card (zb M)*(2*polynomial C d w.length+ w.length+1)≤(j2 M C d w).length - 1∧ 8*gM M+7≤(j2 M C d w).length∧KM M≤(j2 M C d w).length∧5≤(j2 M C d w).length∧(j2 M C d w).length%2=1∧∀n,n<(j2 M C d w).length→∀s,(LtW (j2 M C d w) n s↔zd M w ((n:ℤ) - o)=s):=by
 obtain⟨h1,h2,h3⟩:=zo (cM M C) w;have hl:(j2 M C d w).length=(zs (cM M C) w).length^(d+3):=by simp[j2,jk]
 obtain⟨s1,s2,s3,s4,s5,s6,s7⟩:=zbZ C d (gM M) (KM M) w.length _ h1 h3;rw[hl];refine⟨_,s1,s2,s3,s4,s5,s6,s7,λ n hn s↦?_⟩
 have:=YC M (cM M C) (by unfold cM;omega) d w n hn
 unfold LtW j2;rw[this];simp
lemma j5 (M:Machine)(C d:ℕ){w:List Bool}{t:ℕ}{c:Configuration M}(h:Halted M w t c)(hb:∀s,s≤ t→∀c':Configuration M,run M w s=some c'→ c'.2.natAbs≤ polynomial C d w.length): zbb M C d 0 w∈language true↔M.accept c.1.q=true:=by
 obtain⟨o,ho,hm,hT,h8,hK,h5,hh,hi⟩:=jb M C d w;unfold zbb;set u:=j2 M C d w;have hg:=Ym M;have hc:0< u.length:=by omega
 have hd:1< u.length:=by omega
 have hW:0< u.length* gM M:=W4 hc hg;let H:=HV (8*(u.length*gM M*u.length)+0) (u.length^3) (Cls M (u.length*gM M) u.length)
 let A:H→ H→Prop:=HA (YG M (eK (kM M) u.length) (zh (u.length*gM M) u.length 0 hW hc)
  (y0 M (eK (kM M) u.length) o (zd M w)))
 let cd:Fin (u.length^8) ⊕ H→VT M (gM M)×(Fin 8→ℕ):=λ x↦match x with
  | .inl i=>(.uu,dig u.length i)
  | .inr x=>hvc (kM M) x
 let Thr:Fin (u.length^8) ⊕ H→Prop:=λ x↦match x with
  | .inl _=>True
  | .inr x=>∃l,x = .bon none l
 have hv:=λ x:H↦zR (kM M) (δ:=0) (by omega) hd x
 obtain⟨n,G,ev,hG,hj⟩:=yZ hg (kM M) (tM M) 0 u h5 hK cd (BH (u.length^8) A) Thr
  (by
   rintro(i|x) (j|y) ha
   ·have:=(YH hc i j).not_left.1 (λ ⟨r,hr⟩↦hr (congrFun (congrArg Prod.snd ha) r))
    rw[this]
   ·exact absurd (congrArg Prod.fst ha).symm (hv y).2.1
   ·exact absurd (congrArg Prod.fst ha) (hv x).2.1
   ·rw[jt (kM M) (by omega) hc ha])
  (by
   rintro(i|x)
   ·exact⟨trivial,λ r↦jX _ hc _ _⟩
   ·exact⟨(hv x).1,(hv x).2.2.2⟩)
  (by
   intro v q hq he;by_cases h1:v = .uu
   ·subst h1;obtain⟨k,hk,hl⟩:=yL u.length hc 8 q hq;exact⟨.inl ⟨k,hk⟩,Prod.ext rfl (funext hl)⟩
   ·have h2:v ≠ .u0:=by rintro rfl;exact absurd he.1 (by omega)
    obtain⟨x,hx⟩:=Yl (kM M) (by omega) hd v q hq he h1 h2
    exact⟨.inr x,hx⟩)
  (by
   rintro(i|x) (j|y)
   ·show i≠j↔_;rw[←YH hc i j];simp[cd,AA]
   ·show True↔_;simp[cd,AA,(hv y).2.1,(hv y).2.2.1]
   ·show True↔_;simp[cd,AA,(hv x).2.1,(hv x).2.2.1]
   ·exact zaV hg (kM M) (by omega) hd hW hc o (zd M w) (LtW u) hi x y)
  (by
   rintro(i|x)
   ·simp[Thr,cd,TV]
   ·exact zaR (kM M) (by omega) hd x)
  (by
   rintro(i|x) (j|y) ha
   ·exact λ e↦ha e.symm
   ·trivial
   ·trivial
   ·exact⟨λ e↦ha.1 e.symm,λ e↦ha.2 (y4 _ e)⟩)
  (by
   rintro(i|x) ha
   ·exact ha rfl
   ·exact ha.1 rfl)
 have hn:Nat.card {x // Thr x}=u.length^8+ u.length^3:=by
  let f:Fin (u.length^8) ⊕ Fin (u.length^3)→{x // Thr x}:=λ x↦match x with
   | .inl i=>⟨.inl i,trivial⟩
   | .inr l=>⟨.inr (.bon none l),l,rfl⟩
  have hf:Function.Bijective f:=by
   constructor
   ·rintro(i|i) (j|j) e
    ·have e':(Sum.inl i:Fin (u.length^8) ⊕ H)=Sum.inl j:=congrArg Subtype.val e;rw[Sum.inl.inj e']
    ·have e':(Sum.inl i:Fin (u.length^8) ⊕ H)=Sum.inr _:=congrArg Subtype.val e;exact absurd e' Sum.inl_ne_inr
    ·have e':(Sum.inr _:Fin (u.length^8) ⊕ H)=Sum.inl j:=congrArg Subtype.val e;exact absurd e' Sum.inr_ne_inl
    ·have e':(Sum.inr (HV.bon none i):Fin (u.length^8) ⊕ H)=Sum.inr (HV.bon none j):=congrArg Subtype.val e;rw[(HV.bon.inj (Sum.inr.inj e')).2]
   ·rintro⟨i|x,hx⟩
    ·exact⟨.inl i,rfl⟩
    ·obtain⟨l,rfl⟩:=hx;exact⟨.inr l,rfl⟩
  rw[←W5 (Equiv.ofBijective f hf),Nat.card_sum,WU,WU]
 rw[hj,hn]
 have hL:=zaK u.length (gM M) 0 h8 (by omega)
 have hp:=zbC (kM M) (tM M) (δ:=0) (by omega) hd hK
 exact jV M h hb (eK (kM M) u.length) ho hm hT hW hc hL (by simp[Nat.pow_mod,hh])
  (hp.trans_lt (Nat.lt_add_of_pos_right (QX hc))) G ev hG
lemma j6 (M:Machine)(C d:ℕ){w:List Bool}{t:ℕ}{c:Configuration M}(h:Halted M w t c)(hb:∀s,s≤ t→∀c':Configuration M,run M w s=some c'→ c'.2.natAbs≤ polynomial C d w.length): zbb M C d 1 w∈language false↔M.accept c.1.q=true:=by
 obtain⟨o,ho,hm,hT,h8,hK,h5,hn,hh⟩:=jb M C d w;unfold zbb;set u:=j2 M C d w;have hg:=Ym M;have hc:0< u.length:=by omega
 have hd:1< u.length:=by omega
 have hW:0< u.length* gM M:=W4 hc hg;let H:=HV (8*(u.length*gM M*u.length)+1) (u.length^3) (Cls M (u.length*gM M) u.length)
 let A:H→ H→Prop:=HA (YG M (eK (kM M) u.length) (zh (u.length*gM M) u.length 1 hW hc)
  (y0 M (eK (kM M) u.length) o (zd M w)))
 let cd:Option (Fin (u.length^8) ⊕ H)→VT M (gM M)×(Fin 8→ℕ):=λ x↦match x with
  | none=>(.u0,zaj 0 0 0 0 0 0 0 0)
  | some (.inl i)=>(.uu,dig u.length i)
  | some (.inr x)=>hvc (kM M) x
 let Thr:Option (Fin (u.length^8) ⊕ H)→Prop:=λ x↦match x with
  | none=>True
  | some (.inl _)=>False
  | some (.inr x)=>∃l,x = .bon none l
 have hv:=λ x:H↦zR (kM M) (δ:=1) Q7 hd x
 obtain⟨n,G,ev,hG,hi⟩:=yZ hg (kM M) (tM M) 1 u h5 hK cd (KH (u.length^8) A) Thr
  (by
   rintro(_|i|x) (_|j|y) ha
   ·rfl
   ·exact absurd (congrArg Prod.fst ha) (by simp[cd])
   ·exact absurd (congrArg Prod.fst ha).symm (hv y).2.2.1
   ·exact absurd (congrArg Prod.fst ha) (by simp[cd])
   ·have:=(YH hc i j).not_left.1 (λ ⟨r,hr⟩↦hr (congrFun (congrArg Prod.snd ha) r))
    rw[this]
   ·exact absurd (congrArg Prod.fst ha).symm (hv y).2.1
   ·exact absurd (congrArg Prod.fst ha) (hv x).2.2.1
   ·exact absurd (congrArg Prod.fst ha) (hv x).2.1
   ·rw[jt (kM M) Q7 hc ha])
  (by
   rintro(_|i|x)
   ·exact⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,λ r↦by fin_cases r<;>exact hc⟩
   ·exact⟨trivial,λ r↦jX _ hc _ _⟩
   ·exact⟨(hv x).1,(hv x).2.2.2⟩)
  (by
   intro v q hq he;by_cases h1:v = .uu
   ·subst h1;obtain⟨k,hk,hj⟩:=yL u.length hc 8 q hq;exact⟨some (.inl ⟨k,hk⟩),Prod.ext rfl (funext hj)⟩
   ·by_cases h2:v = .u0
    ·subst h2;obtain⟨_,a0,a1,a2,a3,a4,a5,a6,a7⟩:=he;refine⟨none,Prod.ext rfl ?_⟩;rw[Yh q,a0,a1,a2,a3,a4,a5,a6,a7]
    ·obtain⟨x,hx⟩:=Yl (kM M) Q7 hd v q hq he h1 h2;exact⟨some (.inr x),hx⟩)
  (by
   rintro(_|i|x) (_|j|y)
   ·show False↔_;simp[cd,AA]
   ·show True↔_;simp[cd,AA]
   ·show True↔_;simp[cd,AA,(hv y).2.1,(hv y).2.2.1]
   ·show True↔_;simp[cd,AA]
   ·show False↔_;simp[cd,AA]
   ·show False↔_;simp[cd,AA,(hv y).2.1,(hv y).2.2.1]
   ·show True↔_;simp[cd,AA,(hv x).2.1,(hv x).2.2.1]
   ·show False↔_;simp[cd,AA,(hv x).2.1,(hv x).2.2.1]
   ·exact zaV hg (kM M) Q7 hd hW hc o (zd M w) (LtW u) hh x y)
  (by
   rintro(_|i|x)
   ·simp[Thr,cd,TV]
   ·simp[Thr,cd,TV]
   ·exact zaR (kM M) Q7 hd x)
  (by
   rintro(_|i|x) (_|j|y) ha
   ·exact ha
   ·trivial
   ·trivial
   ·trivial
   ·exact ha
   ·exact ha
   ·trivial
   ·exact ha
   ·exact⟨λ e↦ha.1 e.symm,λ e↦ha.2 (y4 _ e)⟩)
  (by
   rintro(_|i|x) ha
   ·exact ha
   ·exact ha
   ·exact ha.1 rfl)
 have hl:Nat.card {x // Thr x}=u.length^3+1:=by
  let f:Option (Fin (u.length^3))→{x // Thr x}:=λ x↦match x with
   | none=>⟨none,trivial⟩
   | some l=>⟨some (.inr (.bon none l)),l,rfl⟩
  have hf:Function.Bijective f:=by
   constructor
   ·rintro(_|i) (_|j) e
    ·rfl
    ·have e':(none:Option (Fin (u.length^8) ⊕ H))=some _:=congrArg Subtype.val e;cases e'
    ·have e':(some _:Option (Fin (u.length^8) ⊕ H))=none:=congrArg Subtype.val e;cases e'
    ·have e':(some (Sum.inr (HV.bon none i)):Option (Fin (u.length^8) ⊕ H))=some (Sum.inr (HV.bon none j)):=
      congrArg Subtype.val e
     rw[(HV.bon.inj (Sum.inr.inj (Option.some.inj e'))).2]
   ·rintro⟨_|i|x,hx⟩
    ·exact⟨none,rfl⟩
    ·exact absurd hx id
    ·obtain⟨l,rfl⟩:=hx;exact⟨some l,rfl⟩
  rw[←W5 (Equiv.ofBijective f hf),WL,Fintype.card_option,Xi]
 rw[hi,hl]
 have hL:=zaK u.length (gM M) 1 h8 Q7;have hU:u.length^3+1≤ u.length^8:=Nat.pow_lt_pow_right hd (by omega)
 exact jW M h hb (eK (kM M) u.length) ho hm hT hW hc hL hU G ev hG
/-! ## Membership: machines that rewrite the tape one finite-state pass at a time

`yj`: a language decided by such passes is in `InPSPACE`. -/

inductive SLt (B σ τ:Type):Type
 | fwd (s:σ)
 | bk (c:B)
 | adv
 | setm
 | rew
 | com
 | comm
 | chk (t:τ)
 | rst
 | mk1
 | hlt (a:Bool)
def slM {Γ B σ τ:Type}[Inhabited Γ][Inhabited (SLt B σ τ)](enc:B×B×Bool→Γ)(dec:Γ→Option (B×B×Bool))(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(t0:τ)(ct:τ→B→τ)(ho:τ→Option Bool):TM0.Machine Γ (SLt B σ τ):=λ q c↦
 match q with
 | .fwd s=>(match dec c with
  | some x=>some (.fwd (st s (x.1,λ _↦x.2.2)),.move .right)
  | none=>some (.bk (out s),.move .left))
 | .bk b=>(match dec c with
  | some x=>if x.2.2=true then some (.adv,.write (enc (x.1,b,false))) else some (.bk b,.move .left)
  | none=>none)
 | .adv=>(match dec c with
  | some _=>some (.setm,.move .right)
  | none=>none)
 | .setm=>(match dec c with
  | some x=>some (.rew,.write (enc (x.1,x.2.1,true)))
  | none=>some (.com,.move .left))
 | .rew=>(match dec c with
  | some _=>some (.rew,.move .left)
  | none=>some (.fwd s0,.move .right))
 | .com=>(match dec c with
  | some x=>some (.comm,.write (enc (x.2.1,x.2.1,false)))
  | none=>some (.chk t0,.move .right))
 | .comm=>(match dec c with
  | some _=>some (.com,.move .left)
  | none=>none)
 | .chk t=>(match dec c with
  | some x=>some (.chk (ct t x.1),.move .right)
  | none=>(match ho t with
   | some a=>some (.hlt a,.write c)
   | none=>some (.rst,.move .left)))
 | .rst=>(match dec c with
  | some _=>some (.rst,.move .left)
  | none=>some (.mk1,.move .right))
 | .mk1=>(match dec c with
  | some x=>some (.rew,.write (enc (x.1,x.2.1,true)))
  | none=>none)
 | .hlt _=>none
def slR {B σ τ:Type}(n:ℕ)(q:SLt B σ τ)(h:ℤ):Prop:=
 match q with
 | .fwd _|.adv|.setm|.chk _|.mk1=>0≤ h∧h≤n
 | .bk _|.rew|.com|.comm|.rst => -1≤ h∧h<n
 | .hlt _ => -1≤ h∧h≤n
def slI {Γ B σ τ:Type}[Inhabited Γ](dec:Γ→Option (B×B×Bool))(n:ℕ)(c:TM0.Cfg Γ (SLt B σ τ)×ℤ):Prop:=
 (∀j:ℤ,(dec (c.1.Tape.nth (j - c.2))).isSome=true↔0≤j∧j<n)∧slR n c.1.q c.2
lemma zap {Γ Λ:Type}[Inhabited Γ][Inhabited Λ](δ:TM0.Machine Γ Λ)(c c':TM0.Cfg Γ Λ×ℤ)(h:zf δ (some c)=some c'): ∃q' a,δ c.1.q c.1.Tape.head=some (q',a)∧c'.1.q=q'∧((a = .move .left∧c'.1.Tape=c.1.Tape.move .left∧c'.2=c.2 - 1) ∨(a = .move .right∧c'.1.Tape=c.1.Tape.move .right∧c'.2=c.2+1) ∨(∃b,a = .write b∧c'.1.Tape=c.1.Tape.write b∧c'.2=c.2)):=by
 rcases hd:δ c.1.q c.1.Tape.head with _|⟨q',a⟩
 ·simp[zf,hd]at h
 ·refine⟨q',a,rfl,?_⟩;rcases a with (_|_)|b<;>simp[zf,TM0.step,hd]at h<;>subst h<;>simp
lemma zaZ {Γ B σ τ:Type}[Inhabited Γ][Inhabited (SLt B σ τ)](enc:B×B×Bool→Γ)(dec:Γ→Option (B×B×Bool))(hde:∀x,dec (enc x)=some x)(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(t0:τ)(ct:τ→B→τ)(ho:τ→Option Bool)(n:ℕ)(c c':TM0.Cfg Γ (SLt B σ τ)×ℤ)(hI:slI dec n c)(h:zf (slM enc dec s0 st out t0 ct ho) (some c)=some c'):slI dec n c':=by
 obtain⟨q',a,hd,hq,hT⟩:=zap _ _ _ h;obtain⟨⟨q,T⟩,hh⟩:=c;obtain⟨⟨q1,T1⟩,ha⟩:=c';obtain⟨h1,h2⟩:=hI;simp only at hd hq hT h1 h2;subst hq
 have hc:(dec T.head).isSome=true↔0≤ hh∧hh<n:=by
  have:=h1 hh;rwa [sub_self,Qg]at this
 have key:(∀j:ℤ,(dec (T1.nth (j - ha))).isSome=true↔0≤j∧j<n) ∨
   (∃b,a = .write b∧¬((dec b).isSome=true↔(dec T.head).isSome=true)):=by
  rcases hT with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨b,hg,rfl,hi⟩
  ·left;intro j;rw[Tape.move_left_nth,←h1 j];congr! 3;ring_nf
  ·left;intro j;rw[Tape.move_right_nth,←h1 j];congr! 3;ring_nf
  ·by_cases hb:(dec b).isSome=true↔(dec T.head).isSome=true
   ·left;intro j;rw[W2,hi];split_ifs with h0
    ·have:j=hh:=by omega
     rw[hb,hc,this]
    ·exact h1 j
   ·right;exact⟨b,hg,hb⟩
 have he:ha=hh - 1∧a = .move .left∨ha=hh+1∧a = .move .right∨ha=hh∧∃b,a = .write b:=by
  rcases hT with ⟨a1,_,a2⟩|⟨a1,_,a2⟩|⟨b,a1,_,a2⟩
  ·exact Qq ⟨a2,a1⟩
  ·exact Qj (Qq ⟨a2,a1⟩)
  ·exact Qj (Qj ⟨a2,b,a1⟩)
 clear hT h h1
 cases q<;>simp only[slM]at hd<;>simp only[slR]at h2 <;>
  rcases hx:dec T.head with _|x<;>rw[hx]at hc key<;>(try rw[hx]at hd) <;>
  simp only[Option.isSome_none,Option.isSome_some,QM,false_iff,true_iff,reduceCtorEq]at hc hd <;>
  (try split_ifs at hd)<;>(try split at hd) <;>
  simp only[Option.some.injEq,Prod.mk.injEq,reduceCtorEq]at hd <;>
  obtain⟨rfl,rfl⟩:=hd <;>
  refine⟨key.resolve_right ?_,?_⟩ <;>
  first
  | (rintro⟨b,hb,hf⟩;cases hb;done)
  | (rintro⟨b,hb,hf⟩;cases hb;simp[hde,hx]at hf;done)
  | (simp only[slR];simp only[reduceCtorEq,Qw,QD,Qd,Xp,exists_false,TM0.Stmt.move.injEq]at he;omega)
  | (simp only[slR];simp at he;omega)
lemma zba {Γ B σ τ:Type}[Inhabited Γ][Inhabited (SLt B σ τ)](enc:B×B×Bool→Γ)(dec:Γ→Option (B×B×Bool))(hde:∀x,dec (enc x)=some x)(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(t0:τ)(ct:τ→B→τ)(ho:τ→Option Bool)(n:ℕ)(c:TM0.Cfg Γ (SLt B σ τ)×ℤ)(hI:slI dec n c):∀(s:ℕ)(e:TM0.Cfg Γ (SLt B σ τ)×ℤ),(zf (slM enc dec s0 st out t0 ct ho))^[s] (some c)=some e→ slI dec n e:=by
 intro s
 induction s with
 | zero=>intro e he;cases he;exact hI
 | succ s ih=>
  intro e he;rw[Qb]at he;rcases hm:(zf (slM enc dec s0 st out t0 ct ho))^[s] (some c) with _|e'
  ·rw[hm]at he;cases he
  ·rw[hm]at he;exact zaZ enc dec hde s0 st out t0 ct ho n e' e (ih e' hm) he
def YF {Γ Λ:Type}[Inhabited Γ][Inhabited Λ](δ:TM0.Machine Γ Λ)(q:Λ)(tp:Tape Γ)(q':Λ)(tp':Tape Γ):Prop:=∃T,zQ δ T q tp q' tp'
lemma zQ.e {Γ Λ:Type}[Inhabited Γ][Inhabited Λ]{δ:TM0.Machine Γ Λ}{T:ℕ}{q q':Λ}{tp tp':Tape Γ}(h:zQ δ T q tp q' tp'):YF δ q tp q' tp':=⟨T,h⟩
lemma YF.trans {Γ Λ:Type}[Inhabited Γ][Inhabited Λ]{δ:TM0.Machine Γ Λ}{q q' q'':Λ}{tp tp' tp'':Tape Γ}(h1:YF δ q tp q' tp')(h2:YF δ q' tp' q'' tp''): YF δ q tp q'' tp'':=by
 obtain⟨T,h1⟩:=h1;obtain⟨T',h2⟩:=h2;exact⟨_,zQ.trans h1 h2⟩
def slC {B:Type}(X U:ℕ→B)(i j:ℕ):B×B×Bool:=(X j,if j< i then U j else X j,decide (i=j))
lemma zT (i k:ℕ):List.range' 0 (i+1+k)=List.range' 0 i ++ i :: List.range' (i+1) k:=by
 have h:=List.range'_append (s:=0) (m:=i) (n:=k+1) (step:=1);rw[Nat.mul_comm,Nat.mul_one,QW,WN]at h;rw[show i+1+k=i+(k+1) by omega,←h]
lemma Yx {B:Type}(X:ℕ→B)(i:ℕ):∀(n a:ℕ),zc (R:=1) (λ _↦i) a ((List.range' a n).map X) =
   (List.range' a n).map (λ j↦(X j,λ _↦decide (i=j))):=by
 intro n
 induction n with
 | zero=>intro a;rfl
 | succ n ih=>intro a;simp[WN,zc,ih (a+1)]
lemma zbG {Γ B σ τ:Type}[Inhabited Γ][Inhabited (SLt B σ τ)](enc:B×B×Bool→Γ)(dec:Γ→Option (B×B×Bool))(hde:∀x,dec (enc x)=some x)(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(t0:τ)(ct:τ→B→τ)(ho:τ→Option Bool)(l:List (B×B×Bool))(rest:List Γ): ∀(s:σ)(L:ListBlank Γ),YF (slM enc dec s0 st out t0 ct ho) (.fwd s) (tpL L (l.map enc ++ rest)) (.fwd ((l.map (λ x↦(x.1,λ _↦x.2.2))).foldl st s)) (tpL (zm L (l.map enc)) rest):=by
 induction l with
 | nil=>intro s L;exact(zQ.refl _ _ _).e
 | cons x l ih=>
  intro s L
  exact(z1 (δ:=slM enc dec s0 st out t0 ct ho) (q := .fwd s)
   (q' := .fwd (st s (x.1,λ _↦x.2.2))) (a:=enc x) (by simp[slM,hde]) L _).e.trans (ih _ _)
lemma zbI {Γ B σ τ:Type}[Inhabited Γ][Inhabited (SLt B σ τ)](enc:B×B×Bool→Γ)(dec:Γ→Option (B×B×Bool))(hde:∀x,dec (enc x)=some x)(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(t0:τ)(ct:τ→B→τ)(ho:τ→Option Bool)(l:List (B×B×Bool))(rest:List Γ): ∀(t:τ)(L:ListBlank Γ),YF (slM enc dec s0 st out t0 ct ho) (.chk t) (tpL L (l.map enc ++ rest)) (.chk ((l.map Prod.fst).foldl ct t)) (tpL (zm L (l.map enc)) rest):=by
 induction l with
 | nil=>intro s L;exact(zQ.refl _ _ _).e
 | cons x l ih=>
  intro t L
  exact(z1 (δ:=slM enc dec s0 st out t0 ct ho) (q := .chk t)
   (q' := .chk (ct t x.1)) (a:=enc x) (by simp[slM,hde]) L _).e.trans (ih _ _)
lemma zbH {Γ B σ τ:Type}[Inhabited Γ][Inhabited (SLt B σ τ)](enc:B×B×Bool→Γ)(dec:Γ→Option (B×B×Bool))(hde:∀x,dec (enc x)=some x)(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(t0:τ)(ct:τ→B→τ)(ho:τ→Option Bool)(L:ListBlank Γ)(z:Γ)(hz:dec z=none)(q0:SLt B σ τ)(l:List (B×B×Bool)): ∀(q0:SLt B σ τ)(c:Γ)(R:List Γ),slM enc dec s0 st out t0 ct ho q0 c=some (.com,.move .left) → YF (slM enc dec s0 st out t0 ct ho) q0 (tpL (zm (L.cons z) (l.map enc)) (c :: R)) (.chk t0) (tpL (L.cons z) ((l.map (λ x↦(x.2.1,x.2.1,false))).map enc ++ c :: R)):=by
 induction l using List.reverseRecOn with
 | nil=>
  intro q0 c R h
  exact(Yu h L z R).e.trans (z1 (δ:=slM enc dec s0 st out t0 ct ho) (q := .com) (q' := .chk t0)
   (a:=z) (by simp[slM,hz]) L _).e
 | append_singleton l x ih=>
  intro q0 c R h;have h1:=Yu h (zm (L.cons z) (l.map enc)) (enc x) R
  have h2:=ym (δ:=slM enc dec s0 st out t0 ct ho) (q := .com) (q' := .comm) (a:=enc x)
   (b:=enc (x.2.1,x.2.1,false)) (by simp[slM,hde]) (zm (L.cons z) (l.map enc)) (c :: R)
  have h3:=ih .comm (enc (x.2.1,x.2.1,false)) (c :: R) (by simp[slM,hde])
  rw[QB,List.map_singleton,z7];have:=h1.e.trans (h2.e.trans h3);simpa using this
lemma zaJ {B:Type}(X U:ℕ→B){i j:ℕ}(h:j< i):slC X U i j=(X j,U j,false):=by
 have:¬i=j:=by omega
 simp[slC,h,this]
lemma YL {B:Type}(X U:ℕ→B){i j:ℕ}(h:i<j):slC X U i j=(X j,X j,false):=by
 have h1:¬i=j:=by omega
 have h2:¬j< i:=by omega
 simp[slC,h1,h2]
lemma YM {B:Type}(X U:ℕ→B)(i:ℕ):slC X U i i=(X i,X i,true):=by simp[slC]
lemma YK {Γ B σ τ:Type}[Inhabited Γ][Inhabited (SLt B σ τ)](enc:B×B×Bool→Γ)(dec:Γ→Option (B×B×Bool))(hde:∀x,dec (enc x)=some x)(hd0:dec default=none)(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(t0:τ)(ct:τ→B→τ)(ho:τ→Option Bool)(L:ListBlank Γ)(z:Γ)(hz:dec z=none)(X U:ℕ→B)(i k:ℕ)(hU:out ((zc (R:=1) (λ _↦i) 0 ((List.range' 0 (i+1+k)).map X)).foldl st s0)=U i):
  YF (slM enc dec s0 st out t0 ct ho) (.fwd s0)
   (tpL (L.cons z) (((List.range' 0 (i+1+k)).map (slC X U i)).map enc))
   (if k=0 then .chk t0 else .fwd s0)
   (tpL (L.cons z) (((List.range' 0 (i+1+k)).map
    (if k=0 then λ j↦(U j,U j,false) else slC X U (i+1))).map enc)):=by
 set P:=(List.range' 0 i).map (λ j↦enc (X j,U j,false)) with hP
 have hs:((List.range' 0 (i+1+k)).map (slC X U i)).map enc =
   P ++ enc (X i,X i,true) :: (List.range' (i+1) k).map (λ j↦enc (X j,X j,false)):=by
  rw[zT,QB,QB,QN,QN,YM,Qu,Qu]
  congr 1
  ·refine Q2 (λ j hj↦?_)
   have:=Wf.1 hj;simp only[Q3];rw[zaJ X U (by omega)]
  ·congr 1;refine Q2 (λ j hj↦?_)
   have:=Wf.1 hj;simp only[Q3];rw[YL X U (by omega)]
 set Q:=(List.range' (i+1) k).map (λ j↦enc (X j,X j,false)) with hQ
 have h1:=zbG enc dec hde s0 st out t0 ct ho ((List.range' 0 (i+1+k)).map (slC X U i)) [] s0 (L.cons z);set S:=(((List.range' 0 (i+1+k)).map (slC X U i)).map (λ x↦(x.1,λ _↦x.2.2))).foldl st s0 with hS
 have hf:out S=U i:=by
  rw[←hU,hS,Yx,Qu];rfl
 rw[Wx,←zk _ [],Wl,hs]at h1
 have e1:zm (L.cons z) (P ++ enc (X i,X i,true) :: Q) =
   zm ((zm (L.cons z) P).cons (enc (X i,X i,true))) Q:=by rw[yC];rfl
 rw[e1]at h1
 have h2:=yA (δ:=slM enc dec s0 st out t0 ct ho) (q := .bk (U i)) (zm (L.cons z) P)
  (enc (X i,X i,true)) Q (by
   intro a ha;obtain⟨j,_,rfl⟩:=QS.1 ha;simp[slM,hde]) (.fwd S) default [] (by simp[slM,hd0,hf])
 have h3:=ym (δ:=slM enc dec s0 st out t0 ct ho) (q := .bk (U i)) (q' := .adv)
  (a:=enc (X i,X i,true)) (b:=enc (X i,U i,false)) (by simp[slM,hde]) (zm (L.cons z) P) (Q ++ [default])
 have h4:=z1 (δ:=slM enc dec s0 st out t0 ct ho) (q := .adv) (q' := .setm)
  (a:=enc (X i,U i,false)) (by simp[slM,hde]) (zm (L.cons z) P) (Q ++ [default])
 rw[←z7]at h4
 have hb:P ++ [enc (X i,U i,false)]=(List.range' 0 (i+1)).map (λ j↦enc (X j,U j,false)):=by
  rw[List.range'_1_concat,QB];simp[hP]
 have hh:=h1.trans (h2.e.trans (h3.e.trans h4.e))
 rw[hs];rcases k with _|k
 ·simp only[WC];have hc:Q=[]:=by simp[hQ]
  rw[hc,Wl,hb]at hh
  have h5:=zbH enc dec hde s0 st out t0 ct ho L z hz .setm
   ((List.range' 0 (i+1)).map (λ j↦(X j,U j,false))) .setm default [] (by simp[slM,hd0])
  rw[zk]at h5
  simp only[Qu]at h5 ⊢;rw[hc];exact hh.trans h5
 ·simp only[Wh,W1,Qw,Q4]
  have hd:Q=enc (X (i+1),X (i+1),false) :: (List.range' (i+1+1) k).map (λ j↦enc (X j,X j,false)):=by
   rw[hQ,WN,QN]
  set Q':=(List.range' (i+1+1) k).map (λ j↦enc (X j,X j,false)) with hg
  have h5:=ym (δ:=slM enc dec s0 st out t0 ct ho) (q := .setm) (q' := .rew)
   (a:=enc (X (i+1),X (i+1),false)) (b:=enc (X (i+1),X (i+1),true)) (by simp[slM,hde])
   (zm (L.cons z) (P ++ [enc (X i,U i,false)])) (Q' ++ [default])
  have h6:=yA (δ:=slM enc dec s0 st out t0 ct ho) (q := .rew) L z (P ++ [enc (X i,U i,false)]) (by
   intro a ha;rw[hb]at ha;obtain⟨j,_,rfl⟩:=QS.1 ha;simp[slM,hde]) .rew (enc (X (i+1),X (i+1),true)) (Q' ++ [default]) (by simp[slM,hde])
  have h7:=z1 (δ:=slM enc dec s0 st out t0 ct ho) (q := .rew) (q' := .fwd s0) (a:=z)
   (by simp[slM,hz]) L ((P ++ [enc (X i,U i,false)]) ++ enc (X (i+1),X (i+1),true) :: (Q' ++ [default]))
  have he:((List.range' 0 (i+1+(k+1))).map (slC X U (i+1))).map enc =
    (P ++ [enc (X i,U i,false)]) ++ enc (X (i+1),X (i+1),true) :: Q':=by
   rw[show i+1+(k+1)=(i+1)+1+k by omega,zT,QB,QB,QN,
    QN,YM,Qu,Qu,hb]
   congr 1
   ·refine Q2 (λ j hj↦?_)
    have:=Wf.1 hj;simp only[Q3];rw[zaJ X U (by omega)]
   ·congr 1;refine Q2 (λ j hj↦?_)
    have:=Wf.1 hj;simp only[Q3];rw[YL X U (by omega)]
  have e8:(P ++ [enc (X i,U i,false)]) ++ enc (X (i+1),X (i+1),true) :: (Q' ++ [default]) =
    ((P ++ [enc (X i,U i,false)]) ++ enc (X (i+1),X (i+1),true) :: Q') ++ [default]:=by simp
  rw[e8,zk,←he]at h7
  rw[hd,List.cons_append]at hh;rw[e8,←he]at h6;rw[hd] ;exact hh.trans (h5.e.trans (h6.e.trans h7.e))
def slU {B σ:Type}(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(x:List B):List B:=
 (List.range' 0 x.length).map (λ i↦out ((zc (R:=1) (λ _↦i) 0 x).foldl st s0))
lemma zam {Γ B σ τ:Type}[Inhabited Γ][Inhabited (SLt B σ τ)](enc:B×B×Bool→Γ)(dec:Γ→Option (B×B×Bool))(hde:∀x,dec (enc x)=some x)(hd0:dec default=none)(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(t0:τ)(ct:τ→B→τ)(ho:τ→Option Bool)(L:ListBlank Γ)(z:Γ)(hz:dec z=none)(X U:ℕ→B)(n:ℕ)(hU:∀i,i<n→ out ((zc (R:=1) (λ _↦i) 0 ((List.range' 0 n).map X)).foldl st s0)=U i):
  ∀(k i:ℕ),i+1+ k=n→ YF (slM enc dec s0 st out t0 ct ho) (.fwd s0)
   (tpL (L.cons z) (((List.range' 0 n).map (slC X U i)).map enc)) (.chk t0)
   (tpL (L.cons z) (((List.range' 0 n).map (λ j↦(U j,U j,false))).map enc)):=by
 intro k
 induction k with
 | zero=>
  intro i hi;subst hi;have:=YK enc dec hde hd0 s0 st out t0 ct ho L z hz X U i 0 (hU i (by omega))
  simpa only[WC]using this
 | succ k ih=>
  intro i hi;have h2:=ih (i+1) (by omega)
  subst hi;have:=YK enc dec hde hd0 s0 st out t0 ct ho L z hz X U i (k+1) (hU i (by omega))
  simp only[Wh,W1,Qw,Q4]at this;exact this.trans h2
lemma Yt {B σ:Type}(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(x:List B): (slU s0 st out x).length=x.length:=by simp[slU]
lemma Yj {Γ B σ τ:Type}[Inhabited Γ][Inhabited (SLt B σ τ)](enc:B×B×Bool→Γ)(dec:Γ→Option (B×B×Bool))(hde:∀x,dec (enc x)=some x)(hd0:dec default=none)(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(t0:τ)(ct:τ→B→τ)(ho:τ→Option Bool)(L:ListBlank Γ)(z:Γ)(hz:dec z=none)(x:List B)(hx:x≠[]): (∀a,ho (x.foldl ct t0)=some a→∃tp,YF (slM enc dec s0 st out t0 ct ho) (.chk t0) (tpL (L.cons z) (x.map (λ b↦enc (b,b,false)))) (.hlt a) tp)∧(ho (x.foldl ct t0)=none→ YF (slM enc dec s0 st out t0 ct ho) (.chk t0) (tpL (L.cons z) (x.map (λ b↦enc (b,b,false)))) (.chk t0) (tpL (L.cons z) ((slU s0 st out x).map (λ b↦enc (b,b,false))))):=by
 have h1:=zbI enc dec hde s0 st out t0 ct ho (x.map (λ b↦(b,b,false))) [] t0 (L.cons z)
 have e1:(x.map (λ b↦(b,b,false))).map enc=x.map (λ b↦enc (b,b,false)):=by
  rw[Qu];rfl
 have e2:((x.map (λ b:B↦(b,b,false))).map Prod.fst)=x:=by
  rw[Qu];exact List.map_id x
 rw[e1,e2,Wx,←zk _ [],Wl]at h1
 constructor
 ·intro a ha
  exact⟨_,h1.trans (ym (δ:=slM enc dec s0 st out t0 ct ho) (q := .chk (x.foldl ct t0)) (q' := .hlt a)
   (a:=default) (b:=default) (by simp[slM,hd0,ha]) _ []).e⟩
 ·intro ha
  have h2:=yA (δ:=slM enc dec s0 st out t0 ct ho) (q := .rst) L z (x.map (λ b↦enc (b,b,false))) (by
   intro a hc;obtain⟨j,_,rfl⟩:=QS.1 hc;simp[slM,hde]) (.chk (x.foldl ct t0)) default [] (by simp[slM,hd0,ha])
  have h3:=z1 (δ:=slM enc dec s0 st out t0 ct ho) (q := .rst) (q' := .mk1) (a:=z)
   (by simp[slM,hz]) L (x.map (λ b↦enc (b,b,false)) ++ [default])
  rw[zk]at h3
  obtain⟨b,y,rfl⟩:=List.exists_cons_of_ne_nil hx
  have h4:=ym (δ:=slM enc dec s0 st out t0 ct ho) (q := .mk1) (q' := .rew)
   (a:=enc (b,b,false)) (b:=enc (b,b,true)) (by simp[slM,hde]) (L.cons z)
   (y.map (λ b↦enc (b,b,false)))
  have h5:=yA (δ:=slM enc dec s0 st out t0 ct ho) (q := .rew) L z [] (by simp) .rew (enc (b,b,true))
   (y.map (λ b↦enc (b,b,false))) (by simp[slM,hde])
  have h6:=z1 (δ:=slM enc dec s0 st out t0 ct ho) (q := .rew) (q' := .fwd s0) (a:=z)
   (by simp[slM,hz]) L (enc (b,b,true) :: y.map (λ b↦enc (b,b,false)))
  let X:ℕ→B:=λ j↦((b :: y)[j]?).getD b
  let U:ℕ→B:=λ i↦out ((zc (R:=1) (λ _↦i) 0 (b :: y)).foldl st s0)
  have hX:(List.range' 0 (0+1+y.length)).map X=b :: y:=by
   apply List.ext_getElem
   ·simp[QJ]
   ·intro i g1 g2;simp only[List.getElem_map,List.getElem_range',QW,Nat.one_mul,X];rw[Wi g2];rfl
  have h7:=zam enc dec hde hd0 s0 st out t0 ct ho L z hz X U (0+1+y.length)
   (λ i _↦by rw[hX]) y.length 0 rfl
  have hb:=hX
  rw[zT,QB,QN]at hb;simp only[List.range'_zero,List.map_nil,Wl,List.cons.injEq]at hb
  have e7:((List.range' 0 (0+1+y.length)).map (slC X U 0)).map enc =
    enc (b,b,true) :: y.map (λ b↦enc (b,b,false)):=by
   rw[zT,QB,QN,YM,hb.1]
   simp only[List.range'_zero,List.map_nil,Wl,QN,List.cons.injEq,Qt]
   conv_rhs=>rw[←hb.2]
   rw[Qu,Qu];refine Q2 (λ j hj↦?_)
   have:=Wf.1 hj;simp only[Q3];rw[YL X U (by omega)]
  have e8:((List.range' 0 (0+1+y.length)).map (λ j↦(U j,U j,false))).map enc =
    (slU s0 st out (b :: y)).map (λ b↦enc (b,b,false)):=by
   unfold slU
   rw[Qu,Qu,show(b :: y).length=0+1+y.length by simp[QJ]]
   rfl
  rw[e7,e8]at h7
  exact h1.trans (h2.e.trans (h3.e.trans (h4.e.trans (h5.e.trans (h6.e.trans h7)))))
lemma zbF {Γ B σ τ:Type}[Inhabited Γ][Inhabited (SLt B σ τ)](enc:B×B×Bool→Γ)(dec:Γ→Option (B×B×Bool))(hde:∀x,dec (enc x)=some x)(hd0:dec default=none)(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(t0:τ)(ct:τ→B→τ)(ho:τ→Option Bool)(L:ListBlank Γ)(z:Γ)(hz:dec z=none)(a:Bool): ∀(N:ℕ)(x:List B),x≠[]→(∀i,i< N→ ho (((slU s0 st out)^[i] x).foldl ct t0)=none) → ho (((slU s0 st out)^[N] x).foldl ct t0)=some a →∃tp,YF (slM enc dec s0 st out t0 ct ho) (.chk t0) (tpL (L.cons z) (x.map (λ b↦enc (b,b,false)))) (.hlt a) tp:=by
 intro N
 induction N with
 | zero=>intro x hx _ h;exact(Yj enc dec hde hd0 s0 st out t0 ct ho L z hz x hx).1 a h
 | succ N ih=>
  intro x hx h1 h2
  have ha:slU s0 st out x≠[]:=by
   intro h;have:=Yt s0 st out x;rw[h]at this;exact hx (List.length_eq_zero_iff.1 this.symm)
  obtain⟨tp,h⟩:=ih (slU s0 st out x) ha (λ i hi↦h1 (i+1) (by omega)) h2
  exact⟨tp,((Yj enc dec hde hd0 s0 st out t0 ct ho L z hz x hx).2 (h1 0 (by omega))).trans h⟩
lemma j7 {Γ Λ:Type}[Inhabited Γ][Inhabited Λ](δ:TM0.Machine Γ Λ)(k:ℤ): ∀(s:ℕ)(c:TM0.Cfg Γ Λ)(h:ℤ),(zf δ)^[s] (some (c,h+ k)) = ((zf δ)^[s] (some (c,h))).map (λ e↦(e.1,e.2+ k)):=by
 have one:∀e:Option (TM0.Cfg Γ Λ×ℤ),zf δ (e.map (λ e↦(e.1,e.2+ k))) =
   (zf δ e).map (λ e↦(e.1,e.2+ k)):=by
  rintro(_|⟨c,h⟩)
  ·rfl
  ·rcases hd:δ c.q c.Tape.head with _|⟨q',(_|_)|b⟩<;>simp[zf,TM0.step,hd]<;>ring
 intro s
 induction s with
 | zero=>intro c h;rfl
 | succ s ih=>intro c h;rw[Qb,Qb,ih,one]
lemma YE (B σ τ:Type)[Finite B][Finite σ][Finite τ]:Finite (SLt B σ τ):=by
 let f:SLt B σ τ→σ ⊕ B ⊕ τ ⊕ Bool ⊕ Fin 7:=λ v↦
  match v with
  | .fwd s => .inl s
  | .bk b => .inr (.inl b)
  | .chk t => .inr (.inr (.inl t))
  | .hlt a => .inr (.inr (.inr (.inl a)))
  | .adv => .inr (.inr (.inr (.inr 0)))
  | .setm => .inr (.inr (.inr (.inr 1)))
  | .rew => .inr (.inr (.inr (.inr 2)))
  | .com => .inr (.inr (.inr (.inr 3)))
  | .comm => .inr (.inr (.inr (.inr 4)))
  | .rst => .inr (.inr (.inr (.inr 5)))
  | .mk1 => .inr (.inr (.inr (.inr 6)))
 apply QR f
 intro u v h;cases u<;>cases v<;>simp_all[f]
lemma Yy {A Γ:Type}{R:ℕ}(p:Fin R→ℕ)(F:A→Γ)(l:List A):∀i,(zc p i l).map (λ x↦F x.1)=l.map F:=by
 induction l with
 | nil=>intro i;rfl
 | cons a t ih=>intro i;simp only[zc,QN,ih]
lemma YJ {Γ:Type}[Inhabited Γ](P:Γ→Bool)(hP:P default=false)(R:List Γ)(hR:∀a∈R,P a=true)(j:ℤ): P ((tpL ((ListBlank.mk []).cons default) R).nth j)=true↔0≤j∧j< R.length:=by
 rw[yT];rcases lt_or_ge j 0 with h|h
 ·obtain⟨n,rfl⟩:∃n:ℕ,j=Int.negSucc n:=⟨(-j-1).toNat,by omega⟩
  have e:(tpL (ListBlank.mk ([]:List Γ)) R).nth (Int.negSucc n) =
    (ListBlank.mk ([]:List Γ)).nth n:=rfl
  rw[e,Wg]
  refine Wn ?_ (by omega)
  simp[List.getI,hP]
 ·obtain⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le h;unfold tpL;rw[Tape.mk'_nth_nat,Wg];by_cases hn:n< R.length
  ·rw[List.getI_eq_getElem _ hn];exact WI (hR _ (List.getElem_mem hn)) ⟨by omega,by omega⟩
  ·rw[W7 _ (by omega),hP]
   exact Wn (by simp) (by omega)
lemma yj {B σ τ:Type}[Finite B][Finite σ][Finite τ](c0:ℕ)(hc0:0<c0)(β:Option Bool→B)(s0:σ)(st:σ→B×(Fin 1→Bool)→σ)(out:σ→B)(t0:τ)(ct:τ→B→τ)(ho:τ→Option Bool)(Lg:Set (List Bool))(H:∀w,∃N a,(∀i,i< N→ ho (((slU s0 st out)^[i] ((zs c0 w).map β)).foldl ct t0)=none)∧ ho (((slU s0 st out)^[N] ((zs c0 w).map β)).foldl ct t0)=some a∧(a=true↔w∈Lg)): InPSPACE Lg:=by
 classical
 let Z:=B×B×Bool
 letI:Fintype Z:=Fintype.ofFinite Z
 let eZ:Z≃ Fin (Fintype.card Z):=Fintype.equivFin Z;let Γ:=Alphabet (Fintype.card Z);let enc:B×B×Bool→Γ:=λ x↦some (.inr (eZ x))
 let dec:Γ→Option (B×B×Bool):=λ c↦match c with
  | some (.inr f)=>some (eZ.symm f)
  | _=>none
 let rd:Γ→Option B:=λ c↦match c with
  | some (.inl b)=>some (β (some b))
  | _=>none
 let enc0:B×(Fin 0→Bool)→Γ:=λ x↦enc (x.1,x.1,false)
 let dec0:Γ→Option (B×(Fin 0→Bool)):=λ c↦(dec c).map (λ x↦(x.1,λ r↦r.elim0))
 have ha:∀x,dec (enc x)=some x:=λ x↦by simp[dec,enc]
 have hf:∀x,dec0 (enc0 x)=some x:=λ x↦by
  simp only[dec0,enc0,ha,Wj,Option.some.injEq];exact Prod.ext rfl (funext λ r↦r.elim0)
 haveI:=j0 c0
 haveI:=YE B σ τ
 letI i0:Inhabited (S0 c0):=⟨.go true false⟩
 letI i1:Inhabited (SLt B σ τ):=⟨.chk t0⟩
 letI:Fintype (S0 c0):=Fintype.ofFinite _
 letI:Fintype (SLt B σ τ):=Fintype.ofFinite _
 let δ₁:=S0M c0 rd (β none) enc0 dec0;let δ₂:=slM enc dec s0 st out t0 ct ho
 refine yY Lg (Fintype.card Z) _ (yQ δ₁ δ₂)
  (λ q↦match q with|.inl (.hlt a)=>a|_=>false) (5*c0+20) 1 (λ w↦?_)
 obtain⟨N,a,hN,hA,hh⟩:=H w
 obtain⟨hm,hn,hp⟩:=zo c0 w
 have hi:(zs c0 w).map β≠[]:=by
  intro h;have:=congrArg List.length h;simp only[Wa,Xl]at this;omega
 have r0:=zaM c0 rd (β none) enc0 dec0 rfl hf rfl (w.map (symbol _)) (w.map (λ b↦β (some b)))
  (by simp only[Qu];rfl)
 have ex:(w.map (λ b↦β (some b))) ++ List.replicate
   (zaf c0 (decide ((w.map (λ b↦β (some b))).length%2=1))).val (β none)=(zs c0 w).map β:=by
  unfold zs
  rw[QB,List.map_replicate,Qu,Wa];rfl
 rw[ex,show(zc (λ _↦0) 0 ((zs c0 w).map β)).map enc0 =
  ((zs c0 w).map β).map (λ b↦enc (b,b,false)) from Yy _ (λ b↦enc (b,b,false)) _ _,
  Wa]at r0
 set x:=(zs c0 w).map β with hx
 have hq:x.length=(zs c0 w).length:=by simp[hx]
 obtain⟨tp,T2,r2⟩:=zbF enc dec ha rfl s0 st out t0 ct ho (ListBlank.mk []) default rfl a N x hi hN hA;obtain⟨h',t1,hr,e1⟩:=r0 0;obtain⟨hj,t2,_,e2⟩:=r2 h'
 have ht:h'.natAbs≤ t1:=by
  have:=zO _ t1 _ _ e1;simpa using this
 have hc:=λ k↦yi δ₁ δ₂ t1 k _ _ e1 rfl
 refine⟨t1+1+ t2,(⟨.inl (.hlt a),tp⟩,hj),
  (hc t2).trans (congrArg (Option.map (yd (Λ₁:=S0 c0))) e2),rfl,hh,λ s hs c' hd↦?_⟩
 have hk:5*w.length+5*c0+11≤ polynomial (5*c0+20) 1 w.length:=by
  unfold polynomial;rw[pow_one,Nat.mul_add,Nat.mul_one,Nat.add_mul];have:=QE (5*c0*w.length);omega
 refine le_trans ?_ hk
 by_cases h1:s≤ t1
 ·have:=zO _ s _ _ hd;simp only[sub_zero]at this;omega
 ·obtain⟨k,rfl⟩:∃k,s=t1+1+ k:=⟨s - (t1+1),by omega⟩
  have h2:=(hc k).symm.trans hd;obtain⟨e,he,rfl⟩:=Wo.1 h2
  have h3:=j7 δ₂ h' k
   (⟨default,tpL ((ListBlank.mk []).cons default) (x.map (λ b↦enc (b,b,false)))⟩) 0
  rw[zero_add]at h3
  obtain⟨e0,hl,rfl⟩:=Wo.1 (h3.symm.trans he)
  have hI:=zba enc dec ha s0 st out t0 ct ho x.length
   (⟨default,tpL ((ListBlank.mk []).cons default) (x.map (λ b↦enc (b,b,false)))⟩,0)
   ⟨λ j↦by
    have:=YJ (λ g↦(dec g).isSome) rfl (x.map (λ b↦enc (b,b,false))) (by
     intro g hg;obtain⟨b,_,rfl⟩:=QS.1 hg;simp[ha]) j
    rw[Wa]at this
    simpa only[sub_zero]using this,⟨Q7,by omega⟩⟩ k e0 hl
  have hb : -1≤ e0.2∧e0.2≤ x.length:=by
   have h4:=hI.2;revert h4;cases e0.1.q<;>simp only[slR]<;>omega
  show(e0.2+ h').natAbs≤ _
  omega
def zt {B:Type}(upd:List B→(Fin 1→ℕ)→B)(x:List B):List B:=
 (List.range' 0 x.length).map (λ i↦upd x (λ _↦i))
lemma y7 {B:Type}(upd:List B→(Fin 1→ℕ)→B)(x:List B): (zt upd x).length=x.length:=by simp[zt]
lemma yk {B:Type}[Finite B](c0:ℕ)(hc0:0<c0)(β:Option Bool→B)(upd:List B→(Fin 1→ℕ)→B)(hupd:∀b,za (λ x p↦upd x p=b))(halt:List B→Option Bool)(hhalt:∀a,za (R:=1) (λ x _↦halt x=some a))
  (Lg:Set (List Bool))
  (H:∀w,∃N a,(∀i,i< N→ halt ((zt upd)^[i] ((zs c0 w).map β))=none)∧
   halt ((zt upd)^[N] ((zs c0 w).map β))=some a∧(a=true↔w∈Lg)):InPSPACE Lg:=by
 obtain⟨σ,_,s0,st,out,hb⟩:=za.toFun (λ x p↦some (upd x p))
  (λ b↦(hupd b).congr (λ x p _↦by simp))
 obtain⟨τ,_,t0,ct,ho,hc⟩:=za.toFun (R:=1) (λ x _↦halt x) hhalt
 let ct':τ×Bool→B→τ×Bool:=λ t b↦(ct t.1 (b,λ _↦t.2),false)
 have key:∀(x:List B)(i:ℕ)(t:τ),(x.foldl ct' (t,decide (0=i))).1 =
   (zc (R:=1) (λ _↦0) i x).foldl ct t:=by
  intro x
  induction x with
  | nil=>intro i t;rfl
  | cons b x ih=>
   intro i t;have:=ih (i+1) (ct t (b,λ _↦decide (0=i)))
   rw[show decide (0=i+1)=false by simp]at this
   exact this
 have hh:∀x:List B,x≠[]→ ho (x.foldl ct' (t0,true)).1=halt x:=by
  intro x hx;have h1:=key x 0 t0;rw[show decide (0=0)=true from rfl]at h1;rw[h1];exact hc x _ (λ _↦WB.2 hx)
 have hd:slU s0 st (λ s↦(out s).getD (β none))=zt upd:=by
  funext x;refine Q2 (λ i hi↦?_)
  have:=Wf.1 hi;show(out ((zc (R:=1) (λ _↦i) 0 x).foldl st s0)).getD (β none)=upd x (λ _↦i)
  rw[hb x (λ _↦i) (λ _↦by omega)];rfl
 refine yj c0 hc0 β s0 st (λ s↦(out s).getD (β none)) (t0,true) ct'
  (λ t↦ho t.1) Lg (λ w↦?_)
 obtain⟨N,a,h1,h2,h3⟩:=H w
 have ha:∀i,(zt upd)^[i] ((zs c0 w).map β)≠[]:=by
  intro i
  have hl:((zt upd)^[i] ((zs c0 w).map β)).length=(zs c0 w).length:=by
   induction i with
   | zero=>simp
   | succ i ih=>rw[Qb,y7,ih]
  intro h
  rw[h]at hl;have:=(zo c0 w).1;simp only[Xl]at hl;omega
 rw[hd]
 exact⟨N,a,λ i hi↦(hh _ (ha i)).trans (h1 i hi),(hh _ (ha N)).trans h2,h3⟩
lemma YY {n:ℕ}(G:SimpleGraph (Fin n))(hG:DiameterTwo G)(S:Finset (Fin n))(hS:GeneralPosition G.Adj S)(v:Fin n): Legal G S v↔v∉S∧∀u∈S,∀w∈S,u≠w→ G.Adj v u→(G.Adj v w↔G.Adj u w):=by
 unfold Legal;exact Qz (λ hv↦zU G hG S hS v hv)
lemma zZ {R:ℕ}(p:Fin R→ ℕ)(q i:ℕ):
  (λ r:Fin (R+1)↦decide ((Fin.snoc p q:Fin (R+1)→ ℕ) r=i)) =
   (Fin.snoc (λ r↦decide (p r=i)) (decide (q=i)):Fin (R+1)→Bool):=by
 funext r
 refine Fin.lastCases ?_ (λ r↦?_) r<;>simp
lemma jd {A:Type}{R:ℕ}(p:Fin R→ ℕ)(q:ℕ)(x:List A):∀i,q< i →
  zc (Fin.snoc p q:Fin (R+1)→ ℕ) i x =
   (zc p i x).map (λ y↦(y.1,(Fin.snoc y.2 false:Fin (R+1)→Bool))):=by
 induction x with
 | nil=>intro i _;rfl
 | cons a x ih=>
  intro i hi
  have:decide (q=i)=false:=by simp;omega
  simp only[zc,List.map_cons,zZ,this,ih (i+1) (by omega)]
lemma za.exP {A:Type}{R:ℕ}{P:List A→(Fin (R+1)→ℕ)→Prop}(h:za P): za (λ x (p:Fin R→ℕ)↦∃q,q< x.length∧P x (Fin.snoc p q)):=by
 classical
 obtain⟨σ,_,s0,st,acc,hb⟩:=h;let N:A×(Fin R→Bool)→A×(Fin (R+1)→Bool):=λ y↦(y.1,Fin.snoc y.2 false)
 let Y:A×(Fin R→Bool)→A×(Fin (R+1)→Bool):=λ y↦(y.1,Fin.snoc y.2 true)
 let st':σ× Set σ→A×(Fin R→Bool)→σ× Set σ:=λ u y↦
  (st u.1 (N y),{t|(∃t1∈u.2,t=st t1 (N y))∨t=st u.1 (Y y)})
 have key:∀(x:List A)(p:Fin R→ℕ)(i:ℕ)(s:σ)(T:Set σ)(t:σ),
   t∈((zc p i x).foldl st' (s,T)).2↔
    (∃t1∈T,t=((zc p i x).map N).foldl st t1) ∨
    ∃q,i≤ q∧q< i+ x.length∧t=(zc (Fin.snoc p q:Fin (R+1)→ℕ) i x).foldl st s:=by
  intro x p
  induction x with
  | nil=>intro i s T t;simp[zc];intro q h1 h2;omega
  | cons a x ih=>
   intro i s T t;simp only[zc,Wb,QN,QL];rw[ih];constructor
   ·rintro(⟨t1,(⟨t2,h2,rfl⟩|rfl),rfl⟩|⟨q,h1,h2,rfl⟩)
    ·exact Qq ⟨t2,h2,rfl⟩
    ·refine Qj ⟨i,Q7,by omega,?_⟩
     rw[jd p i x (i+1) (by omega),zZ];simp[Y,N]
    ·refine Qj ⟨q,by omega,by omega,?_⟩
     have:decide (q=i)=false:=by simp;omega
     rw[zZ,this]
   ·rintro(⟨t2,h2,rfl⟩|⟨q,h1,h2,rfl⟩)
    ·exact Qq ⟨_,Qq ⟨t2,h2,rfl⟩,rfl⟩
    ·rcases WH h1 with rfl|h1
     ·refine Qq ⟨_,Qj rfl,?_⟩;rw[jd p i x (i+1) (by omega),zZ];simp[Y,N]
     ·refine Qj ⟨q,by omega,by omega,?_⟩
      have:decide (q=i)=false:=by simp;omega
      rw[zZ,this]
 refine⟨σ× Set σ,inferInstance,(s0,∅),st',λ u↦decide (∃t∈u.2,acc t=true),λ x p hp↦?_⟩
 rw[Qr]
 have hq:∀q,q< x.length→∀r,(Fin.snoc p q:Fin (R+1)→ℕ) r< x.length:=by
  intro q hq r;refine Fin.lastCases ?_ (λ r↦?_) r
  ·simpa using hq
  ·simpa using hp r
 constructor
 ·rintro⟨t,ht,ha⟩;rcases (key x p 0 s0 ∅ t).1 ht with ⟨t1,h1,_⟩|⟨q,_,h2,rfl⟩
  ·exact absurd h1 (Set.notMem_empty _)
  ·exact⟨q,by omega,(hb x _ (hq q (by omega))).1 ha⟩
 ·rintro⟨q,h1,h2⟩;exact⟨_,(key x p 0 s0 ∅ _).2 (Qj ⟨q,by omega,by omega,rfl⟩),(hb x _ (hq q h1)).2 h2⟩
/-! ## The minimax search machine

State `SS`: input bits `lt`, program counter `pc` and marker tracks `tr`; `stp` is one step. -/

inductive Pc where
 | ini|p0|pk|pc (fl:Bool)|ts (tn fd:Bool)|nx (tn fd:Bool)|rt (tn r:Bool)|sr (tn r:Bool)
 | hl (r:Bool)
 deriving DecidableEq,Fintype
inductive Tk where
 | A|C|B|F|Z|D|V|P|W|K|T|S
 deriving DecidableEq
instance : Finite Tk:=
 Finite.of_surjective (![.A,.C,.B,.F,.Z,.D,.V,.P,.W,.K,.T,.S]:Fin 12→ Tk) (λ t↦by cases t<;>decide)
structure SS where
 L:ℕ
 lt:ℕ→Option Bool
 pc:Pc
 tr:Tk→ℕ→Prop
abbrev BB := Option Bool× Pc×(Tk→Bool)
def dec (x:List BB):SS:=
 ⟨x.length,λ i↦(x[i]?).bind (λ a↦a.1),(x[0]?.map (λ a↦a.2.1)).getD .ini,
  λ t i↦∃a,x[i]?=some a∧a.2.2 t=true⟩
def SS.ex (s:SS)(φ:ℕ→Prop):Prop:=∃q,q< s.L∧φ q
def SS.sro (s:SS)(i j:ℕ):Prop:=
 (¬s.ex (λ q↦i< q∧(q<j∨q=j)∧s.tr .F q))∧¬s.ex (λ q↦j< q∧(q< i∨q=i)∧s.tr .F q)
def SS.meet (s:SS)(X Y:Tk):Prop:=s.ex (λ q↦s.tr X q∧s.tr Y q)
def SS.inRow (s:SS)(X:Tk)(i:ℕ):Prop:=s.ex (λ d↦s.tr .D d∧s.tr X d∧s.sro d i)
def SS.look (s:SS)(X Y:Tk):Prop:=s.ex (λ q↦s.tr Y q∧s.lt q=some true∧s.inRow X q)
def SS.shf (s:SS)(X:Tk)(i:ℕ):Prop:=s.ex (λ j↦j+1=i∧s.tr X j)
def SS.push (s:SS)(X:Tk)(i:ℕ):Prop:=((¬s.ex (λ q↦s.tr X q))∧s.tr .F i)∨s.shf X i
def SS.popp (s:SS)(X:Tk)(i:ℕ):Prop:=(¬s.meet X .F)∧s.ex (λ j↦i+1=j∧s.tr X j)
def SS.lst (s:SS)(X:Tk):Prop:=
 s.ex (λ q↦s.tr X q∧s.ex (λ q'↦q+1=q'∧s.lt q'=some false))
def SS.rd (s:SS)(b:Option Bool):Prop:=s.ex (λ q↦s.tr .B q∧s.lt q=b)
def SS.okB (s:SS):Prop:=s.ex (λ q↦s.tr .B q∧¬s.lt q=none)
def SS.okA (s:SS):Prop:=s.ex (λ q↦s.tr .A q∧s.lt q=some true)
def SS.fin (s:SS):Prop:=
 s.ex (λ q↦s.tr .B q∧s.ex (λ q'↦q+1=q'∧s.lt q'=none))
def SS.badG (s:SS):Prop:=
 (s.meet .V .P∧s.look .V .P)∨(¬(s.look .V .P↔s.look .P .V)) ∨
 ¬(s.meet .V .P∨s.look .V .P∨s.ex (λ q↦s.tr .V q∧s.lt q=some true∧
   s.ex (λ q'↦s.tr .P q'∧s.lt q'=some true∧s.sro q q')))
def SS.badL (s:SS):Prop:=
 s.meet .V .S∨(s.meet .S .P∧s.ex (λ q↦s.tr .V q∧s.lt q=some true∧s.inRow .S q∧(¬s.inRow .P q)∧
  s.ex (λ q'↦s.tr .P q'∧s.sro q q'∧¬(s.lt q'=some true↔s.look .V .P))))
def SS.nonE (s:SS):Prop:=(¬s.meet .V .P)∧¬s.look .V .P
def SS.score (s:SS):Prop:=
 ¬s.ex (λ q↦s.tr .K q∧¬s.ex (λ q'↦s.tr .W q'∧s.sro q q'∧(q< q'∨q=q')))
def SS.fnd (s:SS):Prop:=s.ex (λ q↦s.tr .V q∧s.tr .T q∧s.inRow .W q)
open Classical in
noncomputable def npc (bs:Bool)(s:SS):Pc→Pc
 | .ini => .p0
 | .p0=>if s.okB∧s.okA then(if s.lst .A∧s.lst .C then .pk else .p0) else .hl false
 | .pk=>if s.rd (some true) then(if s.meet .K .Z then .hl false else .pk)
   else if s.rd (some false)∧s.fin then .pc false else .hl false
 | .pc fl=>if s.badG then .hl false else if s.meet .P .Z then
   (if s.meet .V .Z then(if fl=true∨s.nonE then .ts bs false else .hl false)
    else(if fl=true∨s.nonE then .pc true else .pc false))
   else(if fl=true∨s.nonE then .pc true else .pc false)
 | .ts tn fd=>if s.badL then .nx tn fd else if s.meet .P .Z then .ts (!tn) false else .ts tn fd
 | .nx tn fd=>if s.meet .V .Z then(if fd=true then .rt tn (!tn) else if s.score then .rt tn true else .rt tn false)
   else .ts tn fd
 | .rt tn r=>if s.ex (λ q↦s.tr .W q) then .sr tn r else .hl r
 | .sr tn r=>if s.fnd then(if r=!tn then .rt (!tn) r else .nx (!tn) true) else .sr tn r
 | .hl r => .hl r
def ntr (s:SS):Pc→ Tk→ℕ→Prop
 | .ini,.A,i=>i=0
 | .ini,.C,i=>i=0
 | .ini,.B,i=>s.ex (λ j↦j+1=i∧s.lt j=some false∧¬s.ex (λ q↦q<j∧¬s.lt q=some true))
 | .ini,_,_=>False
 | .p0,.A,i=>(s.lst .A∧i=0)∨((¬s.lst .A)∧s.shf .A i)
 | .p0,.C,i=>(s.lst .A∧s.shf .C i)∨((¬s.lst .A)∧s.tr .C i)
 | .p0,.B,i=>s.shf .B i
 | .p0,.F,i=>s.tr .F i∨(s.tr .B i∧s.ex (λ q↦s.tr .A q∧q=0))
 | .p0,.D,i=>s.tr .D i∨(s.tr .B i∧s.meet .A .C)
 | .p0,.Z,i=>s.tr .Z i∨(s.tr .B i∧s.lst .A)
 | .pk,.A,_=>False
 | .pk,.C,_=>False
 | .pk,.B,i=>s.rd (some true)∧s.shf .B i
 | .pk,.K,i=>(s.rd (some true)∧s.push .K i)∨((¬s.rd (some true))∧s.tr .K i)
 | .pk,.V,i=>s.tr .F i
 | .pk,.P,i=>s.tr .F i
 | .pc _,.P,i=>(s.meet .P .Z∧s.tr .F i)∨((¬s.meet .P .Z)∧s.shf .P i)
 | .pc _,.V,i=>(s.meet .P .Z∧(¬s.meet .V .Z)∧s.shf .V i)∨(s.meet .P .Z∧s.meet .V .Z∧s.tr .F i) ∨
   ((¬s.meet .P .Z)∧s.tr .V i)
 | .ts _ _,.P,i=>(s.badL∧s.tr .P i)∨((¬s.badL)∧((s.meet .P .Z∧s.tr .F i)∨((¬s.meet .P .Z)∧s.shf .P i)))
 | .ts _ _,.V,i=>(((¬s.badL)∧s.meet .P .Z)∧s.tr .F i)∨((¬((¬s.badL)∧s.meet .P .Z))∧s.tr .V i)
 | .ts _ _,.S,i=>s.tr .S i∨(((¬s.badL)∧s.meet .P .Z)∧s.tr .V i)
 | .ts _ _,.W,i=>(((¬s.badL)∧s.meet .P .Z)∧s.push .W i)∨((¬((¬s.badL)∧s.meet .P .Z))∧s.tr .W i)
 | .ts _ _,.T,i=>s.tr .T i∨(((¬s.badL)∧s.meet .P .Z)∧s.tr .V i∧
   s.ex (λ d↦s.tr .D d∧s.sro d i∧s.push .W d))
 | .nx _ _,.V,i=>(s.meet .V .Z∧s.tr .F i)∨((¬s.meet .V .Z)∧s.shf .V i)
 | .nx _ _,.P,i=>s.tr .F i
 | .sr _ _,.S,i=>s.tr .S i∧¬(s.fnd∧s.tr .V i)
 | .sr _ _,.T,i=>s.tr .T i∧¬(s.fnd∧s.inRow .W i)
 | .sr _ _,.W,i=>(s.fnd∧s.popp .W i)∨((¬s.fnd)∧s.tr .W i)
 | .sr tn r,.V,i=>(s.fnd∧r=(!tn)∧s.tr .F i)∨(s.fnd∧(¬r=(!tn))∧s.tr .V i)∨((¬s.fnd)∧s.shf .V i)
 | _,t,i=>s.tr t i
noncomputable def stp (bs:Bool)(s:SS):SS:=
 ⟨s.L,s.lt,npc bs s s.pc,λ t i↦i< s.L∧ntr s s.pc t i⟩
open Classical in noncomputable def Yi (bs:Bool)(x:List BB)(p:Fin 1→ℕ):BB:=
 ((dec x).lt (p 0),npc bs (dec x) (dec x).pc,λ t↦decide (ntr (dec x) (dec x).pc t (p 0)))
def hlt (x:List BB):Option Bool:=match (dec x).pc with|.hl r=>some r|_=>none
lemma zbt (bs:Bool)(x:List BB)(hx:x≠[]):dec (zt (Yi bs) x)=stp bs (dec x):=by
 have hl:0< x.length:=WB.2 hx
 have key:∀i,(zt (Yi bs) x)[i]?=if i< x.length then some (Yi bs x (λ _↦i)) else none:=by
  intro i;unfold zt;by_cases h:i< x.length
  ·simp[h,List.getElem?_range']
  ·simp[h]
 unfold dec stp
 simp only[key,hl,WC,SS.mk.injEq];refine⟨by simp[zt,dec],?_,by simp[Yi,dec],?_⟩
 ·funext i;by_cases h:i< x.length
  ·simp[h,Yi,dec]
  ·simp[h,dec]
 ·funext t i;by_cases h:i< x.length
  ·rw[Qp h];show(∃a,some (Yi bs x (λ _↦i))=some a∧a.2.2 t=true)=(i< x.length∧ntr (dec x) (dec x).pc t i)
   simp only[Option.some.injEq,exists_eq_left',h,Qt];exact propext (@decide_eq_true_iff _ (Classical.propDecidable _))
  ·simp[h,dec]
lemma za.exL {R:ℕ}{P:List BB→(Fin R→ℕ)→ℕ→Prop}(h:za (λ x (p:Fin (R+1)→ℕ)↦P x (λ r↦p r.castSucc) (p (Fin.last R)))): za (λ x p↦(dec x).ex (λ q↦P x p q)):=by
 refine h.exP.congr (λ x p _↦?_)
 simp[SS.ex,dec]
lemma za.tr {R:ℕ}(t:Tk)(r:Fin R):za (λ x p↦(dec x).tr t (p r)):=
 za.letter r (λ a:BB↦a.2.2 t)
lemma za.lett {R:ℕ}(o:Option Bool)(r:Fin R):za (λ x p↦(dec x).lt (p r)=o):=by
 refine(za.letter r (λ a:BB↦decide (a.1=o))).congr (λ x p hp↦?_)
 have:=hp r;simp[dec,this]
lemma za.iff {A:Type}{R:ℕ}{P P':List A→(Fin R→ℕ)→Prop}(h:za P)(h':za P'):za (λ x p↦(P x p↔P' x p)):=
 ((h.and h').or (h.not.and h'.not)).congr (λ x p _↦by tauto)
lemma za.pcq {R:ℕ}(q:Pc):za (λ x (_:Fin (R+1)→ℕ)↦(dec x).pc=q):=by
 refine(((za.at (Fin.last (R+1)) 0).and (za.letter (Fin.last (R+1)) (λ a:BB↦decide (a.2.1=q)))).exP).congr
  (λ x p hp↦?_)
 have:=hp 0
 have h0:0< x.length:=by omega
 constructor
 ·rintro⟨q',_,h1,a,h2,h3⟩;simp only[Fin.snoc_last]at h1 h2;subst h1;simpa [dec,h2]using h3
 ·intro h;refine⟨0,h0,by simp,x[0],by simp[h0],?_⟩
  simpa [dec,h0]using h
lemma za.cs {R:ℕ}{f:Pc→ List BB→(Fin (R+1)→ℕ)→Prop}(h:∀q,za (f q)): za (λ x p↦f (dec x).pc x p):=
 (za.ex (λ q↦(za.pcq q).and (h q))).congr (λ x p _↦by simp)
lemma za.ite {A α:Type}{R:ℕ}{P:List A→(Fin R→ℕ)→Prop}{inst:∀x p,Decidable (P x p)}{a b:List A→(Fin R→ℕ)→α}{c:α}(h:za P)(h1:za (λ x p↦a x p=c))(h2:za (λ x p↦b x p=c)): za (λ x p↦(@ite _ (P x p) (inst x p) (a x p) (b x p))=c):=
 ((h.and h1).or (h.not.and h2)).congr (λ x p _↦by by_cases h:P x p<;>simp[h])
lemma za.sro {R:ℕ}(r r':Fin R):za (λ x p↦(dec x).sro (p r) (p r')):=
 za.and (za.not (za.exL (za.and (za.lt _ _) (za.and (za.or (za.lt _ _) (za.eq _ _)) (za.tr _ _)))))
  (za.not (za.exL (za.and (za.lt _ _) (za.and (za.or (za.lt _ _) (za.eq _ _)) (za.tr _ _)))))
lemma za.meet {R:ℕ}(X Y:Tk):za (λ x (_:Fin R→ℕ)↦(dec x).meet X Y):=
 za.exL (za.and (za.tr _ _) (za.tr _ _))
lemma za.inRow {R:ℕ}(X:Tk)(r:Fin R):za (λ x p↦(dec x).inRow X (p r)):=
 za.exL (za.and (za.tr _ _) (za.and (za.tr _ _) (za.sro _ _)))
lemma za.look {R:ℕ}(X Y:Tk):za (λ x (_:Fin R→ℕ)↦(dec x).look X Y):=
 za.exL (za.and (za.tr _ _) (za.and (za.lett _ _) (za.inRow _ _)))
lemma za.shf {R:ℕ}(X:Tk)(r:Fin R):za (λ x p↦(dec x).shf X (p r)):=
 za.exL (za.and (za.succ _ _) (za.tr _ _))
lemma za.push {R:ℕ}(X:Tk)(r:Fin R):za (λ x p↦(dec x).push X (p r)):=
 za.or (za.and (za.not (za.exL (za.tr _ _))) (za.tr _ _)) (za.shf _ _)
lemma za.popp {R:ℕ}(X:Tk)(r:Fin R):za (λ x p↦(dec x).popp X (p r)):=
 za.and (za.not (za.meet _ _)) (za.exL (za.and (za.succ _ _) (za.tr _ _)))
lemma za.lst {R:ℕ}(X:Tk):za (λ x (_:Fin R→ℕ)↦(dec x).lst X):=
 za.exL (za.and (za.tr _ _) (za.exL (za.and (za.succ _ _) (za.lett _ _))))
lemma za.rd {R:ℕ}(b:Option Bool):za (λ x (_:Fin R→ℕ)↦(dec x).rd b):=
 za.exL (za.and (za.tr _ _) (za.lett _ _))
lemma za.okB {R:ℕ}:za (λ x (_:Fin R→ℕ)↦(dec x).okB):=
 za.exL (za.and (za.tr _ _) (za.not (za.lett _ _)))
lemma za.okA {R:ℕ}:za (λ x (_:Fin R→ℕ)↦(dec x).okA):=
 za.exL (za.and (za.tr _ _) (za.lett _ _))
lemma za.fin {R:ℕ}:za (λ x (_:Fin R→ℕ)↦(dec x).fin):=
 za.exL (za.and (za.tr _ _) (za.exL (za.and (za.succ _ _) (za.lett _ _))))
lemma za.nonE {R:ℕ}:za (λ x (_:Fin R→ℕ)↦(dec x).nonE):=
 za.and (za.not (za.meet _ _)) (za.not (za.look _ _))
lemma za.badG {R:ℕ}:za (λ x (_:Fin R→ℕ)↦(dec x).badG):=
 za.or (za.and (za.meet _ _) (za.look _ _)) (za.or (za.not (za.iff (za.look _ _) (za.look _ _)))
  (za.not (za.or (za.meet _ _) (za.or (za.look _ _) (za.exL (za.and (za.tr _ _) (za.and (za.lett _ _)
   (za.exL (za.and (za.tr _ _) (za.and (za.lett _ _) (za.sro _ _)))))))))))
lemma za.badL {R:ℕ}:za (λ x (_:Fin R→ℕ)↦(dec x).badL):=
 za.or (za.meet _ _) (za.and (za.meet _ _) (za.exL (za.and (za.tr _ _) (za.and (za.lett _ _)
  (za.and (za.inRow _ _) (za.and (za.not (za.inRow _ _)) (za.exL (za.and (za.tr _ _) (za.and (za.sro _ _)
   (za.not (za.iff (za.lett _ _) (za.look _ _))))))))))))
lemma za.score {R:ℕ}:za (λ x (_:Fin R→ℕ)↦(dec x).score):=
 za.not (za.exL (za.and (za.tr _ _) (za.not (za.exL (za.and (za.tr _ _) (za.and (za.sro _ _)
  (za.or (za.lt _ _) (za.eq _ _))))))))
lemma za.fnd {R:ℕ}:za (λ x (_:Fin R→ℕ)↦(dec x).fnd):=
 za.exL (za.and (za.tr _ _) (za.and (za.tr _ _) (za.inRow _ _)))
lemma zbg {R:ℕ}(bs:Bool)(c q:Pc):za (λ x (_:Fin R→ℕ)↦npc bs (dec x) q=c):=by
 cases q<;>simp only[npc] <;>
 repeat' first
  | exact za.const _
  | exact za.meet _ _
  | exact za.lst _
  | exact za.rd _
  | exact za.okB
  | exact za.okA
  | exact za.fin
  | exact za.nonE
  | exact za.badG
  | exact za.badL
  | exact za.score
  | exact za.fnd
  | exact za.exL (za.tr _ _)
  | refine za.ite ?_ ?_ ?_
  | refine za.and ?_ ?_
  | refine za.or ?_ ?_
lemma zbf {R:ℕ}(r:Fin R)(q:Pc)(t:Tk):za (λ x p↦ntr (dec x) q t (p r)):=by
 cases q<;>cases t<;>simp only[ntr] <;>
 repeat' first
  | exact za.const _
  | exact za.tr _ _
  | exact za.at _ _
  | exact za.lt _ _
  | exact za.succ _ _
  | exact za.lett _ _
  | exact za.meet _ _
  | exact za.sro _ _
  | exact za.inRow _ _
  | exact za.push _ _
  | exact za.popp _ _
  | exact za.shf _ _
  | exact za.lst _
  | exact za.rd _
  | exact za.badL
  | exact za.fnd
  | refine za.and ?_ ?_
  | refine za.or ?_ ?_
  | refine za.not ?_
  | refine za.exL ?_
lemma zak (bs:Bool)(b:BB):za (λ x p↦Yi bs x p=b):=by
 obtain⟨b1,b2,b3⟩:=b
 have h3:za (λ x (p:Fin 1→ℕ)↦¬∃t,¬(ntr (dec x) (dec x).pc t (p 0)↔b3 t=true)):=
  (za.ex (λ t↦((za.cs (λ q↦zbf 0 q t)).iff (za.const (b3 t=true))).not)).not
 refine((za.lett b1 0).and ((za.cs (λ q↦zbg bs b2 q)).and h3)).congr (λ x p _↦?_)
 unfold Yi;simp only[Prod.mk.injEq,funext_iff,Xo,not_not];refine Qz (λ _↦Qz (λ _↦WK (λ t↦?_)))
 by_cases h:ntr (dec x) (dec x).pc t (p 0)<;>cases h':b3 t<;>simp[h]
lemma zbo (a:Bool):za (R:=1) (λ x _↦hlt x=some a):=by
 refine(za.pcq (.hl a)).congr (λ x p _↦?_)
 unfold hlt;cases (dec x).pc<;>simp
def stt (w:List Bool):SS:=
 ⟨(zs 2 w).length,λ i↦((zs 2 w)[i]?).bind id,.ini,λ _ _↦False⟩
lemma yX (bs:Bool)(Lg:Set (List Bool))(H:∀w,∃N a,((stp bs)^[N] (stt w)).pc = .hl a∧(a=true↔w∈Lg)):InPSPACE Lg:=by
 classical
 refine yk (B:=BB) 2 (by norm_num) (λ o↦(o,.ini,λ _↦false)) (Yi bs) (zak bs) hlt zbo Lg
  (λ w↦?_)
 set x0:=(zs 2 w).map (λ o↦((o,.ini,λ _↦false):BB)) with hb
 have he:∀i,(zt (Yi bs))^[i] x0≠[]:=by
  intro i h
  have hl:((zt (Yi bs))^[i] x0).length=(zs 2 w).length:=by
   clear h;induction i with
   | zero=>simp[hb]
   | succ i ih=>rw[Qb,←ih];simp[zt]
  rw[h]at hl
  have:=(zo 2 w).1;simp only[Xl]at hl;omega
 have h0:dec x0=stt w:=by
  have:=(zo 2 w).1;have hp:0<(zs 2 w).length:=by omega
  unfold dec stt;simp only[hb,SS.mk.injEq];refine⟨by simp,?_,by simp[hp],?_⟩
  ·funext i;cases h:(zs 2 w)[i]?<;>simp[h]
  ·funext t i;simp
 have hd:∀i,dec ((zt (Yi bs))^[i] x0)=(stp bs)^[i] (stt w):=by
  intro i;induction i with
  | zero=>simpa using h0
  | succ i ih=>rw[Qb,Qb,zbt bs _ (he i),ih]
 have hh:∀i a,hlt ((zt (Yi bs))^[i] x0)=some a↔((stp bs)^[i] (stt w)).pc = .hl a:=by
  intro i a;unfold hlt;rw[hd];cases ((stp bs)^[i] (stt w)).pc<;>simp
 obtain⟨N,a,h1,h2⟩:=H w
 have ha:∃N,∃a,((stp bs)^[N] (stt w)).pc = .hl a:=⟨N,a,h1⟩;obtain⟨a',hc⟩:=Nat.find_spec ha;have hf:Nat.find ha≤ N:=Nat.find_min' ha ⟨a,h1⟩
 have hg:∀m,((stp bs)^[m+ Nat.find ha] (stt w)).pc = .hl a':=by
  intro m;induction m with
  | zero=>simpa using hc
  | succ m ih=>
   rw[show m+1+ Nat.find ha=(m+ Nat.find ha)+1 by omega,Qb]
   show npc bs ((stp bs)^[m+ Nat.find ha] (stt w)) ((stp bs)^[m+ Nat.find ha] (stt w)).pc=_;rw[ih];rfl
 have:=hg (N - Nat.find ha)
 rw[Xc hf,h1]at this;cases this;refine⟨Nat.find ha,a,λ i hi↦?_,(hh _ _).2 hc,h2⟩
 cases h:hlt ((zt (Yi bs))^[i] x0) with
 | none=>rfl
 | some b=>exact absurd ⟨b,(hh _ _).1 h⟩ (Nat.find_min ha hi)
def cl (n u v:ℕ):ℕ:=n+1+ u*n+ v
def zY (n v i:ℕ):Prop:=∃u,u<n∧i=cl n u v
def y1 (n:ℕ):ℕ→ℕ→Prop
 | 0,_=>False
 | k+1,i=>zY n k i
lemma jY {n u v w:ℕ}(hv:v<n):cl n u v<cl n w 0↔u< w:=by
 unfold cl;constructor
 ·intro h;by_contra h';have:=Ql n (Nat.not_lt.1 h');omega
 ·intro h;have:=Ql n (Nat.succ_le_of_lt h);rw[QA]at this;omega
lemma jZ {n u v u' v':ℕ}(hv:v<n)(hv':v'<n)(h:cl n u v=cl n u' v'):u=u'∧v=v':=by
 have h1:=@jY n u v u' hv;have h2:=@jY n u' v' u hv'
 have:u=u':=by
  rcases Q0 u u' with h'|h'|h'
  ·have:=h1.2 h';unfold cl at *;omega
  ·exact h'
  ·have:=h2.2 h';unfold cl at *;omega
 subst this
 exact⟨rfl,by unfold cl at h;omega⟩
lemma z4 {n u v:ℕ}(hu:u<n)(hv:v<n):cl n u v<n+1+n*n:=by
 have:=Ql n (Nat.succ_le_of_lt hu);rw[QA]at this;unfold cl;omega
lemma zx {n v i:ℕ}(hv:v<n)(h:zY n v i):i<n+1+n*n:=by
 obtain⟨u,hu,rfl⟩:=h;exact z4 hu hv
lemma z3 {n u v x:ℕ}(hu:u<n)(hv:v<n)(hx:x<n):zY n x (cl n u v)↔v=x:=by
 constructor
 ·rintro⟨w,_,h⟩;exact(jZ hv hx h).2
 ·rintro rfl;exact⟨u,hu,rfl⟩
structure Gd (s:SS)(n:ℕ)(m:ℕ→ℕ→Bool):Prop where
 hn:0<n
 hL:n+1+n*n≤ s.L
 hm:∀u v,u<n→ v<n→ s.lt (cl n u v)=some (m u v)
 hF:∀i,s.tr .F i↔zY n 0 i
 hZ:∀i,s.tr .Z i↔zY n (n-1) i
 hD:∀i,s.tr .D i↔∃u,u<n∧i=cl n u u
lemma z2 {s:SS}{n x:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){X:Tk}(hx:x<n)(hX:∀i,s.tr X i↔zY n x i)(φ:ℕ→Prop): s.ex (λ q↦s.tr X q∧φ q)↔∃u,u<n∧φ (cl n u x):=by
 constructor
 ·rintro⟨q,_,h1,h2⟩;obtain⟨u,hu,rfl⟩:=(hX q).1 h1;exact⟨u,hu,h2⟩
 ·rintro⟨u,hu,h⟩;exact⟨_,QI (z4 hu hx) g.hL,(hX _).2 ⟨u,hu,rfl⟩,h⟩
lemma yB {s:SS}{n u v u' v':ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m)(hu:u<n)(hu':u'<n)(hv:v<n)(hv':v'<n):s.sro (cl n u v) (cl n u' v')↔u=u':=by
 have key:∀u v u' v',u<n→ v<n→ u'<n→ v'<n →
   ((¬s.ex (λ q↦cl n u v< q∧(q<cl n u' v'∨q=cl n u' v')∧s.tr .F q))↔¬u< u'):=by
  intro u v u' v' hu hv hu' hv'
  refine QO ⟨?_,λ h↦?_⟩
  ·rintro⟨q,_,h1,h2,h3⟩;obtain⟨w,hw,rfl⟩:=(g.hF q).1 h3;have a1:=(jY hv).1 h1;have a2:¬u'< w:=λ h↦by have:=(jY hv').2 h;omega
   omega
  ·refine⟨cl n u' 0,QI (z4 hu' g.hn) g.hL,(jY hv).2 h,?_,(g.hF _).2 ⟨u',hu',rfl⟩⟩;unfold cl;omega
 unfold SS.sro
 rw[key u v u' v' hu hv hu' hv',key u' v' u v hu' hv' hu hv];omega
lemma zz {s:SS}{n x:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){X Y:Tk}{y:ℕ}(hx:x<n)(hy:y<n)(hX:∀i,s.tr X i↔zY n x i)(hY:∀i,s.tr Y i↔zY n y i):s.meet X Y↔x=y:=by
 unfold SS.meet;rw[z2 g hx hX];constructor
 ·rintro⟨u,hu,h⟩;exact(z3 hu hx hy).1 ((hY _).1 h)
 ·rintro rfl;exact⟨0,g.hn,(hY _).2 ⟨0,g.hn,rfl⟩⟩
lemma yq {s:SS}{n u v:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m)(φ:ℕ→Prop)(hu:u<n)(hv:v<n): s.ex (λ d↦s.tr .D d∧φ d∧s.sro d (cl n u v))↔φ (cl n u u):=by
 constructor
 ·rintro⟨d,_,h1,h2,h3⟩;obtain⟨w,hw,rfl⟩:=(g.hD d).1 h1;rw[yB g hw hu hw hv]at h3;subst h3;exact h2
 ·intro h;exact⟨_,QI (z4 hu hu) g.hL,(g.hD _).2 ⟨u,hu,rfl⟩,h,(yB g hu hu hu hv).2 rfl⟩
lemma zM {s:SS}{n x u v:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){X:Tk}(hx:x<n)(hX:∀i,s.tr X i↔zY n x i)(hu:u<n)(hv:v<n):s.inRow X (cl n u v)↔u=x:=by
 unfold SS.inRow;rw[yq g _ hu hv,hX,z3 hu hu hx]
lemma yJ {s:SS}{n x:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){X Y:Tk}{y:ℕ}(hx:x<n)(hy:y<n)(hX:∀i,s.tr X i↔zY n x i)(hY:∀i,s.tr Y i↔zY n y i):s.look X Y↔m x y=true:=by
 unfold SS.look;rw[z2 g hy hY];constructor
 ·rintro⟨u,hu,h1,h2⟩;rw[zM g hx hX hu hy]at h2;subst h2;rw[g.hm _ _ hu hy]at h1;simpa using h1
 ·intro h;exact⟨x,hx,by rw[g.hm _ _ hx hy,h],(zM g hx hX hx hy).2 rfl⟩
lemma yw {s:SS}{n x:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){X:Tk}(hx:x+1<n)(hX:∀i,s.tr X i↔zY n x i)(i:ℕ):s.shf X i↔zY n (x+1) i:=by
 constructor
 ·rintro⟨j,_,h1,h2⟩;obtain⟨u,hu,rfl⟩:=(hX j).1 h2;exact⟨u,hu,by rw[←h1];rfl⟩
 ·rintro⟨u,hu,rfl⟩;exact⟨cl n u x,QI (z4 hu (by omega)) g.hL,rfl,(hX _).2 ⟨u,hu,rfl⟩⟩
lemma Ya {s:SS}{n k:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){X:Tk}(hk:k≤n)(hX:∀i,s.tr X i↔y1 n k i):s.ex (λ q↦s.tr X q)↔k≠0:=by
 cases k with
 | zero=>simp[SS.ex,hX,y1]
 | succ k=>
  exact WI ⟨cl n 0 k,QI (z4 g.hn (by omega)) g.hL,(hX _).2 ⟨0,g.hn,rfl⟩⟩ (by omega)
lemma jH {s:SS}{n k:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){X:Tk}(hk:k<n)(hX:∀i,s.tr X i↔y1 n k i)(i:ℕ):s.push X i↔y1 n (k+1) i:=by
 unfold SS.push;rw[Ya g hk.le hX,g.hF];cases k with
 | zero=>
  have:¬s.shf X i:=by rintro⟨j,_,_,h⟩;exact(hX j).1 h
  simp[this,y1]
 | succ k=>rw[yw g hk hX];simp[y1]
lemma YO {s:SS}{n k:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){X:Tk}(hk:k+1≤n)(hX:∀i,s.tr X i↔y1 n (k+1) i)(i:ℕ):s.popp X i↔y1 n k i:=by
 unfold SS.popp;rw[zz g hk g.hn hX g.hF];cases k with
 | zero=>simp[y1]
 | succ k=>
  simp only[y1]at hX ⊢;constructor
  ·rintro⟨_,j,_,h1,h2⟩;obtain⟨u,hu,rfl⟩:=(hX j).1 h2;exact⟨u,hu,by unfold cl at *;omega⟩
  ·rintro⟨u,hu,rfl⟩;exact⟨by omega,cl n u (k+1),QI (z4 hu (by omega)) g.hL,rfl,(hX _).2 ⟨u,hu,rfl⟩⟩
lemma zbn {s:SS}{n u v:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){l:List ℕ}(hl:∀x∈l,x<n)(hS:∀i,s.tr .S i↔∃x∈l,zY n x i)(hu:u<n)(hv:v<n):s.inRow .S (cl n u v)↔u∈l:=by
 unfold SS.inRow;rw[yq g _ hu hv,hS];constructor
 ·rintro⟨x,hx,h⟩;rw[(z3 hu hu (hl x hx)).1 h];exact hx
 ·intro h;exact⟨u,h,u,hu,rfl⟩
lemma zaN {s:SS}{n x:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){l:List ℕ}(hl:∀x∈l,x<n){X:Tk}(hx:x<n)(hX:∀i,s.tr X i↔zY n x i)(hS:∀i,s.tr .S i↔∃x∈l,zY n x i):s.meet X .S↔x∈l:=by
 unfold SS.meet;rw[z2 g hx hX];constructor
 ·rintro⟨u,hu,h⟩;obtain⟨y,hy,h⟩:=(hS _).1 h;rw[(z3 hu hx (hl y hy)).1 h];exact hy
 ·intro h;exact⟨0,g.hn,(hS _).2 ⟨x,h,0,g.hn,rfl⟩⟩
lemma YV (s:SS)(X Y:Tk):s.meet X Y↔s.meet Y X:=by
 unfold SS.meet SS.ex;constructor<;>rintro⟨q,h,a,b⟩<;>exact⟨q,h,b,a⟩
lemma zaB {s:SS}{n v p:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m)(hv:v<n)(hp:p<n)(hV:∀i,s.tr .V i↔zY n v i)(hP:∀i,s.tr .P i↔zY n p i): s.badG↔(v=p∧m v p=true)∨(¬(m v p=true↔m p v=true)) ∨¬(v=p∨m v p=true∨∃u,u<n∧m u v=true∧m u p=true):=by
 unfold SS.badG;rw[zz g hv hp hV hP,yJ g hv hp hV hP,yJ g hp hv hP hV,z2 g hv hV]
 have:(∃u,u<n∧s.lt (cl n u v)=some true∧s.ex (λ q'↦s.tr .P q'∧s.lt q'=some true∧s.sro (cl n u v) q'))↔
   ∃u,u<n∧m u v=true∧m u p=true:=by
  refine exists_congr (λ u↦Qz (λ hu↦?_))
  rw[z2 g hp hP,g.hm _ _ hu hv];constructor
  ·rintro⟨h1,u',ha,h2,h3⟩;rw[yB g hu ha hv hp]at h3;subst h3;rw[g.hm _ _ hu hp]at h2;exact⟨by simpa using h1,by simpa using h2⟩
  ·rintro⟨h1,h2⟩;exact⟨by rw[h1],u,hu,by rw[g.hm _ _ hu hp,h2],(yB g hu hu hv hp).2 rfl⟩
 rw[this]
lemma jv {s:SS}{n v p:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){l:List ℕ}(hl:∀x∈l,x<n)(hv:v<n)(hp:p<n)(hV:∀i,s.tr .V i↔zY n v i)(hP:∀i,s.tr .P i↔zY n p i)(hS:∀i,s.tr .S i↔∃x∈l,zY n x i): s.badL↔v∈l∨(p∈l∧∃u,u<n∧m u v=true∧u∈l∧u≠p∧¬(m u p=true↔m v p=true)):=by
 unfold SS.badL;rw[zaN g hl hv hV hS,YV s .S .P,zaN g hl hp hP hS,z2 g hv hV,yJ g hv hp hV hP];refine or_congr_right (Qz (λ _↦exists_congr (λ u↦Qz (λ hu↦?_))))
 rw[z2 g hp hP,g.hm _ _ hu hv,zbn g hl hS hu hv,zM g hp hP hu hv];refine WE (by simp) (Qz (λ _↦Qz (λ _↦?_)))
 constructor
 ·rintro⟨u',ha,h2,h3⟩;rw[yB g hu ha hv hp]at h2;subst h2;rw[g.hm _ _ hu hp]at h3;simpa using h3
 ·intro h;refine⟨u,hu,(yB g hu hu hv hp).2 rfl,?_⟩;rw[g.hm _ _ hu hp];simpa using h
lemma YN {s:SS}{n k t:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m)(hk:k≤n)(ht:t≤n)(hK:∀i,s.tr .K i↔y1 n k i)(hW:∀i,s.tr .W i↔y1 n t i):s.score↔k≤ t:=by
 unfold SS.score;cases k with
 | zero=>
  refine WI ?_ (by omega)
  rintro⟨q,_,h,_⟩;exact(hK q).1 h
 | succ k=>
  rw[z2 g hk hK];cases t with
  | zero=>
   refine Wn (not_not.2 ⟨0,g.hn,?_⟩) (by omega)
   rintro⟨q,_,h,_⟩;exact(hW q).1 h
  | succ t=>
   simp only[Xo,not_and,not_not];constructor
   ·intro h;obtain⟨u,hu,h1,h2⟩:=(z2 g ht hW _).1 (h 0 g.hn);rw[yB g g.hn hu hk ht]at h1;subst h1;unfold cl at h2;omega
   ·intro h u hu;refine(z2 g ht hW _).2 ⟨u,hu,(yB g hu hu hk ht).2 rfl,?_⟩;unfold cl;omega
lemma Y3 {s:SS}{n v:ℕ}{m:ℕ→ℕ→Bool}(g:Gd s n m){l:List ℕ}{y:ℕ}(hl:∀x∈l ++ [y],x<n)(hv:v<n)(hlen:l.length<n)(hV:∀i,s.tr .V i↔zY n v i)(hW:∀i,s.tr .W i↔y1 n (l.length+1) i)(hT:∀i,s.tr .T i↔∃t x,(l ++ [y])[t]?=some x∧i=cl n t x):s.fnd↔v=y:=by
 unfold SS.fnd;rw[z2 g hv hV];constructor
 ·rintro⟨u,hu,h1,h2⟩;rw[zM g hlen hW hu hv]at h2;subst h2;obtain⟨t,x,h3,h4⟩:=(hT _).1 h1;obtain⟨rfl,rfl⟩:=jZ hv (hl x (Wu h3)) h4;simpa using h3.symm
 ·rintro rfl;exact⟨l.length,hlen,(hT _).2 ⟨l.length,v,by simp,rfl⟩,(zM g hlen hW hlen hv).2 rfl⟩
def enc (L:ℕ)(lt:ℕ→Option Bool)(n k:ℕ)(q:Pc)(v p:ℕ)(l:List ℕ):SS:=
 ⟨L,lt,q,λ t i↦match t with
  | .A=>False
  | .C=>False
  | .B=>False
  | .F=>zY n 0 i
  | .Z=>zY n (n-1) i
  | .D=>∃u,u<n∧i=cl n u u
  | .V=>zY n v i
  | .P=>zY n p i
  | .W=>y1 n l.length i
  | .K=>y1 n k i
  | .T=>∃t x,l[t]?=some x∧i=cl n t x
  | .S=>∃x∈l,zY n x i⟩
structure Vd (L:ℕ)(lt:ℕ→Option Bool)(n:ℕ)(m:ℕ→ℕ→Bool)(k:ℕ):Prop where
 hn:0<n
 hL:n+1+n*n≤ L
 hm:∀u v,u<n→ v<n→ lt (cl n u v)=some (m u v)
 hk:k≤n
structure Lv (n:ℕ)(l:List ℕ):Prop where
 hl:∀x∈l,x<n
 hd:l.Nodup
lemma Lv.len {n:ℕ}{l:List ℕ}(h:Lv n l):l.length≤n:=by
 have:=(h.hd.subperm (l₂:=List.range n) (λ x hx↦Q6.2 (h.hl x hx))).length_le
 simpa using this
lemma Lv.snoc {n:ℕ}{l:List ℕ}{v:ℕ}(h:Lv n l)(hv:v<n)(hvl:v∉l):Lv n (l ++ [v]):=by
 refine⟨λ x hx↦?_,?_⟩
 ·rcases QP.1 hx with hx|hx
  ·exact h.hl x hx
  ·rw[Wm.1 hx];exact hv
 ·rw[Xg];refine⟨h.hd,List.nodup_singleton _,λ a ha b hb↦?_⟩
  rw[Wm.1 hb];rintro rfl;exact hvl ha
lemma Vd.gd {L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k)(q:Pc)(v p:ℕ)(l:List ℕ): Gd (enc L lt n k q v p l) n m:=
 ⟨h.hn,h.hL,h.hm,λ _↦Qa,λ _↦Qa,λ _↦Qa⟩
lemma zbN {L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){q:Pc}{v p:ℕ}{l:List ℕ}(hl:Lv n l)(hv:v<n)(hp:p<n)(t:Tk)(i:ℕ)(ht:(enc L lt n k q v p l).tr t i):i<L:=by
 refine QI ?_ h.hL
 have hO:∀j,j≤n→ y1 n j i→ i<n+1+n*n:=by
  intro j hj h';cases j with
  | zero=>exact h'.elim
  | succ j=>exact zx hj h'
 cases t with
 | A=>exact ht.elim
 | C=>exact ht.elim
 | B=>exact ht.elim
 | F=>exact zx h.hn ht
 | Z=>exact zx (WT h.hn Xm) ht
 | D=>obtain⟨u,hu,rfl⟩:=ht;exact z4 hu hu
 | V=>exact zx hv ht
 | P=>exact zx hp ht
 | W=>exact hO _ hl.len ht
 | K=>exact hO _ h.hk ht
 | T=>
  obtain⟨t,x,h1,rfl⟩:=ht;exact z4 (QI (QV.1 h1).1 hl.len) (hl.hl x (Wu h1))
 | S=>obtain⟨x,hx,h1⟩:=ht;exact zx (hl.hl x hx) h1
lemma zW {bs:Bool}{s:SS}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){q:Pc}{v p:ℕ}{l:List ℕ}(hl:Lv n l)(hv:v<n)(hp:p<n)(hsL:s.L=L)(hslt:s.lt=lt)(h1:npc bs s s.pc=q)(h2:∀t i,ntr s s.pc t i↔(enc L lt n k q v p l).tr t i):stp bs s=enc L lt n k q v p l:=by
 unfold stp;rw[hsL,hslt,h1]
 have:(λ t i↦i<L∧ntr s s.pc t i)=(enc L lt n k q v p l).tr:=by
  funext t i;refine propext ⟨λ hh↦(h2 t i).1 hh.2,λ hh↦⟨zbN h hl hv hp t i hh,(h2 t i).2 hh⟩⟩
 rw[this];rfl
def bdl (n:ℕ)(m:ℕ→ℕ→Bool)(l:List ℕ)(v p:ℕ):Prop:=
 v∈l∨(p∈l∧∃u,u<n∧m u v=true∧u∈l∧u≠p∧¬(m u p=true↔m v p=true))
lemma zaH {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){v p:ℕ}{l:List ℕ}(hl:Lv n l)(hv:v<n)(hp:p<n)(tn fd:Bool)(hb:bdl n m l v p): stp bs (enc L lt n k (.ts tn fd) v p l)=enc L lt n k (.nx tn fd) v p l:=by
 have g:=h.gd (.ts tn fd) v p l;have ha:=(jv g hl.hl hv hp (λ _↦Qa) (λ _↦Qa) (λ _↦Qa)).2 hb
 refine zW h hl hv hp rfl rfl (Qp ha) (λ t i↦?_)
 show ntr _ (.ts tn fd) t i↔_;cases t<;>simp only[ntr,ha,Q9,Qv,Qt,Qd,QD,Qy]<;>exact Qa
lemma zci {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){v p:ℕ}{l:List ℕ}(hl:Lv n l)(hv:v<n)(hp:p+1<n)(tn fd:Bool)(hb:¬bdl n m l v p): stp bs (enc L lt n k (.ts tn fd) v p l)=enc L lt n k (.ts tn fd) v (p+1) l:=by
 have g:=h.gd (.ts tn fd) v p l;have ha:p<n:=by omega
 have hc:=(QO (jv g hl.hl hv ha (λ _↦Qa) (λ _↦Qa) (λ _↦Qa))).2 hb
 have hz:¬(enc L lt n k (.ts tn fd) v p l).meet .P .Z:=by
  rw[zz g ha (WT h.hn Xm) (λ _↦Qa) (λ _↦Qa)];omega
 have hs:=yw g (X := .P) hp (λ _↦Qa)
 refine zW h hl hv hp rfl rfl ((Qn hc).trans (Qn hz)) (λ t i↦?_)
 show ntr _ (.ts tn fd) t i↔_;cases t<;>simp only[ntr,hc,hz,hs,Q9,Qv,Qt,Qw,Qd,QD,Qy]<;>exact Qa
lemma zbY {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){v:ℕ}{l:List ℕ}(hl:Lv n l)(hv:v<n)(tn fd:Bool)(hb:¬bdl n m l v (n-1)): stp bs (enc L lt n k (.ts tn fd) v (n-1) l)=enc L lt n k (.ts (!tn) false) 0 0 (l ++ [v]):=by
 have g:=h.gd (.ts tn fd) v (n-1) l;have hc:n - 1<n:=WT h.hn Xm;have he:=(QO (jv g hl.hl hv hc (λ _↦Qa) (λ _↦Qa) (λ _↦Qa))).2 hb
 have hz:(enc L lt n k (.ts tn fd) v (n-1) l).meet .P .Z:=
  (zz g hc hc (λ _↦Qa) (λ _↦Qa)).2 rfl
 have hg:v∉l:=λ h'↦hb (Qq h')
 have hf:=hl.snoc hv hg;have ha:l.length<n:=by simpa using hf.len
 have hs:=jH g (X := .W) ha (λ _↦Qa)
 refine zW h hf h.hn h.hn rfl rfl ((Qn he).trans (Qp hz)) (λ t i↦?_)
 show ntr _ (.ts tn fd) t i↔_;cases t<;>simp only[ntr,he,hz,hs,Q9,Qv,Qt,Qw,Xp,Qd,QD,Qy]
 case T=>
  constructor
  ·rintro(⟨t,x,h1,h2⟩|⟨⟨u,hu,rfl⟩,h2⟩)
   ·exact⟨t,x,by rw[Qs (QV.1 h1).1];exact h1,h2⟩
   ·obtain⟨d,hd,h3,h4,h5⟩:=h2;have h6:=(yq g (λ d↦y1 n (l.length+1) d) hu hv).1 ⟨d,hd,h3,h5,h4⟩
    rw[(z3 hu hu ha).1 h6];exact⟨l.length,v,by simp,rfl⟩
  ·rintro⟨t,x,h1,rfl⟩;rcases lt_or_ge t l.length with ht|ht
   ·rw[Qs ht]at h1;exact Qq ⟨t,x,h1,rfl⟩
   ·have h2:=(QV.1 h1).1;simp only[QC,Wt]at h2;obtain rfl:t=l.length:=by omega
    obtain rfl:v=x:=by simpa using h1
    obtain⟨d,hd,h3,h5,h4⟩:=(yq g (λ d↦y1 n (l.length+1) d) ha hv).2 ⟨l.length,ha,rfl⟩
    exact Qj ⟨⟨_,ha,rfl⟩,d,hd,h3,h4,h5⟩
 case S=>
  constructor
  ·rintro(⟨x,h1,h2⟩|h2)
   ·exact⟨x,W6 _ h1,h2⟩
   ·exact⟨v,by simp,h2⟩
  ·rintro⟨x,h1,h2⟩;rcases QP.1 h1 with h1|h1
   ·exact Qq ⟨x,h1,h2⟩
   ·rw[Wm.1 h1]at h2;exact Qj h2
 case W=>
  show _↔y1 n (l ++ [v]).length i;rw[QC];exact Qa
 all_goals exact Qa
lemma zcn {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){v p:ℕ}{l:List ℕ}(hl:Lv n l)(hv:v+1<n)(tn fd:Bool): stp bs (enc L lt n k (.nx tn fd) v p l)=enc L lt n k (.ts tn fd) (v+1) 0 l:=by
 have g:=h.gd (.nx tn fd) v p l
 have hz:¬(enc L lt n k (.nx tn fd) v p l).meet .V .Z:=by
  rw[zz g (by omega:v<n) (WT h.hn Xm) (λ _↦Qa) (λ _↦Qa)];omega
 have hs:=yw g (X := .V) hv (λ _↦Qa)
 refine zW h hl hv h.hn rfl rfl (Qn hz) (λ t i↦?_)
 show ntr _ (.nx tn fd) t i↔_;cases t<;>simp only[ntr,hz,hs,Q9,Qv,Qt,Qw,Qd,QD,Qy]<;>exact Qa
lemma zco {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){p:ℕ}{l:List ℕ}(hl:Lv n l)(tn fd:Bool): stp bs (enc L lt n k (.nx tn fd) (n-1) p l)=enc L lt n k (.rt tn (if fd=true then !tn else decide (k≤ l.length))) 0 0 l:=by
 have g:=h.gd (.nx tn fd) (n-1) p l;have ha:n - 1<n:=WT h.hn Xm
 have hz:(enc L lt n k (.nx tn fd) (n-1) p l).meet .V .Z:=
  (zz g ha ha (λ _↦Qa) (λ _↦Qa)).2 rfl
 have hb:=YN g h.hk hl.len (λ _↦Qa) (λ _↦Qa)
 refine zW h hl h.hn h.hn rfl rfl ((Qp hz).trans ?_) (λ t i↦?_)
 ·cases fd
  ·by_cases h':k≤ l.length
   ·simp[hb.2 h',h']
   ·simp[(QO hb).2 h',h']
  ·simp
 show ntr _ (.nx tn fd) t i↔_
 cases t<;>simp only[ntr,hz,Q9,Qv,Qt,Qw,Qd,QD,Qy]<;>exact Qa
lemma zcm {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k)(tn r:Bool): (stp bs (enc L lt n k (.rt tn r) 0 0 [])).pc = .hl r:=by
 have g:=h.gd (.rt tn r) 0 0 [];exact Qn (by rw[Ya g (X := .W) (k:=0) (QE _) (λ _↦Qa)];simp)
lemma zcl {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){l:List ℕ}(hl:Lv n l)(hne:l.length≠0)(tn r:Bool): stp bs (enc L lt n k (.rt tn r) 0 0 l)=enc L lt n k (.sr tn r) 0 0 l:=by
 have g:=h.gd (.rt tn r) 0 0 l;refine zW h hl h.hn h.hn rfl rfl (Qp ((Ya g (X := .W) hl.len (λ _↦Qa)).2 hne)) (λ t i↦?_)
 show ntr _ (.rt tn r) t i↔_;cases t<;>simp only[ntr]<;>exact Qa
lemma zck {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){l:List ℕ}{y v p:ℕ}(hl:Lv n (l ++ [y]))(hv:v+1<n)(hp:p<n)(hy:v≠y)(tn r:Bool): stp bs (enc L lt n k (.sr tn r) v p (l ++ [y]))=enc L lt n k (.sr tn r) (v+1) p (l ++ [y]):=by
 have g:=h.gd (.sr tn r) v p (l ++ [y]);have ha:l.length<n:=by simpa using hl.len
 have hf:=(QO (Y3 g hl.hl (by omega:v<n) ha (λ _↦Qa) (λ i↦by
  show y1 n (l ++ [y]).length i↔_;rw[QC];exact Qa) (λ _↦Qa))).2 hy
 have hs:=yw g (X := .V) hv (λ _↦Qa)
 refine zW h hl hv hp rfl rfl (Qn hf) (λ t i↦?_)
 show ntr _ (.sr tn r) t i↔_;cases t<;>simp only[ntr,hf,hs,Q9,Qv,Qt,Qw,Xp,Qd,QD,Qy]<;>exact Qa
lemma zcj {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){l:List ℕ}{y p:ℕ}(hl:Lv n (l ++ [y]))(hp:p<n)(tn r:Bool): stp bs (enc L lt n k (.sr tn r) y p (l ++ [y])) = enc L lt n k (if r=!tn then .rt (!tn) r else .nx (!tn) true) (if r=!tn then 0 else y) p l:=by
 have g:=h.gd (.sr tn r) y p (l ++ [y]);have ha:l.length<n:=by simpa using hl.len
 have hy:y<n:=hl.hl y (by simp)
 have hW:∀i,(enc L lt n k (.sr tn r) y p (l ++ [y])).tr .W i↔y1 n (l.length+1) i:=λ i↦by
  show y1 n (l ++ [y]).length i↔_;rw[QC];exact Qa
 have hf:=(Y3 g hl.hl hy ha (λ _↦Qa) hW (λ _↦Qa)).2 rfl
 have hs:=YO g (X := .W) ha hW;have hb:Lv n l:=⟨λ x hx↦hl.hl x (W6 _ hx),(Xg.1 hl.hd).1⟩
 have hc:y∉l:=λ h'↦(Xg.1 hl.hd).2.2 y h' y (by simp) rfl
 refine zW h hb (by split_ifs;exacts [h.hn,hy]) hp rfl rfl (Qp hf) (λ t i↦?_)
 show ntr _ (.sr tn r) t i↔_;cases t<;>simp only[ntr,hf,hs,Q9,Qv,Qt,Qw,Xp,Qd,QD,Qy]
 case V=>
  by_cases h':r=!tn
  ·simp only[h',WC,Q9,Qv,Qt,Qd];exact Qa
  ·simp only[h',Q4,Qy,Qv,Qt,QD];exact Qa
 case T=>
  constructor
  ·rintro⟨⟨t,x,h1,rfl⟩,h2⟩;have ht:=(QV.1 h1).1;have hx:=hl.hl x (Wu h1);rw[zM g ha hW (QI ht hl.len) hx]at h2;simp only[QC,Wt]at ht;rw[Qs (by omega)]at h1
   exact⟨t,x,h1,rfl⟩
  ·rintro⟨t,x,h1,rfl⟩;have ht:=(QV.1 h1).1;refine⟨⟨t,x,by rw[Qs ht];exact h1,rfl⟩,?_⟩
   rw[zM g ha hW (by omega) (hb.hl x (Wu h1))]
   omega
 case S=>
  constructor
  ·rintro⟨⟨x,h1,h2⟩,h3⟩;rcases QP.1 h1 with h1|h1
   ·exact⟨x,h1,h2⟩
   ·rw[Wm.1 h1]at h2;exact absurd h2 h3
  ·rintro⟨x,h1,h2⟩;refine⟨⟨x,W6 _ h1,h2⟩,?_⟩;obtain⟨u,hu,rfl⟩:=h2;intro h3;have:=(z3 hu (hb.hl x h1) hy).1 h3;subst this;exact hc h1
 all_goals exact Qa
def Rc (bs:Bool)(s s':SS):Prop:=∃N,(stp bs)^[N] s=s'
lemma Rc.refl (bs:Bool)(s:SS):Rc bs s s:=⟨0,rfl⟩
lemma Rc.trans {bs:Bool}{a b c:SS}(h:Rc bs a b)(h':Rc bs b c):Rc bs a c:=by
 obtain⟨N,rfl⟩:=h;obtain⟨N',rfl⟩:=h';exact⟨N'+ N,Qi _ _ _ _⟩
lemma Rc.one {bs:Bool}{a b:SS}(h:stp bs a=b):Rc bs a b:=⟨1,h⟩
lemma Rc.head {bs:Bool}{a b c:SS}(h:stp bs a=b)(h':Rc bs b c):Rc bs a c:=(Rc.one h).trans h'
def lgl (n:ℕ)(m:ℕ→ℕ→Bool)(l:List ℕ)(v:ℕ):Prop:=v<n∧∀p,p<n→¬bdl n m l v p
lemma zaW {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){v:ℕ}{l:List ℕ}(hl:Lv n l)(hv:v<n)(tn fd:Bool):∀d p,p+ d+1=n→(∀p',p'< p→¬bdl n m l v p') →(lgl n m l v∧Rc bs (enc L lt n k (.ts tn fd) v p l) (enc L lt n k (.ts (!tn) false) 0 0 (l ++ [v]))) ∨(¬lgl n m l v∧∃p',p'<n∧Rc bs (enc L lt n k (.ts tn fd) v p l) (enc L lt n k (.nx tn fd) v p' l)):=by
 intro d
 induction d with
 | zero=>
  intro p hp hq;by_cases hb:bdl n m l v p
  ·exact Qj ⟨λ h'↦h'.2 p (by omega) hb,p,by omega,Rc.one (zaH h hl hv (by omega) tn fd hb)⟩
  ·obtain rfl:p=n - 1:=by omega
   refine Qq ⟨⟨hv,λ p' ha↦?_⟩,Rc.one (zbY h hl hv tn fd hb)⟩
   rcases QY p' (n-1) with h1|h1
   ·exact hq p' h1
   ·rw[show p'=n - 1 by omega];exact hb
 | succ d ih=>
  intro p hp hq;by_cases hb:bdl n m l v p
  ·exact Qj ⟨λ h'↦h'.2 p (by omega) hb,p,by omega,Rc.one (zaH h hl hv (by omega) tn fd hb)⟩
  ·have hs:=zci (bs:=bs) h hl hv (by omega:p+1<n) tn fd hb
   rcases ih (p+1) (by omega) (λ p' ha↦by
    rcases QY p' p with h1|h1
    ·exact hq p' h1
    ·rw[show p'=p by omega];exact hb) with ⟨h1,h2⟩|⟨h1,p',h2,h3⟩
   ·exact Qq ⟨h1,Rc.head hs h2⟩
   ·exact Qj ⟨h1,p',h2,Rc.head hs h3⟩
lemma zaY {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){y:ℕ}{l:List ℕ}(hl:Lv n (l ++ [y]))(tn r:Bool):∀d v,v+ d=y → Rc bs (enc L lt n k (.sr tn r) v 0 (l ++ [y])) (enc L lt n k (if r=!tn then .rt (!tn) r else .nx (!tn) true) (if r=!tn then 0 else y) 0 l):=by
 have hy:y<n:=hl.hl y (by simp)
 intro d;induction d with
 | zero=>
  intro v hv;obtain rfl:v=y:=by omega
  exact Rc.one (zcj h hl h.hn tn r)
 | succ d ih=>
  intro v hv;exact Rc.head (zck h hl (by omega) h.hn (by omega) tn r) (ih (v+1) (by omega))
def QQ (n k:ℕ)(m:ℕ→ℕ→Bool)(l:List ℕ)(Φ:ℕ→Prop)(tn:Bool)(v:ℕ)(fd:Bool):Prop:=
 (tn=true∧∃v',v≤ v'∧lgl n m l v'∧Φ v') ∨
 (tn=false∧(∀v',v≤ v'→ lgl n m l v'→Φ v')∧(fd=true∨∃v',v≤ v'∧lgl n m l v')) ∨
 (fd=false∧(¬∃v',v≤ v'∧lgl n m l v')∧k≤ l.length)
lemma zbA {n k:ℕ}{m:ℕ→ℕ→Bool}{l:List ℕ}{Φ:ℕ→Prop}{tn:Bool}{v:ℕ}{fd:Bool}(hv:¬lgl n m l v): QQ n k m l Φ tn v fd↔QQ n k m l Φ tn (v+1) fd:=by
 have:∀v',(v≤ v'∧lgl n m l v')↔(v+1≤ v'∧lgl n m l v'):=by
  intro v';refine⟨λ h↦⟨?_,h.2⟩,λ h↦⟨by omega,h.2⟩⟩
  rcases WH h.1 with h1|h1
  ·subst h1;exact absurd h.2 hv
  ·exact h1
 unfold QQ
 simp only[←WM,←and_imp,this]
lemma Yk {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){l:List ℕ}(hl:Lv n l)(tn:Bool)(Φ:ℕ→Prop)(hc:∀v,lgl n m l v→∃r,Rc bs (enc L lt n k (.ts (!tn) false) 0 0 (l ++ [v])) (enc L lt n k (.rt (!tn) r) 0 0 (l ++ [v]))∧(r=true↔Φ v))(v:ℕ)(fd:Bool)(hv:v<n)(hN:∀p fd,∃r,Rc bs (enc L lt n k (.nx tn fd) v p l) (enc L lt n k (.rt tn r) 0 0 l)∧(r=true↔QQ n k m l Φ tn (v+1) fd)): ∃r,Rc bs (enc L lt n k (.ts tn fd) v 0 l) (enc L lt n k (.rt tn r) 0 0 l)∧(r=true↔QQ n k m l Φ tn v fd):=by
 have hn:=h.hn;rcases zaW (bs:=bs) h hl hv tn fd (n-1) 0 (by omega) (λ p' hd↦absurd hd (Nat.not_lt_zero _)) with ⟨h1,h2⟩|⟨h1,p',h2,h3⟩
 ·obtain⟨r',h3,h4⟩:=hc v h1;have he:v∉l:=λ h'↦h1.2 0 hn (Qq h')
  have ha:=hl.snoc hv he;have h5:=(h2.trans h3).trans (Rc.head (zcl h ha (by simp) (!tn) r') (zaY h ha (!tn) r' v 0 (by omega)))
  rw[WV]at h5;by_cases hr:r'=tn
  ·rw[Qp hr,Qp hr]at h5;refine⟨r',h5,?_⟩;subst hr;unfold QQ;cases r'
   ·have hΦ:¬Φ v:=λ h'↦by simpa using h4.2 h'
    have a1:¬∀v',v≤ v'→ lgl n m l v'→Φ v':=λ h'↦hΦ (h' v Q7 h1)
    have a2:∃v',v≤ v'∧lgl n m l v':=⟨v,Q7,h1⟩;simp only[a1,a2];simp
   ·have a2:∃v',v≤ v'∧lgl n m l v'∧Φ v':=⟨v,Q7,h1,h4.1 rfl⟩;simp only[a2];simp
  ·rw[Qn hr,Qn hr]at h5;obtain⟨r,h6,h7⟩:=hN 0 true;refine⟨r,h5.trans h6,h7.trans ?_⟩;unfold QQ;have a2:∃v',v≤ v'∧lgl n m l v':=⟨v,Q7,h1⟩;cases tn
   ·have hΦ:Φ v:=h4.1 (by simpa using hr)
    have a3:(∀v',v+1≤ v'→ lgl n m l v'→Φ v')↔(∀v',v≤ v'→ lgl n m l v'→Φ v'):=by
     refine⟨λ h' v' h8 h9↦?_,λ h' v' h8 h9↦h' v' (by omega) h9⟩
     rcases WH h8 with rfl|h8
     ·exact hΦ
     ·exact h' v' h8 h9
    simp only[a2,a3];simp
   ·have hΦ:¬Φ v:=λ h'↦hr (h4.2 h')
    have a3:(∃v',v+1≤ v'∧lgl n m l v'∧Φ v')↔(∃v',v≤ v'∧lgl n m l v'∧Φ v'):=by
     refine⟨λ ⟨v',h8,h9⟩↦⟨v',by omega,h9⟩,λ ⟨v',h8,h9,hb⟩↦?_⟩
     rcases WH h8 with rfl|h8
     ·exact absurd hb hΦ
     ·exact⟨v',h8,h9,hb⟩
    simp only[a2,a3];simp
 ·obtain⟨r,h4,h5⟩:=hN p' fd;exact⟨r,h3.trans h4,h5.trans (zbA h1).symm⟩
lemma zce {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){l:List ℕ}(hl:Lv n l)(tn:Bool)(Φ:ℕ→Prop)(hc:∀v,lgl n m l v→∃r,Rc bs (enc L lt n k (.ts (!tn) false) 0 0 (l ++ [v])) (enc L lt n k (.rt (!tn) r) 0 0 (l ++ [v]))∧(r=true↔Φ v)):∀d v fd,v+ d+1=n →∃r,Rc bs (enc L lt n k (.ts tn fd) v 0 l) (enc L lt n k (.rt tn r) 0 0 l)∧(r=true↔QQ n k m l Φ tn v fd):=by
 intro d
 induction d with
 | zero=>
  intro v fd hv
  have hN:∀p fd,∃r,Rc bs (enc L lt n k (.nx tn fd) v p l) (enc L lt n k (.rt tn r) 0 0 l)∧
    (r=true↔QQ n k m l Φ tn (v+1) fd):=by
   intro p fd
   obtain rfl:v=n - 1:=by omega
   refine⟨_,Rc.one (zco h hl tn fd),?_⟩;have h0:∀v',n - 1+1≤ v'→¬lgl n m l v':=λ v' h1 h2↦by have:=h2.1;omega
   have h1:¬∃v',n - 1+1≤ v'∧lgl n m l v':=λ ⟨v',h1,h2⟩↦h0 v' h1 h2
   have h2:¬∃v',n - 1+1≤ v'∧lgl n m l v'∧Φ v':=λ ⟨v',h1,h2,_⟩↦h0 v' h1 h2
   have h3:(∀v',n - 1+1≤ v'→ lgl n m l v'→Φ v')↔True:=iff_true_intro (λ v' h1 h2↦absurd h2 (h0 v' h1))
   unfold QQ;simp only[h1,h2,h3];cases tn<;>cases fd<;>simp
  exact Yk h hl tn Φ hc v fd (by omega) hN
 | succ d ih=>
  intro v fd hv
  have hN:∀p fd,∃r,Rc bs (enc L lt n k (.nx tn fd) v p l) (enc L lt n k (.rt tn r) 0 0 l)∧
    (r=true↔QQ n k m l Φ tn (v+1) fd):=by
   intro p fd
   obtain⟨r,h1,h2⟩:=ih (v+1) fd (by omega)
   exact⟨r,Rc.head (zcn h hl (by omega) tn fd) h1,h2⟩
  exact Yk h hl tn Φ hc v fd (by omega) hN
def Fv (n k:ℕ)(m:ℕ→ℕ→Bool):ℕ→Bool→ List ℕ→Prop
 | 0,_,l=>k≤ l.length
 | f+1,tn,l=>((¬∃v,lgl n m l v)∧k≤ l.length)∨((∃v,lgl n m l v)∧if tn then
   ∃v,lgl n m l v∧Fv n k m f false (l ++ [v]) else ∀v,lgl n m l v→Fv n k m f true (l ++ [v]))
lemma zbD (n k:ℕ)(m:ℕ→ℕ→Bool)(f:ℕ)(tn:Bool)(l:List ℕ): Fv n k m (f+1) tn l↔((¬∃v,lgl n m l v)∧k≤ l.length)∨((∃v,lgl n m l v)∧if tn then ∃v,lgl n m l v∧Fv n k m f false (l ++ [v]) else ∀v,lgl n m l v→Fv n k m f true (l ++ [v])):=Qa
-- `dfs`: the search ends with the answer `Fv`; `zbU` equates `Fv` with `Force`.

lemma dfs {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k): ∀f l tn,Lv n l→ n≤ l.length+ f →∃r,Rc bs (enc L lt n k (.ts tn false) 0 0 l) (enc L lt n k (.rt tn r) 0 0 l)∧(r=true↔Fv n k m f tn l):=by
 have hn:=h.hn;intro f;induction f with
 | zero=>
  intro l tn hl hf
  have ha:∀v,¬lgl n m l v:=by
   intro v hv;have h1:v∉l:=λ h'↦hv.2 0 hn (Qq h')
   have:=(hl.snoc hv.1 h1).len;simp only[QC,Wt]at this;omega
  obtain⟨r,h1,h2⟩:=zce (bs:=bs) h hl tn (λ _↦True) (λ v hv↦absurd hv (ha v)) (n-1) 0 false (by omega)
  refine⟨r,h1,h2.trans ?_⟩;unfold QQ Fv;cases tn<;>simp[ha]
 | succ f ih=>
  intro l tn hl hf
  obtain⟨r,h1,h2⟩:=zce (bs:=bs) h hl tn (λ v↦Fv n k m f (!tn) (l ++ [v])) (λ v hv↦by
   have h1:v∉l:=λ h'↦hv.2 0 hn (Qq h')
   exact ih (l ++ [v]) (!tn) (hl.snoc hv.1 h1) (by simp only[QC,Wt];omega)) (n-1) 0 false (by omega)
  refine⟨r,h1,h2.trans ?_⟩
  rw[zbD];unfold QQ;cases tn
  ·by_cases he:∃v,lgl n m l v<;>simp[he]
  ·by_cases he:∃v,lgl n m l v
   ·simp[he]
   ·have:¬∃v,lgl n m l v∧Fv n k m f false (l ++ [v]):=λ ⟨v,h1,_⟩↦he ⟨v,h1⟩
    have h3:∀v,¬lgl n m l v:=λ v h↦he ⟨v,h⟩
    simp[h3]
def y5 {n:ℕ}(l:List ℕ):Finset (Fin n):=Finset.univ.filter (λ x↦x.val∈l)
lemma jL {n:ℕ}{l:List ℕ}(hl:Lv n l):(y5 l:Finset (Fin n)).card=l.length:=by
 rw[←Xn hl.hd];refine Finset.card_bij (λ x _↦x.val) (λ x hx↦?_) (λ a _ b _ h↦QH h) (λ b hb↦?_)
 ·simpa [y5]using hx
 ·have:=List.mem_toFinset.1 hb;exact⟨⟨b,hl.hl b this⟩,by simpa [y5]using this,rfl⟩
lemma jK {n:ℕ}(l:List ℕ)(v:Fin n):y5 (l ++ [v.val])=insert v (y5 l):=by
 ext x;simp[y5,W8,or_comm]
lemma zbj {n:ℕ}(G:SimpleGraph (Fin n))(hG:DiameterTwo G)(m:ℕ→ℕ→Bool)(hm:∀u v:Fin n,m u v=true↔G.Adj u v)(l:List ℕ)(hS:GeneralPosition G.Adj (y5 l))(v:Fin n): lgl n m l v↔Legal G (y5 l) v:=by
 have hn:0<n:=WF (QE _) v.2;rw[YY G hG _ hS];unfold lgl bdl;constructor
 ·rintro⟨_,h⟩;refine⟨λ h'↦h 0 hn (Qq (by simpa [y5]using h')),λ u hu w hw hb ha↦?_⟩
  by_contra hc;refine h w w.2 (Qj ⟨by simpa [y5]using hw,u,u.2,(hm u v).2 ha.symm,by simpa [y5]using hu,λ h'↦hb (QH h'),?_⟩)
  rw[hm,hm];exact λ h'↦hc h'.symm
 ·rintro⟨h1,h2⟩;refine⟨v.2,λ p hp↦?_⟩
  rintro(h'|⟨h3,u,hu,h4,h5,h6,h7⟩)
  ·exact h1 (by simpa [y5]using h')
  ·have a1:=hm ⟨u,hu⟩ v;have a2:=hm ⟨u,hu⟩ ⟨p,hp⟩;have a3:=hm v ⟨p,hp⟩;simp only at a1 a2 a3;rw[a2,a3]at h7
   exact h7 (h2 ⟨u,hu⟩ (by simpa [y5]using h5) ⟨p,hp⟩ (by simpa [y5]using h3) (λ h'↦h6 (congrArg Fin.val h'))
    (a1.1 h4).symm).symm
lemma zbU {n:ℕ}(G:SimpleGraph (Fin n))(hG:DiameterTwo G)(m:ℕ→ℕ→Bool)(hm:∀u v:Fin n,m u v=true↔G.Adj u v)(k:ℕ):∀f tn l,Lv n l→ GeneralPosition G.Adj (y5 l) →(Fv n k m f tn l↔Force G k f tn (y5 l)):=by
 intro f
 induction f with
 | zero=>intro tn l hl _;unfold Fv Force;rw[jL hl]
 | succ f ih=>
  intro tn l hl hS;have hL:=zbj G hG m hm l hS
  have hE:(∃v,lgl n m l v)↔∃v,Legal G (y5 l) v:=
   ⟨λ ⟨v,hv⟩↦⟨⟨v,hv.1⟩,(hL ⟨v,hv.1⟩).1 hv⟩,λ ⟨v,hv⟩↦⟨v,(hL v).2 hv⟩⟩
  have hc:∀(v:Fin n) tn,Legal G (y5 l) v→(Fv n k m f tn (l ++ [v.val])↔Force G k f tn (insert v (y5 l))):=by
   intro v tn hv;rw[←jK];refine ih tn _ (hl.snoc v.2 (λ h'↦hv.1 (by simpa [y5]using h'))) ?_
   rw[jK];exact hv.2
  unfold Fv Force
  rw[hE,jL hl];refine or_congr_right (Qz (λ _↦?_))
  cases tn
  ·simp only[QM,Q4]
   exact⟨λ h v hv↦(hc v _ hv).1 (h v ((hL v).2 hv)),
    λ h v hv↦(hc ⟨v,hv.1⟩ _ ((hL ⟨v,hv.1⟩).1 hv)).2 (h ⟨v,hv.1⟩ ((hL ⟨v,hv.1⟩).1 hv))⟩
  ·simp only[WC]
   exact⟨λ ⟨v,hv,h⟩↦⟨⟨v,hv.1⟩,(hL ⟨v,hv.1⟩).1 hv,(hc ⟨v,hv.1⟩ _ ((hL ⟨v,hv.1⟩).1 hv)).1 h⟩,
    λ ⟨v,hv,h⟩↦⟨v,(hL v).2 hv,(hc v _ hv).2 h⟩⟩
lemma zat {n:ℕ}(G:SimpleGraph (Fin n))(k:ℕ):∀f tn S,Force G k f tn S→ k≤n:=by
 have hc:∀S:Finset (Fin n),S.card≤n:=λ S↦by simpa using S.card_le_univ
 intro f;induction f with
 | zero=>intro tn S h;exact le_trans h (hc S)
 | succ f ih=>
  intro tn S h;rcases h with ⟨_,h⟩|⟨⟨v,hv⟩,h⟩
  ·exact h.trans (hc S)
  ·cases tn
   ·exact ih _ _ (h v hv)
   ·obtain⟨v,_,h⟩:=h;exact ih _ _ h
-- `bdg` marks a bad pair (loop, asymmetry or distance above two); `j1`: `GOk` holds exactly for simple graphs of diameter two.

def bdg (n:ℕ)(m:ℕ→ℕ→Bool)(v p:ℕ):Prop:=
 (v=p∧m v p=true)∨(¬(m v p=true↔m p v=true)) ∨
   ¬(v=p∨m v p=true∨∃u,u<n∧m u v=true∧m u p=true)
def ne2 (m:ℕ→ℕ→Bool)(v p:ℕ):Prop:=v≠p∧¬m v p=true
open Classical in lemma YQ {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k){v p:ℕ}(hv:v<n)(hp:p<n)(fl:Bool): (bdg n m v p→(stp bs (enc L lt n k (.pc fl) v p [])).pc = .hl false)∧(¬bdg n m v p→ p+1<n→ stp bs (enc L lt n k (.pc fl) v p [])=enc L lt n k (.pc (decide (fl=true∨ne2 m v p))) v (p+1) [])∧(¬bdg n m v p→ p=n - 1→ v+1<n → stp bs (enc L lt n k (.pc fl) v p [])=enc L lt n k (.pc (decide (fl=true∨ne2 m v p))) (v+1) 0 [])∧(¬bdg n m v p→ p=n - 1→ v=n - 1→(fl=true∨ne2 m v p) → stp bs (enc L lt n k (.pc fl) v p [])=enc L lt n k (.ts bs false) 0 0 [])∧(¬bdg n m v p→ p=n - 1→ v=n - 1→¬(fl=true∨ne2 m v p) →(stp bs (enc L lt n k (.pc fl) v p [])).pc = .hl false):=by
 have g:=h.gd (.pc fl) v p [];have hl:Lv n []:=⟨by simp,Xr⟩
 have hf:n - 1<n:=WT h.hn Xm;have hb:=zaB g hv hp (λ _↦Qa) (λ _↦Qa)
 have hc:=zz g (X := .P) (Y := .Z) hp hf (λ _↦Qa) (λ _↦Qa)
 have he:=zz g (X := .V) (Y := .Z) hv hf (λ _↦Qa) (λ _↦Qa)
 have hd:(enc L lt n k (.pc fl) v p []).nonE↔ne2 m v p:=by
  unfold SS.nonE ne2;rw[zz g hv hp (λ _↦Qa) (λ _↦Qa),yJ g hv hp (λ _↦Qa) (λ _↦Qa)]
 have hq:(if fl=true∨(enc L lt n k (.pc fl) v p []).nonE then Pc.pc true else Pc.pc false) =
   .pc (decide (fl=true∨ne2 m v p)):=by
  by_cases h':fl=true∨ne2 m v p
  ·rw[Qp (by rw[hd];exact h'),decide_eq_true h']
  ·rw[Qn (by rw[hd];exact h'),decide_eq_false h']
 refine⟨λ hx↦Qp (hb.2 hx),λ hx h1↦?_,λ hx h1 h2↦?_,λ hx h1 h2 h3↦?_,λ hx h1 h2 h3↦?_⟩
 ·have hz:¬(enc L lt n k (.pc fl) v p []).meet .P .Z:=by rw[hc];omega
  have hs:=yw g (X := .P) h1 (λ _↦Qa)
  refine zW h hl hv h1 rfl rfl ((Qn (mt hb.1 hx)).trans ((Qn hz).trans hq)) (λ t i↦?_)
  show ntr _ (.pc fl) t i↔_;cases t<;>simp only[ntr,hz,hs,Q9,Qv,Qt,Qw,Qd,QD,Qy]<;>exact Qa
 ·have hz:=hc.2 h1;have ha:¬(enc L lt n k (.pc fl) v p []).meet .V .Z:=by rw[he];omega
  have hs:=yw g (X := .V) h2 (λ _↦Qa)
  refine zW h hl h2 h.hn rfl rfl ((Qn (mt hb.1 hx)).trans ((Qp hz).trans ((Qn ha).trans hq))) (λ t i↦?_)
  show ntr _ (.pc fl) t i↔_;cases t<;>simp only[ntr,hz,ha,hs,Q9,Qv,Qt,Qw,Qd,QD,Qy]<;>exact Qa
 ·have hz:=hc.2 h1;have ha:=he.2 h2
  refine zW h hl h.hn h.hn rfl rfl ((Qn (mt hb.1 hx)).trans ((Qp hz).trans ((Qp ha).trans
   (Qp (by rw[hd];exact h3))))) (λ t i↦?_)
  show ntr _ (.pc fl) t i↔_
  cases t<;>simp only[ntr,hz,ha,Q9,Qv,Qt,Qw,Qd,QD,Qy]<;>exact Qa
 ·exact(Qn (mt hb.1 hx)).trans ((Qp (hc.2 h1)).trans ((Qp (he.2 h2)).trans (Qn (by rw[hd];exact h3))))
def GOk (n:ℕ)(m:ℕ→ℕ→Bool):Prop:=
 (∀v p,v<n→ p<n→¬bdg n m v p)∧∃v p,v<n∧p<n∧ne2 m v p
lemma zbd {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n k:ℕ}{m:ℕ→ℕ→Bool}(h:Vd L lt n m k): ∀d v p fl,v<n→ p<n→ cl n v p+ d+1=n+1+n*n →(∀v' p',v'<n→ p'<n→ cl n v' p'<cl n v p→¬bdg n m v' p') →(fl=true↔∃v' p',v'<n∧p'<n∧cl n v' p'<cl n v p∧ne2 m v' p') →(GOk n m∧Rc bs (enc L lt n k (.pc fl) v p []) (enc L lt n k (.ts bs false) 0 0 [])) ∨(¬GOk n m∧∃s,Rc bs (enc L lt n k (.pc fl) v p []) s∧s.pc = .hl false):=by
 classical
 have hn:=h.hn;intro d;induction d with
 | zero=>
  intro v p fl hv hp hd h1 h2;obtain⟨s1,s2,s3,s4,s5⟩:=YQ (bs:=bs) h hv hp fl;by_cases hb:bdg n m v p
  ·exact Qj ⟨λ g↦g.1 v p hv hp hb,_,Rc.one rfl,s1 hb⟩
  have ha:v=n - 1:=by
   by_contra h';have:=Ql n (show v+1+1≤n by omega)
   simp only[QA]at this;unfold cl at hd;omega
  have hc:p=n - 1:=by
   by_contra h';have:=Ql n (show v+1≤n by omega)
   simp only[QA]at this;unfold cl at hd;omega
  have hg:∀v' p',v'<n→ p'<n→ cl n v' p'<cl n v p∨(v'=v∧p'=p):=by
   intro v' p' h3 h4;have:=z4 h3 h4;rcases QY (cl n v' p') (cl n v p) with h5|h5
   ·exact Qq h5
   ·exact Qj (jZ h4 hp (by omega))
  have hh:GOk n m↔(fl=true∨ne2 m v p):=by
   constructor
   ·rintro⟨_,v',p',h3,h4,h5⟩;rcases hg v' p' h3 h4 with h6|⟨rfl,rfl⟩
    ·exact Qq (h2.2 ⟨v',p',h3,h4,h6,h5⟩)
    ·exact Qj h5
   ·intro h3;refine⟨λ v' p' h4 h5↦?_,?_⟩
    ·rcases hg v' p' h4 h5 with h6|⟨rfl,rfl⟩
     ·exact h1 v' p' h4 h5 h6
     ·exact hb
    ·rcases h3 with h3|h3
     ·obtain⟨v',p',h4,h5,_,h6⟩:=h2.1 h3;exact⟨v',p',h4,h5,h6⟩
     ·exact⟨v,p,hv,hp,h3⟩
  by_cases hf:fl=true∨ne2 m v p
  ·exact Qq ⟨hh.2 hf,Rc.one (s4 hb hc ha hf)⟩
  ·exact Qj ⟨mt hh.1 hf,_,Rc.one rfl,s5 hb hc ha hf⟩
 | succ d ih=>
  intro v p fl hv hp hd h1 h2;obtain⟨s1,s2,s3,s4,s5⟩:=YQ (bs:=bs) h hv hp fl;by_cases hb:bdg n m v p
  ·exact Qj ⟨λ g↦g.1 v p hv hp hb,_,Rc.one rfl,s1 hb⟩
  have key:∀v2 p2,v2<n→ p2<n→ cl n v2 p2=cl n v p+1 →
    stp bs (enc L lt n k (.pc fl) v p [])=enc L lt n k (.pc (decide (fl=true∨ne2 m v p))) v2 p2 [] →
    (GOk n m∧Rc bs (enc L lt n k (.pc fl) v p []) (enc L lt n k (.ts bs false) 0 0 [])) ∨
    (¬GOk n m∧∃s,Rc bs (enc L lt n k (.pc fl) v p []) s∧s.pc = .hl false):=by
   intro v2 p2 hi hj he hs
   have hg:∀v' p',v'<n→ p'<n→ cl n v' p'<cl n v2 p2→ cl n v' p'<cl n v p∨(v'=v∧p'=p):=by
    intro v' p' h3 h4 h5;rcases QY (cl n v' p') (cl n v p) with h6|h6
    ·exact Qq h6
    ·exact Qj (jZ h4 hp (by omega))
   rcases ih v2 p2 (decide (fl=true∨ne2 m v p)) hi hj (by omega) (λ v' p' h3 h4 h5↦by
    rcases hg v' p' h3 h4 h5 with h6|⟨rfl,rfl⟩
    ·exact h1 v' p' h3 h4 h6
    ·exact hb) (by
    rw[decide_eq_true_iff];constructor
    ·rintro(h3|h3)
     ·obtain⟨v',p',h4,h5,h6,h7⟩:=h2.1 h3;exact⟨v',p',h4,h5,by omega,h7⟩
     ·exact⟨v,p,hv,hp,by omega,h3⟩
    ·rintro⟨v',p',h3,h4,h5,h7⟩;rcases hg v' p' h3 h4 h5 with h6|⟨rfl,rfl⟩
     ·exact Qq (h2.2 ⟨v',p',h3,h4,h6,h7⟩)
     ·exact Qj h7) with ⟨a,b⟩|⟨a,s,b,c⟩
   ·exact Qq ⟨a,Rc.head hs b⟩
   ·exact Qj ⟨a,s,Rc.head hs b,c⟩
  by_cases hc:p+1<n
  ·exact key v (p+1) hv hc rfl (s2 hb hc)
  ·have ha:v+1<n:=by
    by_contra h';have:=z4 hv hp;obtain rfl:v=n - 1:=by omega
    have:=QA (n-1) n;rw[Wy,Xc hn]at this;unfold cl at hd;omega
   refine key (v+1) 0 ha hn ?_ (s3 hb (by omega) ha)
   unfold cl;rw[QA];omega
lemma j1 {n:ℕ}(m:ℕ→ℕ→Bool): GOk n m↔∃G:SimpleGraph (Fin n),(∀u v:Fin n,m u v=true↔G.Adj u v)∧DiameterTwo G:=by
 constructor
 ·rintro⟨h1,v0,p0,h2,h3,h4⟩
  have hs:∀u v:Fin n,m u v=true→ m v u=true:=by
   intro u v h;by_contra h';exact h1 u v u.2 v.2 (Qj (Qq (λ ha↦h' (ha.1 h))))
  refine⟨⟨λ u v↦m u v=true,⟨λ u v h↦hs u v h⟩,⟨λ u h↦h1 u u u.2 u.2 (Qq ⟨rfl,h⟩)⟩⟩,λ _ _↦Qa,
   ⟨⟨v0,h2⟩,⟨p0,h3⟩,λ h↦h4.1 (congrArg Fin.val h),h4.2⟩,λ u v↦?_⟩
  by_contra h'
  refine h1 u v u.2 v.2 (Qj (Qj ?_));rintro(h|h|⟨w,hw,h5,h6⟩)
  ·exact h' (Qq (QH h))
  ·exact h' (Qj (Qq h))
  ·exact h' (Qj (Qj ⟨⟨w,hw⟩,hs ⟨w,hw⟩ u h5,h6⟩))
 ·rintro⟨G,hm,⟨u,v,h1,h2⟩,h3⟩;refine⟨λ v p hv hp↦?_,u,v,u.2,v.2,λ h↦h1 (QH h),λ h↦h2 ((hm u v).1 h)⟩
  have a1:=hm ⟨v,hv⟩ ⟨p,hp⟩;have a2:=hm ⟨p,hp⟩ ⟨v,hv⟩;simp only at a1 a2;unfold bdg;rw[a1,a2];rintro(⟨rfl,h⟩|h|h)
  ·exact G.loopless.irrefl _ h
  ·exact h ⟨λ h↦h.symm,λ h↦h.symm⟩
  ·apply h;rcases h3 ⟨v,hv⟩ ⟨p,hp⟩ with h4|h4|⟨w,h4,h5⟩
   ·exact Qq (congrArg Fin.val h4)
   ·exact Qj (Qq h4)
   ·exact Qj (Qj ⟨w,w.2,(hm w ⟨v,hv⟩).2 h4.symm,(hm w ⟨p,hp⟩).2 h5⟩)
structure Wd (L:ℕ)(lt:ℕ→Option Bool)(n:ℕ):Prop where
 hn:0<n
 ht:∀i,i<n→ lt i=some true
 hf:lt n=some false
 hs:∀i,lt i≠none→ i+1<L
def pst (L:ℕ)(lt:ℕ→Option Bool)(n c a:ℕ):SS:=
 ⟨L,lt,.p0,λ t i↦match t with
  | .A=>i=a
  | .C=>i=c
  | .B=>i=cl n c a
  | .F=>zY n 0 i∧i<cl n c a
  | .Z=>zY n (n-1) i∧i<cl n c a
  | .D=>(∃u,u<n∧i=cl n u u)∧i<cl n c a
  | _=>False⟩
def kst (L:ℕ)(lt:ℕ→Option Bool)(n j:ℕ)(X:Prop):SS:=
 ⟨L,lt,.pk,λ t i↦match t with
  | .A=>i=0∧¬X
  | .C=>i=n∧¬X
  | .B=>i=n+1+n*n+j
  | .F=>zY n 0 i
  | .Z=>zY n (n-1) i
  | .D=>∃u,u<n∧i=cl n u u
  | .V=>X∧zY n 0 i
  | .P=>X∧zY n 0 i
  | .K=>y1 n j i
  | _=>False⟩
lemma zbX {s:SS}{x:ℕ}(φ:ℕ→Prop):s.ex (λ q↦q=x∧φ q)↔x< s.L∧φ x:=
 ⟨λ ⟨_,h1,h2,h3⟩↦by subst h2;exact⟨h1,h3⟩,λ ⟨h1,h2⟩↦⟨x,h1,rfl,h2⟩⟩
lemma zcc {s:SS}{x:ℕ}(φ:ℕ→Prop):s.ex (λ q↦x+1=q∧φ q)↔x+1< s.L∧φ (x+1):=
 ⟨λ ⟨_,h1,h2,h3⟩↦by subst h2;exact⟨h1,h3⟩,λ ⟨h1,h2⟩↦⟨x+1,h1,rfl,h2⟩⟩
lemma zan {s:SS}{x:ℕ}{X:Tk}(hx:x< s.L)(hX:∀i,s.tr X i↔i=x)(i:ℕ):s.shf X i↔i=x+1:=by
 constructor
 ·rintro⟨j,_,h1,h2⟩;rw[(hX j).1 h2]at h1;exact h1.symm
 ·rintro rfl;exact⟨x,hx,rfl,(hX x).2 rfl⟩
lemma zbK {L:ℕ}{lt:ℕ→Option Bool}{n:ℕ}(w:Wd L lt n){s:SS}(hL:s.L=L)(hl:s.lt=lt){x:ℕ}{X:Tk}(hx:x<n)(hX:∀i,s.tr X i↔i=x):s.lst X↔x+1=n:=by
 have h1:=w.hs n (by rw[w.hf];simp)
 unfold SS.lst;simp only[hX];rw[zbX,zcc,hL,hl];constructor
 ·rintro⟨_,_,h2⟩;by_contra h';rw[w.ht (x+1) (by omega)]at h2;simp at h2
 ·intro h2;exact⟨by omega,by omega,by rw[h2];exact w.hf⟩
lemma zcb {φ:ℕ→Prop}{N:ℕ}{ψ:Prop}(h:φ N↔ψ)(i:ℕ):(φ i∧i< N)∨(i=N∧ψ)↔φ i∧i< N+1:=by
 constructor
 ·rintro(⟨h1,h2⟩|⟨rfl,h2⟩)
  ·exact⟨h1,by omega⟩
  ·exact⟨h.2 h2,by omega⟩
 ·rintro⟨h1,h2⟩;rcases QY i N with h3|h3
  ·exact Qq ⟨h1,h3⟩
  ·obtain rfl:i=N:=by omega
   exact Qj ⟨rfl,h.1 h1⟩
lemma yO {bs:Bool}{s s':SS}(hsL:s.L=s'.L)(hslt:s.lt=s'.lt)(h1:npc bs s s.pc=s'.pc)(h2:∀t i,ntr s s.pc t i↔s'.tr t i)(h3:∀t i,s'.tr t i→ i< s'.L):stp bs s=s':=by
 unfold stp;rw[hsL,hslt,h1]
 have:(λ t i↦i< s'.L∧ntr s s.pc t i)=s'.tr:=by
  funext t i;exact propext ⟨λ hh↦(h2 t i).1 hh.2,λ hh↦⟨h3 t i hh,(h2 t i).2 hh⟩⟩
 rw[this]
lemma YT {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n:ℕ}(w:Wd L lt n){c a:ℕ}(hc:c<n)(ha:a<n): (lt (cl n c a)=none→(stp bs (pst L lt n c a)).pc = .hl false)∧(lt (cl n c a)≠none→ a+1<n→ stp bs (pst L lt n c a)=pst L lt n c (a+1))∧(lt (cl n c a)≠none→ a+1=n→ c+1<n→ stp bs (pst L lt n c a)=pst L lt n (c+1) 0)∧(lt (cl n c a)≠none→ a+1=n→ c+1=n→ stp bs (pst L lt n c a)=kst L lt n 0 False):=by
 have hs:=w.hs n (by rw[w.hf];simp)
 have hn:=w.hn;have he:=zbK w (s:=pst L lt n c a) (X := .A) rfl rfl ha (λ _↦Qa)
 have ho:=zbK w (s:=pst L lt n c a) (X := .C) rfl rfl hc (λ _↦Qa)
 have hq:=zan (s:=pst L lt n c a) (X := .A) (x:=a) (show a<L by omega) (λ _↦Qa)
 have hp:=zan (s:=pst L lt n c a) (X := .C) (x:=c) (show c<L by omega) (λ _↦Qa)
 have hr:(pst L lt n c a).okA:=⟨a,show a<L by omega,rfl,w.ht a ha⟩
 have hf:(pst L lt n c a).ex (λ q↦(pst L lt n c a).tr .A q∧q=0)↔a=0:=
  (zbX (s:=pst L lt n c a) (x:=a) (λ q↦q=0)).trans ⟨λ h↦h.2,λ h↦⟨show a<L by omega,h⟩⟩
 have hm:(pst L lt n c a).meet .A .C↔a=c:=
  (zbX (s:=pst L lt n c a) (x:=a) (λ q↦q=c)).trans ⟨λ h↦h.2,λ h↦⟨show a<L by omega,h⟩⟩
 have e1:zY n 0 (cl n c a)↔a=0:=z3 hc ha hn
 have e2:zY n (n-1) (cl n c a)↔a+1=n:=(z3 hc ha (by omega)).trans (by omega)
 have e3:(∃u,u<n∧cl n c a=cl n u u)↔a=c:=by
  constructor
  ·rintro⟨u,hu,h⟩;have:=jZ ha hu h;omega
  ·rintro rfl;exact⟨a,hc,rfl⟩
 have m1:=zcb e1
 have m2:=zcb e2;have m3:=zcb (φ:=λ i↦∃u,u<n∧i=cl n u u) e3
 have hg:∀i,(pst L lt n c a).tr .F i↔(zY n 0 i∧i<cl n c a):=λ _↦Qa
 have hi:∀i,(pst L lt n c a).tr .Z i↔(zY n (n-1) i∧i<cl n c a):=λ _↦Qa
 have hj:∀i,(pst L lt n c a).tr .D i↔((∃u,u<n∧i=cl n u u)∧i<cl n c a):=λ _↦Qa
 have hk:∀i,(pst L lt n c a).tr .B i↔i=cl n c a:=λ _↦Qa
 have ht:∀i,(pst L lt n c a).tr .C i↔i=c:=λ _↦Qa
 have ok:lt (cl n c a)≠none→(pst L lt n c a).okB∧(pst L lt n c a).okA:=λ h↦
  ⟨⟨cl n c a,show cl n c a<L by have:=w.hs _ h;omega,rfl,h⟩,hr⟩
 have hd:lt (cl n c a)≠none→∀i,(pst L lt n c a).shf .B i↔i=cl n c a+1:=λ h↦
  zan (s:=pst L lt n c a) (X := .B) (x:=cl n c a) (show cl n c a<L by have:=w.hs _ h;omega) (λ _↦Qa)
 refine⟨λ h↦?_,λ h h1↦?_,λ h h1 h2↦?_,λ h h1 h2↦?_⟩
 ·refine Qn ?_;rintro⟨⟨q,_,h1,h2⟩,_⟩;rw[show q=cl n c a from h1]at h2;exact h2 h
 ·have hz:¬(pst L lt n c a).lst .A:=by rw[he];omega
  have hb:=w.hs _ h;refine yO rfl rfl ((Qp (ok h)).trans (Qn (λ h'↦hz h'.1))) (λ t i↦?_) (λ t i hh↦?_)
  ·show ntr _ .p0 t i↔_
   cases t<;>simp only[ntr,hz,hq,hd h,hf,hm,hg,hi,hj,hk,Qv,QD,Qy,Qt,m1,m3,
    Qw,Qd]
   case Z=>
    have:a+1≠n:=by omega
    have h5:=m2 i;simp only[this,Qw,Qd]at h5;exact h5
   all_goals exact Qa
  ·show i<L;cases t<;>simp only[pst]at hh<;>first|exact hh.elim|(unfold cl at *;omega)
 ·have hz:=he.2 h1;have hl:¬(pst L lt n c a).lst .C:=by rw[ho];omega
  have hb:=w.hs _ h;have hN:cl n c a+1=cl n (c+1) 0:=by unfold cl;rw[QA];omega
  rw[hN]at m1 m2 m3 hd;simp only[h1]at m2;refine yO rfl rfl ((Qp (ok h)).trans (Qn (λ h'↦hl h'.2))) (λ t i↦?_) (λ t i hh↦?_)
  ·show ntr _ .p0 t i↔_
   cases t<;>simp only[ntr,hz,hp,hd h,hf,hm,hg,hi,hj,hk,Qv,QD,Q9,Qt,m1,m2,m3,
    Qw,Qd]<;>exact Qa
  ·show i<L;cases t<;>simp only[pst]at hh<;>first|exact hh.elim|(rw[←hN]at hh;unfold cl at *;omega)|omega
 ·have hz:=he.2 h1;have hl:=ho.2 h2;have hb:=w.hs _ h
  have hN:cl n c a+1=n+1+n*n:=by
   have:=QA c n;rw[Wy,h2]at this;unfold cl;omega
  rw[hN]at m1 m2 m3 hd
  simp only[h1]at m2;refine yO rfl rfl ((Qp (ok h)).trans (Qp ⟨hz,hl⟩)) (λ t i↦?_) (λ t i hh↦?_)
  ·show ntr _ .p0 t i↔_
   cases t<;>simp only[ntr,hz,hp,hd h,hf,hm,hg,hi,hj,hk,Qv,QD,Q9,Qt,m1,m2,m3,
    Qw,Qd]
   case A=>exact⟨λ h↦⟨h,not_false⟩,λ h↦h.1⟩
   case C=>rw[h2];exact⟨λ h↦⟨h,not_false⟩,λ h↦h.1⟩
   case F=>exact⟨λ h↦h.1,λ h↦⟨h,zx hn h⟩⟩
   case Z=>exact⟨λ h↦h.1,λ h↦⟨h,zx (by omega) h⟩⟩
   case D=>exact⟨λ h↦h.1,λ h↦⟨h,by obtain⟨u,hu,rfl⟩:=h;exact z4 hu hu⟩⟩
   case V=>exact⟨λ h↦h.elim,λ h↦h.1.elim⟩
   case P=>exact⟨λ h↦h.elim,λ h↦h.1.elim⟩
   all_goals exact Qa
  ·show i<L;cases t with
   | A=>have:=hh.1;omega
   | C=>have:=hh.1;omega
   | B=>have:i=n+1+n*n+0:=hh;omega
   | F=>have:=zx hn hh;omega
   | Z=>have:=zx (by omega) hh;omega
   | D=>obtain⟨u,hu,rfl⟩:=hh;have:=z4 hu hu;omega
   | V=>exact hh.1.elim
   | P=>exact hh.1.elim
   | K=>exact hh.elim
   | W=>exact hh.elim
   | T=>exact hh.elim
   | S=>exact hh.elim
def ist (L:ℕ)(lt:ℕ→Option Bool):SS:=⟨L,lt,.ini,λ _ _↦False⟩
lemma zas {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n:ℕ}(w:Wd L lt n):stp bs (ist L lt)=pst L lt n 0 0:=by
 have hb:=w.hs n (by rw[w.hf];simp)
 have hn:=w.hn;have h0:cl n 0 0=n+1:=by unfold cl;omega
 have ha:∀u v,n+1≤ cl n u v:=λ u v↦by unfold cl;omega
 refine yO rfl rfl rfl (λ t i↦?_) (λ t i hh↦?_)
 ·show ntr _ .ini t i↔_;cases t<;>simp only[ntr]
  case B=>
   show _↔i=cl n 0 0;rw[h0];constructor
   ·rintro⟨j,_,h1,h2,h3⟩;change lt j=some false at h2;rcases Q0 j n with h4|h4|h4
    ·rw[w.ht j h4]at h2;simp at h2
    ·omega
    ·refine absurd ⟨n,show n<L by omega,h4,?_⟩ h3
     show ¬lt n=some true;rw[w.hf];simp
   ·rintro rfl;refine⟨n,show n<L by omega,rfl,w.hf,?_⟩
    rintro⟨q,_,h1,h2⟩;exact h2 (w.ht q h1)
  case F=>exact⟨λ h↦h.elim,λ h↦by obtain⟨⟨u,_,rfl⟩,h2⟩:=h;have:=ha u 0;omega⟩
  case Z=>exact⟨λ h↦h.elim,λ h↦by obtain⟨⟨u,_,rfl⟩,h2⟩:=h;have:=ha u (n-1);omega⟩
  case D=>exact⟨λ h↦h.elim,λ h↦by obtain⟨⟨u,_,rfl⟩,h2⟩:=h;have:=ha u u;omega⟩
  all_goals exact Qa
 ·show i<L;cases t<;>simp only[pst]at hh<;>first|exact hh.elim|omega
lemma zbm {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}(hs:∀i,lt i≠none→ i+1<L)(hw:¬∃n,Wd L lt n): (stp bs (stp bs (ist L lt))).pc = .hl false:=by
 refine Qn ?_;rintro⟨⟨q,_,⟨_,j,_,_,h2,h3⟩,_⟩,⟨a,_,⟨_,ha⟩,h4⟩⟩;change a=0 at ha;subst ha;change lt j=some false at h2;change lt 0=some true at h4;have hj:=hs j (by rw[h2];simp)
 refine hw ⟨j,Xd (λ h↦by subst h;rw[h2]at h4;simp at h4),λ i hi↦?_,h2,hs⟩
 by_contra h';exact h3 ⟨i,show i<L by omega,hi,h'⟩
lemma zbe {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n:ℕ}(w:Wd L lt n): ∀d c a,c<n→ a<n→ cl n c a+ d+1=n+1+n*n →(∀v p,v<n→ p<n→ cl n v p<cl n c a→ lt (cl n v p)≠none) →((∀v p,v<n→ p<n→ lt (cl n v p)≠none)∧Rc bs (pst L lt n c a) (kst L lt n 0 False)) ∨(¬(∀v p,v<n→ p<n→ lt (cl n v p)≠none)∧∃s,Rc bs (pst L lt n c a) s∧s.pc = .hl false):=by
 have hn:=w.hn;intro d;induction d with
 | zero=>
  intro c a hc ha hd h1;obtain⟨s1,s2,s3,s4⟩:=YT (bs:=bs) w hc ha;by_cases hb:lt (cl n c a)=none
  ·exact Qj ⟨λ g↦g c a hc ha hb,_,Rc.one rfl,s1 hb⟩
  have h2:c+1=n∧a+1=n:=by
   have a1:=Ql n (show c+1≤n by omega)
   rw[QA]at a1;constructor
   ·by_contra h';have:=Ql n (show c+1+1≤n by omega)
    simp only[QA]at this;unfold cl at hd;omega
   ·unfold cl at hd;omega
  refine Qq ⟨λ v p hv hp↦?_,Rc.one (s4 hb h2.2 h2.1)⟩
  have:=z4 hv hp;rcases QY (cl n v p) (cl n c a) with h5|h5
  ·exact h1 v p hv hp h5
  ·rw[show cl n v p=cl n c a by omega];exact hb
 | succ d ih=>
  intro c a hc ha hd h1;obtain⟨s1,s2,s3,s4⟩:=YT (bs:=bs) w hc ha;by_cases hb:lt (cl n c a)=none
  ·exact Qj ⟨λ g↦g c a hc ha hb,_,Rc.one rfl,s1 hb⟩
  have key:∀c2 a2,c2<n→ a2<n→ cl n c2 a2=cl n c a+1→ stp bs (pst L lt n c a)=pst L lt n c2 a2 →
    ((∀v p,v<n→ p<n→ lt (cl n v p)≠none)∧Rc bs (pst L lt n c a) (kst L lt n 0 False)) ∨
    (¬(∀v p,v<n→ p<n→ lt (cl n v p)≠none)∧∃s,Rc bs (pst L lt n c a) s∧s.pc = .hl false):=by
   intro c2 a2 hf hg he hs
   rcases ih c2 a2 hf hg (by omega) (λ v p hv hp h5↦by
    rcases QY (cl n v p) (cl n c a) with h6|h6
    ·exact h1 v p hv hp h6
    ·rw[show cl n v p=cl n c a by omega];exact hb) with ⟨x,y⟩|⟨x,s,y,z⟩
   ·exact Qq ⟨x,Rc.head hs y⟩
   ·exact Qj ⟨x,s,Rc.head hs y,z⟩
  by_cases h2:a+1<n
  ·exact key c (a+1) hc h2 rfl (s2 hb h2)
  ·have h3:c+1<n:=by
    by_contra h';have:=QA c n;rw[Wy,show c+1=n by omega]at this
    unfold cl at hd;omega
   refine key (c+1) 0 h3 hn ?_ (s3 hb (by omega) h3)
   unfold cl;rw[QA];omega
lemma YP {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n:ℕ}{m:ℕ→ℕ→Bool}(w:Wd L lt n)(hm:∀u v,u<n→ v<n→ lt (cl n u v)=some (m u v)){j:ℕ}(hj:j≤n)(X:Prop): (lt (n+1+n*n+j)=some true→ j<n→ stp bs (kst L lt n j X)=kst L lt n (j+1) True)∧(lt (n+1+n*n+j)=some false→ lt (n+1+n*n+j+1)=none → stp bs (kst L lt n j X)=enc L lt n j (.pc false) 0 0 [])∧((lt (n+1+n*n+j)=some true∧j=n)∨lt (n+1+n*n+j)=none ∨(lt (n+1+n*n+j)=some false∧lt (n+1+n*n+j+1)≠none) →(stp bs (kst L lt n j X)).pc = .hl false):=by
 have hn:=w.hn;have ha:n - 1<n:=by omega
 have hL:n+1+n*n≤ L:=by
  have:=w.hs (cl n (n-1) (n-1)) (by rw[hm _ _ ha ha];simp)
  have h2:=QA (n-1) n;rw[Wy,Xc hn]at h2;unfold cl at this;omega
 have g:Gd (kst L lt n j X) n m:=⟨hn,hL,hm,λ _↦Qa,λ _↦Qa,λ _↦Qa⟩
 have hc:∀b,b≠none→((kst L lt n j X).rd b↔lt (n+1+n*n+j)=b):=λ b hb↦
  (zbX (s:=kst L lt n j X) (x:=n+1+n*n+j) (λ q↦lt q=b)).trans
   ⟨λ h↦h.2,λ h↦⟨by have:=w.hs _ (h.trans_ne hb);show _<L;omega,h⟩⟩
 have r1:=hc (some true) (by simp)
 have r2:=hc (some false) (by simp)
 refine⟨λ h h1↦?_,λ h h1↦?_,λ h↦?_⟩
 ·have hb:=w.hs _ (h.trans_ne (by simp))
  have hr:=r1.2 h
  have hz:¬(kst L lt n j X).meet .K .Z:=by
   cases j with
   | zero=>rintro⟨_,_,h,_⟩;exact h
   | succ j=>rw[zz g (X := .K) (Y := .Z) hj ha (λ _↦Qa) (λ _↦Qa)];omega
  have hp:=jH g (X := .K) h1 (λ _↦Qa)
  have hd:=zan (s:=kst L lt n j X) (X := .B) (x:=n+1+n*n+j) (show _<L by omega) (λ _↦Qa)
  refine yO rfl rfl ((Qp hr).trans (Qn hz)) (λ t i↦?_) (λ t i hh↦?_)
  ·show ntr _ .pk t i↔_;cases t<;>simp only[ntr,hr,hp,hd,Qt,Q9,Qv,Qd]
   case A=>exact⟨λ h↦h.elim,λ h↦h.2 trivial⟩
   case C=>exact⟨λ h↦h.elim,λ h↦h.2 trivial⟩
   case V=>exact⟨λ h↦⟨trivial,h⟩,λ h↦h.2⟩
   case P=>exact⟨λ h↦⟨trivial,h⟩,λ h↦h.2⟩
   all_goals exact Qa
  ·show i<L;cases t with
   | A=>exact(hh.2 trivial).elim
   | C=>exact(hh.2 trivial).elim
   | B=>have:i=n+1+n*n+(j+1):=hh;omega
   | F=>have:=zx hn hh;omega
   | Z=>have:=zx ha hh;omega
   | D=>obtain⟨u,hu,rfl⟩:=hh;have:=z4 hu hu;omega
   | V=>have:=zx hn hh.2;omega
   | P=>have:=zx hn hh.2;omega
   | K=>have:=zx h1 hh;omega
   | W=>exact hh.elim
   | T=>exact hh.elim
   | S=>exact hh.elim
 ·have hb:=w.hs _ (h.trans_ne (by simp))
  have hr:¬(kst L lt n j X).rd (some true):=by rw[r1,h];simp
  have hf:(kst L lt n j X).fin:=
   ⟨n+1+n*n+j,show _<L by omega,rfl,n+1+n*n+j+1,show _<L by omega,rfl,h1⟩
  refine zW ⟨hn,hL,hm,hj⟩ ⟨by simp,Xr⟩ hn hn rfl rfl ((Qn hr).trans (Qp ⟨r2.2 h,hf⟩)) (λ t i↦?_)
  show ntr _ .pk t i↔_;cases t<;>simp only[ntr,hr,Qv,Qy,Qt,QD]
  case T=>exact⟨λ h↦h.elim,λ ⟨t,x,h,_⟩↦by simp at h⟩
  case S=>exact⟨λ h↦h.elim,λ ⟨x,h,_⟩↦by simp at h⟩
  all_goals exact Qa
 ·rcases h with ⟨h,rfl⟩|h|⟨h,h1⟩
  ·refine(Qp (r1.2 h)).trans (Qp ?_);obtain⟨j',rfl⟩:∃j',j=j'+1:=⟨j - 1,by omega⟩
   exact(zz g (X := .K) (Y := .Z) (Nat.lt_succ_self _) ha (λ _↦Qa) (λ _↦Qa)).2 rfl
  ·exact(Qn (by rw[r1,h];simp)).trans (Qn (λ h'↦by have:=r2.1 h'.1;rw[h]at this;simp at this))
  ·refine(Qn (by rw[r1,h];simp)).trans (Qn ?_)
   rintro⟨_,q,_,h2,q',_,h3,h4⟩;change q=_ at h2;subst h2;subst h3;exact h1 h4
def Tl (lt:ℕ→Option Bool)(e k:ℕ):Prop:=(∀i,i< k→ lt (e+ i)=some true)∧lt (e+ k)=some false∧lt (e+ k+1)=none
lemma zbc {bs:Bool}{L:ℕ}{lt:ℕ→Option Bool}{n:ℕ}{m:ℕ→ℕ→Bool}(w:Wd L lt n)(hm:∀u v,u<n→ v<n→ lt (cl n u v)=some (m u v)):∀d j X,j+ d=n →(∀i,i<j→ lt (n+1+n*n+ i)=some true) →(∃k,k≤n∧Tl lt (n+1+n*n) k∧Rc bs (kst L lt n j X) (enc L lt n k (.pc false) 0 0 [])) ∨((¬∃k,k≤n∧Tl lt (n+1+n*n) k)∧∃s,Rc bs (kst L lt n j X) s∧s.pc = .hl false):=by
 have ha:∀j,(∀i,i<j→ lt (n+1+n*n+ i)=some true) →
   ((lt (n+1+n*n+j)=some true∧j=n)∨lt (n+1+n*n+j)=none ∨
   (lt (n+1+n*n+j)=some false∧lt (n+1+n*n+j+1)≠none))→¬∃k,k≤n∧Tl lt (n+1+n*n) k:=by
  rintro j h1 h2 ⟨k,hk,h3,h4,h5⟩
  rcases Q0 k j with h6|rfl|h6
  ·rw[h1 k h6]at h4;simp at h4
  ·rcases h2 with ⟨h,_⟩|h|⟨_,h⟩
   ·rw[h4]at h;simp at h
   ·rw[h4]at h;simp at h
   ·exact h h5
  ·rcases h2 with ⟨_,h⟩|h|⟨h,_⟩
   ·omega
   ·rw[h3 j h6]at h;simp at h
   ·rw[h3 j h6]at h;simp at h
 intro d
 induction d with
 | zero=>
  intro j X hj h1;obtain⟨s1,s2,s3⟩:=YP (bs:=bs) w hm (by omega:j≤n) X
  by_cases h2:lt (n+1+n*n+j)=some false∧lt (n+1+n*n+j+1)=none
  ·exact Qq ⟨j,by omega,⟨h1,h2⟩,Rc.one (s2 h2.1 h2.2)⟩
  ·have h3:(lt (n+1+n*n+j)=some true∧j=n)∨lt (n+1+n*n+j)=none ∨
     (lt (n+1+n*n+j)=some false∧lt (n+1+n*n+j+1)≠none):=by
    rcases h:lt (n+1+n*n+j) with _|_|_
    ·exact Qj (Qq rfl)
    ·exact Qj (Qj ⟨rfl,λ h'↦h2 ⟨h,h'⟩⟩)
    ·exact Qq ⟨rfl,by omega⟩
   exact Qj ⟨ha j h1 h3,_,Rc.one rfl,s3 h3⟩
 | succ d ih=>
  intro j X hj h1;obtain⟨s1,s2,s3⟩:=YP (bs:=bs) w hm (by omega:j≤n) X
  by_cases h2:lt (n+1+n*n+j)=some false∧lt (n+1+n*n+j+1)=none
  ·exact Qq ⟨j,by omega,⟨h1,h2⟩,Rc.one (s2 h2.1 h2.2)⟩
  by_cases h4:lt (n+1+n*n+j)=some true
  ·have hs:=s1 h4 (by omega)
   rcases ih (j+1) True (by omega) (λ i hi↦by
    rcases QY i j with h5|h5
    ·exact h1 i h5
    ·rw[show i=j by omega];exact h4) with ⟨k,x,y,z⟩|⟨x,s,y,z⟩
   ·exact Qq ⟨k,x,y,Rc.head hs z⟩
   ·exact Qj ⟨x,s,Rc.head hs y,z⟩
  ·have h3:(lt (n+1+n*n+j)=some true∧j=n)∨lt (n+1+n*n+j)=none ∨
     (lt (n+1+n*n+j)=some false∧lt (n+1+n*n+j+1)≠none):=by
    rcases h:lt (n+1+n*n+j) with _|_|_
    ·exact Qj (Qq rfl)
    ·exact Qj (Qj ⟨rfl,λ h'↦h2 ⟨h,h'⟩⟩)
    ·exact absurd h h4
   exact Qj ⟨ha j h1 h3,_,Rc.one rfl,s3 h3⟩
lemma zaG (n:ℕ)(x:List Bool):(∀i,i<n→(unary n ++ x)[i]?=some true)∧(unary n ++ x)[n]?=some false∧∀j,(unary n ++ x)[n+1+j]?=x[j]?:=by
 have h:unary n ++ x=List.replicate n true ++ (false :: x):=by simp[unary,Wr]
 rw[h];refine⟨λ i hi↦?_,?_,λ j↦?_⟩
 ·rw[Qs (by simpa using hi)];simp[hi]
 ·rw[QU (by simp)];simp
 ·rw[QU (by simp;omega),WX,show n+1+j - n=j+1 by omega,
   List.getElem?_cons_succ]
open Classical in def Ch (w:List Bool)(n:ℕ)(G:SimpleGraph (Fin n))(k:ℕ):Prop:=
 (∀i,i<n→ w[i]?=some true)∧w[n]?=some false∧(∀u v:Fin n,w[cl n u v]?=some (decide (G.Adj u v)))∧
  Tl (λ i↦w[i]?) (n+1+n*n) k
lemma Y8 {n:ℕ}(G:SimpleGraph (Fin n))(k:ℕ):Ch (graphCode G ++ unary k) n G k:=by
 classical
 obtain⟨M,hM,ha,hb⟩:∃M:List Bool,graphCode G=unary n ++ M∧M.length=n*n∧
   ∀u v:Fin n,M[u.val*n+ v.val]?=some (decide (G.Adj u v)):=by
  refine⟨(List.ofFn (λ u:Fin n↦List.ofFn (λ v:Fin n↦decide (G.Adj u v)))).flatten,?_,zw _ _,?_⟩
  ·unfold graphCode;congr!
  ·intro u v;have hn:0<n:=WF (QE _) v.2;have h1:=z4 u.2 v.2;have h2:u.val*n+ v.val<n*n:=by unfold cl at h1;omega
   rw[zB,List.getElem?_ofFn,WQ h2]
   have e1:(u.val*n+ v.val)/n=u:=by
    rw[QJ,Ws _ _ hn,Q5 v.2,QW]
   have e2:(u.val*n+ v.val)%n=v:=by
    rw[QJ,Nat.add_mul_mod_self_right,QF v.2]
   simp only[e1,e2,Fin.eta]
 rw[hM,Wr]
 obtain⟨a1,a2,a3⟩:=zaG n (M ++ unary k);obtain⟨b1,b2,b3⟩:=zaG k [];rw[Wx]at b1 b2 b3
 have c1:∀i,(unary n ++ (M ++ unary k))[n+1+n*n+ i]?=(unary k)[i]?:=by
  intro i;rw[show n+1+n*n+ i=n+1+(n*n+ i) by omega,a3,QU (by omega),ha]
  congr 1;omega
 refine⟨a1,a2,λ u v↦?_,λ i hi↦(c1 i).trans (b1 i hi),(c1 k).trans b2,?_⟩
 ·have h1:=z4 u.2 v.2;unfold cl at h1 ⊢;rw[show n+1+ u.val*n+ v.val=n+1+(u.val*n+ v.val) by omega,a3,Qs (by omega)]
  exact hb u v
 ·exact(c1 (k+1)).trans (by simpa using b3 0)
lemma zbv {w w':List Bool}{n k:ℕ}{G:SimpleGraph (Fin n)}(h:Ch w n G k)(h':Ch w' n G k):w=w':=by
 obtain⟨a1,a2,a3,a4,a5,a6⟩:=h;obtain⟨b1,b2,b3,b4,b5,b6⟩:=h';refine List.ext_getElem? (λ i↦?_)
 rcases Q0 i n with h1|rfl|h1
 ·rw[a1 i h1,b1 i h1]
 ·rw[a2,b2]
 rcases QY i (n+1+n*n) with h2|h2
 ·have h3:i - (n+1)<n*n:=by omega
  have hn:0<n:=Xd (by rintro rfl;omega)
  have h4:=Nat.div_add_mod' (i - (n+1)) n;have h5:i=cl n ((i - (n+1))/n) ((i - (n+1))%n):=by unfold cl;omega
  have c1:=a3 ⟨(i - (n+1))/n,QZ h3⟩ ⟨(i - (n+1))%n,Q8 _ hn⟩;have c2:=b3 ⟨(i - (n+1))/n,QZ h3⟩ ⟨(i - (n+1))%n,Q8 _ hn⟩;simp only[←h5]at c1 c2;rw[c1,c2]
 ·obtain⟨j,rfl⟩:=QG h2;rcases Q0 j k with h3|rfl|h3
  ·exact(a4 j h3).trans (b4 j h3).symm
  ·exact a5.trans b5.symm
  ·have c1:=Xt.1 a6;have c2:=Xt.1 b6;rw[Wc (by omega),Wc (by omega)]
lemma zaX (w:List Bool):stt w=ist (zs 2 w).length (λ i↦w[i]?):=by
 unfold stt ist;simp only[SS.mk.injEq,Qt,Xp];funext i;unfold zs;rcases QY i w.length with h|h
 ·rw[Qs (by simpa using h)];simp[h]
 ·rw[QU (by simpa using h),Wc h,Xy]
  split_ifs<;>rfl
/-! ## Membership and hardness for both starters -/

lemma language_inPSPACE (builderStarts:Bool): InPSPACE (language builderStarts):=by
 classical
 refine yX builderStarts _ (λ w↦?_)
 rw[zaX];have hL:=(zo 2 w).1;generalize (zs 2 w).length=L at hL;set lt:ℕ→Option Bool:=λ i↦w[i]? with hlt
 have hs:∀i,lt i≠none→ i+1<L:=by
  intro i hi
  have:i< w.length:=by
   by_contra h';exact hi (Wc (by omega))
  omega
 have hW:∀n (G:SimpleGraph (Fin n)) k,DiameterTwo G→ Ch w n G k→ Wd L lt n:=by
  rintro n G k ⟨⟨u,_⟩,_⟩ ⟨a1,a2,_⟩;exact⟨WF (QE _) u.2,a1,a2,hs⟩
 have ha:(∃s,Rc builderStarts (ist L lt) s∧s.pc = .hl false)→ w∉language builderStarts →
   ∃N a,((stp builderStarts)^[N] (ist L lt)).pc = .hl a∧(a=true↔w∈language builderStarts):=by
  rintro⟨s,⟨N,rfl⟩,h⟩ h'
  exact⟨N,false,h,by simp[h']⟩
 have he:w∈language builderStarts→∃(n:ℕ)(G:SimpleGraph (Fin n))(k:ℕ),Ch w n G k∧DiameterTwo G∧k≤n:=by
  rintro⟨n,k,G,h1,h2,h3⟩;exact⟨n,G,k,by rw[h1];exact Y8 G k,h2,zat G k _ _ _ h3⟩
 by_cases hw:∃n,Wd L lt n
 swap
 ·refine ha ⟨_,⟨2,rfl⟩,zbm hs hw⟩ (λ h↦?_)
  obtain⟨n,G,k,h1,h2,_⟩:=he h;exact hw ⟨n,hW n G k h2 h1⟩
 obtain⟨n,wd⟩:=hw
 have hn:=wd.hn;have hl:0<n*n:=W4 hn hn;have hb:cl n 0 0=n+1:=by unfold cl;omega
 have hd:w∈language builderStarts→∃(G:SimpleGraph (Fin n))(k:ℕ),Ch w n G k∧DiameterTwo G∧k≤n:=by
  intro h;obtain⟨n',G,k,h1,h2,h3⟩:=he h;have w':=hW n' G k h2 h1
  obtain rfl:n'=n:=by
   rcases Q0 n' n with h4|h4|h4
   ·have:=wd.ht _ h4;rw[w'.hf]at this;simp at this
   ·exact h4
   ·have:=w'.ht _ h4;rw[wd.hf]at this;simp at this
  exact⟨G,k,h1,h2,h3⟩
 have hi:=Rc.one (zas (bs:=builderStarts) wd)
 rcases zbe (bs:=builderStarts) wd (n*n-1) 0 0 hn hn (by omega) (λ v p _ _ h↦by
  rw[hb]at h;unfold cl at h;omega) with ⟨a1,r1⟩|⟨a1,s,r1,e1⟩
 swap
 ·refine ha ⟨s,hi.trans r1,e1⟩ (λ h↦?_)
  obtain⟨G,k,h1,_⟩:=hd h;refine a1 (λ v p hv hp↦?_)
  have:=h1.2.2.1 ⟨v,hv⟩ ⟨p,hp⟩;show w[cl n v p]?≠none;rw[this];simp
 let m:ℕ→ℕ→Bool:=λ u v↦decide (lt (cl n u v)=some true)
 have hm:∀u v,u<n→ v<n→ lt (cl n u v)=some (m u v):=by
  intro u v hu hv;have:=a1 u v hu hv;show lt (cl n u v)=some (decide (lt (cl n u v)=some true));rcases h:lt (cl n u v) with _|_|_
  ·exact absurd h this
  ·simp
  ·simp
 have hg:∀(G:SimpleGraph (Fin n)) k,Ch w n G k→∀u v:Fin n,m u v=true↔G.Adj u v:=by
  intro G k h u v;have h1:=hm u v u.2 v.2;have h2:lt (cl n u v)=some (decide (G.Adj u v)):=h.2.2.1 u v;rw[h2]at h1;rw[←Option.some.inj h1];simp
 rcases zbc (bs:=builderStarts) wd hm n 0 False (by omega) (λ i hi↦absurd hi (Nat.not_lt_zero _)) with ⟨k,hk,a2,r2⟩|⟨a2,s,r2,e2⟩
 swap
 ·refine ha ⟨s,(hi.trans r1).trans r2,e2⟩ (λ h↦?_)
  obtain⟨G,k,h1,_,h3⟩:=hd h;exact a2 ⟨k,h3,h1.2.2.2⟩
 have hh:n+1+n*n≤ L:=by have:=hs (n+1+n*n+ k) (by rw[a2.2.1];simp);omega
 have vd:Vd L lt n m k:=⟨hn,hh,hm,hk⟩
 rcases zbd (bs:=builderStarts) vd (n*n-1) 0 0 false hn hn (by omega) (λ v p _ _ h↦by
   rw[hb]at h;unfold cl at h;omega) (by
   refine Wn (by simp) ?_
   rintro⟨v,p,_,_,h,_⟩;rw[hb]at h;unfold cl at h;omega) with ⟨a3,r3⟩|⟨a3,s,r3,e3⟩
 swap
 ·refine ha ⟨s,((hi.trans r1).trans r2).trans r3,e3⟩ (λ h↦?_)
  obtain⟨G,k,h1,h2,_⟩:=hd h;exact a3 ((j1 m).2 ⟨G,hg G k h1,h2⟩)
 obtain⟨G,hG,hD⟩:=(j1 m).1 a3
 have l0:Lv n []:=⟨by simp,Xr⟩
 have hc:Ch w n G k:=by
  refine⟨wd.ht,wd.hf,λ u v↦?_,a2⟩
  refine(hm u v u.2 v.2).trans (congrArg some ?_);rw[Bool.eq_iff_iff,hG];simp
 have hj:w=graphCode G ++ unary k:=zbv hc (Y8 G k)
 obtain⟨r,r4,e4⟩:=dfs (bs:=builderStarts) vd n [] builderStarts l0 (by simp)
 have hf:(y5 []:Finset (Fin n))=∅:=by simp[y5]
 have e5:=zbU G hD m hG k n builderStarts [] l0 (by rw[hf];exact yr G)
 rw[hf]at e5;obtain⟨N,hN⟩:=(((hi.trans r1).trans r2).trans r3).trans r4;refine⟨N+1,r,?_,?_⟩
 ·rw[Qb,hN];exact zcm vd builderStarts r
 ·rw[e4,e5];have:=zF G k builderStarts;rw[←hj]at this;rw[this];exact⟨λ h↦⟨hD,h⟩,λ h↦h.2⟩
lemma language_hard (builderStarts:Bool): ∀K:Set (List Bool),InPSPACE K→ Reduces K (language builderStarts):=by
 rintro K ⟨M,C,d,hM⟩;cases builderStarts
 ·refine⟨zbb M C d 1,jF M C d 1,λ w↦?_⟩
  obtain⟨t,c,h1,h2,h3⟩:=hM w;rw[j6 M C d h1 h3,h2]
 ·refine⟨zbb M C d 0,jF M C d 0,λ w↦?_⟩
  obtain⟨t,c,h1,h2,h3⟩:=hM w;rw[j5 M C d h1 h3,h2]

end Prove2MeBuilderBlockerGeneralPosition.Proof_both_starters

open Prove2MeBuilderBlockerGeneralPosition.Proof_both_starters

theorem Prove2MeBuilderBlockerGeneralPosition.both_starters (builderStarts : Bool) : PSPACEComplete (language builderStarts) := by
 exact⟨language_inPSPACE builderStarts,language_hard builderStarts⟩
