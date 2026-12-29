import OreStrong
open OreStrong
-- spot evaluation of the parametric family (compiled evaluation, sanity only)
#eval (List.range 14).map fun t => let t := t+4; (t, ore (Ltheta t), (Ltheta t).length, 2*(t*t/4), simpleB (Ltheta t), bipartiteB (Ltheta t) (LthetaSide t))
#eval (List.range 5).map fun t => let E := Ltheta (t+4); let k := (t+4)*(t+4)/4
  let col := E.map (fun e => LColor 1 1 ((t+4)/2-1) ((t+5)/2-1) e.1 e.2)
  (checkColoring E k col, noThreeFreeB E, checkColoring E (k-1) col)
#eval let E := L 2 1 3 2; (ore E, E.length, checkColoring E 15 (E.map fun e => LColor 2 1 3 2 e.1 e.2), E.map fun e => LColor 2 1 3 2 e.1 e.2)
-- the covering hypotheses cannot be met by a non-injective local map: C4 -> path is not a cover
example : ¬ IsCover [(0,1),(1,2),(2,3),(3,0)] [(0,1),(1,2)] (fun v => if v = 3 then 1 else v) := by
  intro h; exact absurd (h.inj 0 1 3 (Or.inl (by decide)) (Or.inr (by decide)) (by decide)) (by decide)
