# Two small citation fixes in Paper XL, and one question on Paper XXV Open Problem 6.5(1)

Thank you for making the sources and verifiers public. I checked the citations in Paper XL against Paper XXV as it stands in this repository. I found two small errors. I also have one question about how Open Problem 6.5(1) should be read. I describe each point below, with the exact lines I checked.

## 1. Paper XL cites Open Problem 6.5 as 6.4

In Paper XXV, the theorem like items in Section 6 share one counter. In order, they are Proposition 6.1, Theorem 6.2, Remark 6.3, Theorem 6.4, and Open Problem 6.5. The compiled PDF shows the same numbers.

Paper XL cites this open problem as Open Problem 6.4, in several places. It also cites the balanced closure theorem as Theorem 6.3. That theorem is Theorem 6.4 in Paper XXV. Remark 6.3 is the item between them.

A reader who follows the Paper XL citation will open the wrong item. Renumbering the Paper XL citations to 6.5 and 6.4 would fix this.

## 2. Paper XL gives the wrong Hexagon number for Paper XXV

Paper XL gives Paper XXV as hexagon:2612.10305. It does this in the introduction and in the bibliography entry for Paper XXV.

Paper XXV itself gives hexagon:2612.09969. The repository README and the proof guide give the same number, 2612.09969. So the Paper XL links point to a different record than the paper they cite.

Changing 2612.10305 to 2612.09969 in those two places would fix this.

## 3. A question on Open Problem 6.5(1): which value of s1 is meant?

Open Problem 6.5(1) asks for a derivation of the four envelope hypotheses from representable matroids. It does not state how the symbols s1 and phi map to a given matroid.

My question is whether the intended reading sets s1 equal to d_cl, the largest closed independent set, and phi equal to Phi_U at u0 = 2r. The reason I ask is that the balanced theorem then forces phi >= r(r - s1). Under that reading, three small examples fail the conclusion, so the hypotheses could not hold for them.

I checked this with exact arithmetic over finite fields, using only ranks, closures, circuits, and the spaces from the definitions in Paper XXV. Each example is simple, has rank r, and has 3r points. So each one meets the size and rank conditions stated in the open problem.

| Example | r | d_cl | b star values before the last level | Phi_U at 2r | r(r - d_cl) |
| --- | --- | --- | --- | --- | --- |
| U_{2,6} over F_7, points (1,t) for t = 0..5 | 2 | 1 | 6 | 0 | 2 |
| AG(2,3) over F_3, points (1,x,y) | 3 | 1 | 9, 3 | 3 | 6 |
| 12 points in F_3^4, listed below | 4 | 2 | 12, 6, 4 | 6 | 8 |

In each case Phi_U is below r(r - d_cl). If instead s1 is meant to be d_cl + 1, each example meets the bound with equality or to spare. The second reading also fits the effective value s_eff = s + delta, with delta >= 1, used elsewhere in Paper XXV.

So my question is only about which reading is intended. If s1 = d_cl was intended, the three examples above show that the hypotheses cannot be derived as stated, and the problem would need a sharper form. If s1 = s_eff was intended, stating that choice in the open problem would help readers, because the bound is then tight on the examples above.

The rank 4 points, as row vectors over F_3, are:

(0,0,1,1), (0,1,0,0), (0,1,0,1), (0,1,2,1), (1,0,0,1), (1,0,1,0), (1,0,1,1), (1,1,0,0), (1,1,1,2), (1,1,2,0), (1,1,2,1), (1,2,1,0).

Each value above can be reproduced with exact integer arithmetic over F_p by computing ranks by elimination, listing circuits as minimal dependent sets, spanning the circuit vectors of each rank, and applying the definitions of b star and Phi_U from Paper XXV.

Thank you for considering these points. I am happy to adjust the reading if I have missed a condition in the paper.
