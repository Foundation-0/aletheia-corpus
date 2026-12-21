# SOP-27 why-peel: Budnitz incidence and boundary

| Claim | T1: premise | T2: comparison | T3: intervention | T4: certificate and boundary |
|---|---|---|---|---|
| Matching nullity at k=5 | a=(k-5)/(k-1)=0 | For k≥6, a>0 removes one edge-kernel direction when r>0; nullity is max(0,r-1). | At k=5 the shift disappears: each of r matching edges contributes one kernel direction. | PASS within the matching family: equality shifts from full r=2 or omit-one r=0,1 to full r=1 or omit-one r=0. Non-matching deletions and reducedness at k=5: OPEN_BOUNDARY. |
| Haynsworth versus Kron | J-I has inertia (1,0,k-1). | Ordinary positive-Laplacian Kron/DtN requires different sign and positivity hypotheses. | Compute the rational adjacency Schur complement. | Indefinite Haynsworth additivity PASS; unchanged positive-Laplacian transfer FAIL. |
| Conway-99 Order-10 feasibility | A reported numerical residual measures approximate feasibility. | Strict rational primal feasibility requires an exact feasible point and positive margins. | Request exact rational primal witness and margin; independently replay the named companion bundle. | FALSE_BEDROCK_SUSPECT for conflating residual with exact feasibility; companion bundle replay OPEN_BOUNDARY. No assertion that the published duals are wrong. |
| Novel k≥6 Lean classification | Jacob Budnitz's reduced-graphs manuscript reports an existing Lean proof for k≥6. | Independent algebraic kernel proofs and finite exact checks have different scope. | Credit upstream and request its Lean sources and axiom report for comparison. | FALSE_BEDROCK_SUSPECT for a novelty claim without upstream comparison. |

Source: [collaboration brief](REPORT_W16B_BUDNITZ_COLLAB_BRIEF.md); [Budnitz manuscript](https://jacobbudnitz.com/mathematics/reduced-graphs-attaining-inertia-equality/). Finite exact checks do not establish the full graph classification.
