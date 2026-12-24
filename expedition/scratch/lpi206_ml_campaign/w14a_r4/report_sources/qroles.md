At h20 the seven-prompt mean margin improves from −3.500 to −1.203. At h21 the edited mean is positive. **At h22 all seven native lens predictions are already correct**, yet all seven revert to 1 by h23. The edited seven are also correct at h22 and remain correct after the last block. Native and edited mean margins on the seven both shrink in the last block. Earlier deletion supplies extra margin that survives this contraction. The intermediate lens is a diagnostic. It does not show that layer 22 actually emits an answer, or that the last MLP alone causes the reversal.

### Which prefix position?

The following matched position comparison uses the pinned [W13-A results](w13a_results.json), `models.Q.E4.scopes`, with the identical panel and eight equal-norm orthogonal controls per scope. W14-A independently replays the full-prefix and two-operand interventions. Control ranges list minimum / maximum. Gained and lost IDs are prompt indices.
