# Proposed wording for `docs/paper.qmd`

## Line 79

Persistent state adds no information about $X$ given $Y$ when it is computed from $Y$ and randomness that is independent of $X$ given $Y$. Data from another session that enter outside $Y$ are accounted for through $E$.

## Lines 214 and 215

The bounds of Sections 1–3 apply. Exceeding the Bayes accuracy attainable from the full input $Y$ requires a witness (channel $E$) that carries information about the target conditional on $Y$.

In the next bullet, call the companion theorem's $\mathsf{C}$ condition “certifiability given context” and scope the verifier's claim to the supplied context.

## Line 394

Prompt-driven updates remain a closed function of $(Y_{\text{train}}, Y_{\text{prompt}}, R)$ across sessions if any carried state was computed from data already in $Y$ and the randomness $R$ used across sessions satisfies $I(X; R \mid Y) = 0$ (A13, A2, and A1). Additional data from another session enter through $E$.
