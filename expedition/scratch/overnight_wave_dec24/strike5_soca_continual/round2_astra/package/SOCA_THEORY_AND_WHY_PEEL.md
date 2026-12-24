# What the filter protects

An old example can change in two ways. A layer can change how it handles the same input, or an earlier layer can change that input. Schur-Orthogonal Continual Adapters (SOCA) use a small summary of the inputs to reduce the first effect. A rank planner tries to limit the second. The two claims need different tests.

## Which weight changes leave an old example alone?

Stack the old inputs as rows of $X$ and let $C=X^T X/N$. At fixed input, changing a linear map by $D$ changes the mean squared output by

$$
d_C(D)=\|DX^T\|_F^2/N=\mathrm{tr}(D C D^T).
$$

For squared loss with target map $W_*$, the change in loss is the gradient inner product with $D$ plus $d_C(D)/2$. For any downstream computation that only sees these outputs, $DC=0$ preserves them exactly. This follows from $d_C(D)=0$. It does require the old inputs to stay fixed.

If two features always occur together, their difference has zero variance. A diagonal penalty cannot distinguish that difference from their sum. The rational example gives drift $5/8$ for one diagonal penalty and zero for hard projection. It refutes a universal guarantee. The experiment measures which method wins at finite training budget.

A second trap appears in adaptive optimisers. If $P$ is a hard nullspace projector, a diagonal rescaling $H$ can make $(GP)H$ leave the nullspace. The witness has drift $13/8$. Applying $P$ to the right factor in every forward pass keeps the represented update in the nullspace in exact arithmetic. A positive ridge allows leakage.

The metric inner product $\mathrm{tr}(D_1 C D_2^T)$ is zero when $D_2 C=0$. Its normalised cosine is then undefined because the second norm vanishes. The rational test with “cosine” in its label checks the numerator. The benchmark requires nonzero norms.

## Why the Schur complement appears

Factor $C=\Phi^T\Phi$. Eliminating the old block $\Phi\Phi^T+\alpha I$ in a joint Gram matrix with new features $\Psi$ leaves $\Psi S\Psi^T$, where

$$
S=I-\Phi^T(\Phi\Phi^T+\alpha I)^{-1}\Phi
 =\alpha(C+\alpha I)^{-1}.
$$

Multiplying by $C+\alpha I$ verifies the identity for $\alpha>0$. At zero ridge take the limit or use the pseudoinverse. Nonzero cross-covariance decreases the trace but need not decrease every direction strictly. For rows $(1,1,0)$ and $(1,0,1)$, the hard residual is $2-1/2=3/2$.

In eigenvector $u_i$ the soft filter has gain $\alpha/(\sigma_i+\alpha)$. It is invertible, so it removes no directions exactly. For raw update $M$,

$$
d_C(MS)=\sum_i\frac{\sigma_i\alpha^2}{(\sigma_i+\alpha)^2}\|Mu_i\|^2
\leq \frac{\alpha}{4}\|M\|_F^2.
$$

The inequality follows from $(\sigma_i-\alpha)^2\geq0$. Equality holds for updates supported at $\sigma_i=\alpha$. This bounds a fixed raw update. Training can increase its norm. A hard filter runs out of directions when the union of old spans fills the input space. Adding individual ranks can double count overlapping directions.

## What changes when memory is limited?

Each input tap stores $k$ eigenvectors and eigenvalues and the average discarded eigenvalue $\rho$. At the next task we reconstruct $U\,\mathrm{diag}(\sigma_i-\rho)U^T+\rho I$ and add the new input Gram. This preserves trace in exact arithmetic. Compression loses information about the discarded directions. Later eigenpairs can differ from those of the full history.

The actual forward filter leaves the whole discarded space open. It uses $S_k=I-U\,\mathrm{diag}(\sigma_i/(\sigma_i+\alpha))U^T$ with $\alpha=0.02\,\mathrm{tr}(C)/d$ subject to a numerical floor. For the matrix **just compressed**, a valid coefficient in the drift bound is $\max(\alpha/4,\sigma_{k+1})$. The tail mean cannot replace its maximum in that claim.

For example, keep one direction of $\mathrm{diag}(10,8,0,0)$. The tail mean is $8/3$ and a unit update on the second coordinate has drift 8. The primary planner uses the mean as a heuristic. The secondary run substitutes the largest discarded value. Neither quantity certifies an arbitrary earlier task after repeated compression.

For current Gram $C_B$, $\kappa=\mathrm{tr}(S_k C_B)/\mathrm{tr}(C_B)$ measures overlap with the open directions. The energy after filtering would use $S_k^2$. These coincide for a hard projector. The benchmark uses the first expression.

## What can a rank schedule optimise?

Write the old input as $h$ and its change as $e$. The change before the activation is exactly

$$
(W+D)(h+e)-Wh = Dh + We + De.
$$

The last term survives even if $Dh=0$. In the two-layer ReLU example, $e=(0,1)$ gives $We=(1,1)$ and $De=(2,1)$. The one-step norm bound is tight at 5. Unrolling the looser bound gives 10. If every layer has zero direct error on the old inputs, induction from $e=0$ gives zero total error.

For a feedforward block with activation Lipschitz constant $L$, the incoming error multiplier is at most $L(\|W\|+\|D\|)$, plus one for an identity skip. Products of these multipliers bound the propagation of local errors. The benchmark uses a depth weight from 1.8 down to 1. It does not estimate those operator norms for attention or normalisation.

Average $\kappa$ and the risk coefficient divided by the mean eigenvalue over a layer's distinct taps. Divide each series by its layer mean to get $k_i,m_i$. For relative rank $x_i=r_i/8$ and depth weight $g_i=1.8^{(L-1-i)/(L-1)}$ with zero-based layer index $i$, the benchmark minimises

$$
\sum_i(0.35 g_i m_i x_i-k_i\sqrt{x_i})
+\sum_{i>0}0.15 g_i m_{i-1}\sqrt{x_{i-1}x_i}.
$$

The state is layer, spent rank and last rank. For each next rank keep the lowest cost reaching the new state, then trace back from total rank $8L$. Every continuation of a state has the same added cost, so discarding more expensive prefixes preserves the optimum. This is optimal for that score. The score is a hypothesis about loss.

The exact script enumerates 4,096 schedules, 336 feasible, on a separate rational cost table. The coupled optimum costs -199, uniform costs -64 and the uncoupled plan scores -197 when evaluated with coupling. The CPU tests also compare the actual floating-point planner with exhaustive search. The routing example in the rational script is a separate construction. No benchmark arm uses it.
