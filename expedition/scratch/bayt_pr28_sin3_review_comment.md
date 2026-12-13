One algebraic correction for the Scope Boundaries paragraph: $\sin(3^\circ)$ is not transcendental.

$\sin(3^\circ)=\sin(18^\circ-15^\circ)=\sin18^\circ\cos15^\circ-\cos18^\circ\sin15^\circ$ with $\sin18^\circ=(\sqrt5-1)/4$, $\cos18^\circ=\sqrt{10+2\sqrt5}/4$, $\sin15^\circ=(\sqrt6-\sqrt2)/4$ and $\cos15^\circ=(\sqrt6+\sqrt2)/4$, so $\sin(3^\circ)$ is algebraic and expressible in nested quadratic radicals. Its minimal polynomial over $\mathbb{Q}$ is

$$65536x^{16}-262144x^{14}+430080x^{12}-372736x^{10}+182784x^8-50176x^6+7040x^4-384x^2+1,$$

degree 16. The polynomial is even, $P(x)=Q(x^2)$ with $Q$ irreducible of degree 8, so $\sin^2(3^\circ)$ is the degree-8 number.

al-Kāshī's $\sin(1^\circ)$ is algebraic too: $\sin(1^\circ)=\cos(2\pi\cdot89/360)$ with $89$ coprime to $360$, hence of degree $\varphi(360)/2=48$ over $\mathbb{Q}$. It is not constructible with straightedge and compass because 48 is not a power of 2, which is exactly why the cubic fixed-point iteration is needed. That is a constructibility boundary, not transcendence.

Verified in exact $\mathbb{Q}$ arithmetic in the tower $\mathbb{Q}(\sqrt2,\sqrt3,\sqrt5,\sqrt{10+2\sqrt5})$: the Chebyshev identities $\sin(30\cdot3^\circ)=1$ and $\cos(15\cdot3^\circ)=\sqrt2/2$ hold, $P(\sin3^\circ)=0$, the powers $1,\sin3^\circ,\ldots,\sin^{15}3^\circ$ are linearly independent over $\mathbb{Q}$, and the README bracket $[52335956242,52335956244]/10^{12}$ isolates the root by an exact sign change with $P'<0$ throughout.

Suggested replacement wording: identifying the radical expression with the algebraic number $\sin(3^\circ)$ (degree 16 over $\mathbb{Q}$, constructible via $18^\circ-15^\circ$) and the fixed point of $T_{\sin(3^\circ)/4,\,3/4}$ with the algebraic number $\sin(1^\circ)$ (degree 48 over $\mathbb{Q}$, not constructible by straightedge and compass) relies on standard trigonometric identities outside the Lean kernel.
