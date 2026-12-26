# The Hamilton Khaki Field Murph Conjecture

[Paper, Sections 4–8](../paper/murph-conjecture.pdf) · [Lean statement](../Formality/Conjecture.lean) · [Verification scope](verification.md)

The name **Murph Conjecture** denotes the statement $\Psi_B$ below. The three lamps are the mechanism for dividing a consistency principle. The proposed separation is about shortest proofs. The finite examples of incompatible languages motivate the problem but do not imply it.

The [Murph-versus-team question](murph-vs-team.md) compares two ordinary direct proof systems. The length clause below implies a negative answer to that question for each sound public checker.

## The presentation

Let $B=\mathrm{ZFC}$ and begin with $T=B$. Fix the calculus, binary coding, first-match enumeration, diagonalization, machine implementation and local compiler before choosing a checker. Section 5 describes the conventions. The assertion $\Psi_T(\mathcal K)$ is relative to that fixed presentation $\mathcal K$, suppressed below. All theories share the same unpadded proof format.

A public checker $Q(A,p)$ is a polynomially clocked deterministic program on a Boolean formula and a proof word. Put

$$
\mathrm{Sound}(Q)=\forall A,p\,\bigl(Q(A,p)=1\to\mathrm{Taut}(A)\bigr).
$$

Here $\mathrm{Taut}(A)$ means that the formula is well formed and true under every assignment. Soundness allows incomplete checkers. Define

$$
R=T+\mathrm{Sound}(Q),\qquad Y=R+\mathrm{Con}(R),\qquad Z=Y+\mathrm{Con}(Y).
$$

In a fixed order search for a $Y$-proof of one of three sentences $H_i$. Let $E_i$ say that the first successful pair of proof word and index has index $i$. The parameterized diagonal lemma gives $H_i=\neg E_i$. Grant participant $i$ the principle $\rho_i=(\Box_Y H_i\to H_i)$. Define

$$
V_i=Y+\{\rho_j:j\ne i\},\qquad U=Y+\rho_1+\rho_2+\rho_3.
$$

The pair $V_i$ omits $i$. Section 4 proves that $U$ and $Z$ have the same consequences.

## The certificate

$P_V(A,p)$ checks an ordinary proof in $V$ of the arithmetic assertion that $A$ is a tautology. A circuit $C$ describes the computation table of $P_Y$ on $A$ and a candidate proof. As specified in §5.1, the circuit has an unpadded topological list of $s$ records including all address wires and outputs, with binary backward references and at most two inputs per gate. Its encoding uses $O(s\log(s+2))$ bits. A Boolean formula $\mathrm{Local}_Y(A,C)$ expresses that no address violates any local condition. A certificate $w$ pairs this circuit with a proof $\delta$.

$$
J_{T,Q}(A,w)=P_R(\mathrm{Local}_Y(A,C),\delta),\qquad
m=|A|+2|C|+1+|\delta|.
$$

Each circuit bit has a leading one, a zero ends the field and the remaining bits are the proof. Theorem 5.3 establishes the polynomial translation from this format to an ordinary joint proof. The definition imposes no bound on how long it takes to find the certificate.

## The two obligations

The sentence $D_{T,Q}$ is

$$
\begin{aligned}
\forall k\ge1\ \exists A,w\quad
&\mathrm{Taut}(A)\land J_{T,Q}(A,w)=1\\
&{}\land\forall i\in\{1,2,3\}\ \forall p\quad
\bigl(P_{V_i}(A,p)=1\to |A|+|p|>(m+2)^k\bigr).
\end{aligned}
$$

The same $A,w$ must work against all pairs. In the second obligation the joint theory must prove this entire sentence, with its universal quantifier over $k$.

$$
\Psi_T=\forall Q\left(\mathrm{Sound}(Q)\to
\left[D_{T,Q}\land\mathrm{Prov}_{U_{T,Q}}(\ulcorner D_{T,Q}\urcorner)\right]\right).
$$

**Conjecture 6.2** asserts $\Psi_B$. In Lean the [syntax tree and semantics](../Formality/Syntax.lean) are distinct from the [external length comparison](../Formality/Gap.lean). The theorem `gap_exact` proves that the two definitions agree for every interpretation of the verifier symbols.

## The robust version

For an ordinary program $e$, $\mathrm{Tot}(e)$ says that it halts on every input. Let $B_e=B+\mathrm{Tot}(\bar e)$. Rebuild all the theories for this extension.

$$
\Omega_B=\Psi_B\land\forall e\,\bigl(\mathrm{Tot}(e)\to\Psi_{B_e}\bigr).
$$

**Conjecture 8.1** asserts $\Omega_B$. Theorem 8.2 derives the conditional nonconverse for this strengthening. No such strictness claim is made for the original version.

