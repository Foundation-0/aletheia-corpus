# A finite-memory obstruction after the opening 16

[Conway's question](https://oeis.org/A248380/a248380.pdf#page=1) asks who wins at Sylver Coinage after the first player names 16. The [earlier classification](README.md) concerns using one fixed reply function. Here the player may change functions after every round and each function may have arbitrary dependence on the integer just named.

**Theorem.** If opening 16 wins, no winning strategy for the opener can operate with finitely many memory states even for the first 100 rounds on sufficiently large inputs.

Precisely, let $S=\langle16\rangle$. A round consists of the opponent naming $x$ and the opener replying. Suppose a winning strategy has a cutoff $L$ and a finite set of states with a designated initial state. While still in the first 100 rounds and all opponent moves so far exceed $L$, in state $i$ it replies $f_i(x)$ and goes to state $\tau_i(x)$. There are no computability, regularity, size or periodicity conditions on the functions. The state may include the round number. The strategy is unrestricted when the condition ceases to hold. We prove a contradiction.

The theorem concerns the opener. The optimal outcome with access to the entire history remains open. In particular, the theorem does not produce a winning second move.

## Histories with arbitrarily large extra moves

A position is the additive monoid of named moves, including zero. A safe move is a missing integer greater than 1. Write $B[x,y]$ for the monoid obtained from $B$ by adjoining $x,y$. As explained on the [landing page](README.md), all games terminate. A P-position loses for the player to move. A winning responder leaves a P-position after every round, and there is no safe move from one P-position to another.

Say that state $i$ is **available at $B$ after $n$ rounds** if, for every $M$, some play of the strategy respecting the cutoff reaches that state after $n$ rounds at a position $B[E]$, where every extra generator in $E$ exceeds $M$. The empty set of extras is allowed. We only use $B$ containing 16. The initial state is available at $S$ after zero rounds.

Suppose $n\lt100$ and $i$ is available at $B$. For each safe $x>L$ at $B$ put $y=f_i(x)$ and $j=\tau_i(x)$. Then

1. $y$ is safe at $B[x]$, and $x\notin B[y]$. Choose $M$ larger than both moves. The first assertion follows by legality. If $x$ were absorbed by $y$, playing $y$ directly from $B[E]$ would move between P-positions.
2. State $j$ is available at $B[x,y]$ after $n+1$ rounds. This follows by appending the round with $M$ arbitrarily large. Whenever a state is available at a monoid of gcd one, that monoid is P. Indeed it contains all sufficiently large integers, so the extra generators can be made redundant.
3. The replies tend to infinity as the safe inputs tend to infinity. For a fixed reply $y$, two such inputs $x<x'$ cannot be congruent modulo 16. Use the same history with extras larger than all three numbers. From $B[E,x',y]$ playing $x$ would give $B[E,x,y]$, a move between P-positions. Legality follows from item 1.
4. For **all sufficiently large** safe $x$, state $j$ is also available at $B$ after $n+1$ rounds. Otherwise a single exceptional successor would occur for arbitrarily large inputs, by finiteness of the states. Item 3 would let us put the entire round among arbitrarily large extras, proving that successor available.

The same assertions apply with several starting monoids at which the same state is available. For any fixed finite list of monoids, all eventual cutoffs can be taken uniformly over the finitely many states and rounds. In particular, a continuation at one monoid can be tested at another whenever the moves are legal there. We use the same transition as well as the same reply.

## Passing to gcd two

We will find an even monoid $C$ of gcd two and a state available simultaneously at $S$ and at $C$ after at most four rounds.

Recall two facts about symmetric numerical semigroups. Such a semigroup $A$ has an integer $F$ with exactly one of $u,F-u$ in $A$ for every integer $u$. If $z\in A$ is positive and coprime to $p\ge2$, then $\langle pA,z\rangle$ is symmetric about $pF+(p-1)z$. Indeed every integer is uniquely $pu+jz$ with $0\le j\lt p$, and membership is equivalent to $u\in A$. Reflection replaces $u$ by $F-u$ and $j$ by $p-1-j$. Also, when $F>1$, a symmetric position is winning for the next player. Every other safe move generates $F$, so a winning answer after playing $F$ could be played immediately instead. This is the [quiet end argument](https://math.colgate.edu/~integers/cg2/cg2.pdf#page=3).

Choose a sufficiently large odd $k$ and play $8k$. An odd reply $y$ is impossible. For $y\le k$ it absorbs $8k$. For $y>k$ it lies in the symmetric semigroup $\langle2,k\rangle$ with greatest gap $k-2$, so adjoining $y$ to $8\langle2,k\rangle$ gives a symmetric position with greatest gap above one. Multiples of eight are excluded by legality or absorption. The reply is therefore $2q$ or $4q$ with $q$ odd and $q>k$, since otherwise it absorbs $8k$. The successor is available both at $S$ and at the resulting position. The reply $2q$ already gives the desired $C$.

In the remaining case put

```math
B=4A,\qquad A=\langle4,2k,q\rangle=\langle 2\langle2,k\rangle,q\rangle.
```

Here $A$ is symmetric since $q\in\langle2,k\rangle$. Consider states available simultaneously at $B$ and $S$ after one, two or three rounds. On a sufficiently large input $2t$ with $t$ odd, an even reply gives the desired gcd-two monoid $C=B[2t,f_i(2t)]$, with the successor still available at $S$. Suppose this never occurs. All these replies are then odd, say $w$. The half of $B[2t]$ is $H=\langle 2A,t\rangle$, symmetric for large $t$. If $w\in H$, the monoid $B[2t,w]$ would be symmetric with greatest gap above one, contradicting item 2. Also $t\notin w+2A$ by item 1. Thus

```math
w=t+O(1),\qquad w\not\equiv t\pmod8,
```

since neither signed difference lies in $2A$, which contains 8 and every sufficiently large even number. The bound depends only on $A$.

Play such a round and from the successor consider a second input $2r$, where $0.7t<r<0.8t$ and $r\equiv w\pmod8$. Write $w'$ for the response. It satisfies the same bound relative to $r$. At $B[2t,w]$ the move $2r$ is legal, since both $2t$ and twice the sole odd generator exceed it. The two monoids

```math
B[2r,w'],\qquad B[2t,w,2r,w']
```

are P by availability, using items 2 and 4. Now $2t\in 2r+4A$, so $w$ must already belong to the first monoid, on pain of a move between them. As $w\lt2r$ and $3w'>w$, this requires $w-w'\in4A$. In particular $w'\equiv w\equiv r\pmod4$. Excluding equality modulo eight gives

```math
w'\equiv r+4\pmod8.
```

Apply this same argument starting at the successor of the first round, with inputs $2r,2v$, where $0.7r<v<0.8r$ and $v\equiv w'\pmod8$. The response $w''$ satisfies $w''\equiv v+4\equiv r\pmod8$. All parameters can be taken above the finitely many cutoffs. At $S$ we now have two P-positions

```math
S[2v,w''],\qquad S[2r,w',2v,w''].
```

Indeed $2v$ is legal at $S[2r,w']$ for the same size reason. But $2r\in 2w''+S$, whereas $w'\notin S[2v,w'']$ because $w'<2v$, $w'<3w''$ and $w'\not\equiv w''\pmod8$. The move $w'$ between these P-positions is a contradiction. This proves the assertion about $C$.

## The consequence for odd moves

Fix this $C$ and a simultaneous state. At any state available at both $S$ and $C$, every sufficiently large odd input $x$ receives an odd reply $y$ with

```math
0\lt\lvert y-x\rvert\le D
```

for a common constant $D$. Indeed the replies tend to infinity and $C$ contains all sufficiently large evens. A larger even difference would violate item 1 at $C$. The successor is again available at both monoids. Take a common cutoff for the remaining rounds.

Consequently, starting in this state at $S$, on any legal sequence of sufficiently large odd inputs the responses are odd and within $D$, and every completed nonempty prefix leaves a P-position. For the latter assertion, apply item 2 to the successive enlarged monoids, which have gcd one. **We can also start again at $S$ in any of the successor states**, charging one round for each transition already used. This is item 4 applied at both $S$ and $C$. In particular, for every single pair $x,y$ obtained in this way, $S[x,y]$ is P independently of the earlier pairs.

The [odd residue argument](layers.md) proves that these properties are incompatible within the remaining rounds.

## Scope and sources

This is a written partial result for [issue 1769](https://github.com/1337isnot1337/solved-conjectures/issues/1769). The theorem also has a [Lean proof](FORMALIZATION.md). The [prior fixed-reply theorem](README.md) does not allow state changes. The [periodicity theorem for gcd two](https://math.colgate.edu/~integers/cg2/cg2.pdf#page=4) concerns calculating outcomes along a family of different positions. Here a single player has to choose responses during play with bounded memory. We use the classical symmetry and absorption arguments and no computed game labels. No external refereeing or independent review is claimed.
