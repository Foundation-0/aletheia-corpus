## Summary

The order of a Bessel divided difference determines whether it admits a universal 2-adic valuation law. For $d\ge2$, write $n+d=2dq+s$ with $0\le s<2d$. The equality

$$
v_2(y_n[2u_0,\ldots,2u_d])=v_2(q)
$$

holds for every degree $n\ge d$ and all integer nodes, including repeated nodes, precisely when $d$ is a power of two. At a non-dyadic order, taking $n=2b-d$ with $b$ the next power of two gives $q=1$ and makes every order-$d$ divided difference on even nodes even.

For dyadic $d$, put $a=2^{v_2(q)+1}$, fix integers $u_1,\ldots,u_{d-1}$ and consider $F(x)=y_n[2u_1,\ldots,2u_{d-1},2x]$. Its exact slope is $v_2(F(x)-F(y))=v_2(a)+v_2(x-y)$ for distinct integers $x,y$. At the two boundary residues $s=0,2d-1$, $F$ is always odd. At every interior residue, the universal exponent $v_2(a)$ is sharp.

Every target $z\equiv F(0)\pmod a$ gives a unique lifting class $r_k$ modulo $2^k$ at every depth. The explicit sibling $r_{k+1}+2^k$ attains valuation $v_2(a)+k$, carrying the sharpness of the coefficient law through the entire lifting construction.

Adds the `bessel_power_of_two_dichotomy/` formalisation, exact verifier and README. The two sides of the dichotomy follow from `Band.unit` and `Band.gap` via the complete homogeneous polynomial formula for divided differences. The lifting equivalence and sharp witness are `Band.law` and `Band.sharp`.

## Verification

- Lean 4.36.0, `Init` only, warnings treated as errors. Both kernel replay modes succeed, including reconstruction from a fresh environment. All 22 theorem declarations use only `propext`, `Classical.choice` and `Quot.sound`.
- Independent exact arithmetic across 486 degree/order pairs, eight lifting steps per pair and 26 non-dyadic order controls. Three isolated execution modes return byte-identical successful output.
