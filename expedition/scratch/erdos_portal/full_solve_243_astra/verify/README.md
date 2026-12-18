# Scope of the finite checks

These checks concern two specific steps in the paper proofs. They cannot decide whether an orbit survives infinitely many steps.

- The 48 positive local records prescribe increments $b,c,c$ and an odd prime $p$ coprime to $bc(b+c)$. Two flags specify whether the three increments can occur modulo $p$ starting at height $-b$ and at height $-b-c$, respectively. The first flag tests the change, the second tests the next equal increment. All four possible flag pairs occur. The 48 paired negative records flip one or both flags.
- The 24 positive height records prescribe $u,v,w,z$ and a rational number. They check the four-height formula for $\delta_n$ in [the recursion argument](../construct/FINITELIBRARY.md), including the $u^2$ divisor. The 24 negative records alter the claimed rational by changing its numerator. Some changes preserve the divisor condition, so testing divisibility alone would accept bad records.

[enumerate.py](enumerate.py) exhausts possible clearing denominators and multipliers in a finite field by the actual state update. It computes the height expression from three rational ratios and two centered constants. [characters.py](characters.py) uses Euler's criterion on the product and discriminants, and an independent direct expression in four integers. They share only [the input cases](cases.txt), the specified output format, and standard library facilities. Neither imports the other.

Run the following in this directory.

~~~sh
timeout -k 5 60 bash run.sh
~~~

The runner wraps each interpreter with its own timeout. It compares every emitted result byte for byte between the two programs and across the three modes, then records the digest and counts in standard output. See [parity.log](parity.log).
