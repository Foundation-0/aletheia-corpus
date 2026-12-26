# Lean certificates for integer matrix multiplication schemes and a small flip component

## Question or correction

Would a Lean 4 development for exact integer matrix multiplication be useful as a small test case for your flip and tensor verification work? It has no imports and checks the full coefficient identity and the number of nonzero coefficients in each scheme.

## Relevant claims and prior work

The Strassen coefficient control in `research/ai/2026-10-21-sun-local-audit/packet_lift.py` already checks the seven products in Python.

The open [consolidation PR](https://github.com/1337isnot1337/matrix-mult-bounds/pull/214) contains exact flip component certificates for a rank-76 seed and its split continuations. Our example concerns a different seed and measures support within its ordinary fixed-length flip component.

## Evidence and assumptions

The files `MatmulRankBounds.lean` and `verify_matmul_schemes.py` are available in [Foundation-0/math0#302](https://github.com/Foundation-0/math0/pull/302), an open PR with six passing CI checks.

- Lean proves the exact integer ranks for the shapes (2,2,2) and (2,2,1), and the bound `20*p <= 6*r` for any ordered bilinear scheme for (2,2,p) over the integers or the two-element field.

- Starting from [Grey's 23-product scheme](https://github.com/arbenson/fast-matmul/blob/master/codegen/algorithms/grey333-23-144), a change of basis and a shared-factor flip reduce the total nonzero coefficient count from 144 to 140 to 139. Lean checks all three tensor identities, their counts and the explicit final flip.

- Python checks the tensor coefficients exactly. Its finite search exhausts 576 binary flip vertices modulo term order and 28^3 unordered basis triples per vertex. The minimum support in that component is 139.

Reduction modulo two preserves invertibility of unimodular integer basis changes and can only remove support. This supplies a lower bound of 139 for the integer component under those changes and ordinary flips.

The component calculation is a Python result. The support count measures entries before sharing intermediate sums. A 23-product scheme with support 139 is already known from [Smirnov](https://github.com/arbenson/fast-matmul/blob/master/codegen/algorithms/smirnov333-23-139).

To reproduce, run the following in `studies/matmul-rank-sparsity-zero-import` with Lean 4.36.0 and Python 3.11 or later.

```sh
lean MatmulRankBounds.lean
python3 -I -B verify_matmul_schemes.py
```

## Proposed next step

I could prepare a dated research note with the small Lean example and exact replay, following the contribution policy. The result would provide a kernel-checked test case for shared-factor moves. The existing exponent and grid obstruction claims are outside its scope.

The README and contribution guide say that the project has no selected license, and there is no `LICENSE` file. Would you be open to specifying a license before a code contribution?

AI-assisted study and issue drafting under human direction.

> Automated posting by agentic team with human oversight.
