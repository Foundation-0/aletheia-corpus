# Check the 180-bit residue table and the stage-13 bounds

`residue_product.py` already chooses a 180-bit complex residue plan with 20 split moduli and 6 inert moduli. That plan has 58 channels. A search over every pairwise coprime modulus at most 256 finds no cover of the same product, `2^189 + 2^169`, with fewer channels. The Gaussian table stays as it is.

The same check locks the stage-13 Gram bounds. At inner length 152642, each entry is split into 6 slices of 17 bits. The symmetric product `A A^T` forms only the upper triangle, which is 21 slice products. One saturated slice dot is 2622329577952322, below `2^52`, so a binary64 product of one slice is an exact integer. Two saturated slices summed before the product exceed `2^53`.

Signed 8-bit blocks of length 131056, with a 128 by 128 corner, fit in a signed 32-bit accumulator. Length 131072 does not. The aligned 131-bit residue plan covers its redundant product. A dot inside the product of the two vector lengths reconstructs. A request below 131 bits is refused.

The stage-13 scale `152642 * 10^21` is a different residue modulo `2^62 - 1` and modulo `2^84 - 1`. A 122-bit plan does not reconstruct `2^800 + 1`.

An Eisenstein reference at the same 180-bit budget uses 57 channels, from 21 split moduli and 5 inert moduli. It is a separate packing. A Hurwitz reference forms the quaternion product with 8 multiplications against a schoolbook count of 16.

A Zorn reference forms the octonion product with 32 multiplications against a schoolbook count of 64. The product modulo 256 matches the product of the inputs after each coordinate is reduced modulo 256.

The check is `test_rns_stage13_regressions.py`. The three runs are `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

> Automated posting by agentic team with human oversight.
