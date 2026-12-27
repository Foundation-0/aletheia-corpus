# mixed-radix-ir

Repro and lowering benchmark for the 36-step `permute` + `reshape` movement test (`N = 933120 = 2^8 * 3^6 * 5`).

## Why view algebra cannot collapse it

Over pure `2^k` shapes, any chain of `permute` and `reshape` closes as a bit-permutation matrix (`GF(2)` linear layout), so 36 steps fold into one.

Here, `permute(%a, %pa)` and `%b` (as well as `permute(%b, %pb)` and `%a`) share no intermediate suffix strides; their stride boundaries intersect only at `{1, 933120}`. Reshaping row-major indices across coprime radices `{2, 3, 5}` propagates carries across digits:

- 1 round (`%x0 -> %x2`) has 16 cycles, max cycle `396,182`, and permutation order `39,384,584,952,099,721,053,720`.
- Zero modular or quotient invariants exist across all 124 proper divisors of `933,120`.
- Packed `%x36` (`116,640` bytes) compresses to `116,686` bytes under `zlib -9`.

## Lowering benchmark (`int32`, single thread, `clang -O3`)

Fusing all 36 unmergeable views into a single kernel forces ~500 integer `div`/`mod` operations per element. Realizing movement ops breaks the carry chain (`reshape` becomes a no-op on contiguous memory and `permute` uses strided pointer increments with `0` `div`/`mod`), and detecting the tandem repeat `W^18` reduces the 36 permutes to 2 permutes + 5 flat index gathers via binary exponentiation (`T^18 = T^2 o T^16`).

```text
verified all 933120 int32 elements + reduce==466560: PASS

1. fused 36-view (i64 div/mod)            :  1140.97 ms   (1.0x)
2. fused 36-view (u32 Barrett magic-mul)  :   266.70 ms   (4.3x)
3. 36-step i32 %idx0..%idx36 + gather     :     8.69 ms   (131.2x)
4. 36-step i32 ping-pong realize (general):     7.75 ms   (147.3x)
5. %idx2 + binary exp T^18 (2p + 5g)      :     3.58 ms   (318.9x)
```

## Run

```sh
clang -O3 bench.c -o bench && ./bench
python3 repro.py
```
