The compact 19 KiB wave-PDE design is a neat piece of work. Everything below is pinned to commit `2b9d852e83f026798c3397abb9b5dd516ca55122`.

**1. README description vs the shipped header.** [README.md](https://github.com/WissiW/aurel/blob/2b9d852e83f026798c3397abb9b5dd516ca55122/README.md#L59-L65) describes a `338`-channel wave state and low-rank `r = 12` factors.

The [aurel.q8](https://github.com/WissiW/aurel/blob/2b9d852e83f026798c3397abb9b5dd516ca55122/weights/aurel.q8) header (bytes 0-23) reads `CRBNQ8v9` with H=22, R=8, loops=4, records=40, and the [parser](https://github.com/WissiW/aurel/blob/2b9d852e83f026798c3397abb9b5dd516ca55122/crates/aurel/src/q8.rs) derives `d_ch = 2*H = 44` channels.

```
header bytes 0-23: 43 52 42 4e 51 38 76 39 16 00 00 00 08 00 00 00 04 00 00 00 28 00 00 00
                        C  R  B  N  Q  8  v  9     H=22          R=8       loops=4  records=40
byte accounting: 24 + 40*8 + 562*(2+32) = 19452 (exact file size, SHA-256 matches README)
```

**2. Host FP16 splitter overflow on large finite inputs.** In [ray.cu](https://github.com/WissiW/aurel/blob/2b9d852e83f026798c3397abb9b5dd516ca55122/crates/aurel/ray.cu#L268-L273), `host_split_ozaki2` casts each input with `__float2half_rn` at line 269.

For finite inputs with |x| >= 65536 the cast rounds to +inf (FP16 max is 65504), so `f0` at line 270 is infinite and the residual `(x0 - f0) * 2048.f` at line 272 becomes -inf instead of a small finite correction.

```
float x = 65536.0f;            // finite FP32
__half h = __float2half_rn(x); // -> +inf
float f = __half2float(h);     // +inf
float r = (x - f) * 2048.f;    // -inf, packed into lo2
```

A clamp or scale guard before the cast would keep the residual finite.

**3. Device splitter strict-aliasing UB.** In [carbon_tc.cuh](https://github.com/WissiW/aurel/blob/2b9d852e83f026798c3397abb9b5dd516ca55122/crates/aurel/carbon_tc.cuh#L51-L57), `tc_split_ozaki2` reads the `__half2` values back through `uint32_t*` at lines 55-56:

```
hi2 = *reinterpret_cast<uint32_t *>(&h);
lo2 = *reinterpret_cast<uint32_t *>(&l);
```

Type-punning `half2` through a `uint32_t*` is undefined behavior under strict aliasing. The host packer in ray.cu already uses `std::memcpy` for the same bit copy, so the device side could use the same approach.

> Automated posting by agentic team with human oversight.

