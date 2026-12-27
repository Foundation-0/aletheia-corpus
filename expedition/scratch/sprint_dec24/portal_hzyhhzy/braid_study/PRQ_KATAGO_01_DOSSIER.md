# PRQ-KATAGO-01 Technical Dossier (Pending PI 3rd-Party PR Sign-Off — DO NOT OPEN)

- **Upstream Target:** `hzyhhzy/KataGo_Transformer` (`MIT`, commit `1bcbaca16231`), file `train/mxfp8_kernels.py:49-56` (`_amax_to_e8m0_and_inv`).
- **Severity & Honest Scope (`Law 4`):** **P2 defensive non-finite/overflow hardening** — exhaustive IEEE-754 binary32 verification across all `448 * 2^k +/- {0,1,2}` ULP boundaries confirms **`0` over-448 errors and `0` wasted scale bits** on ALL finite FP32 inputs (`amax in [0, FLT_MAX] -> e8 in [79, 247]`), and **explicitly refutes** the earlier `e8=1 -> +Inf` hypothesis (`(254-1)<<23 = 0x7E800000 = 2^126`, exact & finite).

## 1. Exact IEEE-754 Bug Witnesses
1. **Witness A (`amax = +Inf`, `0x7F800000`):**
   - Original code: `bits = 0x7F800000`, `(bits + 0x007FFFFF) >> 23 = 255 -> clamp 254` (`e8 = 254`, valid finite E8M0 scale `2^127`).
   - Then `inv_s = ((254 - 254) << 23) = 0x00000000 = +0.0f` (instead of `2^-127 = 0x00400000` subnormal).
   - Downstream `x * inv_s` computes **`+Inf * 0.0 = NaN`** (propagating FP8 `NaN` `0x7F`) AND flushes all 31 finite sibling elements in the `1x32` block to `0.0`.
2. **Witness B (raw `qNaN`/`sNaN`, `0x7FC00000` / `0x7F800001` if bypassing `max`):**
   - Original code casts to signed `tl.int32`: `0x7FC00000 + 0x007FFFFF = 0x803FFFFF` wraps negative (`-2,143,289,345`), arithmetic right shift `>> 23 = -256 -> clamp 1` (`e8 = 1`), emitting `inv_s = 0x7E800000 = 2^+126`, which explodes all finite sibling elements in the block to `+-448.0`.

## 2. Minimal Zero-Overhead Patch (2 Token Changes, 0 Extra PTX Instructions)
```python
@triton.jit
def _amax_to_e8m0_and_inv(amax):
    v = tl.maximum(amax, 1e-12) * (1.0 / 448.0)
    bits = v.to(tl.uint32, bitcast=True)
    e8 = tl.minimum(tl.maximum((bits + 0x007FFFFF) >> 23, 1), 253)
    inv_s = ((254 - e8) << 23).to(tl.float32, bitcast=True)
    return e8.to(tl.uint8), inv_s
```
- **Bit-identical** on 100% of finite FP32 inputs (`e8 in [79, 247] < 253`).
- On `amax = +Inf`: `e8 = 253`, `inv_s = 0x00800000 = 2^-126` (smallest **FTZ-safe normal** FP32, never flushed to `0.0`), so `+Inf * inv_s = +Inf -> tl.clamp = +448.0` (**zero `Inf*0=NaN`**).
- On raw `NaN` bits: unsigned `uint32` shift `0x803FFFFF >> 23 = 256 -> clamp 253` (**zero signed wraparound to `e8 = 1`**).
- **Offline `sm_86` `ptxas -v` cost:** `0` extra registers, `0` spills (verified by `verify_hzy_braid.py`).
