# Offline upstream bug report drafts

Status: AWAITING_PI_SIGN_OFF (staged offline only; no upstream issues or pull requests have been opened).

## Report 1: `CassOnMars/dsarho` (`src/nfs/schirokauer.rs`)

### Summary

When the prime modulus `q` is at least 32 bits, `SchirokauerCtx::new` reduces the `d - 1` non-constant Schirokauer maps to Dirichlet unit rank `r = r_1 + r_2 - 1` using fixed small-prime mixing weights (`[I_r | C]` with `[2, 3, 5, ...]`).

The source comment states that the rank-drop probability is `O(1/q)`. That claim fails for number fields whose real subfield unit space lies in the kernel of the fixed integer projection, giving probability `1` rank collapse across every odd prime `q`.

A second issue sits in `eval_mont_pow`: the polynomial accumulator is a fixed stack array of length 8 (`[Uint::<N>::ZERO; 8]`), which panics out of bounds whenever `degree >= 9` and `q^2 <= 512` bits.

### Concrete counterexample

Take the monic, Eisenstein-irreducible, totally complex quartic polynomial `g(y) = (y - 1)^4 + 4*(y - 1)^2 + 2 = y^4 - 4*y^3 + 10*y^2 - 12*y + 7`. It has `r_1 = 0`, `r_2 = 2`, unit rank `1`, and discriminant `2048 = 2^11`, so it is squarefree modulo every odd prime `q >= 5`.

Its maximal real subfield `Q(sqrt(2))` embeds via `sqrt(2) = 3 - 2*y + y^2`, giving the fundamental unit `eta = 1 + sqrt(2) = 4 - 2*y + y^2` with exact inverse `eta^{-1} = 2 - 2*y + y^2` in `Z[y]/(g)`.

Because every power `eta^eps` stays in `Z[sqrt(2)]` modulo `q^2`, the raw Schirokauer vector always satisfies `(lam_1, lam_2, lam_3) = (-2*lam, lam, 0) (mod q)`.

For `d = 4` and `num_maps = 1`, `project_raw_maps` computes `lam_1 + 2*lam_2 + 3*lam_3 = -2*lam + 2*lam + 0 = 0 (mod q)` for every prime `q`.

Across 50 tested primes (35 odd primes up to 199 plus 15 cryptographic 33-bit primes above `2^32`, including `4294967311`, `4294967357`, and `4294967371`), the raw vector is nonzero on 48/50 primes (and 15/15 primes above `2^32`, vanishing only at the Pell-Wieferich primes 13 and 31), while the projected map is `0` on all 50/50 primes.

### Question and suggested options

Would seeding the projection matrix entries pseudorandomly in `[1, q - 1]` from `(f, q)` (or keeping all `d - 1` non-constant maps when `d` is small) fit the intended design? For `eval_mont_pow`, falling back to `Q2Engine::Big` whenever `d > 8` would prevent the stack array panic.

---

## Report 2: `microsoft/TRELLIS.3` (`CuMesh` docstring polarity and CFG rescale guard)

### Summary

Two small edge-case discrepancies appear in the shape-generation pipeline and its bundled `CuMesh` wrapper.

### Item 1: Inverted `face_mask` docstring in `extensions/CuMesh/cumesh/cumesh.py`

At line 1012 of `extensions/CuMesh/cumesh/cumesh.py`, `CuMesh.remove_faces(self, face_mask)` documents `face_mask` as a boolean tensor *"indicating which faces to remove."*

In `extensions/CuMesh/src/cumesh/clean_up.cu` (lines 42 to 52), `CuMesh::remove_faces` passes `face_mask` directly to `cub::DeviceSelect::Flagged`, which retains entries whose flag is `true`.

`trellis3/pipelines/geometry.py` (line 65) matches the CUDA behavior by passing `component_ids == areas.argmax()` to keep the largest connected component, so updating the Python docstring to say `face_mask` marks faces to keep would match the implementation and avoid silent inversion for external callers.

### Item 2: Unguarded division in `trellis3/pipelines/samplers/classifier_free_guidance_mixin.py`

At line 14 of `trellis3/pipelines/samplers/classifier_free_guidance_mixin.py`, `_rescale_prediction` computes `x_0_rescaled = x_0_cfg * (std_pos / std_cfg)` without a denominator clamp.

If a target block contains a constant field (such as a uniform free-space pole `(0, 0, 0, -1)`), `std_cfg` is zero and `std_pos / std_cfg` yields `NaN` or `Inf` whenever `guidance_rescale > 0`. Guarding the denominator with `std_cfg.clamp_min(eps)` (or skipping rescaling where `std_cfg == 0`) prevents non-finite propagation.
