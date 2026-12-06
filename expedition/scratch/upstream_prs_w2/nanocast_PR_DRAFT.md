# PR Draft: `udgamlabs/nanocast`

**Target:** `https://github.com/udgamlabs/nanocast` (`Apache-2.0`, `isPrivate: false`, `isArchived: false`, 0 open PRs/issues)  
**Patch:** `nanocast.patch`

**Title:**
`fix: replace bare asserts for -O safety, add opt-in spherical latitude padding, and add CPU unit tests`

**Body:**

Two small hardening improvements keep runtime validation active under `python -O` and make latitude padding configurable without altering any pretrained `NanoCast-40M` checkpoint behavior:

1. **Replace 5 bare `assert`s with explicit exceptions (`src/gfs_snapshot.py`, `src/data_prep.py`, `src/model.py`):**
   `decode_grib_240x121`, `fetch_gfs_cycle`, `data_prep.main`, and `SphereUNetFast.__init__` previously relied on `assert` for GRIB grid dimensions (`361x720` / `121x240`), `np.isfinite` checks on fetched GFS arrays, ERA5 grid shape validation, and `img_w % div == 0`. Under `python -O`, those checks are stripped silently, allowing malformed or `NaN` GFS downloads through to binary snapshot export. Replacing them with explicit `ValueError` and `RuntimeError` keeps validation enforced regardless of optimization flags.

2. **Opt-in `lat_pad_mode="spherical"` and `diag_bias_init` preserving exact pretrained checkpoint compatibility (`src/model.py`):**
   For `img_h = 121` (`pad_top = 3, pad_bot = 4`), `_forward_core` pads height to `128` via `F.pad(..., mode="replicate")` before `self.stem` runs `sphere_pad_v2`. Replicating the poles first feeds flat duplicated polar rows into the `3x3` spherical stem. Because the released `nanocast_40m.safetensors` and `nanocast_40m_fp16.onnx` weights were trained with replicate padding, this patch extracts a WebGPU-safe positive-index `sphere_pad_lat` helper (sharing the `180°` across-pole slice logic with `sphere_pad_v2`) behind `lat_pad_mode: str = "replicate"` so existing checkpoints retain exact bit-for-bit forward parity by default while new training runs can opt into `lat_pad_mode="spherical"`.
   Similarly, zero-initializing `self.head[-1].conv.bias` leaves untrained `diag_tp = F.softplus(0) ≈ 0.6931` (`log1p(mm)`) at step 0; an optional `diag_bias_init: float = 0.0` parameter is added with default `0.0` so both default initialization and loaded checkpoint weights remain unchanged.

### Verification

- Added 6 CPU unit tests in `tests/test_nanocast.py` verifying `sphere_pad_v2`/`sphere_pad_lat` indexing, `39,863,341` parameters for `g2_40m_v2`, exact persistence (`next_prog == x_prog`), bit-for-bit weight/forward compatibility under default `lat_pad_mode="replicate"`, `physics.py` latitude weights (`mean == 1.0`) and TOA solar bounds, and all 5 `ValueError`/`RuntimeError` guards under `-O` (using mocked `eccodes` and `xarray` modules).
- Ran `pytest tests/test_nanocast.py -v` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`: `6 passed` in all three modes (`onnxruntime` / live S3 / WeatherBench 2 downloads were not run locally).
