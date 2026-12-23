# Receipt: LPI-303B Interp-Suite v2 Frontend + Live Integration (2026-12-22)

**Verdict: PASS**

| File | SHA-256 |
|---|---|
| `app/index.html` | `926f1c980fd62c9885ebcd6c9aac2e8ef37a3ad6686bf35aed90c027966d48ee` |
| `app/styles.css` | `f8c48a341281b0fd3f679dabf1c30f846d91825b6b25ae49ef113fd29fa42d12` |
| `app/js/api_client.js` | `4088b54a95592448d24f888001be696470d514d90ac2d96229be1245497296e3` |
| `app/js/charts.js` | `d823734115a6ae26ab868215c4f608d69bf6739c4de6b8b3ab513674be61252a` |
| `app/js/cloud_view.js` | `01cbc1c9fa6bde4c5a4e0a575be7994c4b909257f4ed8168afdae0370a85b2b1` |
| `app/js/insight_tab.js` | `e14a3f6e6b08f37bedd86ab94491876d58cdfe767a9e7dbfb8e6500850fcabe8` |
| `app/js/main.js` | `4760f462ff1d633704c30c8e49723149681d6bed32ed80a34d379d324051b0120` |
| `app/js/sim_backend.js` | `5f479158b96d94369860f8736fcee71c46b222ff72e10922e07b759aaa2d504b` |
| `verify_suite_v2.py` | `9d2eb6812a971ee3897b8625fd4bee9c2d277c8922494d852e99c56160a026df` |
| `smoke_suite_headless.mjs` | `664e88e2a490b9b161927d38c4bd04181b31dae13bb22f4cc904b7cef5078ac3` |
| `insight_regression.mjs` | `77113d1a895a19c073a5c67f07ea0261c6e7e4c9b380f8330cf03581beab0da4` |
| `run_live_e2e_test.sh` | `2dff4d0366fbfab8791790ddf76d37770dd217dd578ce472cf2fa3f85af7d1d8` |
| `SUITE_V2_GUIDE.md` | `717101f6f198be9d531975cd4f3df278fd14abdec11c9559dda3c3a03e05b01f` |

**R4 3-Mode Verifier (`verify_suite_v2.py`)**
- Stdout SHA-256: `d2f5364c785b7a054eaf07c9e5e29239d8aed0f13c0e30242a05373fc916a902` (byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`, `RC=0`).
- `81/81` checks PASS: `16/16` v1 original files untouched & byte-identical copy in `app/insight/`, `0` remote URLs, `0` bare asserts, `13` API routes matched, `2,576` real SmolLM2 weight nodes + real capture (`mean_kl=0.2524`), `38/38` Suite v2 touch/lasso/brush/pinch/pacing/capture-to-insight checks PASS, `746/746` v1 Insight graphics checks (`5` stories, `18` steps, `113` control presses, `0` empty, `0` errors), `0` stray processes.

**Live End-to-End Integration (`run_live_e2e_test.sh`)**
- `live_interp_server.py --port 8779 --device cpu --preload smollm2-360m` + `node smoke_suite_headless.mjs --live-url http://127.0.0.1:8779`: **`RC=0` PASS** (`mode="live"`, `real_geometry_2576=true`, full touch/lasso/brush/pinch/stylus/hooks/SSE/capture-to-insight round-trip, clean trap teardown, `0` stray processes).

`WEIGHTS_TOUCHED=FALSE` `EXTERNAL_CDN=0` `STRAY_TEST_SERVER=FALSE`
