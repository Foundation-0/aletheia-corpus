# Receipt: LPI-302A Interpretability Panel v1 (2026-12-22)

**Verdict: PASS**

| File | SHA-256 |
|---|---|
| `build_panel_bundle.py` | `06bc219bca13c40bb79431303d190c1400a535a9f6f03ed76bc346446b5c8570` |
| `panel_provenance.json` | `9521a3c76d03ebba65f9500c9bccdd63380cabe6b8a0ba20174f3801b44e91bc` |
| `app/data/panel_bundle.json` | `d45a2bc3602516cd9cfe50299736e843d8df1b31ca588a2c37d771c626ecd154` |
| `app/index.html` | `1933899abb71687e82f8e94bf9e1aea986cf7210d4464f1b56f706ec66092cc4` |
| `app/styles.css` | `99bf29f65da9ac63287177ce7451dbdfe33b96c70193ea821edb0c0ce0cda970` |
| `app/js/charts.js` | `692c796883b7b4a67a88519e8bbb314eba0bff5fc0485575842e05025c38e39a` |
| `app/js/cloud3d.js` | `c23bba1ba1e240fb4d3da8db63cff8d359ffff6ffb530904411bdd3b97697e58` |
| `app/js/data.js` | `5b46b1f7adfdb9d54ddf786250629fb524546f1fe92f0566af7dfb3f1143fd7c` |
| `app/js/main.js` | `7498197e196016f0083c85bbb18b02a19ef3adea96470597724eee682b2e05e5` |
| `app/js/presets.js` | `8f961b207993c46b97550e440c58ce7c1486dc34e935c3561e1ddb93e77673a1` |
| `app/js/state.js` | `115efa8613d778fe29850f867167f43c2e91248412f592456a320f09348030fb` |
| `app/js/views.js` | `30c7b37f42ef6ffa2738c85ae264c46483972073a1cffab9d4dd772f6a8b3b74` |
| `launch_panel.sh` | `bc6dd2c944d21467477530bd36ac05b6657c58fc36587cc7734be1595e5c76d3` |
| `verify_panel_v1.py` | `557b8bfcb8f8a069ba4e157042b80e608eb836b4c079b7e892edc33857844698` |
| `smoke_headless.mjs` | `77113d1a895a19c073a5c67f07ea0261c6e7e4c9b380f8330cf03581beab0da4` |
| `PANEL_V1_GUIDE.md` | `00cd2a8fb297cb6ccf378bc7267a2e4ca664d06992c2754d8a73223a98573073` |

Not hashed: this receipt, the prompt files and the run logs (one is still being written).

**Verifier** (stdout SHA-256 `35a2cbfe2afaa6d34525fea429e59bc671265029bebecb02d58fa2ca5304bec9` in all modes)
- `-I -B`: 232 checks, RC=0, PASS
- `-I -O -B`: 232 checks, RC=0, PASS
- `-I -B -W error`: 232 checks, RC=0, PASS
- Bare asserts: 0. Rebuilt bundle and provenance are byte-identical to the files on disk.

**Headless smoke test** (standalone RC=0, and inside each verifier mode)
- 5 views, 6 models, 5 guided presets (18 steps), 113 control presses, playback PASS
- Console errors 0, page errors 0, failed or 404 requests 0, outside requests 0
- 746 size checks on visible canvases and charts, 0 empty
- Stray processes 0, port 8765 free, `bash -n launch_panel.sh` OK

**Changed in this pass:** smoke test and verifier now also check failed requests, graphic sizes, sliders, step buttons, colours and cameras. The 3D basis caption in `main.js` now says the 74.7% excludes the first word.

**Not tested:** a visible browser, a real GPU, frame rate, or running `launch_panel.sh` itself.

`GUI_OPENED=FALSE` `STRAY_SERVER=FALSE` `WEIGHTS_TOUCHED=FALSE` `EXTERNAL_CDN=0`
