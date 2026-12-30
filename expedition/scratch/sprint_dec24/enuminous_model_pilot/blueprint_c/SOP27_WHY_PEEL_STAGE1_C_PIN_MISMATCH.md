# SOP-27 · Blueprint C Stage 1 · T1 prototype friction

The [v1.0 failure](checks_gpu/stage.stderr) occurred at the full weight digest check, before model load or output creation. Partition integrity checks read the inputs. Search evaluated zero proposals and held-out scoring touched zero rows. No quality inference follows.

The [snapshot link](checks_gpu_v1_1/payload.log) resolves to a shared Hugging Face Xet blob named `2b9d5a54a773ac33ffd53bd50baf170ebeb718cd94ea271a8ef4c89a01b582f5`. v1.0 used that identifier as the payload digest. GNU sha256sum on the 3,457,635,448 bytes and the earlier [SphereMap source record](../../gpu_strike20_gauss_seidel_deconv/deliverable/pins.json) agree on `135922caef64e81e52af88ede8b7c3ddaa9d6da220a9737fb3065275dbfb4330`.

The dry run called `model_pins()` with default `full=False`. Size, header and metadata could all pass while the payload pin was wrong. v1.1 separates the identifiers and requires the same full-byte check in CPU preflight and execution. The snapshot, science, controls and gates stay fixed.
