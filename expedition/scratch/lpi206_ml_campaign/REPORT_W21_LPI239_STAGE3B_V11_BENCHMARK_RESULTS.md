# LPI-239 Stage-3B v1.1 guarded benchmark, seed 23901

**Receipt FAIL (guard exit 1), scientific verdict FALSIFIED on measured failing gates, PARTIAL/FRAGILE for full-ledger exactness.** Locked G1 = productivity, G2 = predictive quality. All arm triples are Tidepool / AR / MDLM.
**Preflight:** 147/147 unique checks PASS, 0 failures, direct/replay maximum absolute differences 0 / 0 / 0, common threads 4. Final receipt checks 159/159 PASS.
**Binary SHA-256** `e7b2a95216a83df621904f42d6dfa548ca41024332fa30865d5fd9d8bc149de5` | **receipt SHA-256** `1f5c91e0bbfa26a86b472307023d107c776610c1dd6acdc61ae6c6e6537dd894`
**Manifest SHA-256** `b1b7a5b0ca2d14a1758ba03d1573d1621f7b2f59054f65a5709c5bae10b4653c` | checksummed artifacts 165/165 | **WEIGHTS=0 new checkpoint payloads** in both source trees (0 added, 0 changed, 0 removed among 19930 candidate paths).

| Resource point | Conditional BPB (128 x 8 bytes) | 16-hole CE bits (512 windows) | Tidepool - AR BPB delta [95% trajectory CI] | Tidepool - MDLM BPB delta [95% trajectory CI] | Tidepool - AR 16-hole CE delta [95% window CI] | Tidepool - MDLM 16-hole CE delta [95% window CI] |
| --- | --- | --- | --- | --- | --- | --- |
| wall | 4.9417799683236305 / 1.9012531634850476 / 5.0853987219249186 | 4.4738100265631253 / 2.9064260381183735 / 5.0585767576611573 | 3.0405268048385796 [2.8873614326151706, 3.1984803165824203] | -0.1436187536012869 [-0.22208316256028773, -0.064897538438987226] | 1.5673839884447471 [1.446029272787885, 1.690368385038111] | -0.58476673109803146 [-0.62979142499402596, -0.54044074726248437] |
| compute | 5.3752236684816923 / 2.0806658342989537 / 5.0853987219249186 | 4.9691072173340718 / 2.9380561275971493 / 5.0585767576611573 | 3.2945578341827391 [3.0859787622555448, 3.4968738123914913] | 0.28982494655677421 [0.2077420702504969, 0.37375581258314161] | 2.0310510897369234 [1.9224256686703696, 2.1396493983255298] | -0.089469540327084054 [-0.12767000089464725, -0.051042086658687827] |
| bytes | 5.0830771466849383 / 2.0191705004156217 / 5.0853987219249186 | 4.8865021298409808 / 2.9159557888654102 / 5.0585767576611573 | 3.0639066462693174 [2.8549556533827949, 3.253390223120022] | -0.0023215752399773151 [-0.089507427618032681, 0.084449646189152225] | 1.9705463409755741 [1.8636041393286651, 2.084480219051025] | -0.17207462782017441 [-0.21555334715693986, -0.12264352772534506] |

| Gate | Locked result / Law-4 verdict | Measured wall / compute values |
| --- | --- | --- |
| G1 | FAIL, FALSIFIED | sites/s 48662.203896569212 / 27129.780683064382 / 19701.654383865396, optimizer/reduction/packing ratio 0.34960933243781711 (limit <0.15), completed steps 10460 / 5834 / 4238 |
| G2 | FAIL, FALSIFIED | 16-hole accuracy wall 0.2899169921875 / 0.6026611328125 / 0.1287841796875, compute 0.1937255859375 / 0.574462890625 / 0.1287841796875, lambda=0 / mu=0 CE delta [95% trajectory CI] wall 0.045683461480867854 [0.037179762605979917, 0.053770983046161215] / 0.0014843971544510779 [0.00087443242887291588, 0.002059562273950908], compute 0.075753623226332362 [0.067916735250443255, 0.08295141481859282] / -0.0010965166209442982 [-0.0018440973773743903, -0.00036274769811506615] |
| G3 | FAIL, FALSIFIED | Tidepool max raw peak/RMS wall 7.765536463701292, compute 7.661757459889801, min effective rank 1.3532939880696238 / 1.9202536434386468 |
| G4 | PASS (emitted checkpoints), PARTIAL/FRAGILE | W4 BPB deltas wall 0.0075966261723277029 / 0.051883673094848204 / 0.0050182794925284213, compute 0.0018800241994050282 / 0.027546240342175565 / 0.0050182794925284213 |
| G5 | FAIL, FALSIFIED | early windows 1024 / 1024 of 1024 (100.0% / 100.0%), certified early 2.5390625% / 0.29296875%, certified flips 0 / 0, speed ratio 1.6203650751416709 / 1.3619751386428247 |
| G6 | FAIL, FALSIFIED | visual random hidden MSE wall 0.025580346052519236 / 0.021280737898564415 / 0.023148475492283927, compute 0.03470420100882305 / 0.021644360382862431 / 0.023148475492283927, full-tile easy/hard Tidepool wall 0.014328355077703631 / 0.041574825154668579 |
**Matching:** the locked bytes row matches ordered input exposure, the additional traffic row matches the registered cumulative logical traffic ledger. All values marked U are unavailable.
**Uncertainty:** paired 1,000-draw trajectory bootstrap is the locked analysis, per-window resampling is also retained for the requested 512-window panel.

## Execution and scope

- Guard start Mon Dec 21 11:18:25 UTC 2026, finish Mon Dec 21 11:33:14 UTC 2026, child exit 1. Receipt errors [].
- Compiled with GCC C++20, `-O3 -fopenmp -fno-fast-math -ffp-contract=off -Wall -Wextra`, targeted AVX-512 dispatch. The final compile emitted zero warnings, source search found zero bare assert calls. Source changes are confined to tidepool/src. No scientific threshold, model dimension, initialization, training objective, schedule, held-out data, or pilot search space was changed.
- Explicit OpenMP places {0} through {7} and close binding put workers on separate physical cores. The timed phases use the frozen common thread count. Thread count was verified by the original SIMD parity suite. The direct stride-256 replay test used four threads, while actual matched-state replay uses the selected thread count.
- The guard ran the exact requested command with the 12 GiB available-memory requirement, 1,440-second timeout and the requested external run directory. The primary allowance is 60 seconds pilot plus eleven rotating 20-second rounds per arm. Per-update charging excludes offline evaluation and recorded round-boundary output.
- Guarded invocation: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 1440 -- [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --mode all --arm all --seed 23901 --threads auto --data [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json --out [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_run_s23901_v11 --receipt [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/STAGE3B_TIDEPOOL_RECEIPT_S23901_V11.json`.
- Data provenance remains unverified as disclosed by the original data-audit. Train/val arrays, contamination exclusions and the asin(eps) correction are unchanged.
- The registered ledger covers dense forward and reverse, pressure Gram/factor/solves, rotations, controllers, norms, codecs, attention, noise, optimizer, gradient reduction, spectral diagnostics and snapshot payload copies. Shape counts and full-update scalar/native arithmetic agree in the preflight receipt. The independent analytic shape checks specifically cover dense FLOPs and pressure factor/solve FLOPs, the aggregate loop counts and logical tensor traffic are instrumented formulas. An independent operation-by-operation and load/store audit for every remaining primitive was not demonstrated. In particular, the comparison counter is only partially instrumented and the receipt does not register a complete separate scalar load/store count. The recorded logical traffic uses tensor-shape and payload counts, with incomplete verification of scalar-loop and diagnostic accesses. Consequently the ledger-based matching results are provisional under the exact-count requirement. The G1 optimizer-ratio failure is a direct elapsed-time observation. G4 has numerical PASS at wall, compute and bytes, with a PARTIAL/FRAGILE Law-4 classification for the strict full-contract claim. The ratio timer includes per-canvas activation diagnostics within the forward/backward interval. Hardware counters marked unavailable have no inferred values.
- An explicit `traffic` checkpoint selects the most recent completed update within the minimum terminal registered logical traffic. The binding Round-3 identical-exposure `bytes` checkpoint uses the minimum presented bytes under the shared ordered wave schedule, with matching stream digests. This preserves the locked resource definition and supplies the additional requested traffic comparison.
- Each RAM replay anchor stores master weights, all optimizer arrays, EMA/radii and stream cursors/hash. Starting stride 256, thinning may occur earlier than 100,000 updates to satisfy the tighter aggregate memory cap. Each arm is capped at 80 MiB resident snapshot accounting (240 MiB total). Per-update rows occupy 80 B, the last-layer effective rank is computed over the pooled down-projection inputs for each training update. All evaluation checkpoints are materialized after timed training, a final cap overrun is discarded.

## Gate inputs and trained resource records

| Arm | Point | Update | Charged ns | Sites | Registered FLOPs | Input bytes | Logical traffic bytes | Sites/s | Snapshot stride / peak bytes | Weight SHA-256 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| tidepool | wall | 10460 | 219983789118 | 10704896 | 14196228127052 | 14719232 | 15612617759200 | 48662.203896569212 | 256 / 67849184 | d505345113c69da3761c7df69cc952ddcaa0e22111b9200731d6e11c5649acd2 |
| ar | wall | 5834 | 219974944498 | 5967872 | 4265296661484 | 8205824 | 6539908326144 | 27129.780683064382 | 256 / 38718080 | 659b4d2b387b246e44136fac6fa459c35600900a42ec14c50ab27b68a5a212d7 |
| mdlm | wall | 4238 | 219959599106 | 4333568 | 3232709355057 | 5958656 | 5160577525504 | 19701.654383865396 | 256 / 29039072 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| tidepool | compute | 2385 | 49978407298 | 2436096 | 3231370646241 | 3349632 | 3553088229600 | 48742.969848450652 | 256 / 67849184 | 0e76815b73c7aa8d87292c45bc677077dc3a26f63469ec85479399c3d289923e |
| ar | compute | 4421 | 166986843356 | 4520960 | 3232386933225 | 6216320 | 4954321985320 | 27073.749698721742 | 256 / 38718080 | c153f8433d77f0b97c296db5af01035715ba4aefe8cc0a199e2abd8d0ece6e0f |
| mdlm | compute | 4238 | 219959599106 | 4333568 | 3232709355057 | 5958656 | 5160577525504 | 19701.654383865396 | 256 / 29039072 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| tidepool | bytes | 4238 | 88636470009 | 4333568 | 5747735861264 | 5958656 | 6320432525056 | 48891.477735518762 | 256 / 67849184 | 618b3553acddb88bbb656b33b650a48f003d870ffcf7bb30f9e2e1c14f90bfa1 |
| ar | bytes | 4238 | 160266550052 | 4333568 | 3098573774343 | 5958656 | 4748968905792 | 27039.753451945729 | 256 / 38718080 | 317f5b08f1eabe0d5a285da9616d89fe9d34458104094ac1878e14f93953bf24 |
| mdlm | bytes | 4238 | 219959599106 | 4333568 | 3232709355057 | 5958656 | 5160577525504 | 19701.654383865396 | 256 / 29039072 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| tidepool | traffic | 3461 | 72313549693 | 3537920 | 4692621621866 | 4864640 | 5160029449280 | 48924.717636181442 | 256 / 67849184 | e39148ec4ebe5f436afae66fad48c25f1fb7292eedc7f3f65832403c694eee21 |
| ar | traffic | 4603 | 173610814999 | 4708864 | 3366418603536 | 6474688 | 5160217519860 | 27123.102901320537 | 256 / 38718080 | 0b4a166cd156af4c7c4c94a90ba53345b6dda50a22033fe8c3617f5fb6f22311 |
| mdlm | traffic | 4238 | 219959599106 | 4333568 | 3232709355057 | 5958656 | 5160577525504 | 19701.654383865396 | 256 / 29039072 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |

### Full terminal cost counters

| Arm | Counter | Value |
| --- | --- | --- |
| tidepool | cycles_per_site | unavailable |
| tidepool | dense_flops | 11575675060224 |
| tidepool | exp_calls | 1204300800 |
| tidepool | forward_backward_ns | 137476657519 |
| tidepool | hardware_bytes | unavailable |
| tidepool | hypot_calls | 48701472 |
| tidepool | input_bytes | 14719232 |
| tidepool | l2_misses | unavailable |
| tidepool | last_layer_erank | 4.9965367093821342 |
| tidepool | llc_misses | unavailable |
| tidepool | log_calls | 347930412 |
| tidepool | logical_read_bytes | 13244247676000 |
| tidepool | logical_traffic_bytes | 15612617759200 |
| tidepool | logical_write_bytes | 2368370083200 |
| tidepool | max_act_ratio | 8.1675576699800665 |
| tidepool | optimizer_ns | 21173057666 |
| tidepool | optimizer_ratio | 0.34960933243781711 |
| tidepool | partial_noise_canvases | 20908 |
| tidepool | pow_calls | 1370310368 |
| tidepool | process_peak_rss | 	  263720 kB |
| tidepool | raw_shell_violations | 0 |
| tidepool | reduction_ns | 1212299549 |
| tidepool | repack_ns | 25677765246 |
| tidepool | revealed_sites | 5498804 |
| tidepool | rng_draws | 691253717 |
| tidepool | sites_per_second | 48662.203896569212 |
| tidepool | snapshot_peak_bytes | 67849184 |
| tidepool | snapshot_stride | 256 |
| tidepool | solve_flops | 549129050112 |
| tidepool | solve_ns | 99929179304 |
| tidepool | solve_time_fraction | 0.72688106553790244 |
| tidepool | supervised_sites | 5206092 |
| tidepool | supervised_sites_per_second | 23665.7983793862 |
| tidepool | tape_bandwidth | unavailable |
| tidepool | text_bytes | 9366784 |
| tidepool | text_bytes_per_second | 42579.428409498061 |
| tidepool | train_loss | 3.1405530827590602 |
| tidepool | training_max_act_ratio | 8.4824144288982115 |
| tidepool | trig_calls | 1256009894 |
| tidepool | visual_sites | 1338112 |
| tidepool | wave | 20908 |
| ar | cycles_per_site | unavailable |
| ar | dense_flops | 3104439271424 |
| ar | exp_calls | 6695952384 |
| ar | forward_backward_ns | 73254873201 |
| ar | hardware_bytes | unavailable |
| ar | hypot_calls | 745984 |
| ar | input_bytes | 8205824 |
| ar | l2_misses | unavailable |
| ar | last_layer_erank | 85.608496574227516 |
| ar | llc_misses | unavailable |
| ar | log_calls | 5968640 |
| ar | logical_read_bytes | 4794185378960 |
| ar | logical_traffic_bytes | 6539908326144 |
| ar | logical_write_bytes | 1745722947184 |
| ar | max_act_ratio | 24.819335613317943 |
| ar | optimizer_ns | 18396244205 |
| ar | optimizer_ratio | 0.33768291117132554 |
| ar | partial_noise_canvases | 11656 |
| ar | pow_calls | 1151491584 |
| ar | process_peak_rss | 	  266528 kB |
| ar | raw_shell_violations | not_applicable |
| ar | reduction_ns | 527153657 |
| ar | repack_ns | 5813520978 |
| ar | revealed_sites | 3065528 |
| ar | rng_draws | 3451911 |
| ar | sites_per_second | 27129.780683064382 |
| ar | snapshot_peak_bytes | 38718080 |
| ar | snapshot_stride | 256 |
| ar | solve_flops | 0 |
| ar | solve_ns | 0 |
| ar | solve_time_fraction | 0 |
| ar | supervised_sites | 5967872 |
| ar | supervised_sites_per_second | 27129.780683064382 |
| ar | tape_bandwidth | unavailable |
| ar | text_bytes | 5221888 |
| ar | text_bytes_per_second | 23738.558097681336 |
| ar | train_loss | 1.3719916531372776 |
| ar | training_max_act_ratio | 133.12948291230578 |
| ar | trig_calls | 1146955274 |
| ar | visual_sites | 745984 |
| ar | wave | 11656 |
| mdlm | cycles_per_site | unavailable |
| mdlm | dense_flops | 2192438722560 |
| mdlm | exp_calls | 4925100032 |
| mdlm | forward_backward_ns | 75532719391 |
| mdlm | hardware_bytes | unavailable |
| mdlm | hypot_calls | 203136 |
| mdlm | input_bytes | 5958656 |
| mdlm | l2_misses | unavailable |
| mdlm | last_layer_erank | 4.0918034592051855 |
| mdlm | llc_misses | unavailable |
| mdlm | log_calls | 2446864 |
| mdlm | logical_read_bytes | 3859441638016 |
| mdlm | logical_traffic_bytes | 5160577525504 |
| mdlm | logical_write_bytes | 1301135887488 |
| mdlm | max_act_ratio | 232.90838937722063 |
| mdlm | optimizer_ns | 12810956433 |
| mdlm | optimizer_ratio | 0.2417944364012419 |
| mdlm | partial_noise_canvases | 8464 |
| mdlm | pow_calls | 836479488 |
| mdlm | process_peak_rss | 	  267880 kB |
| mdlm | raw_shell_violations | not_applicable |
| mdlm | reduction_ns | 468385982 |
| mdlm | repack_ns | 4984048900 |
| mdlm | revealed_sites | 2226032 |
| mdlm | rng_draws | 2526504 |
| mdlm | sites_per_second | 19701.654383865396 |
| mdlm | snapshot_peak_bytes | 29039072 |
| mdlm | snapshot_stride | 256 |
| mdlm | solve_flops | 0 |
| mdlm | solve_ns | 0 |
| mdlm | solve_time_fraction | 0 |
| mdlm | supervised_sites | 2107536 |
| mdlm | supervised_sites_per_second | 9581.4686359032876 |
| mdlm | tape_bandwidth | unavailable |
| mdlm | text_bytes | 3791872 |
| mdlm | text_bytes_per_second | 17238.947585882222 |
| mdlm | train_loss | 3.1028659884015664 |
| mdlm | training_max_act_ratio | 1017.8145794496966 |
| mdlm | trig_calls | 1253065301 |
| mdlm | visual_sites | 541696 |
| mdlm | wave | 8464 |

### Pilot selection and rate strips

| Arm | LR multiplier | beta2 | 4 threads sites/s | 6 threads sites/s | 8 threads sites/s |
| --- | --- | --- | --- | --- | --- |
| tidepool | 1 | 0.95 | 59150.57274757621 | 58284.32628660592 | 56978.63906204982 |
| ar | 4 | 0.999 | 68041.65786185092 | 66012.53842392375 | 63662.827494715995 |
| mdlm | 4 | 0.999 | 66290.0489848743 | 65723.1083832093 | 64116.913955191434 |

| Arm | LR multiplier | beta2 | Held-out train conditional BPB | Selected |
| --- | --- | --- | --- | --- |
| ar | 0.5 | 0.95 | 7.684254303538445 | False |
| ar | 0.5 | 0.999 | 7.68228559186756 | False |
| ar | 1 | 0.95 | 7.459676279767232 | False |
| ar | 1 | 0.999 | 7.454093893261358 | False |
| ar | 2 | 0.95 | 7.043167763344818 | False |
| ar | 2 | 0.999 | 7.031527772710923 | False |
| ar | 4 | 0.95 | 6.368100845894311 | False |
| ar | 4 | 0.999 | 6.349276504181228 | True |
| mdlm | 0.5 | 0.95 | 7.812481838936353 | False |
| mdlm | 0.5 | 0.999 | 7.811023948749086 | False |
| mdlm | 1 | 0.95 | 7.633219078305242 | False |
| mdlm | 1 | 0.999 | 7.628574004302182 | False |
| mdlm | 2 | 0.95 | 7.25575276032389 | False |
| mdlm | 2 | 0.999 | 7.247244092706019 | False |
| mdlm | 4 | 0.95 | 6.583901067715069 | False |
| mdlm | 4 | 0.999 | 6.570784618442951 | True |

## Co-primary quality, quantization, and visual scores

| Point | Arm | Conditional BPB | 16-hole CE | 16-hole accuracy | 32-hole CE | 32-hole accuracy | Live accuracy | Live distinct-2 | Live invalid UTF-8 | W4 conditional BPB | W4 delta BPB | W4 KL nats | Random visual MSE | Central visual MSE |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| init | tidepool | 9.9899041940285134 | 10.115407747436382 | 0.0029296875 | 10.217301747986403 | 0.003173828125 | 0.00341796875 | 0.99531249999999982 | 1 | 9.836201312492717 | -0.15370288153579637 | 0.029530905189422304 | 0.64136680692777337 | 0.68815793198760755 |
| init | ar | 7.9700577300265412 | 7.9985985960408144 | 0.0096435546875 | 8.0061985321732276 | 0.00823974609375 | 0.00341796875 | 1 | 1 | 7.9842827928516682 | 0.014225062825127033 | 0.0028350131936993881 | 0.087271683187971502 | 0.17109573631485317 |
| init | mdlm | 7.9977632551627327 | 8.0004634719488585 | 0.0023193359375 | 8.0032222663221777 | 0.00042724609375 | 0.00537109375 | 1 | 1 | 7.9756142359679254 | -0.022149019194807273 | 0.0019798229355448144 | 0.13836669110880354 | 0.12919376820056738 |
| wall | tidepool | 4.9417799683236305 | 4.4738100265631253 | 0.2899169921875 | 5.0278506050300598 | 0.18670654296875 | 0.03564453125 | 0.99531250000000004 | 0.5078125 | 4.9493765944959582 | 0.0075966261723277029 | 0.0051765715730411029 | 0.025580346052519236 | 0.10480505154538529 |
| wall | ar | 1.9012531634850476 | 2.9064260381183735 | 0.6026611328125 | 4.8850577072059691 | 0.42926025390625 | 0.34228515625 | 0.97187500000000038 | 0.0078125 | 1.9531368365798958 | 0.051883673094848204 | 0.036888969345437145 | 0.021280737898564415 | 0.03738403220900928 |
| wall | mdlm | 5.0853987219249186 | 5.0585767576611573 | 0.1287841796875 | 5.0941032336965542 | 0.11279296875 | 0.03857421875 | 0.98072916666666665 | 0.078125 | 5.090417001417447 | 0.0050182794925284213 | 0.0045958860916447764 | 0.023148475492283927 | 0.028660719032905277 |
| compute | tidepool | 5.3752236684816923 | 4.9691072173340718 | 0.1937255859375 | 5.3592862300192463 | 0.12554931640625 | 0.03125 | 0.99739583333333337 | 0.5234375 | 5.3771036926810973 | 0.0018800241994050282 | 0.0024278917349966535 | 0.03470420100882305 | 0.1163599473687686 |
| compute | ar | 2.0806658342989537 | 2.9380561275971493 | 0.574462890625 | 4.5806268686064229 | 0.4215087890625 | 0.3349609375 | 0.97083333333333355 | 0.015625 | 2.1082120746411293 | 0.027546240342175565 | 0.037305187815029284 | 0.021644360382862431 | 0.034138546024510198 |
| compute | mdlm | 5.0853987219249186 | 5.0585767576611573 | 0.1287841796875 | 5.0941032336965542 | 0.11279296875 | 0.03857421875 | 0.98072916666666665 | 0.078125 | 5.090417001417447 | 0.0050182794925284213 | 0.0045958860916447764 | 0.023148475492283927 | 0.028660719032905277 |
| bytes | tidepool | 5.0830771466849383 | 4.8865021298409808 | 0.2154541015625 | 5.3521995885235727 | 0.13641357421875 | 0.0361328125 | 0.99583333333333335 | 0.5390625 | 5.0696251348073034 | -0.013452011877634895 | 0.0027095640088576111 | 0.036555014959754724 | 0.1134348688715863 |
| bytes | ar | 2.0191705004156217 | 2.9159557888654102 | 0.590576171875 | 4.6732613344871163 | 0.436279296875 | 0.189453125 | 0.94999999999999984 | 0.0078125 | 2.0512493885711782 | 0.032078888155556484 | 0.032108465703174001 | 0.02915476286524505 | 0.070062760833980234 |
| bytes | mdlm | 5.0853987219249186 | 5.0585767576611573 | 0.1287841796875 | 5.0941032336965542 | 0.11279296875 | 0.03857421875 | 0.98072916666666665 | 0.078125 | 5.090417001417447 | 0.0050182794925284213 | 0.0045958860916447764 | 0.023148475492283927 | 0.028660719032905277 |
| traffic | tidepool | 5.2994125949547435 | U | U | U | U | U | U | U | U | U | U | U | U |
| traffic | ar | 1.8690474677754429 | U | U | U | U | U | U | U | U | U | U | U | U |
| traffic | mdlm | 5.0853987219249186 | U | U | U | U | U | U | U | U | U | U | U | U |

### Paired bootstrap intervals, interventions and supplementary diagnostics

| Point | Diagnostic | Metric | Value |
| --- | --- | --- | --- |
| init | cache_probe / tidepool | cache_probe/cold_median_sec | 0.015265229999999999 |
| init | cache_probe / tidepool | cache_probe/cold_to_warm_ratio | 1.0127432562366365 |
| init | cache_probe / tidepool | cache_probe/copy_bytes | 33816576 |
| init | cache_probe / tidepool | cache_probe/output_hash_parity | 1 |
| init | cache_probe / tidepool | cache_probe/warm_median_sec | 0.015073148999999999 |
| wall | paired_bootstrap / tidepool | ar/panel1/bpb/mean_delta | 3.0405268048385796 |
| wall | paired_bootstrap / tidepool | ar/panel1/bpb/trajectory_ci_high | 3.1984803165824203 |
| wall | paired_bootstrap / tidepool | ar/panel1/bpb/trajectory_ci_low | 2.8873614326151706 |
| wall | paired_bootstrap / tidepool | ar/panel1/bpb/window_ci_high | 3.2075518792107558 |
| wall | paired_bootstrap / tidepool | ar/panel1/bpb/window_ci_low | 2.8739360951850914 |
| wall | paired_bootstrap / tidepool | ar/panel2/16/accuracy/mean_delta | -0.312744140625 |
| wall | paired_bootstrap / tidepool | ar/panel2/16/accuracy/trajectory_ci_high | -0.29474315269297613 |
| wall | paired_bootstrap / tidepool | ar/panel2/16/accuracy/trajectory_ci_low | -0.32896016428642766 |
| wall | paired_bootstrap / tidepool | ar/panel2/16/accuracy/window_ci_high | -0.29601745605468749 |
| wall | paired_bootstrap / tidepool | ar/panel2/16/accuracy/window_ci_low | -0.32947082519531251 |
| wall | paired_bootstrap / tidepool | ar/panel2/16/ce/mean_delta | 1.5673839884447471 |
| wall | paired_bootstrap / tidepool | ar/panel2/16/ce/trajectory_ci_high | 1.7009386591873339 |
| wall | paired_bootstrap / tidepool | ar/panel2/16/ce/trajectory_ci_low | 1.4313307630472381 |
| wall | paired_bootstrap / tidepool | ar/panel2/16/ce/window_ci_high | 1.690368385038111 |
| wall | paired_bootstrap / tidepool | ar/panel2/16/ce/window_ci_low | 1.446029272787885 |
| wall | paired_bootstrap / tidepool | ar/panel2/32/accuracy/mean_delta | -0.2425537109375 |
| wall | paired_bootstrap / tidepool | ar/panel2/32/accuracy/trajectory_ci_high | -0.22565849497267845 |
| wall | paired_bootstrap / tidepool | ar/panel2/32/accuracy/trajectory_ci_low | -0.25924101045065051 |
| wall | paired_bootstrap / tidepool | ar/panel2/32/accuracy/window_ci_high | -0.22326354980468749 |
| wall | paired_bootstrap / tidepool | ar/panel2/32/accuracy/window_ci_low | -0.26037750244140623 |
| wall | paired_bootstrap / tidepool | ar/panel2/32/ce/mean_delta | 0.14279289782409693 |
| wall | paired_bootstrap / tidepool | ar/panel2/32/ce/trajectory_ci_high | 0.29411922059632234 |
| wall | paired_bootstrap / tidepool | ar/panel2/32/ce/trajectory_ci_low | 0.00041059672819805139 |
| wall | paired_bootstrap / tidepool | ar/panel2/32/ce/window_ci_high | 0.31554945869053824 |
| wall | paired_bootstrap / tidepool | ar/panel2/32/ce/window_ci_low | -0.025690640289602412 |
| wall | paired_bootstrap / tidepool | ar/panel3/accuracy/mean_delta | -0.306640625 |
| wall | paired_bootstrap / tidepool | ar/panel3/accuracy/trajectory_ci_high | -0.24168173828125 |
| wall | paired_bootstrap / tidepool | ar/panel3/accuracy/trajectory_ci_low | -0.36512147009966778 |
| wall | paired_bootstrap / tidepool | ar/panel3/accuracy/window_ci_high | -0.24755859375 |
| wall | paired_bootstrap / tidepool | ar/panel3/accuracy/window_ci_low | -0.36767578125 |
| wall | paired_bootstrap / tidepool | ar/panel3/distinct2/mean_delta | 0.023437499999999979 |
| wall | paired_bootstrap / tidepool | ar/panel3/distinct2/trajectory_ci_high | 0.032021506032676131 |
| wall | paired_bootstrap / tidepool | ar/panel3/distinct2/trajectory_ci_low | 0.015897435897435894 |
| wall | paired_bootstrap / tidepool | ar/panel3/distinct2/window_ci_high | 0.033333333333333305 |
| wall | paired_bootstrap / tidepool | ar/panel3/distinct2/window_ci_low | 0.014062499999999997 |
| wall | paired_bootstrap / tidepool | mdlm/panel1/bpb/mean_delta | -0.1436187536012869 |
| wall | paired_bootstrap / tidepool | mdlm/panel1/bpb/trajectory_ci_high | -0.064897538438987226 |
| wall | paired_bootstrap / tidepool | mdlm/panel1/bpb/trajectory_ci_low | -0.22208316256028773 |
| wall | paired_bootstrap / tidepool | mdlm/panel1/bpb/window_ci_high | -0.054427256718441869 |
| wall | paired_bootstrap / tidepool | mdlm/panel1/bpb/window_ci_low | -0.23396826033103454 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/mean_delta | 0.1611328125 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/trajectory_ci_high | 0.17205750199590741 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/trajectory_ci_low | 0.14970638541030143 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/window_ci_high | 0.17224426269531251 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/window_ci_low | 0.14965515136718749 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/16/ce/mean_delta | -0.58476673109803146 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/16/ce/trajectory_ci_high | -0.54171527670249542 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/16/ce/trajectory_ci_low | -0.63375965797418843 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/16/ce/window_ci_high | -0.54044074726248437 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/16/ce/window_ci_low | -0.62979142499402596 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/mean_delta | 0.07391357421875 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/trajectory_ci_high | 0.08013948604256331 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/trajectory_ci_low | 0.06735722450442086 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/window_ci_high | 0.081849670410156256 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/window_ci_low | 0.0662841796875 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/32/ce/mean_delta | -0.066252628666492758 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/32/ce/trajectory_ci_high | -0.036238700027110105 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/32/ce/trajectory_ci_low | -0.098098455147656985 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/32/ce/window_ci_high | -0.036460201172379643 |
| wall | paired_bootstrap / tidepool | mdlm/panel2/32/ce/window_ci_low | -0.097873088946726666 |
| wall | paired_bootstrap / tidepool | mdlm/panel3/accuracy/mean_delta | -0.0029296875 |
| wall | paired_bootstrap / tidepool | mdlm/panel3/accuracy/trajectory_ci_high | 0.0054155511811023599 |
| wall | paired_bootstrap / tidepool | mdlm/panel3/accuracy/trajectory_ci_low | -0.010660632158972578 |
| wall | paired_bootstrap / tidepool | mdlm/panel3/accuracy/window_ci_high | 0.0048828125 |
| wall | paired_bootstrap / tidepool | mdlm/panel3/accuracy/window_ci_low | -0.01171875 |
| wall | paired_bootstrap / tidepool | mdlm/panel3/distinct2/mean_delta | 0.01458333333333333 |
| wall | paired_bootstrap / tidepool | mdlm/panel3/distinct2/trajectory_ci_high | 0.021680539424441852 |
| wall | paired_bootstrap / tidepool | mdlm/panel3/distinct2/trajectory_ci_low | 0.0083333333333333315 |
| wall | paired_bootstrap / tidepool | mdlm/panel3/distinct2/window_ci_high | 0.02135416666666666 |
| wall | paired_bootstrap / tidepool | mdlm/panel3/distinct2/window_ci_low | 0.0078124999999999983 |
| wall | quantization / tidepool | panel1/w4_delta_bpb | 0.0075966261723277029 |
| wall | quantization / tidepool | panel1/w4_kl | 0.0051765715730411029 |
| wall | quantization / tidepool | panel2/16/w4_delta_ce | 0.0060233155426931972 |
| wall | quantization / tidepool | ternary/bpb | 5.3060628002587524 |
| wall | quantization / tidepool | ternary/kl | 0.22134398238764683 |
| wall | quantization / tidepool | weights/max_row_peak_rms | 10.741002881729171 |
| wall | quantization / tidepool | weights/w4_relative_frobenius | 0.10702329002820413 |
| wall | quantization / ar | panel1/w4_delta_bpb | 0.051883673094848204 |
| wall | quantization / ar | panel1/w4_kl | 0.036888969345437145 |
| wall | quantization / ar | panel2/16/w4_delta_ce | 0.046217846711735344 |
| wall | quantization / ar | protected_table/bpb | 1.913251022279038 |
| wall | quantization / ar | protected_table/payload | 113152 |
| wall | quantization / ar | ternary/bpb | 6.5493703024923482 |
| wall | quantization / ar | ternary/kl | 3.1538555323486985 |
| wall | quantization / ar | weights/max_row_peak_rms | 5.1266555557808982 |
| wall | quantization / ar | weights/w4_relative_frobenius | 0.097385824246990174 |
| wall | quantization / mdlm | panel1/w4_delta_bpb | 0.0050182794925284213 |
| wall | quantization / mdlm | panel1/w4_kl | 0.0045958860916447764 |
| wall | quantization / mdlm | panel2/16/w4_delta_ce | 0.010413218953170045 |
| wall | quantization / mdlm | protected_table/bpb | 5.0778520669547991 |
| wall | quantization / mdlm | protected_table/payload | 113152 |
| wall | quantization / mdlm | ternary/bpb | 5.2658559678700811 |
| wall | quantization / mdlm | ternary/kl | 0.1559504503068318 |
| wall | quantization / mdlm | weights/max_row_peak_rms | 7.0354208867659818 |
| wall | quantization / mdlm | weights/w4_relative_frobenius | 0.12260278838652167 |
| wall | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/mean_delta | -0.0224609375 |
| wall | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/trajectory_ci_high | -0.0068359375 |
| wall | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/trajectory_ci_low | -0.037109375 |
| wall | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/window_ci_high | -0.0068359375 |
| wall | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/window_ci_low | -0.0390625 |
| wall | causal_interventions / tidepool | ablation/complementary_pressure/ce/mean_delta | 0.10946067415574652 |
| wall | causal_interventions / tidepool | ablation/complementary_pressure/ce/trajectory_ci_high | 0.13784569233786148 |
| wall | causal_interventions / tidepool | ablation/complementary_pressure/ce/trajectory_ci_low | 0.077546778621102888 |
| wall | causal_interventions / tidepool | ablation/complementary_pressure/ce/window_ci_high | 0.13921381126013951 |
| wall | causal_interventions / tidepool | ablation/complementary_pressure/ce/window_ci_low | 0.081474254447215996 |
| wall | causal_interventions / tidepool | ablation/ell_identity/accuracy/mean_delta | -0.001953125 |
| wall | causal_interventions / tidepool | ablation/ell_identity/accuracy/trajectory_ci_high | 0.0087890625 |
| wall | causal_interventions / tidepool | ablation/ell_identity/accuracy/trajectory_ci_low | -0.0126953125 |
| wall | causal_interventions / tidepool | ablation/ell_identity/accuracy/window_ci_high | 0.009765625 |
| wall | causal_interventions / tidepool | ablation/ell_identity/accuracy/window_ci_low | -0.012719726562499999 |
| wall | causal_interventions / tidepool | ablation/ell_identity/ce/mean_delta | 0.0045261613492476871 |
| wall | causal_interventions / tidepool | ablation/ell_identity/ce/trajectory_ci_high | 0.01960951244682246 |
| wall | causal_interventions / tidepool | ablation/ell_identity/ce/trajectory_ci_low | -0.010475743759268671 |
| wall | causal_interventions / tidepool | ablation/ell_identity/ce/window_ci_high | 0.018278440699282601 |
| wall | causal_interventions / tidepool | ablation/ell_identity/ce/window_ci_low | -0.0096176985751362885 |
| wall | causal_interventions / tidepool | ablation/identity_rope/accuracy/mean_delta | -0.0029296875 |
| wall | causal_interventions / tidepool | ablation/identity_rope/accuracy/trajectory_ci_high | 0.0058837890624999778 |
| wall | causal_interventions / tidepool | ablation/identity_rope/accuracy/trajectory_ci_low | -0.0126953125 |
| wall | causal_interventions / tidepool | ablation/identity_rope/accuracy/window_ci_high | 0.005859375 |
| wall | causal_interventions / tidepool | ablation/identity_rope/accuracy/window_ci_low | -0.0126953125 |
| wall | causal_interventions / tidepool | ablation/identity_rope/ce/mean_delta | 0.0055374324700685831 |
| wall | causal_interventions / tidepool | ablation/identity_rope/ce/trajectory_ci_high | 0.016144671039591295 |
| wall | causal_interventions / tidepool | ablation/identity_rope/ce/trajectory_ci_low | -0.0052834880048955781 |
| wall | causal_interventions / tidepool | ablation/identity_rope/ce/window_ci_high | 0.015956865930820834 |
| wall | causal_interventions / tidepool | ablation/identity_rope/ce/window_ci_low | -0.0055650744993329618 |
| wall | causal_interventions / tidepool | ablation/lambda0/accuracy/mean_delta | -0.0128173828125 |
| wall | causal_interventions / tidepool | ablation/lambda0/accuracy/trajectory_ci_high | -0.007568359375 |
| wall | causal_interventions / tidepool | ablation/lambda0/accuracy/trajectory_ci_low | -0.018261072495404412 |
| wall | causal_interventions / tidepool | ablation/lambda0/accuracy/window_ci_high | -0.0078125 |
| wall | causal_interventions / tidepool | ablation/lambda0/accuracy/window_ci_low | -0.017947387695312501 |
| wall | causal_interventions / tidepool | ablation/lambda0/ce/mean_delta | 0.045683461480867854 |
| wall | causal_interventions / tidepool | ablation/lambda0/ce/trajectory_ci_high | 0.053770983046161215 |
| wall | causal_interventions / tidepool | ablation/lambda0/ce/trajectory_ci_low | 0.037179762605979917 |
| wall | causal_interventions / tidepool | ablation/lambda0/ce/window_ci_high | 0.054345857541869796 |
| wall | causal_interventions / tidepool | ablation/lambda0/ce/window_ci_low | 0.036993469043198113 |
| wall | causal_interventions / tidepool | ablation/mu0/accuracy/mean_delta | -0.00048828125 |
| wall | causal_interventions / tidepool | ablation/mu0/accuracy/trajectory_ci_high | 0.00061758893280632412 |
| wall | causal_interventions / tidepool | ablation/mu0/accuracy/trajectory_ci_low | -0.0016025641025641025 |
| wall | causal_interventions / tidepool | ablation/mu0/accuracy/window_ci_high | 0.00049133300781249722 |
| wall | causal_interventions / tidepool | ablation/mu0/accuracy/window_ci_low | -0.0015869140625 |
| wall | causal_interventions / tidepool | ablation/mu0/ce/mean_delta | 0.0014843971544510779 |
| wall | causal_interventions / tidepool | ablation/mu0/ce/trajectory_ci_high | 0.002059562273950908 |
| wall | causal_interventions / tidepool | ablation/mu0/ce/trajectory_ci_low | 0.00087443242887291588 |
| wall | causal_interventions / tidepool | ablation/mu0/ce/window_ci_high | 0.0021355866183452553 |
| wall | causal_interventions / tidepool | ablation/mu0/ce/window_ci_low | 0.00090041286227124698 |
| wall | causal_interventions / tidepool | complementary_pressure/accuracy | 0.2587890625 |
| wall | causal_interventions / tidepool | complementary_pressure/ce | 4.3467059038514906 |
| wall | causal_interventions / tidepool | complementary_pressure/ns | 21387376 |
| wall | causal_interventions / tidepool | corners/M00 | -0.93937265838641792 |
| wall | causal_interventions / tidepool | corners/M01 | -0.93891540172575105 |
| wall | causal_interventions / tidepool | corners/M10 | -0.93873868008884642 |
| wall | causal_interventions / tidepool | corners/M11 | -0.9386289110842938 |
| wall | causal_interventions / tidepool | corners/g_clean_v | 0.00028649064145724878 |
| wall | causal_interventions / tidepool | corners/g_noisy_v | 0.00063397829757150248 |
| wall | causal_interventions / tidepool | corners/interaction | -0.0003474876561142537 |
| wall | causal_interventions / tidepool | corners/v_clean_g | 0.00010976900455261784 |
| wall | causal_interventions / tidepool | corners/v_noisy_g | 0.00045725666066687154 |
| wall | causal_interventions / tidepool | ell_identity/accuracy | 0.279296875 |
| wall | causal_interventions / tidepool | ell_identity/ce | 4.2417713910449928 |
| wall | causal_interventions / tidepool | ell_identity/ns | 20037821 |
| wall | causal_interventions / tidepool | ema/mean/bpb/mean_delta | 0.003877449060590496 |
| wall | causal_interventions / tidepool | ema/mean/bpb/trajectory_ci_high | 0.042571739907044402 |
| wall | causal_interventions / tidepool | ema/mean/bpb/trajectory_ci_low | -0.033286267992268935 |
| wall | causal_interventions / tidepool | ema/mean/bpb/window_ci_high | 0.040504021710285491 |
| wall | causal_interventions / tidepool | ema/mean/bpb/window_ci_low | -0.031127999268699646 |
| wall | causal_interventions / tidepool | ema/shell/bpb/mean_delta | -0.0023582784934122331 |
| wall | causal_interventions / tidepool | ema/shell/bpb/trajectory_ci_high | 0.034486878026092502 |
| wall | causal_interventions / tidepool | ema/shell/bpb/trajectory_ci_low | -0.038007265045661286 |
| wall | causal_interventions / tidepool | ema/shell/bpb/window_ci_high | 0.034024693755559374 |
| wall | causal_interventions / tidepool | ema/shell/bpb/window_ci_low | -0.038832207761375033 |
| wall | causal_interventions / tidepool | identity_rope/accuracy | 0.2783203125 |
| wall | causal_interventions / tidepool | identity_rope/ce | 4.242782662165812 |
| wall | causal_interventions / tidepool | identity_rope/ns | 20910843 |
| wall | causal_interventions / tidepool | lambda0/accuracy | 0.277099609375 |
| wall | causal_interventions / tidepool | lambda0/ce | 4.5194934880439916 |
| wall | causal_interventions / tidepool | lambda0/first64_accuracy | 0.2587890625 |
| wall | causal_interventions / tidepool | lambda0/first64_ce | 4.263822193801694 |
| wall | causal_interventions / tidepool | lambda0/ns | 158988736 |
| wall | causal_interventions / tidepool | mean/bpb | 4.9456574173842229 |
| wall | causal_interventions / tidepool | mu0/accuracy | 0.2894287109375 |
| wall | causal_interventions / tidepool | mu0/ce | 4.4752944237175738 |
| wall | causal_interventions / tidepool | mu0/first64_accuracy | 0.2822265625 |
| wall | causal_interventions / tidepool | mu0/first64_ce | 4.2393415624942019 |
| wall | causal_interventions / tidepool | mu0/ns | 167957169 |
| wall | causal_interventions / tidepool | shell/bpb | 4.9394216898302217 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/easy/flagged | 0 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/easy/hidden_pixels | 65536 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/easy/mse | 0.080631401187241838 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/easy/null_nearest | 0.0029480765431626251 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/easy/null_zero | 0.091470996996914106 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/easy/observed_changes | 0 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/easy/psnr | 10.934957931015548 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/hard/flagged | 0 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/hard/hidden_pixels | 65536 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/hard/mse | 0.12051540599923177 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/hard/null_nearest | 0.052650686716313747 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/hard/null_zero | 0.15245426031066076 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/hard/observed_changes | 0 |
| wall | full_visual_tiles / tidepool | visual_tiles/central/hard/psnr | 9.18957431821201 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/easy/flagged | 0 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/easy/hidden_pixels | 65536 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/easy/mse | 0.014328355077703631 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/easy/null_nearest | 0.0017574461725811789 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/easy/null_zero | 0.091572078151561945 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/easy/observed_changes | 0 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/easy/psnr | 18.438036645699292 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/hard/flagged | 0 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/hard/hidden_pixels | 65536 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/hard/mse | 0.041574825154668579 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/hard/null_nearest | 0.040538956919629825 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/hard/null_zero | 0.15211669002307002 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/hard/observed_changes | 0 |
| wall | full_visual_tiles / tidepool | visual_tiles/random/hard/psnr | 13.81169568555161 |
| compute | paired_bootstrap / tidepool | ar/panel1/bpb/mean_delta | 3.2945578341827391 |
| compute | paired_bootstrap / tidepool | ar/panel1/bpb/trajectory_ci_high | 3.4968738123914913 |
| compute | paired_bootstrap / tidepool | ar/panel1/bpb/trajectory_ci_low | 3.0859787622555448 |
| compute | paired_bootstrap / tidepool | ar/panel1/bpb/window_ci_high | 3.5135851632495765 |
| compute | paired_bootstrap / tidepool | ar/panel1/bpb/window_ci_low | 3.0791997191033862 |
| compute | paired_bootstrap / tidepool | ar/panel2/16/accuracy/mean_delta | -0.3807373046875 |
| compute | paired_bootstrap / tidepool | ar/panel2/16/accuracy/trajectory_ci_high | -0.35888248665299349 |
| compute | paired_bootstrap / tidepool | ar/panel2/16/accuracy/trajectory_ci_low | -0.40271289262468918 |
| compute | paired_bootstrap / tidepool | ar/panel2/16/accuracy/window_ci_high | -0.362548828125 |
| compute | paired_bootstrap / tidepool | ar/panel2/16/accuracy/window_ci_low | -0.39844055175781251 |
| compute | paired_bootstrap / tidepool | ar/panel2/16/ce/mean_delta | 2.0310510897369234 |
| compute | paired_bootstrap / tidepool | ar/panel2/16/ce/trajectory_ci_high | 2.1493801839985602 |
| compute | paired_bootstrap / tidepool | ar/panel2/16/ce/trajectory_ci_low | 1.911600223737983 |
| compute | paired_bootstrap / tidepool | ar/panel2/16/ce/window_ci_high | 2.1396493983255298 |
| compute | paired_bootstrap / tidepool | ar/panel2/16/ce/window_ci_low | 1.9224256686703696 |
| compute | paired_bootstrap / tidepool | ar/panel2/32/accuracy/mean_delta | -0.29595947265625 |
| compute | paired_bootstrap / tidepool | ar/panel2/32/accuracy/trajectory_ci_high | -0.27369519545395377 |
| compute | paired_bootstrap / tidepool | ar/panel2/32/accuracy/trajectory_ci_low | -0.31792368224906353 |
| compute | paired_bootstrap / tidepool | ar/panel2/32/accuracy/window_ci_high | -0.27733917236328126 |
| compute | paired_bootstrap / tidepool | ar/panel2/32/accuracy/window_ci_low | -0.31421051025390623 |
| compute | paired_bootstrap / tidepool | ar/panel2/32/ce/mean_delta | 0.77865936141281988 |
| compute | paired_bootstrap / tidepool | ar/panel2/32/ce/trajectory_ci_high | 0.92198558135545816 |
| compute | paired_bootstrap / tidepool | ar/panel2/32/ce/trajectory_ci_low | 0.63419395349188445 |
| compute | paired_bootstrap / tidepool | ar/panel2/32/ce/window_ci_high | 0.91425769992689054 |
| compute | paired_bootstrap / tidepool | ar/panel2/32/ce/window_ci_low | 0.64417922877285216 |
| compute | paired_bootstrap / tidepool | ar/panel3/accuracy/mean_delta | -0.3037109375 |
| compute | paired_bootstrap / tidepool | ar/panel3/accuracy/trajectory_ci_high | -0.23189697265625003 |
| compute | paired_bootstrap / tidepool | ar/panel3/accuracy/trajectory_ci_low | -0.36777713607080104 |
| compute | paired_bootstrap / tidepool | ar/panel3/accuracy/window_ci_high | -0.24168701171875001 |
| compute | paired_bootstrap / tidepool | ar/panel3/accuracy/window_ci_low | -0.36232910156249998 |
| compute | paired_bootstrap / tidepool | ar/panel3/distinct2/mean_delta | 0.026562499999999992 |
| compute | paired_bootstrap / tidepool | ar/panel3/distinct2/trajectory_ci_high | 0.037099587396849196 |
| compute | paired_bootstrap / tidepool | ar/panel3/distinct2/trajectory_ci_low | 0.017674848484848484 |
| compute | paired_bootstrap / tidepool | ar/panel3/distinct2/window_ci_high | 0.036979166666666653 |
| compute | paired_bootstrap / tidepool | ar/panel3/distinct2/window_ci_low | 0.017187499999999994 |
| compute | paired_bootstrap / tidepool | mdlm/panel1/bpb/mean_delta | 0.28982494655677421 |
| compute | paired_bootstrap / tidepool | mdlm/panel1/bpb/trajectory_ci_high | 0.37375581258314161 |
| compute | paired_bootstrap / tidepool | mdlm/panel1/bpb/trajectory_ci_low | 0.2077420702504969 |
| compute | paired_bootstrap / tidepool | mdlm/panel1/bpb/window_ci_high | 0.38884649431428331 |
| compute | paired_bootstrap / tidepool | mdlm/panel1/bpb/window_ci_low | 0.19188598549055655 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/mean_delta | 0.06494140625 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/trajectory_ci_high | 0.076063239644970415 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/trajectory_ci_low | 0.054835341722557183 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/window_ci_high | 0.075442504882812497 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/window_ci_low | 0.054806518554687503 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/16/ce/mean_delta | -0.089469540327084054 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/16/ce/trajectory_ci_high | -0.04769564747957937 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/16/ce/trajectory_ci_low | -0.13197103067843613 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/16/ce/window_ci_high | -0.051042086658687827 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/16/ce/window_ci_low | -0.12767000089464725 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/mean_delta | 0.01275634765625 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/trajectory_ci_high | 0.019599313773192583 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/trajectory_ci_low | 0.0069371344461697723 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/window_ci_high | 0.020510864257812497 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/window_ci_low | 0.0052490234375 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/32/ce/mean_delta | 0.26518299632268999 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/32/ce/trajectory_ci_high | 0.2897260366761461 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/32/ce/trajectory_ci_low | 0.23994400469413585 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/32/ce/window_ci_high | 0.29311418928688199 |
| compute | paired_bootstrap / tidepool | mdlm/panel2/32/ce/window_ci_low | 0.23839294709630127 |
| compute | paired_bootstrap / tidepool | mdlm/panel3/accuracy/mean_delta | -0.00732421875 |
| compute | paired_bootstrap / tidepool | mdlm/panel3/accuracy/trajectory_ci_high | 0.0005228086004404113 |
| compute | paired_bootstrap / tidepool | mdlm/panel3/accuracy/trajectory_ci_low | -0.015137088660037878 |
| compute | paired_bootstrap / tidepool | mdlm/panel3/accuracy/window_ci_high | 0.0005004882812499889 |
| compute | paired_bootstrap / tidepool | mdlm/panel3/accuracy/window_ci_low | -0.01513671875 |
| compute | paired_bootstrap / tidepool | mdlm/panel3/distinct2/mean_delta | 0.016666666666666663 |
| compute | paired_bootstrap / tidepool | mdlm/panel3/distinct2/trajectory_ci_high | 0.023623782564369512 |
| compute | paired_bootstrap / tidepool | mdlm/panel3/distinct2/trajectory_ci_low | 0.010252525252525251 |
| compute | paired_bootstrap / tidepool | mdlm/panel3/distinct2/window_ci_high | 0.023958333333333325 |
| compute | paired_bootstrap / tidepool | mdlm/panel3/distinct2/window_ci_low | 0.0098958333333333311 |
| compute | quantization / tidepool | panel1/w4_delta_bpb | 0.0018800241994050282 |
| compute | quantization / tidepool | panel1/w4_kl | 0.0024278917349966535 |
| compute | quantization / tidepool | panel2/16/w4_delta_ce | 0.0088835198795260695 |
| compute | quantization / tidepool | ternary/bpb | 5.6099382188540368 |
| compute | quantization / tidepool | ternary/kl | 0.098939321988028517 |
| compute | quantization / tidepool | weights/max_row_peak_rms | 10.643079787438806 |
| compute | quantization / tidepool | weights/w4_relative_frobenius | 0.10250255339679154 |
| compute | quantization / ar | panel1/w4_delta_bpb | 0.027546240342175565 |
| compute | quantization / ar | panel1/w4_kl | 0.037305187815029284 |
| compute | quantization / ar | panel2/16/w4_delta_ce | 0.13844287366659724 |
| compute | quantization / ar | protected_table/bpb | 2.0947868745841864 |
| compute | quantization / ar | protected_table/payload | 113152 |
| compute | quantization / ar | ternary/bpb | 5.4767984524604136 |
| compute | quantization / ar | ternary/kl | 2.3204153705709083 |
| compute | quantization / ar | weights/max_row_peak_rms | 5.2443822276765149 |
| compute | quantization / ar | weights/w4_relative_frobenius | 0.094241711154377461 |
| compute | quantization / mdlm | panel1/w4_delta_bpb | 0.0050182794925284213 |
| compute | quantization / mdlm | panel1/w4_kl | 0.0045958860916447764 |
| compute | quantization / mdlm | panel2/16/w4_delta_ce | 0.010413218953170045 |
| compute | quantization / mdlm | protected_table/bpb | 5.0778520669547991 |
| compute | quantization / mdlm | protected_table/payload | 113152 |
| compute | quantization / mdlm | ternary/bpb | 5.2658559678700811 |
| compute | quantization / mdlm | ternary/kl | 0.1559504503068318 |
| compute | quantization / mdlm | weights/max_row_peak_rms | 7.0354208867659818 |
| compute | quantization / mdlm | weights/w4_relative_frobenius | 0.12260278838652167 |
| compute | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/mean_delta | -0.029296875 |
| compute | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/trajectory_ci_high | -0.0107421875 |
| compute | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/trajectory_ci_low | -0.0478515625 |
| compute | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/window_ci_high | -0.01171875 |
| compute | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/window_ci_low | -0.046875 |
| compute | causal_interventions / tidepool | ablation/complementary_pressure/ce/mean_delta | 0.12414049260648177 |
| compute | causal_interventions / tidepool | ablation/complementary_pressure/ce/trajectory_ci_high | 0.14537730097498125 |
| compute | causal_interventions / tidepool | ablation/complementary_pressure/ce/trajectory_ci_low | 0.10256881728048584 |
| compute | causal_interventions / tidepool | ablation/complementary_pressure/ce/window_ci_high | 0.14484400874383291 |
| compute | causal_interventions / tidepool | ablation/complementary_pressure/ce/window_ci_low | 0.10217985868715984 |
| compute | causal_interventions / tidepool | ablation/ell_identity/accuracy/mean_delta | 0.01171875 |
| compute | causal_interventions / tidepool | ablation/ell_identity/accuracy/trajectory_ci_high | 0.0244140625 |
| compute | causal_interventions / tidepool | ablation/ell_identity/accuracy/trajectory_ci_low | -0.0009765625 |
| compute | causal_interventions / tidepool | ablation/ell_identity/accuracy/window_ci_high | 0.024438476562499978 |
| compute | causal_interventions / tidepool | ablation/ell_identity/accuracy/window_ci_low | -0.0009765625 |
| compute | causal_interventions / tidepool | ablation/ell_identity/ce/mean_delta | -0.01610776210527487 |
| compute | causal_interventions / tidepool | ablation/ell_identity/ce/trajectory_ci_high | -0.003424874975620633 |
| compute | causal_interventions / tidepool | ablation/ell_identity/ce/trajectory_ci_low | -0.029277941209244936 |
| compute | causal_interventions / tidepool | ablation/ell_identity/ce/window_ci_high | -0.0031397410414866077 |
| compute | causal_interventions / tidepool | ablation/ell_identity/ce/window_ci_low | -0.028923178041840799 |
| compute | causal_interventions / tidepool | ablation/identity_rope/accuracy/mean_delta | 0.0048828125 |
| compute | causal_interventions / tidepool | ablation/identity_rope/accuracy/trajectory_ci_high | 0.015625 |
| compute | causal_interventions / tidepool | ablation/identity_rope/accuracy/trajectory_ci_low | -0.0068359375 |
| compute | causal_interventions / tidepool | ablation/identity_rope/accuracy/window_ci_high | 0.0166015625 |
| compute | causal_interventions / tidepool | ablation/identity_rope/accuracy/window_ci_low | -0.005859375 |
| compute | causal_interventions / tidepool | ablation/identity_rope/ce/mean_delta | -0.002939955748418939 |
| compute | causal_interventions / tidepool | ablation/identity_rope/ce/trajectory_ci_high | 0.0089778035670010775 |
| compute | causal_interventions / tidepool | ablation/identity_rope/ce/trajectory_ci_low | -0.015178578148703265 |
| compute | causal_interventions / tidepool | ablation/identity_rope/ce/window_ci_high | 0.0089452941958959743 |
| compute | causal_interventions / tidepool | ablation/identity_rope/ce/window_ci_low | -0.015079295534659292 |
| compute | causal_interventions / tidepool | ablation/lambda0/accuracy/mean_delta | -0.021728515625 |
| compute | causal_interventions / tidepool | ablation/lambda0/accuracy/trajectory_ci_high | -0.015502261207217262 |
| compute | causal_interventions / tidepool | ablation/lambda0/accuracy/trajectory_ci_low | -0.027320359281437126 |
| compute | causal_interventions / tidepool | ablation/lambda0/accuracy/window_ci_high | -0.0167236328125 |
| compute | causal_interventions / tidepool | ablation/lambda0/accuracy/window_ci_low | -0.0267333984375 |
| compute | causal_interventions / tidepool | ablation/lambda0/ce/mean_delta | 0.075753623226332362 |
| compute | causal_interventions / tidepool | ablation/lambda0/ce/trajectory_ci_high | 0.08295141481859282 |
| compute | causal_interventions / tidepool | ablation/lambda0/ce/trajectory_ci_low | 0.067916735250443255 |
| compute | causal_interventions / tidepool | ablation/lambda0/ce/window_ci_high | 0.083752175505729221 |
| compute | causal_interventions / tidepool | ablation/lambda0/ce/window_ci_low | 0.067826891808858245 |
| compute | causal_interventions / tidepool | ablation/mu0/accuracy/mean_delta | -0.000732421875 |
| compute | causal_interventions / tidepool | ablation/mu0/accuracy/trajectory_ci_high | 0.00047530780372985693 |
| compute | causal_interventions / tidepool | ablation/mu0/accuracy/trajectory_ci_low | -0.001897896023887875 |
| compute | causal_interventions / tidepool | ablation/mu0/accuracy/window_ci_high | 0.00048828125 |
| compute | causal_interventions / tidepool | ablation/mu0/accuracy/window_ci_low | -0.001953125 |
| compute | causal_interventions / tidepool | ablation/mu0/ce/mean_delta | -0.0010965166209442982 |
| compute | causal_interventions / tidepool | ablation/mu0/ce/trajectory_ci_high | -0.00036274769811506615 |
| compute | causal_interventions / tidepool | ablation/mu0/ce/trajectory_ci_low | -0.0018440973773743903 |
| compute | causal_interventions / tidepool | ablation/mu0/ce/window_ci_high | -0.0002958332394085157 |
| compute | causal_interventions / tidepool | ablation/mu0/ce/window_ci_low | -0.0018787301094026743 |
| compute | causal_interventions / tidepool | complementary_pressure/accuracy | 0.1689453125 |
| compute | causal_interventions / tidepool | complementary_pressure/ce | 4.737521333456046 |
| compute | causal_interventions / tidepool | complementary_pressure/ns | 22737003 |
| compute | causal_interventions / tidepool | corners/M00 | -1.2927463870394718 |
| compute | causal_interventions / tidepool | corners/M01 | -1.2915696528203284 |
| compute | causal_interventions / tidepool | corners/M10 | -1.2901731296996886 |
| compute | causal_interventions / tidepool | corners/M11 | -1.2908675034102437 |
| compute | causal_interventions / tidepool | corners/g_clean_v | 0.0007021494100847292 |
| compute | causal_interventions / tidepool | corners/g_noisy_v | 0.002573257339783197 |
| compute | causal_interventions / tidepool | corners/interaction | -0.0018711079296984678 |
| compute | causal_interventions / tidepool | corners/v_clean_g | -0.00069437371055514063 |
| compute | causal_interventions / tidepool | corners/v_noisy_g | 0.0011767342191433272 |
| compute | causal_interventions / tidepool | ell_identity/accuracy | 0.2099609375 |
| compute | causal_interventions / tidepool | ell_identity/ce | 4.5972730787442897 |
| compute | causal_interventions / tidepool | ell_identity/ns | 20104637 |
| compute | causal_interventions / tidepool | ema/mean/bpb/mean_delta | -0.38079024276191165 |
| compute | causal_interventions / tidepool | ema/mean/bpb/trajectory_ci_high | -0.32875005223898862 |
| compute | causal_interventions / tidepool | ema/mean/bpb/trajectory_ci_low | -0.4328279451224093 |
| compute | causal_interventions / tidepool | ema/mean/bpb/window_ci_high | -0.32772104939403812 |
| compute | causal_interventions / tidepool | ema/mean/bpb/window_ci_low | -0.43251631798160711 |
| compute | causal_interventions / tidepool | ema/shell/bpb/mean_delta | -0.40879371054642843 |
| compute | causal_interventions / tidepool | ema/shell/bpb/trajectory_ci_high | -0.35277012656094647 |
| compute | causal_interventions / tidepool | ema/shell/bpb/trajectory_ci_low | -0.46560637792200499 |
| compute | causal_interventions / tidepool | ema/shell/bpb/window_ci_high | -0.35322522394194122 |
| compute | causal_interventions / tidepool | ema/shell/bpb/window_ci_low | -0.46283905581389678 |
| compute | causal_interventions / tidepool | identity_rope/accuracy | 0.203125 |
| compute | causal_interventions / tidepool | identity_rope/ce | 4.6104408851011431 |
| compute | causal_interventions / tidepool | identity_rope/ns | 28843993 |
| compute | causal_interventions / tidepool | lambda0/accuracy | 0.1719970703125 |
| compute | causal_interventions / tidepool | lambda0/ce | 5.0448608405604016 |
| compute | causal_interventions / tidepool | lambda0/first64_accuracy | 0.177734375 |
| compute | causal_interventions / tidepool | lambda0/first64_ce | 4.6921562659207758 |
| compute | causal_interventions / tidepool | lambda0/ns | 159733964 |
| compute | causal_interventions / tidepool | mean/bpb | 4.994433425719782 |
| compute | causal_interventions / tidepool | mu0/accuracy | 0.1929931640625 |
| compute | causal_interventions / tidepool | mu0/ce | 4.9680107007131307 |
| compute | causal_interventions / tidepool | mu0/first64_accuracy | 0.197265625 |
| compute | causal_interventions / tidepool | mu0/first64_ce | 4.6137123138414573 |
| compute | causal_interventions / tidepool | mu0/ns | 223559353 |
| compute | causal_interventions / tidepool | shell/bpb | 4.9664299579352624 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/easy/flagged | 0 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/easy/hidden_pixels | 65536 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/easy/mse | 0.093443202780977966 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/easy/null_nearest | 0.0029480765431626251 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/easy/null_zero | 0.091470996996914106 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/easy/observed_changes | 0 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/easy/psnr | 10.294522844625437 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/hard/flagged | 0 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/hard/hidden_pixels | 65536 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/hard/mse | 0.13498295579781375 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/hard/null_nearest | 0.052650686716313747 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/hard/null_zero | 0.15245426031066076 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/hard/observed_changes | 0 |
| compute | full_visual_tiles / tidepool | visual_tiles/central/hard/psnr | 8.6972106609961397 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/easy/flagged | 0 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/easy/hidden_pixels | 65536 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/easy/mse | 0.02474461796294905 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/easy/null_nearest | 0.0017574461725811789 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/easy/null_zero | 0.091572078151561945 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/easy/observed_changes | 0 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/easy/psnr | 16.065192469594692 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/hard/flagged | 0 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/hard/hidden_pixels | 65536 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/hard/mse | 0.051508604686831827 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/hard/null_nearest | 0.040538956919629825 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/hard/null_zero | 0.15211669002307002 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/hard/observed_changes | 0 |
| compute | full_visual_tiles / tidepool | visual_tiles/random/hard/psnr | 12.881202145344284 |
| bytes | paired_bootstrap / tidepool | ar/panel1/bpb/mean_delta | 3.0639066462693174 |
| bytes | paired_bootstrap / tidepool | ar/panel1/bpb/trajectory_ci_high | 3.253390223120022 |
| bytes | paired_bootstrap / tidepool | ar/panel1/bpb/trajectory_ci_low | 2.8549556533827949 |
| bytes | paired_bootstrap / tidepool | ar/panel1/bpb/window_ci_high | 3.2641852039572905 |
| bytes | paired_bootstrap / tidepool | ar/panel1/bpb/window_ci_low | 2.8694291859136118 |
| bytes | paired_bootstrap / tidepool | ar/panel2/16/accuracy/mean_delta | -0.3751220703125 |
| bytes | paired_bootstrap / tidepool | ar/panel2/16/accuracy/trajectory_ci_high | -0.35386699870599569 |
| bytes | paired_bootstrap / tidepool | ar/panel2/16/accuracy/trajectory_ci_low | -0.39470299465970221 |
| bytes | paired_bootstrap / tidepool | ar/panel2/16/accuracy/window_ci_high | -0.3580322265625 |
| bytes | paired_bootstrap / tidepool | ar/panel2/16/accuracy/window_ci_low | -0.39270324707031251 |
| bytes | paired_bootstrap / tidepool | ar/panel2/16/ce/mean_delta | 1.9705463409755741 |
| bytes | paired_bootstrap / tidepool | ar/panel2/16/ce/trajectory_ci_high | 2.1008588500805327 |
| bytes | paired_bootstrap / tidepool | ar/panel2/16/ce/trajectory_ci_low | 1.8318265252942505 |
| bytes | paired_bootstrap / tidepool | ar/panel2/16/ce/window_ci_high | 2.084480219051025 |
| bytes | paired_bootstrap / tidepool | ar/panel2/16/ce/window_ci_low | 1.8636041393286651 |
| bytes | paired_bootstrap / tidepool | ar/panel2/32/accuracy/mean_delta | -0.29986572265625 |
| bytes | paired_bootstrap / tidepool | ar/panel2/32/accuracy/trajectory_ci_high | -0.28093266874057315 |
| bytes | paired_bootstrap / tidepool | ar/panel2/32/accuracy/trajectory_ci_low | -0.31740615933615429 |
| bytes | paired_bootstrap / tidepool | ar/panel2/32/accuracy/window_ci_high | -0.28466796875 |
| bytes | paired_bootstrap / tidepool | ar/panel2/32/accuracy/window_ci_low | -0.31598052978515623 |
| bytes | paired_bootstrap / tidepool | ar/panel2/32/ce/mean_delta | 0.6789382540364568 |
| bytes | paired_bootstrap / tidepool | ar/panel2/32/ce/trajectory_ci_high | 0.8211313533146799 |
| bytes | paired_bootstrap / tidepool | ar/panel2/32/ce/trajectory_ci_low | 0.52799821964397431 |
| bytes | paired_bootstrap / tidepool | ar/panel2/32/ce/window_ci_high | 0.81628936135688612 |
| bytes | paired_bootstrap / tidepool | ar/panel2/32/ce/window_ci_low | 0.54758231056162665 |
| bytes | paired_bootstrap / tidepool | ar/panel3/accuracy/mean_delta | -0.1533203125 |
| bytes | paired_bootstrap / tidepool | ar/panel3/accuracy/trajectory_ci_high | -0.10900811140285072 |
| bytes | paired_bootstrap / tidepool | ar/panel3/accuracy/trajectory_ci_low | -0.19597807384672619 |
| bytes | paired_bootstrap / tidepool | ar/panel3/accuracy/window_ci_high | -0.11326904296875001 |
| bytes | paired_bootstrap / tidepool | ar/panel3/accuracy/window_ci_low | -0.19825439453124999 |
| bytes | paired_bootstrap / tidepool | ar/panel3/distinct2/mean_delta | 0.045833333333333323 |
| bytes | paired_bootstrap / tidepool | ar/panel3/distinct2/trajectory_ci_high | 0.058586265884652947 |
| bytes | paired_bootstrap / tidepool | ar/panel3/distinct2/trajectory_ci_low | 0.032812293320105802 |
| bytes | paired_bootstrap / tidepool | ar/panel3/distinct2/window_ci_high | 0.060416666666666639 |
| bytes | paired_bootstrap / tidepool | ar/panel3/distinct2/window_ci_low | 0.033333333333333312 |
| bytes | paired_bootstrap / tidepool | mdlm/panel1/bpb/mean_delta | -0.0023215752399773151 |
| bytes | paired_bootstrap / tidepool | mdlm/panel1/bpb/trajectory_ci_high | 0.084449646189152225 |
| bytes | paired_bootstrap / tidepool | mdlm/panel1/bpb/trajectory_ci_low | -0.089507427618032681 |
| bytes | paired_bootstrap / tidepool | mdlm/panel1/bpb/window_ci_high | 0.089093993625616555 |
| bytes | paired_bootstrap / tidepool | mdlm/panel1/bpb/window_ci_low | -0.088214199195155066 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/mean_delta | 0.086669921875 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/trajectory_ci_high | 0.097143491602067186 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/trajectory_ci_low | 0.075947671440144873 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/window_ci_high | 0.097052001953124994 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/window_ci_low | 0.075436401367187503 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/16/ce/mean_delta | -0.17207462782017441 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/16/ce/trajectory_ci_high | -0.13232154605178872 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/16/ce/trajectory_ci_low | -0.2141275084490733 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/16/ce/window_ci_high | -0.12264352772534506 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/16/ce/window_ci_low | -0.21555334715693986 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/mean_delta | 0.02362060546875 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/trajectory_ci_high | 0.029570671313751025 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/trajectory_ci_low | 0.018343834554977862 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/window_ci_high | 0.031068420410156249 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/window_ci_low | 0.01641845703125 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/32/ce/mean_delta | 0.25809635482701254 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/32/ce/trajectory_ci_high | 0.28323469817560554 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/32/ce/trajectory_ci_low | 0.22898900653085799 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/32/ce/window_ci_high | 0.28924099893824351 |
| bytes | paired_bootstrap / tidepool | mdlm/panel2/32/ce/window_ci_low | 0.22841278217503544 |
| bytes | paired_bootstrap / tidepool | mdlm/panel3/accuracy/mean_delta | -0.00244140625 |
| bytes | paired_bootstrap / tidepool | mdlm/panel3/accuracy/trajectory_ci_high | 0.0081111718798485694 |
| bytes | paired_bootstrap / tidepool | mdlm/panel3/accuracy/trajectory_ci_low | -0.012218045112781954 |
| bytes | paired_bootstrap / tidepool | mdlm/panel3/accuracy/window_ci_high | 0.00830078125 |
| bytes | paired_bootstrap / tidepool | mdlm/panel3/accuracy/window_ci_low | -0.012219238281249999 |
| bytes | paired_bootstrap / tidepool | mdlm/panel3/distinct2/mean_delta | 0.015104166666666663 |
| bytes | paired_bootstrap / tidepool | mdlm/panel3/distinct2/trajectory_ci_high | 0.02240896358543416 |
| bytes | paired_bootstrap / tidepool | mdlm/panel3/distinct2/trajectory_ci_low | 0.0082032520325203244 |
| bytes | paired_bootstrap / tidepool | mdlm/panel3/distinct2/window_ci_high | 0.022408854166666652 |
| bytes | paired_bootstrap / tidepool | mdlm/panel3/distinct2/window_ci_low | 0.0078124999999999983 |
| bytes | quantization / tidepool | panel1/w4_delta_bpb | -0.013452011877634895 |
| bytes | quantization / tidepool | panel1/w4_kl | 0.0027095640088576111 |
| bytes | quantization / tidepool | panel2/16/w4_delta_ce | 0.0090439953152374741 |
| bytes | quantization / tidepool | ternary/bpb | 5.4900844559895647 |
| bytes | quantization / tidepool | ternary/kl | 0.16309635785166368 |
| bytes | quantization / tidepool | weights/max_row_peak_rms | 9.1476037673924608 |
| bytes | quantization / tidepool | weights/w4_relative_frobenius | 0.10422421381342752 |
| bytes | quantization / ar | panel1/w4_delta_bpb | 0.032078888155556484 |
| bytes | quantization / ar | panel1/w4_kl | 0.032108465703174001 |
| bytes | quantization / ar | panel2/16/w4_delta_ce | 0.058089764310028436 |
| bytes | quantization / ar | protected_table/bpb | 2.0447718948120848 |
| bytes | quantization / ar | protected_table/payload | 113152 |
| bytes | quantization / ar | ternary/bpb | 5.2374324035774729 |
| bytes | quantization / ar | ternary/kl | 2.2963182531457358 |
| bytes | quantization / ar | weights/max_row_peak_rms | 5.4147909174168758 |
| bytes | quantization / ar | weights/w4_relative_frobenius | 0.093767837515043542 |
| bytes | quantization / mdlm | panel1/w4_delta_bpb | 0.0050182794925284213 |
| bytes | quantization / mdlm | panel1/w4_kl | 0.0045958860916447764 |
| bytes | quantization / mdlm | panel2/16/w4_delta_ce | 0.010413218953170045 |
| bytes | quantization / mdlm | protected_table/bpb | 5.0778520669547991 |
| bytes | quantization / mdlm | protected_table/payload | 113152 |
| bytes | quantization / mdlm | ternary/bpb | 5.2658559678700811 |
| bytes | quantization / mdlm | ternary/kl | 0.1559504503068318 |
| bytes | quantization / mdlm | weights/max_row_peak_rms | 7.0354208867659818 |
| bytes | quantization / mdlm | weights/w4_relative_frobenius | 0.12260278838652167 |
| bytes | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/mean_delta | -0.02734375 |
| bytes | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/trajectory_ci_high | -0.0146484375 |
| bytes | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/trajectory_ci_low | -0.041015625 |
| bytes | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/window_ci_high | -0.0146484375 |
| bytes | causal_interventions / tidepool | ablation/complementary_pressure/accuracy/window_ci_low | -0.041015625 |
| bytes | causal_interventions / tidepool | ablation/complementary_pressure/ce/mean_delta | 0.1257573870571205 |
| bytes | causal_interventions / tidepool | ablation/complementary_pressure/ce/trajectory_ci_high | 0.15396584572025362 |
| bytes | causal_interventions / tidepool | ablation/complementary_pressure/ce/trajectory_ci_low | 0.092894924764352044 |
| bytes | causal_interventions / tidepool | ablation/complementary_pressure/ce/window_ci_high | 0.15702291045086411 |
| bytes | causal_interventions / tidepool | ablation/complementary_pressure/ce/window_ci_low | 0.093559304960740081 |
| bytes | causal_interventions / tidepool | ablation/ell_identity/accuracy/mean_delta | 0.0126953125 |
| bytes | causal_interventions / tidepool | ablation/ell_identity/accuracy/trajectory_ci_high | 0.0224609375 |
| bytes | causal_interventions / tidepool | ablation/ell_identity/accuracy/trajectory_ci_low | 0.0029296875 |
| bytes | causal_interventions / tidepool | ablation/ell_identity/accuracy/window_ci_high | 0.0224609375 |
| bytes | causal_interventions / tidepool | ablation/ell_identity/accuracy/window_ci_low | 0.0029296875 |
| bytes | causal_interventions / tidepool | ablation/ell_identity/ce/mean_delta | -0.037100662281654095 |
| bytes | causal_interventions / tidepool | ablation/ell_identity/ce/trajectory_ci_high | -0.023770288358069439 |
| bytes | causal_interventions / tidepool | ablation/ell_identity/ce/trajectory_ci_low | -0.051884417298692753 |
| bytes | causal_interventions / tidepool | ablation/ell_identity/ce/window_ci_high | -0.023031815288978102 |
| bytes | causal_interventions / tidepool | ablation/ell_identity/ce/window_ci_low | -0.0505155963235717 |
| bytes | causal_interventions / tidepool | ablation/identity_rope/accuracy/mean_delta | -0.00390625 |
| bytes | causal_interventions / tidepool | ablation/identity_rope/accuracy/trajectory_ci_high | 0.005859375 |
| bytes | causal_interventions / tidepool | ablation/identity_rope/accuracy/trajectory_ci_low | -0.0126953125 |
| bytes | causal_interventions / tidepool | ablation/identity_rope/accuracy/window_ci_high | 0.0048828125 |
| bytes | causal_interventions / tidepool | ablation/identity_rope/accuracy/window_ci_low | -0.0126953125 |
| bytes | causal_interventions / tidepool | ablation/identity_rope/ce/mean_delta | 0.029182185748969226 |
| bytes | causal_interventions / tidepool | ablation/identity_rope/ce/trajectory_ci_high | 0.039194734463856226 |
| bytes | causal_interventions / tidepool | ablation/identity_rope/ce/trajectory_ci_low | 0.019261727234301366 |
| bytes | causal_interventions / tidepool | ablation/identity_rope/ce/window_ci_high | 0.039197305027648163 |
| bytes | causal_interventions / tidepool | ablation/identity_rope/ce/window_ci_low | 0.020387935289341637 |
| bytes | causal_interventions / tidepool | ablation/lambda0/accuracy/mean_delta | -0.002685546875 |
| bytes | causal_interventions / tidepool | ablation/lambda0/accuracy/trajectory_ci_high | 0.0023088592233009679 |
| bytes | causal_interventions / tidepool | ablation/lambda0/accuracy/trajectory_ci_low | -0.0070122861542506248 |
| bytes | causal_interventions / tidepool | ablation/lambda0/accuracy/window_ci_high | 0.0019561767578124972 |
| bytes | causal_interventions / tidepool | ablation/lambda0/accuracy/window_ci_low | -0.0073272705078124998 |
| bytes | causal_interventions / tidepool | ablation/lambda0/ce/mean_delta | 0.046268899210871448 |
| bytes | causal_interventions / tidepool | ablation/lambda0/ce/trajectory_ci_high | 0.052805587658188671 |
| bytes | causal_interventions / tidepool | ablation/lambda0/ce/trajectory_ci_low | 0.038736218208245396 |
| bytes | causal_interventions / tidepool | ablation/lambda0/ce/window_ci_high | 0.05421911858794598 |
| bytes | causal_interventions / tidepool | ablation/lambda0/ce/window_ci_low | 0.038385334560388819 |
| bytes | causal_interventions / tidepool | ablation/mu0/accuracy/mean_delta | 0.0009765625 |
| bytes | causal_interventions / tidepool | ablation/mu0/accuracy/trajectory_ci_high | 0.0019052197802197797 |
| bytes | causal_interventions / tidepool | ablation/mu0/accuracy/trajectory_ci_low | 0.00011927480916030534 |
| bytes | causal_interventions / tidepool | ablation/mu0/accuracy/window_ci_high | 0.0018310546875 |
| bytes | causal_interventions / tidepool | ablation/mu0/accuracy/window_ci_low | 0.0001220703125 |
| bytes | causal_interventions / tidepool | ablation/mu0/ce/mean_delta | -0.0039660322709597802 |
| bytes | causal_interventions / tidepool | ablation/mu0/ce/trajectory_ci_high | -0.0034577332061158693 |
| bytes | causal_interventions / tidepool | ablation/mu0/ce/trajectory_ci_low | -0.0044267110854278712 |
| bytes | causal_interventions / tidepool | ablation/mu0/ce/window_ci_high | -0.0034657945453728653 |
| bytes | causal_interventions / tidepool | ablation/mu0/ce/window_ci_low | -0.0045394725386323463 |
| bytes | causal_interventions / tidepool | complementary_pressure/accuracy | 0.1923828125 |
| bytes | causal_interventions / tidepool | complementary_pressure/ce | 4.5951709381898604 |
| bytes | causal_interventions / tidepool | complementary_pressure/ns | 20084121 |
| bytes | causal_interventions / tidepool | corners/M00 | -1.1191857959265121 |
| bytes | causal_interventions / tidepool | corners/M01 | -1.118750503815761 |
| bytes | causal_interventions / tidepool | corners/M10 | -1.118397886490186 |
| bytes | causal_interventions / tidepool | corners/M11 | -1.1183796315910683 |
| bytes | causal_interventions / tidepool | corners/g_clean_v | 0.00037087222469267545 |
| bytes | causal_interventions / tidepool | corners/g_noisy_v | 0.00078790943632611743 |
| bytes | causal_interventions / tidepool | corners/interaction | -0.00041703721163344198 |
| bytes | causal_interventions / tidepool | corners/v_clean_g | 1.8254899117664536e-05 |
| bytes | causal_interventions / tidepool | corners/v_noisy_g | 0.00043529211075110652 |
| bytes | causal_interventions / tidepool | ell_identity/accuracy | 0.232421875 |
| bytes | causal_interventions / tidepool | ell_identity/ce | 4.4323128888510874 |
| bytes | causal_interventions / tidepool | ell_identity/ns | 19787499 |
| bytes | causal_interventions / tidepool | ema/mean/bpb/mean_delta | -0.3026543252809723 |
| bytes | causal_interventions / tidepool | ema/mean/bpb/trajectory_ci_high | -0.24373340479881175 |
| bytes | causal_interventions / tidepool | ema/mean/bpb/trajectory_ci_low | -0.36481670359184276 |
| bytes | causal_interventions / tidepool | ema/mean/bpb/window_ci_high | -0.24028218454732833 |
| bytes | causal_interventions / tidepool | ema/mean/bpb/window_ci_low | -0.3623033808436637 |
| bytes | causal_interventions / tidepool | ema/shell/bpb/mean_delta | -0.32971791666468697 |
| bytes | causal_interventions / tidepool | ema/shell/bpb/trajectory_ci_high | -0.26797354157565872 |
| bytes | causal_interventions / tidepool | ema/shell/bpb/trajectory_ci_low | -0.39392439858021155 |
| bytes | causal_interventions / tidepool | ema/shell/bpb/window_ci_high | -0.2629161729950889 |
| bytes | causal_interventions / tidepool | ema/shell/bpb/window_ci_low | -0.39185117407422948 |
| bytes | causal_interventions / tidepool | identity_rope/accuracy | 0.2158203125 |
| bytes | causal_interventions / tidepool | identity_rope/ce | 4.4985957368817093 |
| bytes | causal_interventions / tidepool | identity_rope/ns | 19088670 |
| bytes | causal_interventions / tidepool | lambda0/accuracy | 0.2127685546875 |
| bytes | causal_interventions / tidepool | lambda0/ce | 4.9327710290518549 |
| bytes | causal_interventions / tidepool | lambda0/first64_accuracy | 0.228515625 |
| bytes | causal_interventions / tidepool | lambda0/first64_ce | 4.4553766392459275 |
| bytes | causal_interventions / tidepool | lambda0/ns | 154962128 |
| bytes | causal_interventions / tidepool | mean/bpb | 4.7804228214039686 |
| bytes | causal_interventions / tidepool | mu0/accuracy | 0.2164306640625 |
| bytes | causal_interventions / tidepool | mu0/ce | 4.8825360975700196 |
| bytes | causal_interventions / tidepool | mu0/first64_accuracy | 0.2216796875 |
| bytes | causal_interventions / tidepool | mu0/first64_ce | 4.4673390270146989 |
| bytes | causal_interventions / tidepool | mu0/ns | 166406463 |
| bytes | causal_interventions / tidepool | shell/bpb | 4.7533592300202505 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/easy/flagged | 0 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/easy/hidden_pixels | 65536 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/easy/mse | 0.090374119902394467 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/easy/null_nearest | 0.0029480765431626251 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/easy/null_zero | 0.091470996996914106 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/easy/observed_changes | 0 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/easy/psnr | 10.439559190019185 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/hard/flagged | 0 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/hard/hidden_pixels | 65536 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/hard/mse | 0.12886178387267819 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/hard/null_nearest | 0.052650686716313747 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/hard/null_zero | 0.15245426031066076 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/hard/observed_changes | 0 |
| bytes | full_visual_tiles / tidepool | visual_tiles/central/hard/psnr | 8.8987586087809305 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/easy/flagged | 0 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/easy/hidden_pixels | 65536 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/easy/mse | 0.026160018450129514 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/easy/null_nearest | 0.0017574461725811789 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/easy/null_zero | 0.091572078151561945 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/easy/observed_changes | 0 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/easy/psnr | 15.823619540485879 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/hard/flagged | 0 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/hard/hidden_pixels | 65536 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/hard/mse | 0.050889235294014484 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/hard/null_nearest | 0.040538956919629825 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/hard/null_zero | 0.15211669002307002 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/hard/observed_changes | 0 |
| bytes | full_visual_tiles / tidepool | visual_tiles/random/hard/psnr | 12.933740751649259 |
| init | paired_bootstrap / tidepool | ar/panel1/bpb/mean_delta | 2.0198464640019771 |
| init | paired_bootstrap / tidepool | ar/panel1/bpb/trajectory_ci_high | 2.2366384995175652 |
| init | paired_bootstrap / tidepool | ar/panel1/bpb/trajectory_ci_low | 1.7917447064937728 |
| init | paired_bootstrap / tidepool | ar/panel1/bpb/window_ci_high | 2.2109025671521323 |
| init | paired_bootstrap / tidepool | ar/panel1/bpb/window_ci_low | 1.8208967855792655 |
| init | paired_bootstrap / tidepool | ar/panel2/16/accuracy/mean_delta | -0.0067138671875 |
| init | paired_bootstrap / tidepool | ar/panel2/16/accuracy/trajectory_ci_high | -0.004255836575875486 |
| init | paired_bootstrap / tidepool | ar/panel2/16/accuracy/trajectory_ci_low | -0.0093192721095905189 |
| init | paired_bootstrap / tidepool | ar/panel2/16/accuracy/window_ci_high | -0.0042724609375 |
| init | paired_bootstrap / tidepool | ar/panel2/16/accuracy/window_ci_low | -0.00927734375 |
| init | paired_bootstrap / tidepool | ar/panel2/16/ce/mean_delta | 2.1168091513955671 |
| init | paired_bootstrap / tidepool | ar/panel2/16/ce/trajectory_ci_high | 2.1872123178988372 |
| init | paired_bootstrap / tidepool | ar/panel2/16/ce/trajectory_ci_low | 2.0308978548988668 |
| init | paired_bootstrap / tidepool | ar/panel2/16/ce/window_ci_high | 2.189833346080639 |
| init | paired_bootstrap / tidepool | ar/panel2/16/ce/window_ci_low | 2.0433409375560609 |
| init | paired_bootstrap / tidepool | ar/panel2/32/accuracy/mean_delta | -0.00506591796875 |
| init | paired_bootstrap / tidepool | ar/panel2/32/accuracy/trajectory_ci_high | -0.0034104413682372278 |
| init | paired_bootstrap / tidepool | ar/panel2/32/accuracy/trajectory_ci_low | -0.0065338533748859843 |
| init | paired_bootstrap / tidepool | ar/panel2/32/accuracy/window_ci_high | -0.00341796875 |
| init | paired_bootstrap / tidepool | ar/panel2/32/accuracy/window_ci_low | -0.0067138671875 |
| init | paired_bootstrap / tidepool | ar/panel2/32/ce/mean_delta | 2.2111032158131714 |
| init | paired_bootstrap / tidepool | ar/panel2/32/ce/trajectory_ci_high | 2.2761096478167042 |
| init | paired_bootstrap / tidepool | ar/panel2/32/ce/trajectory_ci_low | 2.1319629940573925 |
| init | paired_bootstrap / tidepool | ar/panel2/32/ce/window_ci_high | 2.2724903993324284 |
| init | paired_bootstrap / tidepool | ar/panel2/32/ce/window_ci_low | 2.1527920176583994 |
| init | paired_bootstrap / tidepool | ar/panel3/accuracy/mean_delta | 0 |
| init | paired_bootstrap / tidepool | ar/panel3/accuracy/trajectory_ci_high | 0.0036780417295123164 |
| init | paired_bootstrap / tidepool | ar/panel3/accuracy/trajectory_ci_low | -0.0034448818897637795 |
| init | paired_bootstrap / tidepool | ar/panel3/accuracy/window_ci_high | 0.0034301757812499889 |
| init | paired_bootstrap / tidepool | ar/panel3/accuracy/window_ci_low | -0.00341796875 |
| init | paired_bootstrap / tidepool | ar/panel3/distinct2/mean_delta | -0.004687499999999999 |
| init | paired_bootstrap / tidepool | ar/panel3/distinct2/trajectory_ci_high | -0.0015621971899224805 |
| init | paired_bootstrap / tidepool | ar/panel3/distinct2/trajectory_ci_low | -0.0083966279712548355 |
| init | paired_bootstrap / tidepool | ar/panel3/distinct2/window_ci_high | -0.0015624999999999997 |
| init | paired_bootstrap / tidepool | ar/panel3/distinct2/window_ci_low | -0.0083333333333333315 |
| init | paired_bootstrap / tidepool | mdlm/panel1/bpb/mean_delta | 1.9921409388657862 |
| init | paired_bootstrap / tidepool | mdlm/panel1/bpb/trajectory_ci_high | 2.2114061306208606 |
| init | paired_bootstrap / tidepool | mdlm/panel1/bpb/trajectory_ci_low | 1.7642761148636523 |
| init | paired_bootstrap / tidepool | mdlm/panel1/bpb/window_ci_high | 2.1860427136966223 |
| init | paired_bootstrap / tidepool | mdlm/panel1/bpb/window_ci_low | 1.7832634945461414 |
| init | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/mean_delta | 0.0006103515625 |
| init | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/trajectory_ci_high | 0.002164147708954226 |
| init | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/trajectory_ci_low | -0.00077955137343601905 |
| init | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/window_ci_high | 0.0020782470703124972 |
| init | paired_bootstrap / tidepool | mdlm/panel2/16/accuracy/window_ci_low | -0.0008544921875 |
| init | paired_bootstrap / tidepool | mdlm/panel2/16/ce/mean_delta | 2.1149442754875136 |
| init | paired_bootstrap / tidepool | mdlm/panel2/16/ce/trajectory_ci_high | 2.1844328295753632 |
| init | paired_bootstrap / tidepool | mdlm/panel2/16/ce/trajectory_ci_low | 2.030304975742089 |
| init | paired_bootstrap / tidepool | mdlm/panel2/16/ce/window_ci_high | 2.1890347352715223 |
| init | paired_bootstrap / tidepool | mdlm/panel2/16/ce/window_ci_low | 2.0414669201200994 |
| init | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/mean_delta | 0.00274658203125 |
| init | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/trajectory_ci_high | 0.0036764705882352941 |
| init | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/trajectory_ci_low | 0.001906988188976378 |
| init | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/window_ci_high | 0.00372314453125 |
| init | paired_bootstrap / tidepool | mdlm/panel2/32/accuracy/window_ci_low | 0.0018310546875 |
| init | paired_bootstrap / tidepool | mdlm/panel2/32/ce/mean_delta | 2.2140794816642257 |
| init | paired_bootstrap / tidepool | mdlm/panel2/32/ce/trajectory_ci_high | 2.2795555895000703 |
| init | paired_bootstrap / tidepool | mdlm/panel2/32/ce/trajectory_ci_low | 2.1358326250883475 |
| init | paired_bootstrap / tidepool | mdlm/panel2/32/ce/window_ci_high | 2.2737739669643111 |
| init | paired_bootstrap / tidepool | mdlm/panel2/32/ce/window_ci_low | 2.1586817364179218 |
| init | paired_bootstrap / tidepool | mdlm/panel3/accuracy/mean_delta | -0.001953125 |
| init | paired_bootstrap / tidepool | mdlm/panel3/accuracy/trajectory_ci_high | 0.002403846153846154 |
| init | paired_bootstrap / tidepool | mdlm/panel3/accuracy/trajectory_ci_low | -0.0060004629629629627 |
| init | paired_bootstrap / tidepool | mdlm/panel3/accuracy/window_ci_high | 0.00146484375 |
| init | paired_bootstrap / tidepool | mdlm/panel3/accuracy/window_ci_low | -0.005859375 |
| init | paired_bootstrap / tidepool | mdlm/panel3/distinct2/mean_delta | -0.004687499999999999 |
| init | paired_bootstrap / tidepool | mdlm/panel3/distinct2/trajectory_ci_high | -0.0015621971899224805 |
| init | paired_bootstrap / tidepool | mdlm/panel3/distinct2/trajectory_ci_low | -0.0083966279712548355 |
| init | paired_bootstrap / tidepool | mdlm/panel3/distinct2/window_ci_high | -0.0015624999999999997 |
| init | paired_bootstrap / tidepool | mdlm/panel3/distinct2/window_ci_low | -0.0083333333333333315 |
| init | quantization / tidepool | panel1/w4_delta_bpb | -0.15370288153579637 |
| init | quantization / tidepool | panel1/w4_kl | 0.029530905189422304 |
| init | quantization / tidepool | panel2/16/w4_delta_ce | -0.18458003132495371 |
| init | quantization / tidepool | ternary/bpb | 9.8657259705996267 |
| init | quantization / tidepool | ternary/kl | 0.57249260871703023 |
| init | quantization / tidepool | weights/max_row_peak_rms | 4.6711997417254407 |
| init | quantization / tidepool | weights/w4_relative_frobenius | 0.097476135127651325 |
| init | quantization / ar | panel1/w4_delta_bpb | 0.014225062825127033 |
| init | quantization / ar | panel1/w4_kl | 0.0028350131936993881 |
| init | quantization / ar | panel2/16/w4_delta_ce | 0.0074068122056889507 |
| init | quantization / ar | protected_table/bpb | 7.9866869585351061 |
| init | quantization / ar | protected_table/payload | 113152 |
| init | quantization / ar | ternary/bpb | 8.0236918698270543 |
| init | quantization / ar | ternary/kl | 0.016563891383634451 |
| init | quantization / ar | weights/max_row_peak_rms | 4.1461242509949878 |
| init | quantization / ar | weights/w4_relative_frobenius | 0.084882341793120403 |
| init | quantization / mdlm | panel1/w4_delta_bpb | -0.022149019194807273 |
| init | quantization / mdlm | panel1/w4_kl | 0.0019798229355448144 |
| init | quantization / mdlm | panel2/16/w4_delta_ce | -0.0044559560549730648 |
| init | quantization / mdlm | protected_table/bpb | 7.9799615573957716 |
| init | quantization / mdlm | protected_table/payload | 113152 |
| init | quantization / mdlm | ternary/bpb | 8.0304015466266954 |
| init | quantization / mdlm | ternary/kl | 0.012330874867662375 |
| init | quantization / mdlm | weights/max_row_peak_rms | 4.1029679718245378 |
| init | quantization / mdlm | weights/w4_relative_frobenius | 0.084187163983982752 |

### Spectral health (exact down-projection inputs)

| Point | Arm | Panel holes | Layer | Max/RMS | Max/median | Centered max/median | PR | Correlation | Entropy bits | Effective rank | Top 1% energy |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| init | tidepool | 16 | 0 | 1.9750700122858214 | 1.1680736422148725 | 1.1566213162485899 | 2.8359187240765986 | 0.78384698730518876 | 3.3809047868685003 | 10.417265988544706 | 0.021145970387315347 |
| init | tidepool | 16 | 1 | 2.0812413093028126 | 1.4427531196375893 | 1.2785031504804156 | 4.2660821191550529 | 0.72204203026950176 | 4.0204287208606058 | 16.228173432200698 | 0.027710308281348052 |
| init | tidepool | 16 | 2 | 1.7731490344093945 | 1.2341975106188432 | 1.1643242270662251 | 4.0585467056316071 | 0.72625437051717667 | 3.6793826546214481 | 12.811634626253475 | 0.02431241279713103 |
| init | tidepool | 16 | 3 | 1.733549201334633 | 1.2554844941680516 | 1.1641064937052314 | 4.0342755727309205 | 0.73659628431974344 | 3.6638782552037563 | 12.67468735003831 | 0.024508873958036186 |
| init | tidepool | 16 | 4 | 1.7168521378637362 | 1.2482044507762475 | 1.1640459427301932 | 3.9835895430734194 | 0.74335762719892151 | 3.6461149646630582 | 12.519586121703535 | 0.024330802772915997 |
| init | tidepool | 16 | 5 | 1.7170715615020118 | 1.2377945381786326 | 1.1624206180759589 | 3.9752938955153554 | 0.74663036599209232 | 3.644456360658777 | 12.505201166236825 | 0.024150939777521613 |
| init | tidepool | 16 | 6 | 1.7110208312808746 | 1.2514502575672055 | 1.1607945183368109 | 3.9525160767452143 | 0.75043904458146249 | 3.6354975652299077 | 12.427787430085282 | 0.024451790901782958 |
| init | tidepool | 16 | 7 | 1.7122169491786829 | 1.2558819309600535 | 1.1612566385716561 | 3.9511611870355736 | 0.75094293571500492 | 3.6347323301924046 | 12.421197224699021 | 0.024541067197028726 |
| init | tidepool | 32 | 0 | 1.9980515023157486 | 1.1313812060104329 | 1.1394733035312106 | 2.9968964375841125 | 0.77385107866754188 | 3.5173071216736997 | 11.450249435829218 | 0.01961147759004802 |
| init | tidepool | 32 | 1 | 2.1285047438669138 | 1.4191150946591624 | 1.2598323871636792 | 4.0210308140596807 | 0.72340248070448676 | 3.9696717903860206 | 15.667160115099557 | 0.02717266363391662 |
| init | tidepool | 32 | 2 | 1.813030207017587 | 1.2052390190048632 | 1.1484397686557781 | 3.8944664616544666 | 0.73417271971468445 | 3.6482466491856078 | 12.538098373765813 | 0.023500783612363633 |
| init | tidepool | 32 | 3 | 1.7379986106876708 | 1.226238416119013 | 1.1444108496261174 | 3.7665169086835126 | 0.75327154658485151 | 3.5912393075513629 | 12.052322750581014 | 0.023880119708231062 |
| init | tidepool | 32 | 4 | 1.708674618620462 | 1.2259517234220758 | 1.1511816097549079 | 3.6748019548249768 | 0.76420903385807792 | 3.5529596716854286 | 11.736738666327037 | 0.023836131770254728 |
| init | tidepool | 32 | 5 | 1.7072391564135392 | 1.2268217931471022 | 1.1554125506017996 | 3.6909318270737863 | 0.76573176845700686 | 3.5609570551673349 | 11.801980340826692 | 0.024081599989573137 |
| init | tidepool | 32 | 6 | 1.6996862221205939 | 1.2348634949879027 | 1.15877765910755 | 3.6711410089256202 | 0.76880504896828139 | 3.5525513000514777 | 11.733416915905584 | 0.024299951894593906 |
| init | tidepool | 32 | 7 | 1.7003214678441636 | 1.2383454793140733 | 1.1584549846427916 | 3.671169486825653 | 0.76919445130339092 | 3.5523619446783856 | 11.731876992584837 | 0.024397430452973202 |
| init | ar | 16 | 0 | 17.91831456887483 | 3.9061394354900303 | 3.6007578606835375 | 18.330841694626713 | 0.64843870517397217 | 5.3108815187702749 | 39.694893452668211 | 0.1301632775609905 |
| init | ar | 16 | 1 | 18.636903843761328 | 5.1868885654766537 | 4.1269012350201937 | 22.329917458856087 | 0.60715089248834841 | 5.6024446665432786 | 48.585188683428953 | 0.16615310953827481 |
| init | ar | 32 | 0 | 15.688284436600789 | 6.3399715347459829 | 4.4515380856223263 | 9.7636236366598439 | 0.77870832556484471 | 4.5346055013873157 | 23.176736029792274 | 0.22549740266178098 |
| init | ar | 32 | 1 | 19.732270438873652 | 6.5976877873876152 | 6.2557823047890997 | 10.674771731569834 | 0.66593158189449675 | 4.7713204942051997 | 27.309301217608777 | 0.2031978354366365 |
| init | mdlm | 16 | 0 | 14.969771010257579 | 6.6000672338899236 | 5.2301033753413497 | 16.553852395322536 | 0.65578668922928685 | 4.9258651437124392 | 30.397170735891578 | 0.17065350103013238 |
| init | mdlm | 16 | 1 | 17.43229415386638 | 7.6083547591810685 | 4.2951181726806213 | 18.801327068225056 | 0.56696066756577612 | 5.126891030227144 | 34.942018120498396 | 0.21433471529690665 |
| init | mdlm | 32 | 0 | 17.084888935997164 | 8.7483765664878597 | 7.3454560080447511 | 11.23309524292149 | 0.6845131720927734 | 4.3570029842639473 | 20.492200170048161 | 0.19448345920399557 |
| init | mdlm | 32 | 1 | 12.588730488780605 | 10.793282626103734 | 4.7441767431254505 | 13.578168428919009 | 0.63785819305486691 | 4.6331785092851279 | 24.815652933487709 | 0.30697080465914367 |
| wall | tidepool | 16 | 0 | 7.5535280496779382 | 1.341287287615174 | 2.0999649850844673 | 1.1654655542138099 | 0.9983321990936761 | 0.6146289237251803 | 1.5311641149939788 | 0.022839258405802559 |
| wall | tidepool | 16 | 1 | 7.7655364637012916 | 2.0603689152294127 | 9.4128198620466197 | 2.7397167540417589 | 0.99756267717590574 | 2.0269419439106162 | 4.0754007832741834 | 0.057901477140724314 |
| wall | tidepool | 16 | 2 | 2.1691284253714498 | 2.5286738743870023 | 3.8856929139658241 | 2.3317574513044108 | 0.97447208316521283 | 2.1972830436941386 | 4.5861484154188599 | 0.056074794253890108 |
| wall | tidepool | 16 | 3 | 2.1860162567332688 | 2.536035277291131 | 3.9562495803158813 | 2.3384575367698743 | 0.97706420109795999 | 2.2026257988530404 | 4.6031638580638523 | 0.056626095268050458 |
| wall | tidepool | 16 | 4 | 2.20148880600224 | 2.5387452849873875 | 3.9785921579224386 | 2.3475313551315162 | 0.97850972135846059 | 2.2081020753604048 | 4.6206700540645267 | 0.057110782134938989 |
| wall | tidepool | 16 | 5 | 2.2164810459960846 | 2.5432952657730636 | 4.0065171415633065 | 2.3598137668939621 | 0.97985796198419095 | 2.2147573199565693 | 4.6420347413229068 | 0.057614602163088911 |
| wall | tidepool | 16 | 6 | 2.2264900438062676 | 2.5454513314984881 | 4.0330410554494964 | 2.3680975632925523 | 0.98074063946455281 | 2.2181929639477853 | 4.6531024882732988 | 0.057929373214875443 |
| wall | tidepool | 16 | 7 | 2.2285604075473269 | 2.5456537681624716 | 4.0391019330409934 | 2.3698301200794862 | 0.98092055495809427 | 2.2188270804437797 | 4.6551481441508589 | 0.057992171455469657 |
| wall | tidepool | 32 | 0 | 5.6384942147594108 | 1.1891760111986813 | 1.2781398288237606 | 1.1000729704871999 | 0.99879946849091406 | 0.43647528281590625 | 1.3532939880696238 | 0.021634532099639336 |
| wall | tidepool | 32 | 1 | 5.7940294435020983 | 1.7515262451187232 | 2.9802064429853088 | 1.4455638126859467 | 0.99791673848526585 | 1.2586311840617692 | 2.392686173056731 | 0.039928916839129872 |
| wall | tidepool | 32 | 2 | 2.0687668485116748 | 2.6075845335443075 | 4.116132549484945 | 2.450688359151965 | 0.97022010507471113 | 2.272645474599738 | 4.8320837996799453 | 0.055312080823646609 |
| wall | tidepool | 32 | 3 | 2.0915935962686087 | 2.6397717739474129 | 4.3323652249349447 | 2.4718954721059418 | 0.97628063373481733 | 2.272601654979578 | 4.831937034871669 | 0.056019324179001434 |
| wall | tidepool | 32 | 4 | 2.1058493102521374 | 2.6412904343989294 | 4.4049547094245645 | 2.486806511610665 | 0.97824523682858688 | 2.2758712540497488 | 4.8429001366305799 | 0.056526243223233789 |
| wall | tidepool | 32 | 5 | 2.116939621819971 | 2.6401392430933077 | 4.4362500243270562 | 2.4957633839846616 | 0.97949361742811214 | 2.2780647618130652 | 4.8502689973558182 | 0.056941129413067421 |
| wall | tidepool | 32 | 6 | 2.1221909517104689 | 2.639469695536552 | 4.4574143456899638 | 2.4979935745665967 | 0.9801152284707304 | 2.2773004913032242 | 4.8477002383635153 | 0.05713878358129014 |
| wall | tidepool | 32 | 7 | 2.123205993305866 | 2.6393360791504179 | 4.4616831049217858 | 2.4983656472638449 | 0.98023013018131877 | 2.2770725045080931 | 4.8469342245581277 | 0.057174642353976471 |
| wall | ar | 16 | 0 | 16.06525160834844 | 6.9563443431857896 | 5.9053224423839978 | 6.0343886983003303 | 0.89950506922685403 | 4.1690727989273419 | 17.989370507869666 | 0.27094784728621651 |
| wall | ar | 16 | 1 | 112.848055593317 | 10.142125331329847 | 10.413969564230168 | 6.2356706874204972 | 0.72599161794648082 | 4.5126277793975582 | 22.826342051873276 | 0.43099633848547092 |
| wall | ar | 32 | 0 | 13.576968164066574 | 8.3856919103321914 | 6.2364906657227444 | 5.1593470277645217 | 0.91705490615813279 | 3.7700467338530466 | 13.642600191859524 | 0.3365889652913322 |
| wall | ar | 32 | 1 | 110.96812059828258 | 5.9194513099394044 | 5.9384406430760635 | 15.556974999333699 | 0.76760904499756533 | 5.0888386075802954 | 34.03243815498525 | 0.20132630924302874 |
| wall | mdlm | 16 | 0 | 14.587309973015975 | 121.13043427811562 | 141.41355691336378 | 1.4471299491641276 | 0.9983074700331992 | 0.98909373277540491 | 1.9849377077940367 | 0.6284179478410723 |
| wall | mdlm | 16 | 1 | 31.051816930151602 | 109.54281578444666 | 123.641479119804 | 2.3310202708545558 | 0.99915195857151384 | 1.7858214023632775 | 3.4481472921558938 | 0.6681175832721038 |
| wall | mdlm | 32 | 0 | 14.951171739854253 | 118.941871304177 | 141.60732499488429 | 1.5184672460202164 | 0.99830920340423857 | 1.0616541822484202 | 2.0873234580137505 | 0.63182004894496302 |
| wall | mdlm | 32 | 1 | 30.885133915999777 | 107.04970499608191 | 124.71520093103943 | 2.4120605449507204 | 0.99919417999458648 | 1.8118211852521724 | 3.5108520111336006 | 0.67592925887839295 |
| compute | tidepool | 16 | 0 | 7.5303255479929909 | 1.6556336956239674 | 2.922871326649302 | 1.5785944688760736 | 0.98927694258477339 | 1.4668339218762301 | 2.7641461956758357 | 0.038445481862097085 |
| compute | tidepool | 16 | 1 | 7.6617574598898006 | 1.8735825101160113 | 7.6476198878613335 | 3.1343211949329501 | 0.99358245721129124 | 2.2203746591257332 | 4.6601443998966596 | 0.04970353055002194 |
| compute | tidepool | 16 | 2 | 1.9381990052072957 | 2.2615037628433257 | 2.5577997437814779 | 3.5658378626521534 | 0.97089557608656696 | 2.7525644508128533 | 6.7391397846611305 | 0.045651169505903914 |
| compute | tidepool | 16 | 3 | 1.9464830333234757 | 2.2713702968409089 | 2.7184633306455055 | 3.5689939631904992 | 0.97157878757391447 | 2.7477334289822077 | 6.7166107809060414 | 0.045757200422518463 |
| compute | tidepool | 16 | 4 | 1.9438269747399077 | 2.2736125519730233 | 2.7405655443571963 | 3.5748956569623256 | 0.9724964292275351 | 2.7463748256796183 | 6.710288644890352 | 0.045721583885139278 |
| compute | tidepool | 16 | 5 | 1.9405878895020321 | 2.2742211325680657 | 2.75368850048614 | 3.5650499589817173 | 0.97376682208305931 | 2.7427147959474194 | 6.693286625646456 | 0.045635767206749014 |
| compute | tidepool | 16 | 6 | 1.9383486386501163 | 2.2741609503402205 | 2.7621862850065937 | 3.5513739942818874 | 0.97485056871310294 | 2.7384150985080788 | 6.6733681649856331 | 0.045566844667054726 |
| compute | tidepool | 16 | 7 | 1.9379006990812022 | 2.2741408270468755 | 2.763820060871522 | 3.5483172686622204 | 0.97508731686972094 | 2.7374961685996899 | 6.6691188920461082 | 0.045552177545581281 |
| compute | tidepool | 32 | 0 | 5.4439321915130181 | 1.410919154520297 | 1.4385397612035855 | 1.2615339790594815 | 0.99217867157344763 | 0.94129688696853719 | 1.9202536434386468 | 0.028547354335356052 |
| compute | tidepool | 32 | 1 | 6.3624114022156952 | 1.5572593983763778 | 2.8806018422159445 | 1.7725606037829669 | 0.99248247124957634 | 1.6447631813688579 | 3.1269652385191158 | 0.034553403785834047 |
| compute | tidepool | 32 | 2 | 1.736988177290917 | 2.3155580561316369 | 2.5271596382686092 | 3.9118388991512196 | 0.96993298860744193 | 2.8555666033087319 | 7.2378770624779589 | 0.041665638260636753 |
| compute | tidepool | 32 | 3 | 1.7417568581209584 | 2.3953821371623976 | 2.8265976072996279 | 3.8148978943211374 | 0.97158863273527341 | 2.8051140801896732 | 6.9891358069371288 | 0.042440074146216554 |
| compute | tidepool | 32 | 4 | 1.7393614936977888 | 2.4016521588272659 | 2.8495901205445917 | 3.8041043114851756 | 0.97298449622366989 | 2.7946695818721912 | 6.9387201512902585 | 0.042428811253299191 |
| compute | tidepool | 32 | 5 | 1.7376664120600731 | 2.4008838407579352 | 2.8328574021070492 | 3.8110336910966938 | 0.97402833085670937 | 2.7950132080155417 | 6.9403730367260863 | 0.042400735135597362 |
| compute | tidepool | 32 | 6 | 1.7365171121147374 | 2.4013313307497883 | 2.8466133892241428 | 3.8117371268197715 | 0.97475705197083351 | 2.7942064189593485 | 6.9364929016440851 | 0.04237983899320593 |
| compute | tidepool | 32 | 7 | 1.736303383718667 | 2.4013655870947734 | 2.8502916143514869 | 3.8118992936137475 | 0.97490586563822845 | 2.7940935627943881 | 6.9359503092408943 | 0.042375928848105468 |
| compute | ar | 16 | 0 | 17.538552461372579 | 8.6150764370109822 | 7.4965035683314456 | 4.3070805867815443 | 0.91723867627360423 | 3.7790132708865123 | 13.727654762548214 | 0.29451979362496983 |
| compute | ar | 16 | 1 | 99.822934784662763 | 15.192021588587767 | 14.415923730743533 | 3.2722057314662583 | 0.68488987173032456 | 3.6136285843878535 | 12.240822405994571 | 0.57487654655669318 |
| compute | ar | 32 | 0 | 15.687909797198857 | 11.622667436916769 | 8.4494563567485361 | 3.5435415112618154 | 0.92533840669458833 | 3.3234268598346075 | 10.010394045043475 | 0.36318233537482253 |
| compute | ar | 32 | 1 | 103.60923670829287 | 16.811078689097446 | 15.193775674928728 | 3.2441434309107748 | 0.68727547834756797 | 3.4262013048043278 | 10.749527224130674 | 0.54467526085172013 |
| compute | mdlm | 16 | 0 | 14.587309973015975 | 121.13043427811562 | 141.41355691336378 | 1.4471299491641276 | 0.9983074700331992 | 0.98909373277540491 | 1.9849377077940367 | 0.6284179478410723 |
| compute | mdlm | 16 | 1 | 31.051816930151602 | 109.54281578444666 | 123.641479119804 | 2.3310202708545558 | 0.99915195857151384 | 1.7858214023632775 | 3.4481472921558938 | 0.6681175832721038 |
| compute | mdlm | 32 | 0 | 14.951171739854253 | 118.941871304177 | 141.60732499488429 | 1.5184672460202164 | 0.99830920340423857 | 1.0616541822484202 | 2.0873234580137505 | 0.63182004894496302 |
| compute | mdlm | 32 | 1 | 30.885133915999777 | 107.04970499608191 | 124.71520093103943 | 2.4120605449507204 | 0.99919417999458648 | 1.8118211852521724 | 3.5108520111336006 | 0.67592925887839295 |
| bytes | tidepool | 16 | 0 | 7.4031565295192756 | 1.1619345158925234 | 1.3940411092996381 | 1.2213780983559051 | 0.99480276416969837 | 0.82672907885384306 | 1.7736595066518901 | 0.020129004313592345 |
| bytes | tidepool | 16 | 1 | 7.6772355743088188 | 1.903334188863014 | 6.1857434404498051 | 2.3426661433234894 | 0.99873481780097129 | 1.6232257595848201 | 3.080630730556194 | 0.050733914812192013 |
| bytes | tidepool | 16 | 2 | 2.0474549586384856 | 2.6712247378370173 | 3.9055685990455355 | 2.8929598672972023 | 0.98607002222745699 | 2.4766215622308243 | 5.5659253608332131 | 0.057586333253157623 |
| bytes | tidepool | 16 | 3 | 2.0667221043832895 | 2.7018460529321233 | 4.1000941582532224 | 2.8954426429478057 | 0.98539226097624899 | 2.4781518840979344 | 5.5718324833706676 | 0.058574989088901894 |
| bytes | tidepool | 16 | 4 | 2.0730660921438044 | 2.7078302263523395 | 4.181861237247074 | 2.9044163731327011 | 0.98534579448685522 | 2.4800941087160697 | 5.5793386004346042 | 0.058994853607132074 |
| bytes | tidepool | 16 | 5 | 2.0816933899816989 | 2.7111140188431619 | 4.2940787237675799 | 2.912269747180642 | 0.98520967407414228 | 2.4816219283763457 | 5.5852502714044565 | 0.059420179415656506 |
| bytes | tidepool | 16 | 6 | 2.0872234408846224 | 2.7124061806892406 | 4.3549116424349013 | 2.917374355682385 | 0.98508386174361051 | 2.48175173179555 | 5.585752815030963 | 0.059683772857203971 |
| bytes | tidepool | 16 | 7 | 2.0883130412672517 | 2.712821144156794 | 4.3603332522573126 | 2.9184024837743401 | 0.98505465744590825 | 2.4817090969104045 | 5.5855877459040153 | 0.05973535369928596 |
| bytes | tidepool | 32 | 0 | 5.3438949613718121 | 1.1254390664531557 | 1.1866160173453766 | 1.1533203593969943 | 0.99498206177034698 | 0.64356527822815357 | 1.5621849622040489 | 0.019232880079890609 |
| bytes | tidepool | 32 | 1 | 5.757205892909508 | 1.6737168506348812 | 2.7340707016368118 | 1.4338921017730375 | 0.99840482135029374 | 1.1454695810968614 | 2.2121812297140671 | 0.040425154053111235 |
| bytes | tidepool | 32 | 2 | 1.9157429458718098 | 2.7094134089194628 | 4.3170749270597613 | 3.4750694600989802 | 0.97802666694063878 | 2.6469300526436568 | 6.2633306925376475 | 0.053378777979055304 |
| bytes | tidepool | 32 | 3 | 1.9354066118397535 | 2.7410517247375501 | 4.5950029296912547 | 3.4413889885074678 | 0.97738915568432072 | 2.6161162023639006 | 6.1309736423063041 | 0.054495531323850724 |
| bytes | tidepool | 32 | 4 | 1.9385939341478307 | 2.7516321203218519 | 4.6838631791155754 | 3.4427672817573574 | 0.97740748919206055 | 2.608587147877877 | 6.0990610115427373 | 0.054768044468047269 |
| bytes | tidepool | 32 | 5 | 1.9430849701853812 | 2.756061352201665 | 4.7726839362254418 | 3.4382526406072769 | 0.9773230155050181 | 2.6031855838582958 | 6.076268341480846 | 0.055002900594924707 |
| bytes | tidepool | 32 | 6 | 1.9454458776679144 | 2.7575910520378257 | 4.7750701689719852 | 3.4352934513445712 | 0.97727205162712805 | 2.5998116860287306 | 6.0620749360095303 | 0.055120118758682522 |
| bytes | tidepool | 32 | 7 | 1.9458726970974001 | 2.7578746748162146 | 4.775397167948948 | 3.4347327783273296 | 0.97726307493469633 | 2.5991461841751153 | 6.0592792018885193 | 0.055141194427343811 |
| bytes | ar | 16 | 0 | 19.14902344077959 | 7.2392419409965427 | 6.2640899120222153 | 4.7785096102712581 | 0.9103466273227443 | 3.9461851308246692 | 15.414168168318572 | 0.26976043159055069 |
| bytes | ar | 16 | 1 | 76.595830049614662 | 10.949975458786465 | 10.802300557425857 | 5.6756136623720836 | 0.63566104791170819 | 4.3546313355080626 | 20.458540682432609 | 0.40039768377327939 |
| bytes | ar | 32 | 0 | 15.506800748428621 | 9.1469361698337526 | 7.0730002544256623 | 3.9570169641845063 | 0.91631317939245516 | 3.4613793089783327 | 11.014860425551614 | 0.33703387927937423 |
| bytes | ar | 32 | 1 | 98.703012613146527 | 8.8090224518878593 | 8.6121366997614519 | 8.4307143457953959 | 0.71338324366478822 | 4.5069397569684249 | 22.736523255540988 | 0.32005926229551707 |
| bytes | mdlm | 16 | 0 | 14.587309973015975 | 121.13043427811562 | 141.41355691336378 | 1.4471299491641276 | 0.9983074700331992 | 0.98909373277540491 | 1.9849377077940367 | 0.6284179478410723 |
| bytes | mdlm | 16 | 1 | 31.051816930151602 | 109.54281578444666 | 123.641479119804 | 2.3310202708545558 | 0.99915195857151384 | 1.7858214023632775 | 3.4481472921558938 | 0.6681175832721038 |
| bytes | mdlm | 32 | 0 | 14.951171739854253 | 118.941871304177 | 141.60732499488429 | 1.5184672460202164 | 0.99830920340423857 | 1.0616541822484202 | 2.0873234580137505 | 0.63182004894496302 |
| bytes | mdlm | 32 | 1 | 30.885133915999777 | 107.04970499608191 | 124.71520093103943 | 2.4120605449507204 | 0.99919417999458648 | 1.8118211852521724 | 3.5108520111336006 | 0.67592925887839295 |

### Adaptive exit and visual integrity

| Point | Panel metric | Value |
| --- | --- | --- |
| wall | panel4/0/accuracy_loss | 0.00390625 |
| wall | panel4/0/ce_increase | 0.012192030229663864 |
| wall | panel4/0/depth | 2.8203125 |
| wall | panel4/0/early_accuracy_loss | 0.00390625 |
| wall | panel4/0/early_ce_increase | 0.012192030229663864 |
| wall | panel4/0/early_n | 512 |
| wall | panel4/1/accuracy_loss | -0.00177001953125 |
| wall | panel4/1/ce_increase | 0.0077581209405606089 |
| wall | panel4/1/depth | 3.00390625 |
| wall | panel4/1/early_accuracy_loss | -0.00177001953125 |
| wall | panel4/1/early_ce_increase | 0.0077581209405606089 |
| wall | panel4/1/early_n | 512 |
| wall | panel4/adaptive_ce | 4.7899973828524054 |
| wall | panel4/adaptive_dense_flops | 16991125504 |
| wall | panel4/adaptive_median_sec | 0.217363745 |
| wall | panel4/adaptive_solve_flops | 849941568 |
| wall | panel4/bound_violations | 0 |
| wall | panel4/certified_accuracy | 0.88461538461538458 |
| wall | panel4/certified_early | 26 |
| wall | panel4/certified_flips | 0 |
| wall | panel4/certified_fraction | 0.025390625 |
| wall | panel4/certified_scan2_easy | 0 |
| wall | panel4/early | 1024 |
| wall | panel4/early_fraction | 1 |
| wall | panel4/fixed/2/accuracy | 0.215484619140625 |
| wall | panel4/fixed/2/ce | 4.8297835755909171 |
| wall | panel4/fixed/2/seconds | 0.17333127100000001 |
| wall | panel4/fixed/3/accuracy | 0.219482421875 |
| wall | panel4/fixed/3/ce | 4.7875036102965085 |
| wall | panel4/fixed/3/seconds | 0.21695764300000001 |
| wall | panel4/fixed/4/accuracy | 0.21868896484375 |
| wall | panel4/fixed/4/ce | 4.7812448393893821 |
| wall | panel4/fixed/4/seconds | 0.26309495599999999 |
| wall | panel4/fixed/5/accuracy | 0.21966552734375 |
| wall | panel4/fixed/5/ce | 4.7802300398871482 |
| wall | panel4/fixed/5/seconds | 0.305401861 |
| wall | panel4/fixed/6/accuracy | 0.2196044921875 |
| wall | panel4/fixed/6/ce | 4.7800223072672994 |
| wall | panel4/fixed/6/seconds | 0.37816512800000002 |
| wall | panel4/flips | 2122 |
| wall | panel4/full_median_sec | 0.352208621 |
| wall | panel4/minimum_bound_slack | 0.027208986422135845 |
| wall | panel4/reversed_ce | 4.7896418489227948 |
| wall | panel4/reversed_dense_flops | 16991125504 |
| wall | panel4/reversed_solve_flops | 849941568 |
| wall | panel4/reversed_total_scans | 2982 |
| wall | panel4/scan2_easy | 92 |
| wall | panel4/throughput_ratio | 1.6203650751416709 |
| wall | panel4/total_scans | 2982 |
| wall | panel4/trial/0/adaptive_sec | 0.21712016000000001 |
| wall | panel4/trial/0/full_sec | 0.34852077300000001 |
| wall | panel4/trial/1/adaptive_sec | 0.217363745 |
| wall | panel4/trial/1/full_sec | 0.35396887999999999 |
| wall | panel4/trial/2/adaptive_sec | 0.217383246 |
| wall | panel4/trial/2/full_sec | 0.35255035800000001 |
| wall | panel4/trial/3/adaptive_sec | 0.217080774 |
| wall | panel4/trial/3/full_sec | 0.352208621 |
| wall | panel4/trial/4/adaptive_sec | 0.215980546 |
| wall | panel4/trial/4/full_sec | 0.35118090600000001 |
| wall | panel4/trial/5/adaptive_sec | 0.22012494099999999 |
| wall | panel4/trial/5/full_sec | 0.35279726700000003 |
| wall | panel4/trial/6/adaptive_sec | 0.21914466499999999 |
| wall | panel4/trial/6/full_sec | 0.34823078099999999 |
| wall | panel4/two_cycles | 2828 |
| wall | panel4/uncertified_early_fraction | 0.974609375 |
| wall | panel4/watchdog_count | 0 |
| wall | tidepool/panel5/central/flagged | 0 |
| wall | tidepool/panel5/central/mse | 0.10480505154538529 |
| wall | tidepool/panel5/central/null_nearest | 0.022342728313088499 |
| wall | tidepool/panel5/central/null_zero | 0.12125817503071586 |
| wall | tidepool/panel5/central/observed_changes | 0 |
| wall | tidepool/panel5/central/psnr | 9.7961778409452798 |
| wall | tidepool/panel5/clean_mse | 2.4891757775911214e-17 |
| wall | tidepool/panel5/clean_psnr | 166.03944433828374 |
| wall | tidepool/panel5/modality_replay | 1 |
| wall | tidepool/panel5/random/flagged | 0 |
| wall | tidepool/panel5/random/mse | 0.025580346052519236 |
| wall | tidepool/panel5/random/null_nearest | 0.018451948207483887 |
| wall | tidepool/panel5/random/null_zero | 0.11754584347192408 |
| wall | tidepool/panel5/random/observed_changes | 0 |
| wall | tidepool/panel5/random/psnr | 15.92093584654746 |
| wall | tidepool/panel5/text_logits_after | 2b669d3ef88bcfbe44aa4e5b058b9a505dd4a5bc37659dc1553bbed5175f612b |
| wall | tidepool/panel5/text_logits_before | 2b669d3ef88bcfbe44aa4e5b058b9a505dd4a5bc37659dc1553bbed5175f612b |
| wall | tidepool/panel5/weight_after | d505345113c69da3761c7df69cc952ddcaa0e22111b9200731d6e11c5649acd2 |
| wall | tidepool/panel5/weight_before | d505345113c69da3761c7df69cc952ddcaa0e22111b9200731d6e11c5649acd2 |
| wall | tidepool/panel5/weight_between | d505345113c69da3761c7df69cc952ddcaa0e22111b9200731d6e11c5649acd2 |
| wall | ar/panel5/central/flagged | 0 |
| wall | ar/panel5/central/mse | 0.03738403220900928 |
| wall | ar/panel5/central/null_nearest | 0.022342728313088499 |
| wall | ar/panel5/central/null_zero | 0.12125817503071586 |
| wall | ar/panel5/central/observed_changes | 0 |
| wall | ar/panel5/central/psnr | 14.273138578079202 |
| wall | ar/panel5/clean_mse | 2.4891757775911214e-17 |
| wall | ar/panel5/clean_psnr | 166.03944433828374 |
| wall | ar/panel5/modality_replay | 1 |
| wall | ar/panel5/random/flagged | 0 |
| wall | ar/panel5/random/mse | 0.021280737898564415 |
| wall | ar/panel5/random/null_nearest | 0.018451948207483887 |
| wall | ar/panel5/random/null_zero | 0.11754584347192408 |
| wall | ar/panel5/random/observed_changes | 0 |
| wall | ar/panel5/random/psnr | 16.720133171796828 |
| wall | ar/panel5/text_logits_after | 3a5cd2c1f9294887e5ad78ccb6f622b25cdf8639154921f98e289fe65d010a68 |
| wall | ar/panel5/text_logits_before | 3a5cd2c1f9294887e5ad78ccb6f622b25cdf8639154921f98e289fe65d010a68 |
| wall | ar/panel5/weight_after | 659b4d2b387b246e44136fac6fa459c35600900a42ec14c50ab27b68a5a212d7 |
| wall | ar/panel5/weight_before | 659b4d2b387b246e44136fac6fa459c35600900a42ec14c50ab27b68a5a212d7 |
| wall | ar/panel5/weight_between | 659b4d2b387b246e44136fac6fa459c35600900a42ec14c50ab27b68a5a212d7 |
| wall | mdlm/panel5/central/flagged | 0 |
| wall | mdlm/panel5/central/mse | 0.028660719032905277 |
| wall | mdlm/panel5/central/null_nearest | 0.022342728313088499 |
| wall | mdlm/panel5/central/null_zero | 0.12125817503071586 |
| wall | mdlm/panel5/central/observed_changes | 0 |
| wall | mdlm/panel5/central/psnr | 15.427129183313493 |
| wall | mdlm/panel5/clean_mse | 2.4891757775911214e-17 |
| wall | mdlm/panel5/clean_psnr | 166.03944433828374 |
| wall | mdlm/panel5/modality_replay | 1 |
| wall | mdlm/panel5/random/flagged | 0 |
| wall | mdlm/panel5/random/mse | 0.023148475492283927 |
| wall | mdlm/panel5/random/null_nearest | 0.018451948207483887 |
| wall | mdlm/panel5/random/null_zero | 0.11754584347192408 |
| wall | mdlm/panel5/random/observed_changes | 0 |
| wall | mdlm/panel5/random/psnr | 16.35477605384256 |
| wall | mdlm/panel5/text_logits_after | 3babba3598abbcbbe7f3ac766ede587ade58dfc66451f5d64a30b5481d70f3e1 |
| wall | mdlm/panel5/text_logits_before | 3babba3598abbcbbe7f3ac766ede587ade58dfc66451f5d64a30b5481d70f3e1 |
| wall | mdlm/panel5/weight_after | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| wall | mdlm/panel5/weight_before | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| wall | mdlm/panel5/weight_between | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| compute | panel4/0/accuracy_loss | -0.005859375 |
| compute | panel4/0/ce_increase | 0.013116220007776569 |
| compute | panel4/0/depth | 2.734375 |
| compute | panel4/0/early_accuracy_loss | -0.005859375 |
| compute | panel4/0/early_ce_increase | 0.013116220007776569 |
| compute | panel4/0/early_n | 512 |
| compute | panel4/1/accuracy_loss | -6.103515625e-05 |
| compute | panel4/1/ce_increase | 0.0024384441787255184 |
| compute | panel4/1/depth | 4 |
| compute | panel4/1/early_accuracy_loss | -6.103515625e-05 |
| compute | panel4/1/early_ce_increase | 0.0024384441787255184 |
| compute | panel4/1/early_n | 512 |
| compute | panel4/adaptive_ce | 5.2010856032080612 |
| compute | panel4/adaptive_dense_flops | 17968398336 |
| compute | panel4/adaptive_median_sec | 0.25656773100000002 |
| compute | panel4/adaptive_solve_flops | 982762752 |
| compute | panel4/bound_violations | 0 |
| compute | panel4/certified_accuracy | 0 |
| compute | panel4/certified_early | 3 |
| compute | panel4/certified_flips | 0 |
| compute | panel4/certified_fraction | 0.0029296875 |
| compute | panel4/certified_scan2_easy | 0 |
| compute | panel4/early | 1024 |
| compute | panel4/early_fraction | 1 |
| compute | panel4/fixed/2/accuracy | 0.1455078125 |
| compute | panel4/fixed/2/ce | 5.2420663650063641 |
| compute | panel4/fixed/2/seconds | 0.17473206499999999 |
| compute | panel4/fixed/3/accuracy | 0.144012451171875 |
| compute | panel4/fixed/3/ce | 5.2094236063662729 |
| compute | panel4/fixed/3/seconds | 0.21798464300000001 |
| compute | panel4/fixed/4/accuracy | 0.142059326171875 |
| compute | panel4/fixed/4/ce | 5.1947356558104838 |
| compute | panel4/fixed/4/seconds | 0.263627467 |
| compute | panel4/fixed/5/accuracy | 0.141998291015625 |
| compute | panel4/fixed/5/ce | 5.1934320579803321 |
| compute | panel4/fixed/5/seconds | 0.31123366800000002 |
| compute | panel4/fixed/6/accuracy | 0.14202880859375 |
| compute | panel4/fixed/6/ce | 5.1933082711148044 |
| compute | panel4/fixed/6/seconds | 0.35083716500000001 |
| compute | panel4/flips | 337 |
| compute | panel4/full_median_sec | 0.34943887099999998 |
| compute | panel4/minimum_bound_slack | 0.024204540551983289 |
| compute | panel4/reversed_ce | 5.2070531650902732 |
| compute | panel4/reversed_dense_flops | 17968398336 |
| compute | panel4/reversed_solve_flops | 982762752 |
| compute | panel4/reversed_total_scans | 3448 |
| compute | panel4/scan2_easy | 139 |
| compute | panel4/throughput_ratio | 1.3619751386428247 |
| compute | panel4/total_scans | 3448 |
| compute | panel4/trial/0/adaptive_sec | 0.25604085900000001 |
| compute | panel4/trial/0/full_sec | 0.348440154 |
| compute | panel4/trial/1/adaptive_sec | 0.26262523799999998 |
| compute | panel4/trial/1/full_sec | 0.34943887099999998 |
| compute | panel4/trial/2/adaptive_sec | 0.25692582000000003 |
| compute | panel4/trial/2/full_sec | 0.34887200600000001 |
| compute | panel4/trial/3/adaptive_sec | 0.25656773100000002 |
| compute | panel4/trial/3/full_sec | 0.35070093800000002 |
| compute | panel4/trial/4/adaptive_sec | 0.25641699400000001 |
| compute | panel4/trial/4/full_sec | 0.34943909899999998 |
| compute | panel4/trial/5/adaptive_sec | 0.25729240399999997 |
| compute | panel4/trial/5/full_sec | 0.35305361800000001 |
| compute | panel4/trial/6/adaptive_sec | 0.25631894399999999 |
| compute | panel4/trial/6/full_sec | 0.34892324699999999 |
| compute | panel4/two_cycles | 4255 |
| compute | panel4/uncertified_early_fraction | 0.9970703125 |
| compute | panel4/watchdog_count | 0 |
| compute | tidepool/panel5/central/flagged | 0 |
| compute | tidepool/panel5/central/mse | 0.1163599473687686 |
| compute | tidepool/panel5/central/null_nearest | 0.022342728313088499 |
| compute | tidepool/panel5/central/null_zero | 0.12125817503071586 |
| compute | tidepool/panel5/central/observed_changes | 0 |
| compute | tidepool/panel5/central/psnr | 9.3419648386240137 |
| compute | tidepool/panel5/clean_mse | 2.4891757775911214e-17 |
| compute | tidepool/panel5/clean_psnr | 166.03944433828374 |
| compute | tidepool/panel5/modality_replay | 1 |
| compute | tidepool/panel5/random/flagged | 0 |
| compute | tidepool/panel5/random/mse | 0.03470420100882305 |
| compute | tidepool/panel5/random/null_nearest | 0.018451948207483887 |
| compute | tidepool/panel5/random/null_zero | 0.11754584347192408 |
| compute | tidepool/panel5/random/observed_changes | 0 |
| compute | tidepool/panel5/random/psnr | 14.596179498627929 |
| compute | tidepool/panel5/text_logits_after | d52f356b2f7a3ec01b473e5a81393b0121b86b828c9c42a78faf0e8a7c0e088b |
| compute | tidepool/panel5/text_logits_before | d52f356b2f7a3ec01b473e5a81393b0121b86b828c9c42a78faf0e8a7c0e088b |
| compute | tidepool/panel5/weight_after | 0e76815b73c7aa8d87292c45bc677077dc3a26f63469ec85479399c3d289923e |
| compute | tidepool/panel5/weight_before | 0e76815b73c7aa8d87292c45bc677077dc3a26f63469ec85479399c3d289923e |
| compute | tidepool/panel5/weight_between | 0e76815b73c7aa8d87292c45bc677077dc3a26f63469ec85479399c3d289923e |
| compute | ar/panel5/central/flagged | 0 |
| compute | ar/panel5/central/mse | 0.034138546024510198 |
| compute | ar/panel5/central/null_nearest | 0.022342728313088499 |
| compute | ar/panel5/central/null_zero | 0.12125817503071586 |
| compute | ar/panel5/central/observed_changes | 0 |
| compute | ar/panel5/central/psnr | 14.66754979617852 |
| compute | ar/panel5/clean_mse | 2.4891757775911214e-17 |
| compute | ar/panel5/clean_psnr | 166.03944433828374 |
| compute | ar/panel5/modality_replay | 1 |
| compute | ar/panel5/random/flagged | 0 |
| compute | ar/panel5/random/mse | 0.021644360382862431 |
| compute | ar/panel5/random/null_nearest | 0.018451948207483887 |
| compute | ar/panel5/random/null_zero | 0.11754584347192408 |
| compute | ar/panel5/random/observed_changes | 0 |
| compute | ar/panel5/random/psnr | 16.646552435906138 |
| compute | ar/panel5/text_logits_after | ad723117c3dabbfc9f08cb4cfc7d5e1c766b6707ab790c50e21b1d472fd643d2 |
| compute | ar/panel5/text_logits_before | ad723117c3dabbfc9f08cb4cfc7d5e1c766b6707ab790c50e21b1d472fd643d2 |
| compute | ar/panel5/weight_after | c153f8433d77f0b97c296db5af01035715ba4aefe8cc0a199e2abd8d0ece6e0f |
| compute | ar/panel5/weight_before | c153f8433d77f0b97c296db5af01035715ba4aefe8cc0a199e2abd8d0ece6e0f |
| compute | ar/panel5/weight_between | c153f8433d77f0b97c296db5af01035715ba4aefe8cc0a199e2abd8d0ece6e0f |
| compute | mdlm/panel5/central/flagged | 0 |
| compute | mdlm/panel5/central/mse | 0.028660719032905277 |
| compute | mdlm/panel5/central/null_nearest | 0.022342728313088499 |
| compute | mdlm/panel5/central/null_zero | 0.12125817503071586 |
| compute | mdlm/panel5/central/observed_changes | 0 |
| compute | mdlm/panel5/central/psnr | 15.427129183313493 |
| compute | mdlm/panel5/clean_mse | 2.4891757775911214e-17 |
| compute | mdlm/panel5/clean_psnr | 166.03944433828374 |
| compute | mdlm/panel5/modality_replay | 1 |
| compute | mdlm/panel5/random/flagged | 0 |
| compute | mdlm/panel5/random/mse | 0.023148475492283927 |
| compute | mdlm/panel5/random/null_nearest | 0.018451948207483887 |
| compute | mdlm/panel5/random/null_zero | 0.11754584347192408 |
| compute | mdlm/panel5/random/observed_changes | 0 |
| compute | mdlm/panel5/random/psnr | 16.35477605384256 |
| compute | mdlm/panel5/text_logits_after | 3babba3598abbcbbe7f3ac766ede587ade58dfc66451f5d64a30b5481d70f3e1 |
| compute | mdlm/panel5/text_logits_before | 3babba3598abbcbbe7f3ac766ede587ade58dfc66451f5d64a30b5481d70f3e1 |
| compute | mdlm/panel5/weight_after | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| compute | mdlm/panel5/weight_before | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| compute | mdlm/panel5/weight_between | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| bytes | panel4/0/accuracy_loss | -0.00390625 |
| bytes | panel4/0/ce_increase | 0.0089619453500029422 |
| bytes | panel4/0/depth | 2.833984375 |
| bytes | panel4/0/early_accuracy_loss | -0.00390625 |
| bytes | panel4/0/early_ce_increase | 0.0089619453500029422 |
| bytes | panel4/0/early_n | 512 |
| bytes | panel4/1/accuracy_loss | -0.00103759765625 |
| bytes | panel4/1/ce_increase | 0.013373725693691441 |
| bytes | panel4/1/depth | 3.001953125 |
| bytes | panel4/1/early_accuracy_loss | -0.00103759765625 |
| bytes | panel4/1/early_ce_increase | 0.013373725693691441 |
| bytes | panel4/1/early_n | 512 |
| bytes | panel4/adaptive_ce | 5.049506956623981 |
| bytes | panel4/adaptive_dense_flops | 17003708416 |
| bytes | panel4/adaptive_median_sec | 0.22877197499999999 |
| bytes | panel4/adaptive_solve_flops | 851651712 |
| bytes | panel4/bound_violations | 0 |
| bytes | panel4/certified_accuracy | 0.72727272727272729 |
| bytes | panel4/certified_early | 11 |
| bytes | panel4/certified_flips | 0 |
| bytes | panel4/certified_fraction | 0.0107421875 |
| bytes | panel4/certified_scan2_easy | 0 |
| bytes | panel4/early | 1024 |
| bytes | panel4/early_fraction | 1 |
| bytes | panel4/fixed/2/accuracy | 0.193450927734375 |
| bytes | panel4/fixed/2/ce | 5.078499484376823 |
| bytes | panel4/fixed/2/seconds | 0.21066969599999999 |
| bytes | panel4/fixed/3/accuracy | 0.190185546875 |
| bytes | panel4/fixed/3/ce | 5.0482415806266996 |
| bytes | panel4/fixed/3/seconds | 0.21496568499999999 |
| bytes | panel4/fixed/4/accuracy | 0.1895751953125 |
| bytes | panel4/fixed/4/ce | 5.0398845856510688 |
| bytes | panel4/fixed/4/seconds | 0.26156575399999998 |
| bytes | panel4/fixed/5/accuracy | 0.18963623046875 |
| bytes | panel4/fixed/5/ce | 5.0385854928961171 |
| bytes | panel4/fixed/5/seconds | 0.31241698200000001 |
| bytes | panel4/fixed/6/accuracy | 0.188690185546875 |
| bytes | panel4/fixed/6/ce | 5.0383391211021413 |
| bytes | panel4/fixed/6/seconds | 0.364806562 |
| bytes | panel4/flips | 1468 |
| bytes | panel4/full_median_sec | 0.35005888299999999 |
| bytes | panel4/minimum_bound_slack | 0.027324411459020259 |
| bytes | panel4/reversed_ce | 5.0500623268041069 |
| bytes | panel4/reversed_dense_flops | 17003708416 |
| bytes | panel4/reversed_solve_flops | 851651712 |
| bytes | panel4/reversed_total_scans | 2988 |
| bytes | panel4/scan2_easy | 85 |
| bytes | panel4/throughput_ratio | 1.5301650606460866 |
| bytes | panel4/total_scans | 2988 |
| bytes | panel4/trial/0/adaptive_sec | 0.25653787 |
| bytes | panel4/trial/0/full_sec | 0.45123457700000003 |
| bytes | panel4/trial/1/adaptive_sec | 0.22877197499999999 |
| bytes | panel4/trial/1/full_sec | 0.36247852000000003 |
| bytes | panel4/trial/2/adaptive_sec | 0.22915250500000001 |
| bytes | panel4/trial/2/full_sec | 0.34929812100000002 |
| bytes | panel4/trial/3/adaptive_sec | 0.23554359899999999 |
| bytes | panel4/trial/3/full_sec | 0.35005888299999999 |
| bytes | panel4/trial/4/adaptive_sec | 0.21508638799999999 |
| bytes | panel4/trial/4/full_sec | 0.34985685100000002 |
| bytes | panel4/trial/5/adaptive_sec | 0.21392931300000001 |
| bytes | panel4/trial/5/full_sec | 0.37728561599999999 |
| bytes | panel4/trial/6/adaptive_sec | 0.21657211900000001 |
| bytes | panel4/trial/6/full_sec | 0.34866955599999999 |
| bytes | panel4/two_cycles | 2631 |
| bytes | panel4/uncertified_early_fraction | 0.9892578125 |
| bytes | panel4/watchdog_count | 0 |
| bytes | tidepool/panel5/central/flagged | 0 |
| bytes | tidepool/panel5/central/mse | 0.1134348688715863 |
| bytes | tidepool/panel5/central/null_nearest | 0.022342728313088499 |
| bytes | tidepool/panel5/central/null_zero | 0.12125817503071586 |
| bytes | tidepool/panel5/central/observed_changes | 0 |
| bytes | tidepool/panel5/central/psnr | 9.4525342665285983 |
| bytes | tidepool/panel5/clean_mse | 2.4891757775911214e-17 |
| bytes | tidepool/panel5/clean_psnr | 166.03944433828374 |
| bytes | tidepool/panel5/modality_replay | 1 |
| bytes | tidepool/panel5/random/flagged | 0 |
| bytes | tidepool/panel5/random/mse | 0.036555014959754724 |
| bytes | tidepool/panel5/random/null_nearest | 0.018451948207483887 |
| bytes | tidepool/panel5/random/null_zero | 0.11754584347192408 |
| bytes | tidepool/panel5/random/observed_changes | 0 |
| bytes | tidepool/panel5/random/psnr | 14.370530340291172 |
| bytes | tidepool/panel5/text_logits_after | e185baba701123b079afd76a54a274eca582bfd399847f9f5d50d85ac56f5984 |
| bytes | tidepool/panel5/text_logits_before | e185baba701123b079afd76a54a274eca582bfd399847f9f5d50d85ac56f5984 |
| bytes | tidepool/panel5/weight_after | 618b3553acddb88bbb656b33b650a48f003d870ffcf7bb30f9e2e1c14f90bfa1 |
| bytes | tidepool/panel5/weight_before | 618b3553acddb88bbb656b33b650a48f003d870ffcf7bb30f9e2e1c14f90bfa1 |
| bytes | tidepool/panel5/weight_between | 618b3553acddb88bbb656b33b650a48f003d870ffcf7bb30f9e2e1c14f90bfa1 |
| bytes | ar/panel5/central/flagged | 0 |
| bytes | ar/panel5/central/mse | 0.070062760833980234 |
| bytes | ar/panel5/central/null_nearest | 0.022342728313088499 |
| bytes | ar/panel5/central/null_zero | 0.12125817503071586 |
| bytes | ar/panel5/central/observed_changes | 0 |
| bytes | ar/panel5/central/psnr | 11.545127532395787 |
| bytes | ar/panel5/clean_mse | 2.4891757775911214e-17 |
| bytes | ar/panel5/clean_psnr | 166.03944433828374 |
| bytes | ar/panel5/modality_replay | 1 |
| bytes | ar/panel5/random/flagged | 0 |
| bytes | ar/panel5/random/mse | 0.02915476286524505 |
| bytes | ar/panel5/random/null_nearest | 0.018451948207483887 |
| bytes | ar/panel5/random/null_zero | 0.11754584347192408 |
| bytes | ar/panel5/random/observed_changes | 0 |
| bytes | ar/panel5/random/psnr | 15.352904866296413 |
| bytes | ar/panel5/text_logits_after | 846bd3542c3b10f941d333faf21953f3a37be001a295134150b5551b794caba0 |
| bytes | ar/panel5/text_logits_before | 846bd3542c3b10f941d333faf21953f3a37be001a295134150b5551b794caba0 |
| bytes | ar/panel5/weight_after | 317f5b08f1eabe0d5a285da9616d89fe9d34458104094ac1878e14f93953bf24 |
| bytes | ar/panel5/weight_before | 317f5b08f1eabe0d5a285da9616d89fe9d34458104094ac1878e14f93953bf24 |
| bytes | ar/panel5/weight_between | 317f5b08f1eabe0d5a285da9616d89fe9d34458104094ac1878e14f93953bf24 |
| bytes | mdlm/panel5/central/flagged | 0 |
| bytes | mdlm/panel5/central/mse | 0.028660719032905277 |
| bytes | mdlm/panel5/central/null_nearest | 0.022342728313088499 |
| bytes | mdlm/panel5/central/null_zero | 0.12125817503071586 |
| bytes | mdlm/panel5/central/observed_changes | 0 |
| bytes | mdlm/panel5/central/psnr | 15.427129183313493 |
| bytes | mdlm/panel5/clean_mse | 2.4891757775911214e-17 |
| bytes | mdlm/panel5/clean_psnr | 166.03944433828374 |
| bytes | mdlm/panel5/modality_replay | 1 |
| bytes | mdlm/panel5/random/flagged | 0 |
| bytes | mdlm/panel5/random/mse | 0.023148475492283927 |
| bytes | mdlm/panel5/random/null_nearest | 0.018451948207483887 |
| bytes | mdlm/panel5/random/null_zero | 0.11754584347192408 |
| bytes | mdlm/panel5/random/observed_changes | 0 |
| bytes | mdlm/panel5/random/psnr | 16.35477605384256 |
| bytes | mdlm/panel5/text_logits_after | 3babba3598abbcbbe7f3ac766ede587ade58dfc66451f5d64a30b5481d70f3e1 |
| bytes | mdlm/panel5/text_logits_before | 3babba3598abbcbbe7f3ac766ede587ade58dfc66451f5d64a30b5481d70f3e1 |
| bytes | mdlm/panel5/weight_after | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| bytes | mdlm/panel5/weight_before | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| bytes | mdlm/panel5/weight_between | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |

### Exit-window groups by panel, scan depth and certificate

| Point | Panel | Depth | Certificate | Windows | All flips | Certified flips | Right-to-wrong | Wrong-to-right | Wrong-still | Two cycles | Minimum endpoint slack | Mean adaptive CE | Mean full CE |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| wall | 0 | 2 | UNCERTIFIED | 92 | 12 | 0 | 3 | 6 | 53 | 5 | 0.13153206196056383 | 3.6744357478446092 | 3.6370674410680834 |
| wall | 0 | 3 | CERTIFIED | 26 | 0 | 0 | 0 | 0 | 3 | 0 | 0.030039645742401026 | 0.874640816085668 | 0.8757294430691858 |
| wall | 0 | 3 | UNCERTIFIED | 394 | 7 | 0 | 1 | 0 | 255 | 19 | 0.027208986422135845 | 4.146381015241303 | 4.139191320937443 |
| wall | 1 | 3 | UNCERTIFIED | 510 | 2102 | 0 | 110 | 81 | 15324 | 2796 | 0.07046773887205283 | 5.685432975504928 | 5.6776445111740115 |
| wall | 1 | 4 | UNCERTIFIED | 2 | 1 | 0 | 0 | 0 | 58 | 8 | 0.08167993672464612 | 5.461816254172193 | 5.461795697774011 |
| compute | 0 | 2 | UNCERTIFIED | 139 | 20 | 0 | 4 | 2 | 103 | 7 | 0.14535467314677117 | 4.630137191513312 | 4.601866235964644 |
| compute | 0 | 3 | CERTIFIED | 3 | 0 | 0 | 0 | 0 | 3 | 0 | 0.03309103278405928 | 8.55285352206682 | 8.564486006586746 |
| compute | 0 | 3 | UNCERTIFIED | 367 | 17 | 0 | 3 | 2 | 277 | 24 | 0.03018560251061997 | 4.605072410778962 | 4.5972737661297565 |
| compute | 0 | 4 | UNCERTIFIED | 3 | 0 | 0 | 0 | 0 | 3 | 0 | 0.07616274160134637 | 6.260971920511351 | 6.274759690505732 |
| compute | 1 | 3 | UNCERTIFIED | 3 | 11 | 0 | 0 | 0 | 92 | 20 | 0.18402467236677222 | 5.534123390739581 | 5.479235649809038 |
| compute | 1 | 4 | UNCERTIFIED | 506 | 289 | 0 | 16 | 15 | 15342 | 4169 | 0.06895769891066857 | 5.760645391524124 | 5.758540529474731 |
| compute | 1 | 5 | UNCERTIFIED | 3 | 0 | 0 | 0 | 0 | 88 | 35 | 0.02420454055198329 | 5.443532899220585 | 5.437279565980044 |
| bytes | 0 | 2 | UNCERTIFIED | 85 | 9 | 0 | 0 | 0 | 45 | 6 | 0.1334536786055828 | 3.5818733127730376 | 3.5614158323106855 |
| bytes | 0 | 3 | CERTIFIED | 11 | 0 | 0 | 0 | 0 | 3 | 0 | 0.031539243118692904 | 1.6766967229563574 | 1.6780931529438938 |
| bytes | 0 | 3 | UNCERTIFIED | 416 | 13 | 0 | 4 | 2 | 293 | 21 | 0.02732441145902026 | 4.51195882154377 | 4.505071824164523 |
| bytes | 1 | 3 | UNCERTIFIED | 511 | 1446 | 0 | 78 | 61 | 15435 | 2596 | 0.08236840228876557 | 5.799679287774236 | 5.786285907761678 |
| bytes | 1 | 4 | UNCERTIFIED | 1 | 0 | 0 | 0 | 0 | 32 | 8 | 0.10023912883281984 | 7.181242229885456 | 7.177911861138004 |

## Every emitted locked gate clause

All gate cutoffs are reproduced from the machine receipt. The supplementary bytes entries are diagnostic. The preliminary G3 initialization record is mandatory. Numeric values of unavailable ratios are represented by the receipt sentinel, and the original metrics label them undefined or infinite.

### G1 at terminal: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| charged_seconds_min | tidepool | 219.983789118 | ge | 217.8 | PASS |
| charged_seconds_max | tidepool | 219.983789118 | le | 220 | PASS |
| updates | tidepool | 10460 | ge | 256 | PASS |
| optimizer_ratio | tidepool | 0.3496093324378171 | lt | 0.15 | FAIL |
| compute_min | tidepool | 3231370646241 | ge | 3200382261506.43 | PASS |
| compute_max | tidepool | 3231370646241 | le | 3232709355057 | PASS |
| charged_seconds_min | ar | 219.974944498 | ge | 217.8 | PASS |
| charged_seconds_max | ar | 219.974944498 | le | 220 | PASS |
| compute_min | ar | 3232386933225 | ge | 3200382261506.43 | PASS |
| compute_max | ar | 3232386933225 | le | 3232709355057 | PASS |
| charged_seconds_min | mdlm | 219.959599106 | ge | 217.8 | PASS |
| charged_seconds_max | mdlm | 219.959599106 | le | 220 | PASS |
| compute_min | mdlm | 3232709355057 | ge | 3200382261506.43 | PASS |
| compute_max | mdlm | 3232709355057 | le | 3232709355057 | PASS |
| sites_per_second | tidepool | 48662.20389656921 | ge | 2000 | PASS |
| relative_rate | tidepool | 1.7936821703445 | ge | 0.2 | PASS |
| identical_exposure_stream | bytes | 1 | eq | 1 | PASS |

### G2 at bytes: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| conditional_bpb | 1 | 5.083077146684938 | le | 2.2691705004156217 | FAIL |
| unigram_bpb | 1 | 5.083077146684938 | le | 5.381187759513258 | PASS |
| accuracy_floor | 16 | 0.2154541015625 | ge | 0.2 | PASS |
| accuracy_vs_control | 16 | 0.2154541015625 | ge | 0.560576171875 | FAIL |
| accuracy_floor | 32 | 0.13641357421875 | ge | 0.2 | FAIL |
| accuracy_vs_control | 32 | 0.13641357421875 | ge | 0.406279296875 | FAIL |
| live_distinct2 | 3 | 0.9958333333333333 | ge | 0.8549999999999999 | PASS |
| invalid_utf8 | 3 | 0.5390625 | le | 0.098125 | FAIL |
| unresolved_slots | 3 | 0 | eq | 0 | PASS |

### G2 at compute: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| conditional_bpb | 1 | 5.375223668481692 | le | 2.3306658342989537 | FAIL |
| unigram_bpb | 1 | 5.375223668481692 | le | 5.381187759513258 | PASS |
| accuracy_floor | 16 | 0.1937255859375 | ge | 0.2 | FAIL |
| accuracy_vs_control | 16 | 0.1937255859375 | ge | 0.544462890625 | FAIL |
| accuracy_floor | 32 | 0.12554931640625 | ge | 0.2 | FAIL |
| accuracy_vs_control | 32 | 0.12554931640625 | ge | 0.3915087890625 | FAIL |
| live_distinct2 | 3 | 0.9973958333333334 | ge | 0.8737500000000002 | PASS |
| invalid_utf8 | 3 | 0.5234375 | le | 0.098125 | FAIL |
| unresolved_slots | 3 | 0 | eq | 0 | PASS |

### G2 at wall: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| conditional_bpb | 1 | 4.9417799683236305 | le | 2.1512531634850474 | FAIL |
| unigram_bpb | 1 | 4.9417799683236305 | le | 5.381187759513258 | PASS |
| accuracy_floor | 16 | 0.2899169921875 | ge | 0.2 | PASS |
| accuracy_vs_control | 16 | 0.2899169921875 | ge | 0.5726611328125 | FAIL |
| accuracy_floor | 32 | 0.18670654296875 | ge | 0.2 | FAIL |
| accuracy_vs_control | 32 | 0.18670654296875 | ge | 0.39926025390625 | FAIL |
| live_distinct2 | 3 | 0.9953125 | ge | 0.8746875000000004 | PASS |
| invalid_utf8 | 3 | 0.5078125 | le | 0.098125 | FAIL |
| unresolved_slots | 3 | 0 | eq | 0 | PASS |

### G3 at bytes: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| max_rms_bound | panel2/16/layer/0/ | 7.403156529519276 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/0/ | 7.403156529519276 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/0/ | 1.1619345158925234 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/0/ | 1.1619345158925234 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/0/ | 1.1619345158925234 | le | 11.949975458786465 | PASS |
| centered_max_median | panel2/16/layer/0/ | 1.394041109299638 | lt | 20 | PASS |
| participation | panel2/16/layer/0/ | 1.221378098355905 | ge | 8 | FAIL |
| correlation | panel2/16/layer/0/ | 0.9948027641696984 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/1/ | 7.677235574308819 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/1/ | 7.677235574308819 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/1/ | 1.903334188863014 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/1/ | 1.903334188863014 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/1/ | 1.903334188863014 | le | 11.949975458786465 | PASS |
| centered_max_median | panel2/16/layer/1/ | 6.185743440449805 | lt | 20 | PASS |
| participation | panel2/16/layer/1/ | 2.3426661433234894 | ge | 8 | FAIL |
| correlation | panel2/16/layer/1/ | 0.9987348178009713 | le | 0.995 | FAIL |
| max_rms_bound | panel2/16/layer/2/ | 2.0474549586384856 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/2/ | 2.0474549586384856 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/2/ | 2.6712247378370173 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/2/ | 2.6712247378370173 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/2/ | 2.6712247378370173 | le | 11.949975458786465 | PASS |
| centered_max_median | panel2/16/layer/2/ | 3.9055685990455355 | lt | 20 | PASS |
| participation | panel2/16/layer/2/ | 2.8929598672972023 | ge | 8 | FAIL |
| correlation | panel2/16/layer/2/ | 0.986070022227457 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/3/ | 2.0667221043832895 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/3/ | 2.0667221043832895 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/3/ | 2.7018460529321233 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/3/ | 2.7018460529321233 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/3/ | 2.7018460529321233 | le | 11.949975458786465 | PASS |
| centered_max_median | panel2/16/layer/3/ | 4.100094158253222 | lt | 20 | PASS |
| participation | panel2/16/layer/3/ | 2.8954426429478057 | ge | 8 | FAIL |
| correlation | panel2/16/layer/3/ | 0.985392260976249 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/4/ | 2.0730660921438044 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/4/ | 2.0730660921438044 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/4/ | 2.7078302263523395 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/4/ | 2.7078302263523395 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/4/ | 2.7078302263523395 | le | 11.949975458786465 | PASS |
| centered_max_median | panel2/16/layer/4/ | 4.181861237247074 | lt | 20 | PASS |
| participation | panel2/16/layer/4/ | 2.904416373132701 | ge | 8 | FAIL |
| correlation | panel2/16/layer/4/ | 0.9853457944868552 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/5/ | 2.081693389981699 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/5/ | 2.081693389981699 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/5/ | 2.711114018843162 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/5/ | 2.711114018843162 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/5/ | 2.711114018843162 | le | 11.949975458786465 | PASS |
| centered_max_median | panel2/16/layer/5/ | 4.29407872376758 | lt | 20 | PASS |
| participation | panel2/16/layer/5/ | 2.912269747180642 | ge | 8 | FAIL |
| correlation | panel2/16/layer/5/ | 0.9852096740741423 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/6/ | 2.0872234408846224 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/6/ | 2.0872234408846224 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/6/ | 2.7124061806892406 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/6/ | 2.7124061806892406 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/6/ | 2.7124061806892406 | le | 11.949975458786465 | PASS |
| centered_max_median | panel2/16/layer/6/ | 4.354911642434901 | lt | 20 | PASS |
| participation | panel2/16/layer/6/ | 2.917374355682385 | ge | 8 | FAIL |
| correlation | panel2/16/layer/6/ | 0.9850838617436105 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/7/ | 2.0883130412672517 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/7/ | 2.0883130412672517 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/7/ | 2.712821144156794 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/7/ | 2.712821144156794 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/7/ | 2.712821144156794 | le | 11.949975458786465 | PASS |
| centered_max_median | panel2/16/layer/7/ | 4.360333252257313 | lt | 20 | PASS |
| participation | panel2/16/layer/7/ | 2.91840248377434 | ge | 8 | FAIL |
| correlation | panel2/16/layer/7/ | 0.9850546574459083 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/0/ | 5.343894961371812 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/0/ | 5.343894961371812 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/0/ | 1.1254390664531557 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/0/ | 1.1254390664531557 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/0/ | 1.1254390664531557 | le | 10.146936169833753 | PASS |
| centered_max_median | panel2/32/layer/0/ | 1.1866160173453766 | lt | 20 | PASS |
| participation | panel2/32/layer/0/ | 1.1533203593969943 | ge | 8 | FAIL |
| correlation | panel2/32/layer/0/ | 0.994982061770347 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/1/ | 5.757205892909508 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/1/ | 5.757205892909508 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/1/ | 1.6737168506348812 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/1/ | 1.6737168506348812 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/1/ | 1.6737168506348812 | le | 10.146936169833753 | PASS |
| centered_max_median | panel2/32/layer/1/ | 2.7340707016368118 | lt | 20 | PASS |
| participation | panel2/32/layer/1/ | 1.4338921017730375 | ge | 8 | FAIL |
| correlation | panel2/32/layer/1/ | 0.9984048213502937 | le | 0.995 | FAIL |
| max_rms_bound | panel2/32/layer/2/ | 1.9157429458718098 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/2/ | 1.9157429458718098 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/2/ | 2.709413408919463 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/2/ | 2.709413408919463 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/2/ | 2.709413408919463 | le | 10.146936169833753 | PASS |
| centered_max_median | panel2/32/layer/2/ | 4.317074927059761 | lt | 20 | PASS |
| participation | panel2/32/layer/2/ | 3.47506946009898 | ge | 8 | FAIL |
| correlation | panel2/32/layer/2/ | 0.9780266669406388 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/3/ | 1.9354066118397535 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/3/ | 1.9354066118397535 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/3/ | 2.74105172473755 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/3/ | 2.74105172473755 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/3/ | 2.74105172473755 | le | 10.146936169833753 | PASS |
| centered_max_median | panel2/32/layer/3/ | 4.595002929691255 | lt | 20 | PASS |
| participation | panel2/32/layer/3/ | 3.4413889885074678 | ge | 8 | FAIL |
| correlation | panel2/32/layer/3/ | 0.9773891556843207 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/4/ | 1.9385939341478307 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/4/ | 1.9385939341478307 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/4/ | 2.751632120321852 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/4/ | 2.751632120321852 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/4/ | 2.751632120321852 | le | 10.146936169833753 | PASS |
| centered_max_median | panel2/32/layer/4/ | 4.683863179115575 | lt | 20 | PASS |
| participation | panel2/32/layer/4/ | 3.4427672817573574 | ge | 8 | FAIL |
| correlation | panel2/32/layer/4/ | 0.9774074891920606 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/5/ | 1.9430849701853812 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/5/ | 1.9430849701853812 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/5/ | 2.756061352201665 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/5/ | 2.756061352201665 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/5/ | 2.756061352201665 | le | 10.146936169833753 | PASS |
| centered_max_median | panel2/32/layer/5/ | 4.772683936225442 | lt | 20 | PASS |
| participation | panel2/32/layer/5/ | 3.438252640607277 | ge | 8 | FAIL |
| correlation | panel2/32/layer/5/ | 0.9773230155050181 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/6/ | 1.9454458776679144 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/6/ | 1.9454458776679144 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/6/ | 2.7575910520378257 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/6/ | 2.7575910520378257 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/6/ | 2.7575910520378257 | le | 10.146936169833753 | PASS |
| centered_max_median | panel2/32/layer/6/ | 4.775070168971985 | lt | 20 | PASS |
| participation | panel2/32/layer/6/ | 3.435293451344571 | ge | 8 | FAIL |
| correlation | panel2/32/layer/6/ | 0.977272051627128 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/7/ | 1.9458726970974 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/7/ | 1.9458726970974 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/7/ | 2.7578746748162146 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/7/ | 2.7578746748162146 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/7/ | 2.7578746748162146 | le | 10.146936169833753 | PASS |
| centered_max_median | panel2/32/layer/7/ | 4.775397167948948 | lt | 20 | PASS |
| participation | panel2/32/layer/7/ | 3.4347327783273296 | ge | 8 | FAIL |
| correlation | panel2/32/layer/7/ | 0.9772630749346963 | le | 0.995 | PASS |
| training_bound | training | 8.482414428898212 | le | 9.0001 | PASS |

### G3 at compute: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| max_rms_bound | panel2/16/layer/0/ | 7.530325547992991 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/0/ | 7.530325547992991 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/0/ | 1.6556336956239674 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/0/ | 1.6556336956239674 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/0/ | 1.6556336956239674 | le | 16.192021588587767 | PASS |
| centered_max_median | panel2/16/layer/0/ | 2.922871326649302 | lt | 20 | PASS |
| participation | panel2/16/layer/0/ | 1.5785944688760736 | ge | 8 | FAIL |
| correlation | panel2/16/layer/0/ | 0.9892769425847734 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/1/ | 7.661757459889801 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/1/ | 7.661757459889801 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/1/ | 1.8735825101160113 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/1/ | 1.8735825101160113 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/1/ | 1.8735825101160113 | le | 16.192021588587767 | PASS |
| centered_max_median | panel2/16/layer/1/ | 7.6476198878613335 | lt | 20 | PASS |
| participation | panel2/16/layer/1/ | 3.13432119493295 | ge | 8 | FAIL |
| correlation | panel2/16/layer/1/ | 0.9935824572112912 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/2/ | 1.9381990052072957 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/2/ | 1.9381990052072957 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/2/ | 2.2615037628433257 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/2/ | 2.2615037628433257 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/2/ | 2.2615037628433257 | le | 16.192021588587767 | PASS |
| centered_max_median | panel2/16/layer/2/ | 2.557799743781478 | lt | 20 | PASS |
| participation | panel2/16/layer/2/ | 3.5658378626521534 | ge | 8 | FAIL |
| correlation | panel2/16/layer/2/ | 0.970895576086567 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/3/ | 1.9464830333234757 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/3/ | 1.9464830333234757 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/3/ | 2.271370296840909 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/3/ | 2.271370296840909 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/3/ | 2.271370296840909 | le | 16.192021588587767 | PASS |
| centered_max_median | panel2/16/layer/3/ | 2.7184633306455055 | lt | 20 | PASS |
| participation | panel2/16/layer/3/ | 3.568993963190499 | ge | 8 | FAIL |
| correlation | panel2/16/layer/3/ | 0.9715787875739145 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/4/ | 1.9438269747399077 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/4/ | 1.9438269747399077 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/4/ | 2.2736125519730233 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/4/ | 2.2736125519730233 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/4/ | 2.2736125519730233 | le | 16.192021588587767 | PASS |
| centered_max_median | panel2/16/layer/4/ | 2.7405655443571963 | lt | 20 | PASS |
| participation | panel2/16/layer/4/ | 3.5748956569623256 | ge | 8 | FAIL |
| correlation | panel2/16/layer/4/ | 0.9724964292275351 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/5/ | 1.940587889502032 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/5/ | 1.940587889502032 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/5/ | 2.2742211325680657 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/5/ | 2.2742211325680657 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/5/ | 2.2742211325680657 | le | 16.192021588587767 | PASS |
| centered_max_median | panel2/16/layer/5/ | 2.75368850048614 | lt | 20 | PASS |
| participation | panel2/16/layer/5/ | 3.5650499589817173 | ge | 8 | FAIL |
| correlation | panel2/16/layer/5/ | 0.9737668220830593 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/6/ | 1.9383486386501163 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/6/ | 1.9383486386501163 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/6/ | 2.2741609503402205 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/6/ | 2.2741609503402205 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/6/ | 2.2741609503402205 | le | 16.192021588587767 | PASS |
| centered_max_median | panel2/16/layer/6/ | 2.7621862850065937 | lt | 20 | PASS |
| participation | panel2/16/layer/6/ | 3.5513739942818874 | ge | 8 | FAIL |
| correlation | panel2/16/layer/6/ | 0.9748505687131029 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/7/ | 1.9379006990812022 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/7/ | 1.9379006990812022 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/7/ | 2.2741408270468755 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/7/ | 2.2741408270468755 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/7/ | 2.2741408270468755 | le | 16.192021588587767 | PASS |
| centered_max_median | panel2/16/layer/7/ | 2.763820060871522 | lt | 20 | PASS |
| participation | panel2/16/layer/7/ | 3.5483172686622204 | ge | 8 | FAIL |
| correlation | panel2/16/layer/7/ | 0.9750873168697209 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/0/ | 5.443932191513018 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/0/ | 5.443932191513018 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/0/ | 1.410919154520297 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/0/ | 1.410919154520297 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/0/ | 1.410919154520297 | le | 17.811078689097446 | PASS |
| centered_max_median | panel2/32/layer/0/ | 1.4385397612035855 | lt | 20 | PASS |
| participation | panel2/32/layer/0/ | 1.2615339790594815 | ge | 8 | FAIL |
| correlation | panel2/32/layer/0/ | 0.9921786715734476 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/1/ | 6.362411402215695 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/1/ | 6.362411402215695 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/1/ | 1.5572593983763778 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/1/ | 1.5572593983763778 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/1/ | 1.5572593983763778 | le | 17.811078689097446 | PASS |
| centered_max_median | panel2/32/layer/1/ | 2.8806018422159445 | lt | 20 | PASS |
| participation | panel2/32/layer/1/ | 1.7725606037829669 | ge | 8 | FAIL |
| correlation | panel2/32/layer/1/ | 0.9924824712495763 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/2/ | 1.736988177290917 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/2/ | 1.736988177290917 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/2/ | 2.315558056131637 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/2/ | 2.315558056131637 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/2/ | 2.315558056131637 | le | 17.811078689097446 | PASS |
| centered_max_median | panel2/32/layer/2/ | 2.5271596382686092 | lt | 20 | PASS |
| participation | panel2/32/layer/2/ | 3.9118388991512196 | ge | 8 | FAIL |
| correlation | panel2/32/layer/2/ | 0.9699329886074419 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/3/ | 1.7417568581209584 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/3/ | 1.7417568581209584 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/3/ | 2.3953821371623976 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/3/ | 2.3953821371623976 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/3/ | 2.3953821371623976 | le | 17.811078689097446 | PASS |
| centered_max_median | panel2/32/layer/3/ | 2.826597607299628 | lt | 20 | PASS |
| participation | panel2/32/layer/3/ | 3.8148978943211374 | ge | 8 | FAIL |
| correlation | panel2/32/layer/3/ | 0.9715886327352734 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/4/ | 1.7393614936977888 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/4/ | 1.7393614936977888 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/4/ | 2.401652158827266 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/4/ | 2.401652158827266 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/4/ | 2.401652158827266 | le | 17.811078689097446 | PASS |
| centered_max_median | panel2/32/layer/4/ | 2.8495901205445917 | lt | 20 | PASS |
| participation | panel2/32/layer/4/ | 3.8041043114851756 | ge | 8 | FAIL |
| correlation | panel2/32/layer/4/ | 0.9729844962236699 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/5/ | 1.737666412060073 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/5/ | 1.737666412060073 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/5/ | 2.400883840757935 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/5/ | 2.400883840757935 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/5/ | 2.400883840757935 | le | 17.811078689097446 | PASS |
| centered_max_median | panel2/32/layer/5/ | 2.832857402107049 | lt | 20 | PASS |
| participation | panel2/32/layer/5/ | 3.8110336910966938 | ge | 8 | FAIL |
| correlation | panel2/32/layer/5/ | 0.9740283308567094 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/6/ | 1.7365171121147374 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/6/ | 1.7365171121147374 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/6/ | 2.4013313307497883 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/6/ | 2.4013313307497883 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/6/ | 2.4013313307497883 | le | 17.811078689097446 | PASS |
| centered_max_median | panel2/32/layer/6/ | 2.8466133892241428 | lt | 20 | PASS |
| participation | panel2/32/layer/6/ | 3.8117371268197715 | ge | 8 | FAIL |
| correlation | panel2/32/layer/6/ | 0.9747570519708335 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/7/ | 1.736303383718667 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/7/ | 1.736303383718667 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/7/ | 2.4013655870947734 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/7/ | 2.4013655870947734 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/7/ | 2.4013655870947734 | le | 17.811078689097446 | PASS |
| centered_max_median | panel2/32/layer/7/ | 2.850291614351487 | lt | 20 | PASS |
| participation | panel2/32/layer/7/ | 3.8118992936137475 | ge | 8 | FAIL |
| correlation | panel2/32/layer/7/ | 0.9749058656382285 | le | 0.995 | PASS |
| training_bound | training | 8.482414428898212 | le | 9.0001 | PASS |

### G3 at init: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| max_rms_bound | panel2/16/layer/0/ | 1.9750700122858214 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/0/ | 1.9750700122858214 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/0/ | 1.1680736422148725 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/0/ | 1.1680736422148725 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/0/ | 1.1680736422148725 | le | 6.186888565476654 | PASS |
| centered_max_median | panel2/16/layer/0/ | 1.1566213162485899 | lt | 20 | PASS |
| participation | panel2/16/layer/0/ | 2.8359187240765986 | ge | 8 | FAIL |
| correlation | panel2/16/layer/0/ | 0.7838469873051888 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/1/ | 2.0812413093028126 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/1/ | 2.0812413093028126 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/1/ | 1.4427531196375893 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/1/ | 1.4427531196375893 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/1/ | 1.4427531196375893 | le | 6.186888565476654 | PASS |
| centered_max_median | panel2/16/layer/1/ | 1.2785031504804156 | lt | 20 | PASS |
| participation | panel2/16/layer/1/ | 4.266082119155053 | ge | 8 | FAIL |
| correlation | panel2/16/layer/1/ | 0.7220420302695018 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/2/ | 1.7731490344093945 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/2/ | 1.7731490344093945 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/2/ | 1.2341975106188432 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/2/ | 1.2341975106188432 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/2/ | 1.2341975106188432 | le | 6.186888565476654 | PASS |
| centered_max_median | panel2/16/layer/2/ | 1.164324227066225 | lt | 20 | PASS |
| participation | panel2/16/layer/2/ | 4.058546705631607 | ge | 8 | FAIL |
| correlation | panel2/16/layer/2/ | 0.7262543705171767 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/3/ | 1.733549201334633 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/3/ | 1.733549201334633 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/3/ | 1.2554844941680516 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/3/ | 1.2554844941680516 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/3/ | 1.2554844941680516 | le | 6.186888565476654 | PASS |
| centered_max_median | panel2/16/layer/3/ | 1.1641064937052314 | lt | 20 | PASS |
| participation | panel2/16/layer/3/ | 4.0342755727309205 | ge | 8 | FAIL |
| correlation | panel2/16/layer/3/ | 0.7365962843197434 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/4/ | 1.7168521378637362 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/4/ | 1.7168521378637362 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/4/ | 1.2482044507762475 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/4/ | 1.2482044507762475 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/4/ | 1.2482044507762475 | le | 6.186888565476654 | PASS |
| centered_max_median | panel2/16/layer/4/ | 1.1640459427301932 | lt | 20 | PASS |
| participation | panel2/16/layer/4/ | 3.9835895430734194 | ge | 8 | FAIL |
| correlation | panel2/16/layer/4/ | 0.7433576271989215 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/5/ | 1.7170715615020118 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/5/ | 1.7170715615020118 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/5/ | 1.2377945381786326 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/5/ | 1.2377945381786326 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/5/ | 1.2377945381786326 | le | 6.186888565476654 | PASS |
| centered_max_median | panel2/16/layer/5/ | 1.1624206180759589 | lt | 20 | PASS |
| participation | panel2/16/layer/5/ | 3.9752938955153554 | ge | 8 | FAIL |
| correlation | panel2/16/layer/5/ | 0.7466303659920923 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/6/ | 1.7110208312808746 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/6/ | 1.7110208312808746 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/6/ | 1.2514502575672055 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/6/ | 1.2514502575672055 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/6/ | 1.2514502575672055 | le | 6.186888565476654 | PASS |
| centered_max_median | panel2/16/layer/6/ | 1.160794518336811 | lt | 20 | PASS |
| participation | panel2/16/layer/6/ | 3.9525160767452143 | ge | 8 | FAIL |
| correlation | panel2/16/layer/6/ | 0.7504390445814625 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/7/ | 1.712216949178683 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/7/ | 1.712216949178683 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/7/ | 1.2558819309600535 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/7/ | 1.2558819309600535 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/7/ | 1.2558819309600535 | le | 6.186888565476654 | PASS |
| centered_max_median | panel2/16/layer/7/ | 1.161256638571656 | lt | 20 | PASS |
| participation | panel2/16/layer/7/ | 3.9511611870355736 | ge | 8 | FAIL |
| correlation | panel2/16/layer/7/ | 0.7509429357150049 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/0/ | 1.9980515023157486 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/0/ | 1.9980515023157486 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/0/ | 1.131381206010433 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/0/ | 1.131381206010433 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/0/ | 1.131381206010433 | le | 7.597687787387615 | PASS |
| centered_max_median | panel2/32/layer/0/ | 1.1394733035312106 | lt | 20 | PASS |
| participation | panel2/32/layer/0/ | 2.9968964375841125 | ge | 8 | FAIL |
| correlation | panel2/32/layer/0/ | 0.7738510786675419 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/1/ | 2.128504743866914 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/1/ | 2.128504743866914 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/1/ | 1.4191150946591624 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/1/ | 1.4191150946591624 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/1/ | 1.4191150946591624 | le | 7.597687787387615 | PASS |
| centered_max_median | panel2/32/layer/1/ | 1.2598323871636792 | lt | 20 | PASS |
| participation | panel2/32/layer/1/ | 4.021030814059681 | ge | 8 | FAIL |
| correlation | panel2/32/layer/1/ | 0.7234024807044868 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/2/ | 1.813030207017587 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/2/ | 1.813030207017587 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/2/ | 1.2052390190048632 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/2/ | 1.2052390190048632 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/2/ | 1.2052390190048632 | le | 7.597687787387615 | PASS |
| centered_max_median | panel2/32/layer/2/ | 1.1484397686557781 | lt | 20 | PASS |
| participation | panel2/32/layer/2/ | 3.8944664616544666 | ge | 8 | FAIL |
| correlation | panel2/32/layer/2/ | 0.7341727197146845 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/3/ | 1.7379986106876708 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/3/ | 1.7379986106876708 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/3/ | 1.226238416119013 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/3/ | 1.226238416119013 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/3/ | 1.226238416119013 | le | 7.597687787387615 | PASS |
| centered_max_median | panel2/32/layer/3/ | 1.1444108496261174 | lt | 20 | PASS |
| participation | panel2/32/layer/3/ | 3.7665169086835126 | ge | 8 | FAIL |
| correlation | panel2/32/layer/3/ | 0.7532715465848515 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/4/ | 1.708674618620462 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/4/ | 1.708674618620462 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/4/ | 1.2259517234220758 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/4/ | 1.2259517234220758 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/4/ | 1.2259517234220758 | le | 7.597687787387615 | PASS |
| centered_max_median | panel2/32/layer/4/ | 1.151181609754908 | lt | 20 | PASS |
| participation | panel2/32/layer/4/ | 3.674801954824977 | ge | 8 | FAIL |
| correlation | panel2/32/layer/4/ | 0.7642090338580779 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/5/ | 1.7072391564135392 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/5/ | 1.7072391564135392 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/5/ | 1.2268217931471022 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/5/ | 1.2268217931471022 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/5/ | 1.2268217931471022 | le | 7.597687787387615 | PASS |
| centered_max_median | panel2/32/layer/5/ | 1.1554125506017996 | lt | 20 | PASS |
| participation | panel2/32/layer/5/ | 3.6909318270737863 | ge | 8 | FAIL |
| correlation | panel2/32/layer/5/ | 0.7657317684570069 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/6/ | 1.699686222120594 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/6/ | 1.699686222120594 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/6/ | 1.2348634949879027 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/6/ | 1.2348634949879027 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/6/ | 1.2348634949879027 | le | 7.597687787387615 | PASS |
| centered_max_median | panel2/32/layer/6/ | 1.15877765910755 | lt | 20 | PASS |
| participation | panel2/32/layer/6/ | 3.6711410089256202 | ge | 8 | FAIL |
| correlation | panel2/32/layer/6/ | 0.7688050489682814 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/7/ | 1.7003214678441636 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/7/ | 1.7003214678441636 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/7/ | 1.2383454793140733 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/7/ | 1.2383454793140733 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/7/ | 1.2383454793140733 | le | 7.597687787387615 | PASS |
| centered_max_median | panel2/32/layer/7/ | 1.1584549846427916 | lt | 20 | PASS |
| participation | panel2/32/layer/7/ | 3.671169486825653 | ge | 8 | FAIL |
| correlation | panel2/32/layer/7/ | 0.7691944513033909 | le | 0.995 | PASS |

### G3 at wall: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| max_rms_bound | panel2/16/layer/0/ | 7.553528049677938 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/0/ | 7.553528049677938 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/0/ | 1.341287287615174 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/0/ | 1.341287287615174 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/0/ | 1.341287287615174 | le | 11.142125331329847 | PASS |
| centered_max_median | panel2/16/layer/0/ | 2.0999649850844673 | lt | 20 | PASS |
| participation | panel2/16/layer/0/ | 1.16546555421381 | ge | 8 | FAIL |
| correlation | panel2/16/layer/0/ | 0.9983321990936761 | le | 0.995 | FAIL |
| max_rms_bound | panel2/16/layer/1/ | 7.765536463701292 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/1/ | 7.765536463701292 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/1/ | 2.0603689152294127 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/1/ | 2.0603689152294127 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/1/ | 2.0603689152294127 | le | 11.142125331329847 | PASS |
| centered_max_median | panel2/16/layer/1/ | 9.41281986204662 | lt | 20 | PASS |
| participation | panel2/16/layer/1/ | 2.739716754041759 | ge | 8 | FAIL |
| correlation | panel2/16/layer/1/ | 0.9975626771759057 | le | 0.995 | FAIL |
| max_rms_bound | panel2/16/layer/2/ | 2.16912842537145 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/2/ | 2.16912842537145 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/2/ | 2.5286738743870023 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/2/ | 2.5286738743870023 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/2/ | 2.5286738743870023 | le | 11.142125331329847 | PASS |
| centered_max_median | panel2/16/layer/2/ | 3.885692913965824 | lt | 20 | PASS |
| participation | panel2/16/layer/2/ | 2.331757451304411 | ge | 8 | FAIL |
| correlation | panel2/16/layer/2/ | 0.9744720831652128 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/3/ | 2.186016256733269 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/3/ | 2.186016256733269 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/3/ | 2.536035277291131 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/3/ | 2.536035277291131 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/3/ | 2.536035277291131 | le | 11.142125331329847 | PASS |
| centered_max_median | panel2/16/layer/3/ | 3.9562495803158813 | lt | 20 | PASS |
| participation | panel2/16/layer/3/ | 2.3384575367698743 | ge | 8 | FAIL |
| correlation | panel2/16/layer/3/ | 0.97706420109796 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/4/ | 2.20148880600224 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/4/ | 2.20148880600224 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/4/ | 2.5387452849873875 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/4/ | 2.5387452849873875 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/4/ | 2.5387452849873875 | le | 11.142125331329847 | PASS |
| centered_max_median | panel2/16/layer/4/ | 3.9785921579224386 | lt | 20 | PASS |
| participation | panel2/16/layer/4/ | 2.3475313551315162 | ge | 8 | FAIL |
| correlation | panel2/16/layer/4/ | 0.9785097213584606 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/5/ | 2.2164810459960846 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/5/ | 2.2164810459960846 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/5/ | 2.5432952657730636 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/5/ | 2.5432952657730636 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/5/ | 2.5432952657730636 | le | 11.142125331329847 | PASS |
| centered_max_median | panel2/16/layer/5/ | 4.0065171415633065 | lt | 20 | PASS |
| participation | panel2/16/layer/5/ | 2.359813766893962 | ge | 8 | FAIL |
| correlation | panel2/16/layer/5/ | 0.979857961984191 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/6/ | 2.2264900438062676 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/6/ | 2.2264900438062676 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/6/ | 2.545451331498488 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/6/ | 2.545451331498488 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/6/ | 2.545451331498488 | le | 11.142125331329847 | PASS |
| centered_max_median | panel2/16/layer/6/ | 4.033041055449496 | lt | 20 | PASS |
| participation | panel2/16/layer/6/ | 2.3680975632925523 | ge | 8 | FAIL |
| correlation | panel2/16/layer/6/ | 0.9807406394645528 | le | 0.995 | PASS |
| max_rms_bound | panel2/16/layer/7/ | 2.228560407547327 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/16/layer/7/ | 2.228560407547327 | lt | 20 | PASS |
| max_median_bound | panel2/16/layer/7/ | 2.5456537681624716 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/16/layer/7/ | 2.5456537681624716 | lt | 20 | PASS |
| max_median_control | panel2/16/layer/7/ | 2.5456537681624716 | le | 11.142125331329847 | PASS |
| centered_max_median | panel2/16/layer/7/ | 4.039101933040993 | lt | 20 | PASS |
| participation | panel2/16/layer/7/ | 2.3698301200794862 | ge | 8 | FAIL |
| correlation | panel2/16/layer/7/ | 0.9809205549580943 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/0/ | 5.638494214759411 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/0/ | 5.638494214759411 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/0/ | 1.1891760111986813 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/0/ | 1.1891760111986813 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/0/ | 1.1891760111986813 | le | 9.385691910332191 | PASS |
| centered_max_median | panel2/32/layer/0/ | 1.2781398288237606 | lt | 20 | PASS |
| participation | panel2/32/layer/0/ | 1.1000729704871999 | ge | 8 | FAIL |
| correlation | panel2/32/layer/0/ | 0.998799468490914 | le | 0.995 | FAIL |
| max_rms_bound | panel2/32/layer/1/ | 5.794029443502098 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/1/ | 5.794029443502098 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/1/ | 1.7515262451187232 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/1/ | 1.7515262451187232 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/1/ | 1.7515262451187232 | le | 9.385691910332191 | PASS |
| centered_max_median | panel2/32/layer/1/ | 2.980206442985309 | lt | 20 | PASS |
| participation | panel2/32/layer/1/ | 1.4455638126859467 | ge | 8 | FAIL |
| correlation | panel2/32/layer/1/ | 0.9979167384852659 | le | 0.995 | FAIL |
| max_rms_bound | panel2/32/layer/2/ | 2.068766848511675 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/2/ | 2.068766848511675 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/2/ | 2.6075845335443075 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/2/ | 2.6075845335443075 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/2/ | 2.6075845335443075 | le | 9.385691910332191 | PASS |
| centered_max_median | panel2/32/layer/2/ | 4.116132549484945 | lt | 20 | PASS |
| participation | panel2/32/layer/2/ | 2.450688359151965 | ge | 8 | FAIL |
| correlation | panel2/32/layer/2/ | 0.9702201050747111 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/3/ | 2.0915935962686087 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/3/ | 2.0915935962686087 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/3/ | 2.639771773947413 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/3/ | 2.639771773947413 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/3/ | 2.639771773947413 | le | 9.385691910332191 | PASS |
| centered_max_median | panel2/32/layer/3/ | 4.332365224934945 | lt | 20 | PASS |
| participation | panel2/32/layer/3/ | 2.471895472105942 | ge | 8 | FAIL |
| correlation | panel2/32/layer/3/ | 0.9762806337348173 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/4/ | 2.1058493102521374 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/4/ | 2.1058493102521374 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/4/ | 2.6412904343989294 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/4/ | 2.6412904343989294 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/4/ | 2.6412904343989294 | le | 9.385691910332191 | PASS |
| centered_max_median | panel2/32/layer/4/ | 4.4049547094245645 | lt | 20 | PASS |
| participation | panel2/32/layer/4/ | 2.486806511610665 | ge | 8 | FAIL |
| correlation | panel2/32/layer/4/ | 0.9782452368285869 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/5/ | 2.116939621819971 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/5/ | 2.116939621819971 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/5/ | 2.6401392430933077 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/5/ | 2.6401392430933077 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/5/ | 2.6401392430933077 | le | 9.385691910332191 | PASS |
| centered_max_median | panel2/32/layer/5/ | 4.436250024327056 | lt | 20 | PASS |
| participation | panel2/32/layer/5/ | 2.4957633839846616 | ge | 8 | FAIL |
| correlation | panel2/32/layer/5/ | 0.9794936174281121 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/6/ | 2.122190951710469 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/6/ | 2.122190951710469 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/6/ | 2.639469695536552 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/6/ | 2.639469695536552 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/6/ | 2.639469695536552 | le | 9.385691910332191 | PASS |
| centered_max_median | panel2/32/layer/6/ | 4.457414345689964 | lt | 20 | PASS |
| participation | panel2/32/layer/6/ | 2.4979935745665967 | ge | 8 | FAIL |
| correlation | panel2/32/layer/6/ | 0.9801152284707304 | le | 0.995 | PASS |
| max_rms_bound | panel2/32/layer/7/ | 2.123205993305866 | le | 9.0001 | PASS |
| max_rms_cutoff | panel2/32/layer/7/ | 2.123205993305866 | lt | 20 | PASS |
| max_median_bound | panel2/32/layer/7/ | 2.639336079150418 | le | 9.0001 | PASS |
| max_median_cutoff | panel2/32/layer/7/ | 2.639336079150418 | lt | 20 | PASS |
| max_median_control | panel2/32/layer/7/ | 2.639336079150418 | le | 9.385691910332191 | PASS |
| centered_max_median | panel2/32/layer/7/ | 4.461683104921786 | lt | 20 | PASS |
| participation | panel2/32/layer/7/ | 2.498365647263845 | ge | 8 | FAIL |
| correlation | panel2/32/layer/7/ | 0.9802301301813188 | le | 0.995 | PASS |
| training_bound | training | 8.482414428898212 | le | 9.0001 | PASS |

### G4 at bytes: PASS

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| payload | tidepool | 56832 | eq | 56832 | PASS |
| expanded_parity | tidepool | 1 | eq | 1 | PASS |
| payload | ar | 56832 | eq | 56832 | PASS |
| expanded_parity | ar | 1 | eq | 1 | PASS |
| payload | mdlm | 56832 | eq | 56832 | PASS |
| expanded_parity | mdlm | 1 | eq | 1 | PASS |
| kl | 1 | 0.002709564008857611 | le | 0.03 | PASS |
| kl_control | 1 | 0.002709564008857611 | le | 0.0075958860916447764 | PASS |
| bpb_increase | 1 | 0 | le | 0.05 | PASS |
| bpb_increase_control | 1 | 0 | le | 0.015018279492528422 | PASS |
| accuracy_loss | 16 | -0.0020751953125 | le | 0.01 | PASS |
| accuracy_loss | 32 | -0.00164794921875 | le | 0.01 | PASS |
| live_distinct2 | 3 | 0.9963541666666667 | ge | 0.9460416666666667 | PASS |
| live_accuracy_loss | 3 | 0.0029296875 | le | 0.02 | PASS |
| unresolved_slots | 3 | 0 | eq | 0 | PASS |

### G4 at compute: PASS

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| payload | tidepool | 56832 | eq | 56832 | PASS |
| expanded_parity | tidepool | 1 | eq | 1 | PASS |
| payload | ar | 56832 | eq | 56832 | PASS |
| expanded_parity | ar | 1 | eq | 1 | PASS |
| payload | mdlm | 56832 | eq | 56832 | PASS |
| expanded_parity | mdlm | 1 | eq | 1 | PASS |
| kl | 1 | 0.0024278917349966535 | le | 0.03 | PASS |
| kl_control | 1 | 0.0024278917349966535 | le | 0.0075958860916447764 | PASS |
| bpb_increase | 1 | 0.0018800241994050282 | le | 0.05 | PASS |
| bpb_increase_control | 1 | 0.0018800241994050282 | le | 0.015018279492528422 | PASS |
| accuracy_loss | 16 | 0.0067138671875 | le | 0.01 | PASS |
| accuracy_loss | 32 | 0.00360107421875 | le | 0.01 | PASS |
| live_distinct2 | 3 | 0.996875 | ge | 0.9475260416666667 | PASS |
| live_accuracy_loss | 3 | 0 | le | 0.02 | PASS |
| unresolved_slots | 3 | 0 | eq | 0 | PASS |

### G4 at wall: PASS

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| payload | tidepool | 56832 | eq | 56832 | PASS |
| expanded_parity | tidepool | 1 | eq | 1 | PASS |
| payload | ar | 56832 | eq | 56832 | PASS |
| expanded_parity | ar | 1 | eq | 1 | PASS |
| payload | mdlm | 56832 | eq | 56832 | PASS |
| expanded_parity | mdlm | 1 | eq | 1 | PASS |
| kl | 1 | 0.005176571573041103 | le | 0.03 | PASS |
| kl_control | 1 | 0.005176571573041103 | le | 0.0075958860916447764 | PASS |
| bpb_increase | 1 | 0.007596626172327703 | le | 0.05 | PASS |
| bpb_increase_control | 1 | 0.007596626172327703 | le | 0.015018279492528422 | PASS |
| accuracy_loss | 16 | -0.0015869140625 | le | 0.01 | PASS |
| accuracy_loss | 32 | -0.00091552734375 | le | 0.01 | PASS |
| live_distinct2 | 3 | 0.9932291666666668 | ge | 0.945546875 | PASS |
| live_accuracy_loss | 3 | -0.0029296875 | le | 0.02 | PASS |
| unresolved_slots | 3 | 0 | eq | 0 | PASS |

### G5 at bytes: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| easy_scan2 | easy | 85 | ge | 128 | FAIL |
| easy_depth | easy | 2.833984375 | le | 3.6 | PASS |
| depth_delta | pooled | 0.16796875 | ge | 0.5 | FAIL |
| scan_saving | pooled | 0.513671875 | ge | 0.25 | PASS |
| nonempty_early | pooled | 1024 | gt | 0 | PASS |
| certified_fraction | pooled | 0.0107421875 | ge | 0.5 | FAIL |
| certified_easy_scan2 | easy | 0 | ge | 64 | FAIL |
| certified_accuracy | pooled | 0.7272727272727273 | ge | 0.5 | PASS |
| certified_flips | pooled | 0 | eq | 0 | PASS |
| bound_violations | pooled | 0 | eq | 0 | PASS |
| accuracy_loss | panel4/0/ | -0.00390625 | le | 0.01 | PASS |
| ce_increase | panel4/0/ | 0.008961945350002942 | le | 0.05 | PASS |
| early_accuracy_loss | panel4/0/ | -0.00390625 | le | 0.01 | PASS |
| early_ce_increase | panel4/0/ | 0.008961945350002942 | le | 0.05 | PASS |
| accuracy_loss | panel4/1/ | -0.00103759765625 | le | 0.01 | PASS |
| ce_increase | panel4/1/ | 0.01337372569369144 | le | 0.05 | PASS |
| early_accuracy_loss | panel4/1/ | -0.00103759765625 | le | 0.01 | PASS |
| early_ce_increase | panel4/1/ | 0.01337372569369144 | le | 0.05 | PASS |
| equal_scans | pooled | 2988 | eq | 2988 | PASS |
| equal_dense_flops | pooled | 17003708416 | eq | 17003708416 | PASS |
| equal_solve_flops | pooled | 851651712 | eq | 851651712 | PASS |
| throughput_ratio | pooled | 1.5301650606460866 | ge | 1.1 | PASS |
| reversed_depth_ce | pooled | 5.049506956623981 | le | 5.045062326804107 | FAIL |

### G5 at compute: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| easy_scan2 | easy | 139 | ge | 128 | PASS |
| easy_depth | easy | 2.734375 | le | 3.6 | PASS |
| depth_delta | pooled | 1.265625 | ge | 0.5 | PASS |
| scan_saving | pooled | 0.43880208333333337 | ge | 0.25 | PASS |
| nonempty_early | pooled | 1024 | gt | 0 | PASS |
| certified_fraction | pooled | 0.0029296875 | ge | 0.5 | FAIL |
| certified_easy_scan2 | easy | 0 | ge | 64 | FAIL |
| certified_accuracy | pooled | 0 | ge | 0.5 | FAIL |
| certified_flips | pooled | 0 | eq | 0 | PASS |
| bound_violations | pooled | 0 | eq | 0 | PASS |
| accuracy_loss | panel4/0/ | -0.005859375 | le | 0.01 | PASS |
| ce_increase | panel4/0/ | 0.013116220007776569 | le | 0.05 | PASS |
| early_accuracy_loss | panel4/0/ | -0.005859375 | le | 0.01 | PASS |
| early_ce_increase | panel4/0/ | 0.013116220007776569 | le | 0.05 | PASS |
| accuracy_loss | panel4/1/ | -6.103515625e-05 | le | 0.01 | PASS |
| ce_increase | panel4/1/ | 0.0024384441787255184 | le | 0.05 | PASS |
| early_accuracy_loss | panel4/1/ | -6.103515625e-05 | le | 0.01 | PASS |
| early_ce_increase | panel4/1/ | 0.0024384441787255184 | le | 0.05 | PASS |
| equal_scans | pooled | 3448 | eq | 3448 | PASS |
| equal_dense_flops | pooled | 17968398336 | eq | 17968398336 | PASS |
| equal_solve_flops | pooled | 982762752 | eq | 982762752 | PASS |
| throughput_ratio | pooled | 1.3619751386428247 | ge | 1.1 | PASS |
| reversed_depth_ce | pooled | 5.201085603208061 | le | 5.202053165090273 | PASS |

### G5 at wall: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| easy_scan2 | easy | 92 | ge | 128 | FAIL |
| easy_depth | easy | 2.8203125 | le | 3.6 | PASS |
| depth_delta | pooled | 0.18359375 | ge | 0.5 | FAIL |
| scan_saving | pooled | 0.5146484375 | ge | 0.25 | PASS |
| nonempty_early | pooled | 1024 | gt | 0 | PASS |
| certified_fraction | pooled | 0.025390625 | ge | 0.5 | FAIL |
| certified_easy_scan2 | easy | 0 | ge | 64 | FAIL |
| certified_accuracy | pooled | 0.8846153846153846 | ge | 0.5 | PASS |
| certified_flips | pooled | 0 | eq | 0 | PASS |
| bound_violations | pooled | 0 | eq | 0 | PASS |
| accuracy_loss | panel4/0/ | 0.00390625 | le | 0.01 | PASS |
| ce_increase | panel4/0/ | 0.012192030229663864 | le | 0.05 | PASS |
| early_accuracy_loss | panel4/0/ | 0.00390625 | le | 0.01 | PASS |
| early_ce_increase | panel4/0/ | 0.012192030229663864 | le | 0.05 | PASS |
| accuracy_loss | panel4/1/ | -0.00177001953125 | le | 0.01 | PASS |
| ce_increase | panel4/1/ | 0.007758120940560609 | le | 0.05 | PASS |
| early_accuracy_loss | panel4/1/ | -0.00177001953125 | le | 0.01 | PASS |
| early_ce_increase | panel4/1/ | 0.007758120940560609 | le | 0.05 | PASS |
| equal_scans | pooled | 2982 | eq | 2982 | PASS |
| equal_dense_flops | pooled | 16991125504 | eq | 16991125504 | PASS |
| equal_solve_flops | pooled | 849941568 | eq | 849941568 | PASS |
| throughput_ratio | pooled | 1.620365075141671 | ge | 1.1 | PASS |
| reversed_depth_ce | pooled | 4.789997382852405 | le | 4.784641848922795 | FAIL |

### G6 at bytes: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| byte_roundtrip | 5 | 0 | eq | 0 | PASS |
| clean_mse | 5 | 2.4891757775911214e-17 | le | 1e-12 | PASS |
| hidden_mse | 5 | 0.036555014959754724 | le | 0.04000000000000003 | PASS |
| visual_null | 5 | 0.036555014959754724 | le | 0.018082909243334208 | FAIL |
| learned_control | 5 | 0.036555014959754724 | le | 0.033148475492283926 | FAIL |
| flagged | 5 | 0 | eq | 0 | PASS |
| observed_changes | 5 | 0 | eq | 0 | PASS |
| modality_replay | 5 | 1 | eq | 1 | PASS |

### G6 at compute: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| byte_roundtrip | 5 | 0 | eq | 0 | PASS |
| clean_mse | 5 | 2.4891757775911214e-17 | le | 1e-12 | PASS |
| hidden_mse | 5 | 0.03470420100882305 | le | 0.04000000000000003 | PASS |
| visual_null | 5 | 0.03470420100882305 | le | 0.018082909243334208 | FAIL |
| learned_control | 5 | 0.03470420100882305 | le | 0.03164436038286243 | FAIL |
| flagged | 5 | 0 | eq | 0 | PASS |
| observed_changes | 5 | 0 | eq | 0 | PASS |
| modality_replay | 5 | 1 | eq | 1 | PASS |

### G6 at wall: FAIL

| Clause | Panel | Observed | Comparator | Cutoff | Result |
| --- | --- | ---: | --- | ---: | --- |
| byte_roundtrip | 5 | 0 | eq | 0 | PASS |
| clean_mse | 5 | 2.4891757775911214e-17 | le | 1e-12 | PASS |
| hidden_mse | 5 | 0.025580346052519236 | le | 0.04000000000000003 | PASS |
| visual_null | 5 | 0.025580346052519236 | le | 0.018082909243334208 | FAIL |
| learned_control | 5 | 0.025580346052519236 | le | 0.03128073789856441 | PASS |
| flagged | 5 | 0 | eq | 0 | PASS |
| observed_changes | 5 | 0 | eq | 0 | PASS |
| modality_replay | 5 | 1 | eq | 1 | PASS |

## Verification and artifact integrity

| Suite | Passed | Total | Failures |
| --- | --- | --- | --- |
| scalar-check | 57 | 57 | 0 |
| simd-check | 52 | 52 | 0 |
| data-audit | 8 | 8 | 0 |
| replay-check | 38 | 38 | 0 |

| Preflight check | Value | Limit | Pass |
| --- | --- | --- | --- |
| adaptive.certified_flip | 0 | 0 | True |
| adaptive.endpoint_distance | 0.08983141104455118 | 0.14812309148527497 | True |
| all_missing.finite | 1 | 1 | True |
| all_observed.identity | 1 | 1 | True |
| all_observed.loss | 0 | 0 | True |
| ar.arrays | 20 | 20 | True |
| ar.fp64_fd.directions | 1312 | 1 | True |
| ar.fp64_fd.mixed_tolerance_ratio | 0.002620553903894816 | 1 | True |
| ar.fp64_fd.worst_relative | 0.0011102230378987497 | 0.0011102230378987497 | True |
| ar.future_isolation | 1 | 1 | True |
| ar.gradient.4_vs_1 | 1 | 1 | True |
| ar.gradient.4_vs_6 | 1 | 1 | True |
| ar.gradient.4_vs_8 | 1 | 1 | True |
| ar.gradient.max_abs | 0 | 0.0002 | True |
| ar.gradient.max_array_relative_l2 | 0 | 0.0005 | True |
| ar.gradient.relative_l2 | 0 | 0.0005 | True |
| ar.ledger.dense_shape | 266338304 | 266338304 | True |
| ar.ledger.logical_traffic | 429882100 | 0 | True |
| ar.ledger.non_dense_arithmetic | 66771799 | 0 | True |
| ar.ledger.scalar_native_arithmetic | 333110103 | 333110103 | True |
| ar.ledger.scalar_native_special_calls | 772353 | 772353 | True |
| ar.ledger.solve_shape | 0 | 0 | True |
| ar.logits.max_abs | 0 | 0.0002 | True |
| ar.loss.abs | 0 | 0.0002 | True |
| ar.params | 98688 | 98688 | True |
| ar.stride256_replay.max_abs_diff | 0 | 0 | True |
| ar.stride256_replay.optimizer_bits | 1 | 1 | True |
| ar.stride256_replay.stream | 1 | 1 | True |
| ar.stride256_replay.weight_bits | 1 | 1 | True |
| ar.ternary.occupancy | 0.5877278645833334 | 1 | True |
| ar.text_image_text | 1 | 1 | True |
| ar.update.4_vs_1 | 1 | 1 | True |
| ar.update.4_vs_6 | 1 | 1 | True |
| ar.update.4_vs_8 | 1 | 1 | True |
| ar.w4.native_loss_parity | 0 | 2e-07 | True |
| ar.w4.payload | 56832 | 56832 | True |
| ar.w4.scalar_parity | 0 | 0 | True |
| ar.w4.simd_exact | 1 | 1 | True |
| codec.MDS.two_slots_collisions | 0 | 0 | True |
| codec.byte.distance_error | 0 | 1e-15 | True |
| codec.byte.max_inner | 0.25 | 0.25 | True |
| codec.byte.roundtrip_errors | 0 | 0 | True |
| codec.circle.counterexample_error | 0.20050762722761056 | 0.2013579207913308 | True |
| codec.circle.fd | 3.468725306987608e-12 | 2e-07 | True |
| codec.circle.flag | 1 | 1 | True |
| codec.circle.grid_mse | 6.228131660953748e-35 | 1e-12 | True |
| codec.circle.perturb_excess | 0 | 1e-12 | True |
| codec.circle.singular | 0 | 0 | True |
| codec.equal_logits_tiebreak | 0 | 0 | True |
| corpus.window_hashes_verified | 11 | 11 | True |
| four_tape_bytes | 10128640 | 25165824 | True |
| grid.corner_neighbors | 1 | 1 | True |
| host.fp32_fma_gflops | 134.08308122920664 | 0 | True |
| host.fp64_fma_gflops | 63.966481563660636 | 0 | True |
| mdlm.arrays | 20 | 20 | True |
| mdlm.fp64_fd.directions | 1312 | 1 | True |
| mdlm.fp64_fd.mixed_tolerance_ratio | 0.025012741373523308 | 1 | True |
| mdlm.fp64_fd.worst_relative | 0.0005551115122480676 | 0.0005551115122480676 | True |
| mdlm.gradient.4_vs_1 | 1 | 1 | True |
| mdlm.gradient.4_vs_6 | 1 | 1 | True |
| mdlm.gradient.4_vs_8 | 1 | 1 | True |
| mdlm.gradient.max_abs | 0 | 0.0002 | True |
| mdlm.gradient.max_array_relative_l2 | 0 | 0.0005 | True |
| mdlm.gradient.relative_l2 | 0 | 0.0005 | True |
| mdlm.ledger.dense_shape | 259031040 | 259031040 | True |
| mdlm.ledger.logical_traffic | 478504256 | 0 | True |
| mdlm.ledger.non_dense_arithmetic | 77224429 | 0 | True |
| mdlm.ledger.scalar_native_arithmetic | 336255469 | 336255469 | True |
| mdlm.ledger.scalar_native_special_calls | 779506 | 779506 | True |
| mdlm.ledger.solve_shape | 0 | 0 | True |
| mdlm.logits.max_abs | 0 | 0.0002 | True |
| mdlm.loss.abs | 0 | 0.0002 | True |
| mdlm.params | 98688 | 98688 | True |
| mdlm.stride256_replay.max_abs_diff | 0 | 0 | True |
| mdlm.stride256_replay.optimizer_bits | 1 | 1 | True |
| mdlm.stride256_replay.stream | 1 | 1 | True |
| mdlm.stride256_replay.weight_bits | 1 | 1 | True |
| mdlm.terminal_target_isolation | 1 | 1 | True |
| mdlm.ternary.occupancy | 0.5889485677083334 | 1 | True |
| mdlm.text_image_text | 1 | 1 | True |
| mdlm.update.4_vs_1 | 1 | 1 | True |
| mdlm.update.4_vs_6 | 1 | 1 | True |
| mdlm.update.4_vs_8 | 1 | 1 | True |
| mdlm.w4.native_loss_parity | 0 | 2e-07 | True |
| mdlm.w4.payload | 56832 | 56832 | True |
| mdlm.w4.scalar_parity | 0 | 0 | True |
| mdlm.w4.simd_exact | 1 | 1 | True |
| negative.radial_wrong_still | 0 | 0 | True |
| negative.rank_one.PR | 0.9999999999999986 | 8 | True |
| negative.rank_one.correlation | 1.000000000000001 | 0.995 | True |
| negative.rank_one.entropy | 5.467626091731065e-15 | 2.5 | True |
| negative.sign_flip.mu_delta | 0.045657844799557416 | 0 | True |
| negative.sign_flip.pressure_delta | 0 | 0 | True |
| optimizer.zero_gradient | 0 | 1e-07 | True |
| pressure.exact_rational_LDL_FL_Schur_errors | 0 | 0 | True |
| pressure.numeric_pivoted_residual | 8.651232788473439e-16 | 1e-11 | True |
| pressure_mu_w_lambda_fd.directions | 164 | 1 | True |
| pressure_mu_w_lambda_fd.mixed_tolerance_ratio | 0.009289181290902327 | 1 | True |
| pressure_mu_w_lambda_fd.worst_relative | 1.1516455379869478e-06 | 1.1516455379869478e-06 | True |
| schedule.waves | 512 | 512 | True |
| sha256.abc | 1 | 1 | True |
| shared32 | 0 | 0 | True |
| simd.kernel.max_abs | 0 | 0.0002 | True |
| simd.kernel.relative_l2 | 0 | 0.0005 | True |
| stale_tag.rejected | 1 | 1 | True |
| tidepool.arrays | 24 | 24 | True |
| tidepool.fp64_fd.directions | 2368 | 1 | True |
| tidepool.fp64_fd.mixed_tolerance_ratio | 0.0024270457804386352 | 1 | True |
| tidepool.fp64_fd.worst_relative | 1.4032866721742305e-05 | 1.4032866721742305e-05 | True |
| tidepool.gradient.4_vs_1 | 1 | 1 | True |
| tidepool.gradient.4_vs_6 | 1 | 1 | True |
| tidepool.gradient.4_vs_8 | 1 | 1 | True |
| tidepool.gradient.max_abs | 0 | 0.0002 | True |
| tidepool.gradient.max_array_relative_l2 | 0 | 0.0005 | True |
| tidepool.gradient.relative_l2 | 0 | 0.0005 | True |
| tidepool.ledger.dense_shape | 553648128 | 553648128 | True |
| tidepool.ledger.logical_traffic | 727709344 | 0 | True |
| tidepool.ledger.non_dense_arithmetic | 122437741 | 0 | True |
| tidepool.ledger.scalar_native_arithmetic | 676085869 | 676085869 | True |
| tidepool.ledger.scalar_native_special_calls | 177162 | 177162 | True |
| tidepool.ledger.solve_shape | 26264064 | 26264064 | True |
| tidepool.logits.max_abs | 0 | 0.0002 | True |
| tidepool.loss.abs | 0 | 0.0002 | True |
| tidepool.params | 98688 | 98688 | True |
| tidepool.stride256_replay.max_abs_diff | 0 | 0 | True |
| tidepool.stride256_replay.optimizer_bits | 1 | 1 | True |
| tidepool.stride256_replay.stream | 1 | 1 | True |
| tidepool.stride256_replay.weight_bits | 1 | 1 | True |
| tidepool.terminal_target_isolation | 1 | 1 | True |
| tidepool.ternary.occupancy | 0.5890604654947916 | 1 | True |
| tidepool.text_image_text | 1 | 1 | True |
| tidepool.update.4_vs_1 | 1 | 1 | True |
| tidepool.update.4_vs_6 | 1 | 1 | True |
| tidepool.update.4_vs_8 | 1 | 1 | True |
| tidepool.w4.native_loss_parity | 0 | 2e-07 | True |
| tidepool.w4.payload | 56832 | 56832 | True |
| tidepool.w4.scalar_parity | 0 | 0 | True |
| tidepool.w4.simd_exact | 1 | 1 | True |
| train.contributors | 511 | 150 | True |
| train.excluded_shared32 | 8056 | 8056 | True |
| val.contributors | 93 | 20 | True |
| visual.clean_mse | 2.4891757775911214e-17 | 1e-12 | True |
| visual.clean_psnr_db | 166.03944433828374 | 120 | True |
| visual.perturb_excess | 0 | 1e-12 | True |
| w4.extreme_nibble_parity | 1 | 1 | True |
| w4.nonfinite_rejected | 1 | 1 | True |
| w4.zero_group_parity | 1 | 1 | True |

- All receipt-listed artifacts verified: 165/165, mismatches 0. External SHA256SUMS digest `6bd374f66feba2b55e2777926b136d9f0fb8aa8057b2264e390187f5c6f25f26`. Independent manifest digest and binary digest appear above. Receipt-listed input hash mismatches 0 of 13. No weights were written to either source tree if the inventory has no new weight payloads. Existing candidate paths and unrelated activity are retained in the inventory comparison.

| Weight/manifest path relative to external run | Bytes | SHA-256 | Receipt hash |
| --- | ---: | --- | --- |
| 23901/ar/bytes/fp32/manifest.json | 374 | 653fd7e46546244bf620556631b6e1ca9616a02f61720dd0d5decd0818d940cd | 653fd7e46546244bf620556631b6e1ca9616a02f61720dd0d5decd0818d940cd |
| 23901/ar/bytes/fp32/weights.f32 | 394752 | 317f5b08f1eabe0d5a285da9616d89fe9d34458104094ac1878e14f93953bf24 | 317f5b08f1eabe0d5a285da9616d89fe9d34458104094ac1878e14f93953bf24 |
| 23901/ar/bytes/ternary/weights.f32 | 394752 | e66613f644c884136ee3af9e3e89d5a7eb87e882b90e321a650eaf0d4308a1d7 | e66613f644c884136ee3af9e3e89d5a7eb87e882b90e321a650eaf0d4308a1d7 |
| 23901/ar/bytes/w4/weights.w4 | 56832 | 14a8b3d619d9bc8b2088bbf1fa9a76e02b5ef560a5ec2ae1ff35c0e55e69d09b | 14a8b3d619d9bc8b2088bbf1fa9a76e02b5ef560a5ec2ae1ff35c0e55e69d09b |
| 23901/ar/compute/fp32/manifest.json | 374 | 06d39d471c6203d3b3a56122c8f938fadb1ee24bf67c569ce56701ea6c4e6fff | 06d39d471c6203d3b3a56122c8f938fadb1ee24bf67c569ce56701ea6c4e6fff |
| 23901/ar/compute/fp32/weights.f32 | 394752 | c153f8433d77f0b97c296db5af01035715ba4aefe8cc0a199e2abd8d0ece6e0f | c153f8433d77f0b97c296db5af01035715ba4aefe8cc0a199e2abd8d0ece6e0f |
| 23901/ar/compute/ternary/weights.f32 | 394752 | 3b377258f0ffbbdf86e269ba929260404051fce9148c5648fcdb7ee74f33f5a9 | 3b377258f0ffbbdf86e269ba929260404051fce9148c5648fcdb7ee74f33f5a9 |
| 23901/ar/compute/w4/weights.w4 | 56832 | 84ec5024ae352dfded1f28dda77984048f82592171b0d1eb18a0998f3713b823 | 84ec5024ae352dfded1f28dda77984048f82592171b0d1eb18a0998f3713b823 |
| 23901/ar/init/fp32/manifest.json | 342 | 87f8faa9149e4c769a6817ff032b3a75d6e61ad3eb6a2e352733aef424fc321a | 87f8faa9149e4c769a6817ff032b3a75d6e61ad3eb6a2e352733aef424fc321a |
| 23901/ar/init/fp32/weights.f32 | 394752 | 180a60ccb1e87cad67be3edbca0efd665c6ae0d4d4bdd68d0e7fa4b4ad5afea9 | 180a60ccb1e87cad67be3edbca0efd665c6ae0d4d4bdd68d0e7fa4b4ad5afea9 |
| 23901/ar/init/ternary/weights.f32 | 394752 | 9f7ecb006c230aa43b771ec0985f8695d4cfdb6d3d57902ae7091bccb33a308e | 9f7ecb006c230aa43b771ec0985f8695d4cfdb6d3d57902ae7091bccb33a308e |
| 23901/ar/init/w4/weights.w4 | 56832 | c3419703f514fc245800b330688b31b6a955916314d7f8d0fe63ea7527e2ea00 | c3419703f514fc245800b330688b31b6a955916314d7f8d0fe63ea7527e2ea00 |
| 23901/ar/traffic/fp32/manifest.json | 374 | 4a1fe0a8a9c266d0879aeff4ef147166d680a0126bec69ce1cb2b7cb66320b53 | 4a1fe0a8a9c266d0879aeff4ef147166d680a0126bec69ce1cb2b7cb66320b53 |
| 23901/ar/traffic/fp32/weights.f32 | 394752 | 0b4a166cd156af4c7c4c94a90ba53345b6dda50a22033fe8c3617f5fb6f22311 | 0b4a166cd156af4c7c4c94a90ba53345b6dda50a22033fe8c3617f5fb6f22311 |
| 23901/ar/wall/fp32/manifest.json | 374 | 6fb0461f4d4036db6e284c26fe61a5a7f88fd02b2ae794b217145c4e07f5d9b9 | 6fb0461f4d4036db6e284c26fe61a5a7f88fd02b2ae794b217145c4e07f5d9b9 |
| 23901/ar/wall/fp32/weights.f32 | 394752 | 659b4d2b387b246e44136fac6fa459c35600900a42ec14c50ab27b68a5a212d7 | 659b4d2b387b246e44136fac6fa459c35600900a42ec14c50ab27b68a5a212d7 |
| 23901/ar/wall/ternary/weights.f32 | 394752 | d4c1442bf86b6de6649f1d13600c442227fd09b2655d0b2d39864928b92e37bd | d4c1442bf86b6de6649f1d13600c442227fd09b2655d0b2d39864928b92e37bd |
| 23901/ar/wall/w4/weights.w4 | 56832 | ddb9bf39b606898c72accea7c5646752b789e5834fc294e416dabfb98ff6a73f | ddb9bf39b606898c72accea7c5646752b789e5834fc294e416dabfb98ff6a73f |
| 23901/mdlm/bytes/fp32/manifest.json | 376 | 06810e322ef8fad79d5178201ec71e0737476ea7616e9954fb2cb2222134dd68 | 06810e322ef8fad79d5178201ec71e0737476ea7616e9954fb2cb2222134dd68 |
| 23901/mdlm/bytes/fp32/weights.f32 | 394752 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| 23901/mdlm/bytes/ternary/weights.f32 | 394752 | 60698e66dfd9d24aa8ff0ad060f250e5fc57446fb7a94a83cfa36202bd185572 | 60698e66dfd9d24aa8ff0ad060f250e5fc57446fb7a94a83cfa36202bd185572 |
| 23901/mdlm/bytes/w4/weights.w4 | 56832 | e64ac5d1d5b6b0bc04aac6da931a61094420615379e98d2fe6cd35f06cbd2b92 | e64ac5d1d5b6b0bc04aac6da931a61094420615379e98d2fe6cd35f06cbd2b92 |
| 23901/mdlm/compute/fp32/manifest.json | 376 | 06810e322ef8fad79d5178201ec71e0737476ea7616e9954fb2cb2222134dd68 | 06810e322ef8fad79d5178201ec71e0737476ea7616e9954fb2cb2222134dd68 |
| 23901/mdlm/compute/fp32/weights.f32 | 394752 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| 23901/mdlm/compute/ternary/weights.f32 | 394752 | 60698e66dfd9d24aa8ff0ad060f250e5fc57446fb7a94a83cfa36202bd185572 | 60698e66dfd9d24aa8ff0ad060f250e5fc57446fb7a94a83cfa36202bd185572 |
| 23901/mdlm/compute/w4/weights.w4 | 56832 | e64ac5d1d5b6b0bc04aac6da931a61094420615379e98d2fe6cd35f06cbd2b92 | e64ac5d1d5b6b0bc04aac6da931a61094420615379e98d2fe6cd35f06cbd2b92 |
| 23901/mdlm/init/fp32/manifest.json | 344 | cb9d51b8f0b70038f2e3372d322464f898cb3044cced677cb7f7f413f8499dcc | cb9d51b8f0b70038f2e3372d322464f898cb3044cced677cb7f7f413f8499dcc |
| 23901/mdlm/init/fp32/weights.f32 | 394752 | 2924c857295f0d1215d71e7590951749f606a9863d95d53ff61f88fbc068bea7 | 2924c857295f0d1215d71e7590951749f606a9863d95d53ff61f88fbc068bea7 |
| 23901/mdlm/init/ternary/weights.f32 | 394752 | 1e588f7f88e885d0aa5a6ab0e7bf7d3e47e6201b9c7483602ecbf4c491fba198 | 1e588f7f88e885d0aa5a6ab0e7bf7d3e47e6201b9c7483602ecbf4c491fba198 |
| 23901/mdlm/init/w4/weights.w4 | 56832 | 59a53606b911e4574985f8568818ea84e2608bbdb95c16376b2dec25d9be54c2 | 59a53606b911e4574985f8568818ea84e2608bbdb95c16376b2dec25d9be54c2 |
| 23901/mdlm/traffic/fp32/manifest.json | 376 | 06810e322ef8fad79d5178201ec71e0737476ea7616e9954fb2cb2222134dd68 | 06810e322ef8fad79d5178201ec71e0737476ea7616e9954fb2cb2222134dd68 |
| 23901/mdlm/traffic/fp32/weights.f32 | 394752 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| 23901/mdlm/wall/fp32/manifest.json | 376 | 06810e322ef8fad79d5178201ec71e0737476ea7616e9954fb2cb2222134dd68 | 06810e322ef8fad79d5178201ec71e0737476ea7616e9954fb2cb2222134dd68 |
| 23901/mdlm/wall/fp32/weights.f32 | 394752 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 | 2ab4277626f2c95ba12b6c856d8ffe988d2dcd9a05ed9fa64c90220a37cbec75 |
| 23901/mdlm/wall/ternary/weights.f32 | 394752 | 60698e66dfd9d24aa8ff0ad060f250e5fc57446fb7a94a83cfa36202bd185572 | 60698e66dfd9d24aa8ff0ad060f250e5fc57446fb7a94a83cfa36202bd185572 |
| 23901/mdlm/wall/w4/weights.w4 | 56832 | e64ac5d1d5b6b0bc04aac6da931a61094420615379e98d2fe6cd35f06cbd2b92 | e64ac5d1d5b6b0bc04aac6da931a61094420615379e98d2fe6cd35f06cbd2b92 |
| 23901/tidepool/bytes/fp32/manifest.json | 379 | 70f776b4cc24cdad4f987d7971d97ddc7d0764bfdf89db7f4dad67fa96a2ef72 | 70f776b4cc24cdad4f987d7971d97ddc7d0764bfdf89db7f4dad67fa96a2ef72 |
| 23901/tidepool/bytes/fp32/mean.f32 | 394752 | 3b2f898e90c9a5d4c2f7314a6536fd1063e785e571a0eb81ed3fec8a42600012 | 3b2f898e90c9a5d4c2f7314a6536fd1063e785e571a0eb81ed3fec8a42600012 |
| 23901/tidepool/bytes/fp32/shell.f32 | 394752 | d53afc129a77432e94e45ba2e4010f28c1d77d5d480248d4e58bb9877b4e2bfb | d53afc129a77432e94e45ba2e4010f28c1d77d5d480248d4e58bb9877b4e2bfb |
| 23901/tidepool/bytes/fp32/weights.f32 | 394752 | 618b3553acddb88bbb656b33b650a48f003d870ffcf7bb30f9e2e1c14f90bfa1 | 618b3553acddb88bbb656b33b650a48f003d870ffcf7bb30f9e2e1c14f90bfa1 |
| 23901/tidepool/bytes/ternary/weights.f32 | 394752 | e97b7bf3c76f436585a068d8917f3801d6c035bb0648454acb14395f6c6b97c3 | e97b7bf3c76f436585a068d8917f3801d6c035bb0648454acb14395f6c6b97c3 |
| 23901/tidepool/bytes/w4/weights.w4 | 56832 | 75e982f644e6bfcb291d83f8ebe2aab8e73e4d876341763c1b0caaeec4f5bd35 | 75e982f644e6bfcb291d83f8ebe2aab8e73e4d876341763c1b0caaeec4f5bd35 |
| 23901/tidepool/compute/fp32/manifest.json | 379 | d958c308e120a9bc816f2cf4c510135dfb899b9358f9c93dbf6296bde04e0d4a | d958c308e120a9bc816f2cf4c510135dfb899b9358f9c93dbf6296bde04e0d4a |
| 23901/tidepool/compute/fp32/mean.f32 | 394752 | 4235db3edff550bc6cfb7eff87ec9a063b1bc2d9e3ae55639c33e2884af6a6fd | 4235db3edff550bc6cfb7eff87ec9a063b1bc2d9e3ae55639c33e2884af6a6fd |
| 23901/tidepool/compute/fp32/shell.f32 | 394752 | 0f4376e01c7c8f35b990f586ab76b3800a45bf02a378b6e476761df306947b57 | 0f4376e01c7c8f35b990f586ab76b3800a45bf02a378b6e476761df306947b57 |
| 23901/tidepool/compute/fp32/weights.f32 | 394752 | 0e76815b73c7aa8d87292c45bc677077dc3a26f63469ec85479399c3d289923e | 0e76815b73c7aa8d87292c45bc677077dc3a26f63469ec85479399c3d289923e |
| 23901/tidepool/compute/ternary/weights.f32 | 394752 | 16548ad51cdc356f433f4bdab45b5edf611c93d18b85ce407ffa64425246e6f3 | 16548ad51cdc356f433f4bdab45b5edf611c93d18b85ce407ffa64425246e6f3 |
| 23901/tidepool/compute/w4/weights.w4 | 56832 | 89dd318829cf9b797b4cfb83383c4255d6e9ad338daba57d632b6965db75b718 | 89dd318829cf9b797b4cfb83383c4255d6e9ad338daba57d632b6965db75b718 |
| 23901/tidepool/init/fp32/manifest.json | 348 | fb0280127c96ed6fe94966686606a0d4972b1c119f206d3fed9da2e8dec58e81 | fb0280127c96ed6fe94966686606a0d4972b1c119f206d3fed9da2e8dec58e81 |
| 23901/tidepool/init/fp32/weights.f32 | 394752 | 3c4fd385c0c6ce8ab831ffcc2a79a0068a412ddf59e1327ff87e1cb012b877a9 | 3c4fd385c0c6ce8ab831ffcc2a79a0068a412ddf59e1327ff87e1cb012b877a9 |
| 23901/tidepool/init/ternary/weights.f32 | 394752 | a8b40652d311eea92ae59ecb7d8af22bec96c240f948f2d8b9a3d27eb68a9395 | a8b40652d311eea92ae59ecb7d8af22bec96c240f948f2d8b9a3d27eb68a9395 |
| 23901/tidepool/init/w4/weights.w4 | 56832 | c4bf29743652f5b99bbcf62d771a39df462589dc9df3eec88ce96d859dd7bdfd | c4bf29743652f5b99bbcf62d771a39df462589dc9df3eec88ce96d859dd7bdfd |
| 23901/tidepool/traffic/fp32/manifest.json | 379 | 0685de01cf0b184833917fabc532fe65491c99d1932b0e4b936fe973ce9cb8f9 | 0685de01cf0b184833917fabc532fe65491c99d1932b0e4b936fe973ce9cb8f9 |
| 23901/tidepool/traffic/fp32/mean.f32 | 394752 | ba87e5bb11583ae7483f7a99dee41c6435a421e9cdaf09f51caa19ec7b47aa41 | ba87e5bb11583ae7483f7a99dee41c6435a421e9cdaf09f51caa19ec7b47aa41 |
| 23901/tidepool/traffic/fp32/shell.f32 | 394752 | e39b9c913248b932ab0eb2be776541914921b31470e76ae2311e4194ae6968ae | e39b9c913248b932ab0eb2be776541914921b31470e76ae2311e4194ae6968ae |
| 23901/tidepool/traffic/fp32/weights.f32 | 394752 | e39148ec4ebe5f436afae66fad48c25f1fb7292eedc7f3f65832403c694eee21 | e39148ec4ebe5f436afae66fad48c25f1fb7292eedc7f3f65832403c694eee21 |
| 23901/tidepool/wall/fp32/manifest.json | 383 | e1959e29e4a4534daef347243bd9aef5c0df0914920a8eb84394ea18ba96da35 | e1959e29e4a4534daef347243bd9aef5c0df0914920a8eb84394ea18ba96da35 |
| 23901/tidepool/wall/fp32/mean.f32 | 394752 | 90a6686890ab725c482fbaec0899fc3fd86f367b4ff205f050de0e3e0c9eb824 | 90a6686890ab725c482fbaec0899fc3fd86f367b4ff205f050de0e3e0c9eb824 |
| 23901/tidepool/wall/fp32/shell.f32 | 394752 | 8fd7b3963749954619c73d4a158cd9aec3c3ba04bf5f54785782a52c6a0064de | 8fd7b3963749954619c73d4a158cd9aec3c3ba04bf5f54785782a52c6a0064de |
| 23901/tidepool/wall/fp32/weights.f32 | 394752 | d505345113c69da3761c7df69cc952ddcaa0e22111b9200731d6e11c5649acd2 | d505345113c69da3761c7df69cc952ddcaa0e22111b9200731d6e11c5649acd2 |
| 23901/tidepool/wall/ternary/weights.f32 | 394752 | 722d5acd973510d1bcb332d592384b8a9e23bd79cb7ae5b11bb99bdade565620 | 722d5acd973510d1bcb332d592384b8a9e23bd79cb7ae5b11bb99bdade565620 |
| 23901/tidepool/wall/w4/weights.w4 | 56832 | 76307d51d7deb91d5c9d0f2a46e477156c88d2401a9ac0b3bcf5bc22016ed1fc | 76307d51d7deb91d5c9d0f2a46e477156c88d2401a9ac0b3bcf5bc22016ed1fc |

### Other receipt-listed artifacts

| Path relative to external run | Bytes | SHA-256 | Verified |
| --- | ---: | --- | --- |
| 23901/ar/updates.csv | 713414 | b64a71b9cf5a29a4db1ba1e42051415bfb3c8dbad3dd7b58c669cf20ebd52f06 | True |
| 23901/bootstrap/bytes/ablation/complementary_pressure/accuracy.csv | 394012 | 7bd473ca9f06bf52a5a5d599f34fc5c00dda6cdbefa68e24e7ad0f0568093815 | True |
| 23901/bootstrap/bytes/ablation/complementary_pressure/ce.csv | 407807 | 20ee78de51a47bbacfcb25f3473c50a46a5e9a511a6a61d489bc3103dc2a43c8 | True |
| 23901/bootstrap/bytes/ablation/ell_identity/accuracy.csv | 392028 | 05e942502a887876a024dcca1ffd276151647ff9b0fc5b219fd435fd668a9fb2 | True |
| 23901/bootstrap/bytes/ablation/ell_identity/ce.csv | 411648 | c67332db49550f40c35959b4d7c672c933b2add83083ffebce19db48b9830b78 | True |
| 23901/bootstrap/bytes/ablation/identity_rope/accuracy.csv | 392649 | 17b4dc412c5e1b1d138b3e4468fbb8b106c0cd55b0beb7dd0ec977c19f04ce22 | True |
| 23901/bootstrap/bytes/ablation/identity_rope/ce.csv | 409658 | 839cb5a3026a6002b3520d86cd0610f11a7c25783a23d54a477cf92270006ad0 | True |
| 23901/bootstrap/bytes/ablation/lambda0/accuracy.csv | 2248932 | f3e3403617037d87678ec296511d34933b8567c9012e87ff0a30f2f622c3de71 | True |
| 23901/bootstrap/bytes/ablation/lambda0/ce.csv | 2252549 | 2bdc5c2f5598b95228c9dc8f3eb883f036d4219524cd2db40667fa8e8ebed74a | True |
| 23901/bootstrap/bytes/ablation/mu0/accuracy.csv | 2247464 | 4cdf3700f308e2e153870435c5e842e021a33044199a9bc796d4cbc41bd4f2b2 | True |
| 23901/bootstrap/bytes/ablation/mu0/ce.csv | 2256586 | b2d455ca7fd87e6f45f0ad884c0348d0ecce3cde4d910c87f44867659f2a63c7 | True |
| 23901/bootstrap/bytes/ar/panel1/bpb.csv | 712833 | a91c389a3015cd0474de05623d5e6e32c611c8899c4bbe1da848e1b2a1fe4e5a | True |
| 23901/bootstrap/bytes/ar/panel2/16/accuracy.csv | 2247191 | 174f8691baa16840c74c40524a3a7a0dc5b76c424c93e4d2ab149617123538b9 | True |
| 23901/bootstrap/bytes/ar/panel2/16/ce.csv | 2248586 | 88001863c6e1cc3dcc3d232bdffaf2580b8371b8a6c4716559901b2f1fa74f6d | True |
| 23901/bootstrap/bytes/ar/panel2/32/accuracy.csv | 2248436 | d5fb75fdd37881066e17c5ff93cb68c8e5da322d3effaf5d6c23f09625f4462f | True |
| 23901/bootstrap/bytes/ar/panel2/32/ce.csv | 2250589 | 7ea6f410d573f6e433db40e16963a8a274d3c80dbb3ca45ed37b5ca27e53aab5 | True |
| 23901/bootstrap/bytes/ar/panel3/accuracy.csv | 708760 | b05106565f33122b9af93c84cddbfb5525df76a382398a694ba3319b57fc1be9 | True |
| 23901/bootstrap/bytes/ar/panel3/distinct2.csv | 716841 | 6729da508740467fe54a7915a547b7bdcb61c5af52280c9faab6a51f58cb8edf | True |
| 23901/bootstrap/bytes/ema/mean/bpb.csv | 716828 | 51464d6b8886f1c734698166a491b70f4ca4c207b310aac5a59c6925bc18e9d8 | True |
| 23901/bootstrap/bytes/ema/shell/bpb.csv | 716829 | 4d7741c69bd4afb7c8006ed6732eb14648494861ec60f37c9d222174a88533af | True |
| 23901/bootstrap/bytes/mdlm/panel1/bpb.csv | 718210 | c140154e2af6a2019e974a49d34410242c8b978f275d42c710df053d40f994cf | True |
| 23901/bootstrap/bytes/mdlm/panel2/16/accuracy.csv | 2246248 | e7f319047943f6cf53ddcad5bbc347acd89f79e3c35f7c2ac82b03f72aea1b9e | True |
| 23901/bootstrap/bytes/mdlm/panel2/16/ce.csv | 2252597 | e308b2ec4634b9a06c1723d3c8cde78275174724e64695e6702fb7421decbb54 | True |
| 23901/bootstrap/bytes/mdlm/panel2/32/accuracy.csv | 2247362 | 70f994facc980bba455a013d1a22ef87986bbcc5a595c88c9af9819b721e3015 | True |
| 23901/bootstrap/bytes/mdlm/panel2/32/ce.csv | 2250564 | a387147b060758444c69330b3cb47cf88dcec3744c9ba310a81e932b0bf47f81 | True |
| 23901/bootstrap/bytes/mdlm/panel3/accuracy.csv | 709142 | 0fd809746d507ff8d6686fd67be92fb856ccdfd5a01db1d6bb798899b3ee8207 | True |
| 23901/bootstrap/bytes/mdlm/panel3/distinct2.csv | 717021 | 25c81eff7e0032708fc71fc2d996eb469afed099b548a87bbcf0b819a57bcc2f | True |
| 23901/bootstrap/bytes/observations.csv | 1407779 | afb088c5eca021d527be3dd46087bfd0bf9a69e8a079f393e36de6a0c3965896 | True |
| 23901/bootstrap/compute/ablation/complementary_pressure/accuracy.csv | 393922 | 751dc432d3098262cfeee680c2e6d66e4aebfc97299af0cd8e7cd36dc505a645 | True |
| 23901/bootstrap/compute/ablation/complementary_pressure/ce.csv | 407680 | f9f64b3e3a937f65e1c5d9ad23e66856b8f1d1cd4cc2c2aeda96a0cb3769fb61 | True |
| 23901/bootstrap/compute/ablation/ell_identity/accuracy.csv | 391926 | a6b382505c8fd6ca78d1da6961dbe0142f2964985c62cf8dc5c61750d2ddc749 | True |
| 23901/bootstrap/compute/ablation/ell_identity/ce.csv | 412022 | 6a20f8d7cea2f708a0d555d3756994bda40d99fad246eb9a1e0321c8f99cb980 | True |
| 23901/bootstrap/compute/ablation/identity_rope/accuracy.csv | 391715 | ed9473230b9d81a4b9887cab17c1165960f532ba1bf7ee21f0ce7397cddf4262 | True |
| 23901/bootstrap/compute/ablation/identity_rope/ce.csv | 413089 | 3a647f43465506f96e33e15510a26096abd27d83d230972c29287787c25cdbb5 | True |
| 23901/bootstrap/compute/ablation/lambda0/accuracy.csv | 2248267 | 7eddbdc580b3dd3a2ede7e4bfdd3193219d689f1dc169dce634b745df375de36 | True |
| 23901/bootstrap/compute/ablation/lambda0/ce.csv | 2252576 | e235954cfd18645abd581fc28dc402427d3221100b28c0843df9de68520893c3 | True |
| 23901/bootstrap/compute/ablation/mu0/accuracy.csv | 2248459 | 3c3fedb6bafacca86c17a269d74a476aa37ea30dc8c78939e67e7c3b80e6126d | True |
| 23901/bootstrap/compute/ablation/mu0/ce.csv | 2257375 | 413e07107da0d46d09264d94a6a2f7dce0b2105dab1c788210d25ce26ccd9cd0 | True |
| 23901/bootstrap/compute/ar/panel1/bpb.csv | 712851 | 74e3e1c8c876de8fc454a68e399a921a041594cad2ce5f68148f667e5d249895 | True |
| 23901/bootstrap/compute/ar/panel2/16/accuracy.csv | 2247197 | 18e55cda0ef00cfb33d534fa2472e204118ffaf06569ec0c2f074c32f932bd5a | True |
| 23901/bootstrap/compute/ar/panel2/16/ce.csv | 2248610 | 26f99bc064771b04637eeb1ea2fed3231360743f53464bf6eb4dba026ad8fd3a | True |
| 23901/bootstrap/compute/ar/panel2/32/accuracy.csv | 2248410 | 1ef3cb8e706231be1fca1859bd839af385ad8c42af689ca3b064f79e72f84788 | True |
| 23901/bootstrap/compute/ar/panel2/32/ce.csv | 2250570 | 3e10b5ab46fefafa4699e00e4f435a9375ba5f575f50e20b0eb1b98aa1d10ac2 | True |
| 23901/bootstrap/compute/ar/panel3/accuracy.csv | 709027 | 670f8c2f46a865224fd58c332223809c9221bd6e84b060eebaa3ca14e0d59f19 | True |
| 23901/bootstrap/compute/ar/panel3/distinct2.csv | 716794 | 09cd002f10b89721beec39e3b5c0e24114ed651b08f8f141a1e0c8cdd38e3cf3 | True |
| 23901/bootstrap/compute/ema/mean/bpb.csv | 716818 | bf5cb475c8f40394c5bd1eae145a07051373484f441297ddaf3caebbe7bdcfe1 | True |
| 23901/bootstrap/compute/ema/shell/bpb.csv | 716848 | 225928850096200fd1818b7240081c4295352c8cb5d1db5f3af68a9e6922eff9 | True |
| 23901/bootstrap/compute/mdlm/panel1/bpb.csv | 714820 | 1baed34e98fc38b07c49156c643d782e08e6552f31385ff63ea16a34f005f68e | True |
| 23901/bootstrap/compute/mdlm/panel2/16/accuracy.csv | 2246228 | dedf0e83c3611c2305ec17e414b11ab780482e74d7f2063843511f6c2d4a8d53 | True |
| 23901/bootstrap/compute/mdlm/panel2/16/ce.csv | 2253972 | feec5caee5c7425bc106be302785e975cde0a05254813ce6967cf192e9588d30 | True |
| 23901/bootstrap/compute/mdlm/panel2/32/accuracy.csv | 2247478 | 4a1c65b294d0c75d0e621cfaf3e3b4221f0874b553310c43b10d856c467f6031 | True |
| 23901/bootstrap/compute/mdlm/panel2/32/ce.csv | 2250589 | 4b525d4a246ef0bc069f0de8bc93019eda3bd444f5310b8247b180e4e9b154f6 | True |
| 23901/bootstrap/compute/mdlm/panel3/accuracy.csv | 710465 | 0c52066671ccab879e3d2727537ff83527684ab598849256cd0b8c9a6976b3b9 | True |
| 23901/bootstrap/compute/mdlm/panel3/distinct2.csv | 716855 | 5875aae0310a46603d037e16e7d045430cff49b263bde5334e9523292022433c | True |
| 23901/bootstrap/compute/observations.csv | 1407511 | 88b3fb2d8cb3cf2598f939ca2468677fbc771695b297b0bdf5b0b2eb14d3fce5 | True |
| 23901/bootstrap/init/ar/panel1/bpb.csv | 712831 | 2b4225960cf5ab001b2e6d7ec02fd1850a9a1e526ed03d1c68b5e5b1a648183b | True |
| 23901/bootstrap/init/ar/panel2/16/accuracy.csv | 2249304 | a7e606e69e2adce0a20073b7519130b65208538bfbec14960eb45b7e8527f9f9 | True |
| 23901/bootstrap/init/ar/panel2/16/ce.csv | 2248592 | 79c11e679f5e9dd5ef9e76cd9a36f2b2f74962335543ad1e65b26afa15934083 | True |
| 23901/bootstrap/init/ar/panel2/32/accuracy.csv | 2250271 | 0dc2a0a4d9ec1d45bfd37fea4af178072112e3248feeb941aa7e6bd1aaccd6ed | True |
| 23901/bootstrap/init/ar/panel2/32/ce.csv | 2248571 | 246c713f015e15a23a74d657ce4daf1298ce1f50abb78149db9bc5ffc07245a2 | True |
| 23901/bootstrap/init/ar/panel3/accuracy.csv | 706560 | 968fd2e9685b4cde47ec2b4bb93b751e62d1e3a3f63cc0f652d9f34845147074 | True |
| 23901/bootstrap/init/ar/panel3/distinct2.csv | 720760 | 341d44bb3e42be708581b3702e91d0dc98e83b52f8511f9d8595969d085738d3 | True |
| 23901/bootstrap/init/mdlm/panel1/bpb.csv | 712816 | 661e5e305700eb2cf95b1e2a501d7c3d64ab05ff14fe2487830ebe62e44ba430 | True |
| 23901/bootstrap/init/mdlm/panel2/16/accuracy.csv | 2246949 | 7da3513b9f2b1e2aabd2704b0307d77a2194b56a1b5f6f8831652e51e31d927d | True |
| 23901/bootstrap/init/mdlm/panel2/16/ce.csv | 2248610 | 926738a0d8bbc6fda198a3cd52cda18e44b6d8928ee8ec4fd89b0c25800fad29 | True |
| 23901/bootstrap/init/mdlm/panel2/32/accuracy.csv | 2248328 | 26975b03699342426508b11eed67fd305e345e4d3449998c5bb08ef1d3d6e013 | True |
| 23901/bootstrap/init/mdlm/panel2/32/ce.csv | 2248586 | b612f76d03c106730776c4955b7332a5d5022fe832128da3c86b9af7937eb15f | True |
| 23901/bootstrap/init/mdlm/panel3/accuracy.csv | 708630 | 3576ed35e9dfad2f1c2b7174ab1bb0af8d5f417263b6443244ffb307a3a23017 | True |
| 23901/bootstrap/init/mdlm/panel3/distinct2.csv | 720760 | 341d44bb3e42be708581b3702e91d0dc98e83b52f8511f9d8595969d085738d3 | True |
| 23901/bootstrap/init/observations.csv | 1392890 | 404d502c6d553acc4eca1ba1a8834b1bf0cb581c82fe382e9220ef2952d030ba | True |
| 23901/bootstrap/wall/ablation/complementary_pressure/accuracy.csv | 393965 | 62dd7f201d14d1c84e6b109ba0e5911075dfb53f78c9b99f7b71304f4953ace5 | True |
| 23901/bootstrap/wall/ablation/complementary_pressure/ce.csv | 408235 | 7f59fcf82727a8692ed648042e0d5e16796e24d982f305e4af0c66cf00eebdd8 | True |
| 23901/bootstrap/wall/ablation/ell_identity/accuracy.csv | 392298 | 8028c8a33aa155024990f27b9cc7c22591233d7d0bc93a656774aa6904e4c7c4 | True |
| 23901/bootstrap/wall/ablation/ell_identity/ce.csv | 411902 | 69f82dc790eaa59ac45f03f74dc80b37540602f2e4a4d00a8011f205d4259dec | True |
| 23901/bootstrap/wall/ablation/identity_rope/accuracy.csv | 392482 | 33d3f6c8190439a5bb1399cfed31f04e47ad4028a2bebb776dc5fc21b5f12509 | True |
| 23901/bootstrap/wall/ablation/identity_rope/ce.csv | 411755 | bcfca0c8b24b26e290bd4ff9bc8f5555e902f25bae46f508e059eeeb4c75a3ad | True |
| 23901/bootstrap/wall/ablation/lambda0/accuracy.csv | 2248209 | 192dd339a3195d2d092dffae4a8f474e6d2dc4f714974b85ca56723ab4c638cb | True |
| 23901/bootstrap/wall/ablation/lambda0/ce.csv | 2252590 | 76e042069b7611cad2f618f14cea200ed6d5a40b8f667d185cf2d8b734d9f703 | True |
| 23901/bootstrap/wall/ablation/mu0/accuracy.csv | 2247685 | 479dbedbef2fbb598bf4bfdcb9dd5e8c6e04f53ddf5e7ba240bbe7ef35a2f0b2 | True |
| 23901/bootstrap/wall/ablation/mu0/ce.csv | 2254723 | 9db081164356c8c26119846f701097e20eea1015e1827556a1d2205cf6ada510 | True |
| 23901/bootstrap/wall/ar/panel1/bpb.csv | 712799 | ca098a35cf6f5ee51cdd5738568a92a2b2acc05982c676bd48dd4766cff75616 | True |
| 23901/bootstrap/wall/ar/panel2/16/accuracy.csv | 2247210 | 89e3d421da1508559a31486c4b05297a78512b393b7d05edc7631d8b16c16eb5 | True |
| 23901/bootstrap/wall/ar/panel2/16/ce.csv | 2248575 | 35bd2a62c61eecfe6cdf9cb91b53a13ec2a963d836e47164618a42397917013c | True |
| 23901/bootstrap/wall/ar/panel2/32/accuracy.csv | 2248306 | ab6589b840bb01b68c5e6b3678d5d3b37aadaef805cfb11b3b63948833bbf09b | True |
| 23901/bootstrap/wall/ar/panel2/32/ce.csv | 2251335 | 748ba5dc6432f48f2ce974aff96704f3029dd019acd88b2fce82eb8a65632813 | True |
| 23901/bootstrap/wall/ar/panel3/accuracy.csv | 709067 | bdc681783282f4b696a473758f2233201518cfe62e9682d9ce0fdf8461ff8b26 | True |
| 23901/bootstrap/wall/ar/panel3/distinct2.csv | 716823 | 04ba993288f9311ddc2d3ea5c4a6c08149ac2e0ac62066246dbe490fb8f73d85 | True |
| 23901/bootstrap/wall/ema/mean/bpb.csv | 718529 | 435fd3e437103168e938932c5008f4bba9e51788ee1234e94993e756cdb4cf48 | True |
| 23901/bootstrap/wall/ema/shell/bpb.csv | 718752 | 8a728322d5003ffd25544ccf74af70164e11d579836dbb8835c995bdd506ffe1 | True |
| 23901/bootstrap/wall/mdlm/panel1/bpb.csv | 717156 | 78cf259683fe111b42568fda702745710f14a73f5321dc5adbfe39977d0f5128 | True |
| 23901/bootstrap/wall/mdlm/panel2/16/accuracy.csv | 2245229 | 53f1d2d823e43ae3e9667d72e179a22a69fd472bc005a337521e2ef3d4d8a4db | True |
| 23901/bootstrap/wall/mdlm/panel2/16/ce.csv | 2252594 | 4d9c106b88356b9371f6ce59e448d693560e35a94ebe3b31169d8bc6e869d707 | True |
| 23901/bootstrap/wall/mdlm/panel2/32/accuracy.csv | 2247453 | 569ec33b8676adadcb2702a2018dd9653f6cb7512564deaf3b023eacc6870ae3 | True |
| 23901/bootstrap/wall/mdlm/panel2/32/ce.csv | 2254530 | d1e1737a3b731bcaaada7a0bd5562adbd633d149f9680894e0df9828d4af47c5 | True |
| 23901/bootstrap/wall/mdlm/panel3/accuracy.csv | 709008 | 0989d9ae33cb5d6e2edca3a8ebf79ba6a33a7ef7d0382171d0684a6ebd4689c6 | True |
| 23901/bootstrap/wall/mdlm/panel3/distinct2.csv | 716954 | a51037b51d1df801938c39a53c3c0add53b88f90dcaa5501086a29263a9bfbfa | True |
| 23901/bootstrap/wall/observations.csv | 1407698 | 57a1dc606700b8c198c672974873a8ab47fff32a78ffe6330a736d15575fd9f3 | True |
| 23901/mdlm/updates.csv | 516044 | eaaeeff78fd06a304fb0e7d3f9f6a941b6391f21fabcd30cce230e4ccc11366a | True |
| 23901/pilot.json | 1936 | aa00df721c54240494e24483d1e04f7c73e3476e4e51c077735232e5a4845902 | True |
| 23901/tidepool/bytes/fp32/replay.jsonl | 1215280 | 280e25cadccc5fb27a6755562a1a25b7f63603f1ea64ce5693b44eb13ff8654b | True |
| 23901/tidepool/compute/fp32/replay.jsonl | 1213902 | 13177170e77dfe131c74a132fd88128cd621c1109255fef4d7f37ddfaaee1673 | True |
| 23901/tidepool/updates.csv | 1300026 | 69a88aa28d63d851240b44997fbf9840bec30e27d15a4675a380cb54a0565447 | True |
| 23901/tidepool/wall/fp32/replay.jsonl | 1217889 | eb6d49d8d21aafd6c4a1950dc5d1ddc164ab8c715adbd8acc03c40f06c192396 | True |

### Workspace weight inventory

- 0 added, 0 changed, 0 removed among 19930 candidate paths.

## Host measurements

- Initial and final sampled frequency/throttling counters are in `/tmp/lpi239_v11_work/host-at-start.json` and `/tmp/lpi239_v11_work/host-at-finish.json`. Per-arm process RSS, solve time, and cache probe data are above. unavailable hardware counters have no inferred values.
- Binary and receipt verification evidence and guard stdout/stderr are preserved in `/tmp/lpi239_v11_work`. Source checksum and final binary hash are included in the run evidence.


| Physical CPU | Start kHz | End kHz | Core throttle count start | Core throttle count end | Package throttle count start | Package throttle count end |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 3800000 | 800764 | 62279 | 63752 | 23315832 | 23356536 |
| 1 | 3799961 | 800000 | 2211466 | 2242560 | 23315871 | 23356575 |
| 2 | 3799961 | 4662728 | 861312 | 861866 | 23315882 | 23356586 |
| 3 | 3800038 | 800000 | 5612535 | 5620552 | 23315911 | 23356615 |
| 4 | 3800000 | 4662865 | 3470720 | 3471145 | 23315954 | 23356657 |
| 5 | 1005166 | 2879619 | 11643725 | 11644478 | 23315874 | 23356577 |
| 6 | 800000 | 799086 | 70055 | 70055 | 23315895 | 23356598 |
| 7 | 800000 | 4428472 | 2016526 | 2016666 | 23315844 | 23356548 |

- Tidepool solve interval union / forward-backward interval = 0.72688106553790244. This exceeds the locked 15% solve-share diagnostic flag. FP64 was retained.
- The guarded process completed all requested phases. All 17 emitted gate records, including the byte diagnostics and initialization G3 record, are included. The receipt had no runtime errors.
- The sum of the three peak resident replay-anchor accounting values is 135606336 B.
