# Astra M6 · Wave 3F · Joint gauge alignment · Dec 11
Local `[REDACTED_SECRET:unix_home_path]/Projects/astra-m6-gauge-merge` at `e9956979ee67`. See RESULTS.md and THEORY.md. CPU, 40 trained MHA + ReLU models, 10 disjoint pairs/task, 11 α values, 5,500 test-grid rows.
Let t=α, Δ=B−A, bars denote chords, h=ReLU(ax), g_t=h̄_t−ReLU(ā_t x), s>0 the incoming scale of a copy. Each head uses QᵀK and VᵀO in stored coordinates.
> ReLU gives e(t)=-t(1-t)Δw Δh-w_t g_t and e(1/2)=(s+1/s-2)w h/4 after correct permutation.
> For M=LᵀR, M_t-M̄_t=-t(1-t)ΔLᵀΔR and M₁/₂-M̄₁/₂=-ΔLᵀΔR/4.
$$F_t-\bar F_t=S_t(Z_t-\bar Z_t)+(S_t-\bar S_t)\bar Z_t-t(1-t)\Delta S\,\Delta Z.$$
$$b(1/2)=\log\frac{Z_*(z_{1/2})}{\sqrt{Z_*(z_A)Z_*(z_B)}}-(z_{1/2}-\bar z_{1/2})_y.$$
Here F=SZ uses softmax S and projected values Z. Z_* is the logit partition sum. Balancing d*=√(‖w‖/‖a‖), Hungarian matching and two stacked orthogonal fits per head give T(B)=A on orbit for every t.
Cells give mean midpoint CE barrier (nats) / accuracy drop (pp) / positive trapezoid area / mean per-pair peak, six decimals. Perm uses Git Re-Basin-style weights, Path adds balancing, Joint adds O(2), Act uses train probes.

| Same orbit | Raw | Perm | Path | Joint | Act |
| --- | ---: | ---: | ---: | ---: | ---: |
| Geometry PDO.5 | 0.640491/22.539062/0.336045/0.643172 | 0.292751/10.507812/0.152196/0.292751 | 0.275176/10.458984/0.144645/0.275176 | 0/0/0/0 | 0/0/0/0 |
| Geometry PDO2 | 25.060790/43.593750/15.753668/25.060790 | 7.689089/26.171875/4.689090/7.689089 | 0.275176/10.458984/0.144645/0.275176 | 0/0/0/0 | 0/0/0/0 |
| Lookup PDO.5 | 0.915652/29.687500/0.424890/0.915873 | 1.531977/32.363281/0.642624/1.533259 | 1.451594/32.226562/0.612801/1.452791 | 0/0/0/0 | 0/0/0/0 |
| Lookup PDO2 | 5.475907/40.849609/2.908844/5.475907 | 8.216790/33.320312/3.489535/8.216790 | 1.451594/32.226562/0.612801/1.452791 | 0/0/0/0 | 0/0/0/0 |

| Independent seeds | Raw | Perm | Path | Joint | Act |
| --- | ---: | ---: | ---: | ---: | ---: |
| Geometry clean | 0.573839/24.213867/0.304522/0.573839 | 0.475980/15.571289/0.250495/0.475980 | 0.476776/15.678711/0.251032/0.476776 | 0.074652/4.223633/0.039083/0.074652 | 0.039447/2.436523/0.021210/0.039613 |
| Geometry PDO.5 | 0.799654/27.329102/0.422451/0.805999 | 0.269035/10.219727/0.141158/0.269035 | 0.243692/9.780273/0.128539/0.243692 | 0.074652/4.223633/0.039083/0.074652 | 0.039447/2.436523/0.021210/0.039613 |
| Geometry PDO2 | 24.096195/48.110352/15.087961/24.096195 | 7.961542/27.641602/4.806634/7.967156 | 0.243692/9.780273/0.128539/0.243692 | 0.074652/4.223633/0.039083/0.074652 | 0.039447/2.436523/0.021210/0.039613 |
| Lookup clean | 0.698188/35.517578/0.294195/0.703867 | 0.866154/31.279297/0.364156/0.913821 | 0.956563/29.882812/0.399782/1.006693 | 0.338517/11.123047/0.128296/0.345213 | 0.375984/13.603516/0.138875/0.376565 |
| Lookup PDO.5 | 0.668829/30.361328/0.308691/0.707818 | 0.653386/22.216797/0.290899/0.719331 | 0.664822/21.162109/0.300033/0.747451 | 0.338517/11.123047/0.128296/0.345213 | 0.375984/13.603516/0.138875/0.376565 |
| Lookup PDO2 | 5.483138/46.884766/3.351693/6.619230 | 4.260286/33.691406/2.585728/5.714390 | 0.664822/21.162109/0.300033/0.747451 | 0.338517/11.123047/0.128296/0.345213 | 0.375984/13.603516/0.138875/0.376565 |

Law 4. Same-orbit Joint and Act are exactly zero algebraically. Max measured |CE deviation| was 2.776e−17. Scaling can make CE diverge. Rotations at fixed weights are bounded. Full-rank GL product paths stay exact iff (D−I)²=0 for the relative map.
Clean Joint beat Perm by 0.401328 nats on geometry (10/10) and 0.527638 on lookup (9/10). Lookup 6108/6109 worsened 0.540998→0.559109. Path alone worsened both means. Act lost to Joint on lookup in the mean.
PDO.5/2 reuse pairs with derangements, log-scale SD 0.5/2 and large rotations. Lookup training covers all 64 unordered symbolic cases. These are small synthetic tasks.
C11 `-O3 -march=native` median wall ms/pair, 11 rounds of 100-pair batches. raw 0.000267085, perm 0.135131639, path 0.077642004, joint 0.076951654, act 0.429886865, act+probes 1.330051590. Only act+probes includes feature extraction.
UBSan clean, 19/19 mutants killed, 2,012 Fraction checks, no bare asserts. Three isolated flag sets gave identical stdout. Peak RSS 72,128 KiB, cgroup peak 173,694,976 bytes. CUDA disabled, zero Lean calls, no pushes.
SHA-256 `RESULTS.md` `a6d51fa4f365e226eea7fdaf84e1276cf7860f1e13f0a5691ea75505cb63b8d3`
SHA-256 `results/means.csv` `0224a453fe72c496a6ceac3b83ab9f13e0a37c69e8f939799e41249673446615`
SHA-256 `results/stdout.txt` `24a4c5ca6ad7b00c7cedec6e49a72bd95dd6b2e77400485c82cc5b0340fb95fc`
SHA-256 `SHA256SUMS` `f88bc3ae5feb2fa6ebcf71bbff317edb1bf61ba990895e7a445ba6cce819cfea`
