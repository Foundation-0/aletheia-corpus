# W5-A · LPI-207 / LPI-209 · 2×2 CPU experiment
Three seeds per cell, mean±sample SD. Acc is a fraction, S/R are single-site KL, b is transverse ratio, I is inflation. Drops in pp, KL in nats. OV and writes use L1–2.
 
| Cell | CE | Acc | Radius | b | I | S | R | Skew | Re/Im | Cos | Corr | Cross | L0-4b-KL | Drop-pp | Full-4b-KL | Drop-pp |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A_std | 0.4252±0.00082 | 0.7742±0.001 | 0.7618±0.0085 | 7.371±0.3 | 7.447±0.3 | 0.7232±0.62 | 0.003362±0.0025 | 0.4499±0.0039 | 7.556±2.8 | 0.1348±0.045 | 0.3638±0.18 | 0.2804±0.072 | 4.579e-06±1.4e-06 | -0.01132±0.052 | 0.0005542±0.00019 | 0.05095±0.045 |
| A_shell | 0.4252±0.001 | 0.7743±0.0015 | 8.032±0.019 | 0.8223±0.043 | 1.315±0.03 | 0.0001123±2.2e-05 | 2.431e-05±7.5e-06 | 0.4594±0.0063 | 7.058±2.2 | 0.2305±0.035 | 0.2995±0.027 | 0.3226±0.034 | 1.099e-06±1.9e-07 | 0.02264±0.035 | 0.0005551±0.00029 | -0.04529±0.23 |
| M_std | 0.4254±0.00078 | 0.773±0.00052 | 0.6482±0.0074 | 104.8±4 | 104.8±4 | 3.444±0.7 | 0.004561±0.0043 | 0.4573±0.0022 | 1.888±0.13 | 0.1979±0.033 | 0.6334±0.024 | 0.4735±0.017 | 0.01286±0.012 | 0.1925±0.13 | 0.01307±0.012 | 0.3227±0.25 |
| M_shell | 0.4256±0.00043 | 0.7745±0.00088 | 8.018±0.0073 | 6.127±0.45 | 6.21±0.45 | 1.047±0.21 | 0.005764±0.0044 | 0.4573±0.0017 | 1.993±0.16 | 0.1945±0.0037 | 0.2251±0.021 | 0.2511±0.014 | 0.003047±0.0049 | 0.06793±0.25 | 0.00332±0.0039 | 0.2774±0.14 |
 
All 12 models have perfect close and copy accuracy, including paired source flips. Fresh CE 4.176±0.0057. Seven uncertain opens explain the accuracy ceiling.
Effects ordered M−A / shell−std / difference of shell effects (M minus A). Optimizer includes its LR schedule and update scaling.
- Entry I +51.13 / −52.37 / −92.47. S KL +1.884 / −1.560 / −1.675. Shell reduces both in 6/6 pairs, yet mean M_shell S exceeds 1 nat.
- Skew +.00268 / +.00477 / −.00947. Re/Im −5.37 / −.197 / +.602. Optimizer separates ratios much more than skew.
- Cross +.0608 / −.0901 / −.2646. Shell raises A and lowers M. All pooled trained cosines and crosses are positive. A_std copy cross is negative in 3/3.
- L0 PTQ KL +.00795 / −.00491 / −.00981. Shell lowers A 4.17× and M 4.22× in ratios of means, 3/3 wins each.
- Full PTQ KL +.00764 / −.00488 / −.00976. A flat, M 3.94× lower, 2/3 wins each. Accuracy gains are inconsistent.
- Sparing L0 QK restores perfect close and copy accuracy. Muon full KL then favors std .000507 over shell .000920. AdamW is head-limited here.
 
R4 PASS · -I -B / -I -O -B / -I -B -W error · 32.327 / 34.295 / 31.374 s · 98.001 s total · byte-identical · zero bare asserts.
 
SHA-256 script `d63629d21d90c42783fd1f4ccd1e96eeec888a9c7c50a398087ee239ca15fab0`
SHA-256 JSON (all modes) `796550bb25efb0eef0773ec7bb790482d96c7fe2c2d3cc5a26da1587171a5f56`
SHA-256 [report](REPORT_W5A_2X2_CAUSAL_ARRANGEMENT.md) `26c91ec75a491a9c169cb430c6369cbcc173f96207a885bb76448544cc86e108`
