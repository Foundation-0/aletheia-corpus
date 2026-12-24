# Tidepool v2.6 receipt
Verdict: FIX_HOTLOOP_V26B_FIRST
Frozen binary SHA-256 before and after: 11f2da128132481d4f688598c7087f32e2d1baccd7ce8996013381727171ed75
self-test-v2: 276/276
G1 sites/s v2.6 / No-OrthBypass / AR: 3413.333267 / 3549.866600 / 13516.799818
v2.6 G2 mixture / deterministic: 3.9957480814161253 / 4.0024772827186297; G3 distinct2 / invalid of 128 / accuracy: 0.9432291666666669 / 0 / 0.09033203125
v2.6 G4 W4 BPB: 3.9962010182644354; G6 random / central MSE: 0.0089136462501926954 / 0.015975968360258039; R_ret: 0.3606254649074957
No-OrthBypass G2 mixture / deterministic: 4.0157749203431603 / 4.0191889554337461; G3 distinct2 / invalid of 128 / accuracy: 0.94895833333333324 / 0 / 0.09619140625
No-OrthBypass G4 W4 BPB: 4.0160463601596224; G6 random / central MSE: 0.0089048069622181866 / 0.015974173049855284; R_ret: 0.24891092007447224
AR G2 mixture / deterministic: 2.7923697471840327 / not measured; G3 distinct2 / invalid of 128 / accuracy: 0.93593749999999953 / 6.000000 / 0.22265625
AR G4 W4 BPB: 2.8251995828442329; G6 random / central MSE: 0.026403618129856712 / 0.035052598428769295; R_ret: 0.50772288194017301
G4 held-out KL and parity: not measured. G5 certificate accuracy / ratio / flips: not measured.
OrthBypass mixture BPB delta v2.6 minus No-OrthBypass: -0.0200268389270350 (equal time, not equal updates).
R_ret: matched 1024 sites; v2.5 reference not evaluated.
SOP-25: cause unresolved; optimizer full-table update src/optimizer.hpp:58; OBD did not run; checkpoint saves outside timer src/v26_pilot.hpp:228.
WEIGHTS=0 for this evaluation run.
