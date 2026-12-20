# W3-B · LPI-207 | CPU offline | $0
Mean full-vocabulary forward KL in nats at 16 endpoints. E/M/X = first three / interior / last three block calls.

Model zone | radial zero | sphere lock | angular zero | matched tangent | radial/tangent
---|---:|---:|---:|---:|---:
qwen E | 0.0194701057 | 0.886955709 | 1.40522669 | 0.00530204363 | 3.67218889
qwen M | 0.00391869436 | 0.00859508887 | 0.1490265 | 0.00437828022 | 0.895030506
qwen X | 0.0698680826 | 0.0481768571 | 0.48419977 | 0.331369992 | 0.210846137
smol E | 0.00468769161 | 1.26939444 | 1.31318767 | 0.00242926134 | 1.92967777
smol M | 0.00285919249 | 0.00413112383 | 0.0393738876 | 0.00358454184 | 0.797645173
smol X | 0.0263278353 | 0.0183927585 | 0.2550359 | 0.197484427 | 0.133316007
hone E | 0.00734412979 | 0.00546836403 | 0.104851384 | 0.00318183708 | 2.30814137
hone M | 0.00133003375 | 0.00531885193 | 0.0706489748 | 0.000344298469 | 3.86302547
hone X | 0.00142474083 | 0.00083956224 | 0.0849979796 | 0.00249873137 | 0.570185673

Joint M removes radial updates throughout. Keep-only KL <0.05, miss through 64. Radial share vs R uses two-sided 500-permutation tests.
- qwen joint M 0.1534475678 (37.50% flips), first passing ranks L0=64, L1=4, L6=64, L12=16, L18=64, L23=miss, ρ=0.6904, p=0.001996
- smol joint M 0.8995339587 (25.00% flips), first passing ranks L0=64, L1=1, L8=1, L16=1, L24=8, L31=miss, ρ=0.7911, p=0.001996
- hone joint M 0.02077721712 (18.75% flips), first passing ranks L0=16, L1=16, L3=16, L6=1, L9=1, L11=16, ρ=0.5035, p=0.117764

R4 identical metrics, zero bare asserts. Base / -O / -W error seconds 29.201 / 35.577 / 32.220.
SHA-256 probe `e2ab3baaa8ea6565a4c84e35a90ba1996cc80c412e6c8a922962b7a664bccd67`  
Results JSON (base) `3b1a5b50e018bcb7d2798eee0500dc1191c156da43729659335e60d4b091d4b7`  
Sorted compact models JSON `ca682afecf2ce8af3770a451b92abf063678834d5e06994f448ed072adb02611`  
Report `5e17583a42295ccbafab737047c032cf9470e1c397d38a632c8072979785ca23`
