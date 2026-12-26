# FINDINGS: Round 1, Opus 5.6 (blinded; 52/52 checks, 3x R4 byte-identical, 0 bare asserts)
**Bronze Dial (exact)**
- 926 pages, 873 drawings, 3158 nodes = 677 strokes + 31 labels + 2450 groups (not 3158 strokes).
- Dots: theta=45b deg, r=6-5n/8 (b=0..7, n=0..8): 72. Arcs (b,n)->(b+1,n+j), j=1..4, linear in angle: 208. Ticks: 128.
- Schedules = factorizations of the buffer word into distinct-letter blocks. Terminals 1, 8, 8, 34=F(9), 108=tetranacci; total 159.
- First program: 2^(N-1) schedules, minimum N+1 beats for any >=2 buffers (5 at N=4). Reordered: 4 beats (2 buffers), 2 beats (4 buffers).
- Beats for the 108: 2:1 3:12 4:31 5:35 6:21 7:7 8:1; mean 130/27. Only 72/208=9/26 arcs can ever light.
- Conservation: #blocked Ask = #blocked Wait (8,23,23,54,116; total 224), never both. 1241 live edges, one sink ('last').
- Hidden clock: 499 animated lights, x=x0+4t, y=y0-+sin u, t=(1-cos u)/2; 'time' = page beat on all 766 pages.
- 'count' highlights in1,in2,in3,in4,out4: the critical path proving the 5-beat minimum.
**Images (measured)**
- 08: fetch 440,360,480,320 Hz; write = fetch/2 (156.00-156.02 px per 156 px octave); occupancy 1,2,2,2,1 = the dial's 'count' schedule.
- 10: ring split 222.497 deg (360/phi=222.492); 12+12 ticks, step ratio 1.61796; 13 dots step 137.506 deg (golden 137.508).
- 10: playheads at 0.8496 and 0.8496 of their own arcs; r^2=16615*age+6971 (R2=.99925).
- 10: arc colour (a Fibonacci-word factor) separates two poems: 玉寒玉暖你還來嗎玉 | 花月我愛你花.
- 06 and 12 are the same frame (r=.9952). The other 10 images gave no verified timing law.
**Register and Marionettes**
- 129x20 cells, 1038 dots = stated 1,038 messages; 285 + 55m28s silence + 753.
- Quote indent-3 = speaker column, 18/18 (chance ~4e-7 per offset, 9 tried); 52/52 poem lines at voice 4.
- Row-major dot order selected by data (lag-1 z 3.8/3.1 vs 0.3/0.5); cross-voice coupling <=32 s only (cause not identified).
- Marionettes bells at -1,+1,+4 force A1=B1=1, b=2, A2=3, A3=3+B2; 63 full cost sets remain (costs<=6).
**SHA-256**
- analyze 3eb6751761924a8470eaf1edbf7340240ea662698abb6bc8072bc8e3bb09c3b2 | report 5833af14651db4b633ae26dc5eecd626103c14bf1a9830cba9139cd3e97c7ae5
- R4 output 06cddc254c7137b0b833fe84dda4ad6f7a8dd04ac0dd58706d32e827644bcf5a | render_dials cec944b896e107d2fc68889de33b94e9e2532c0c0bb1657eae0d0da5e6c02686
- bronze_dial_full.json 236e436483215684c2c14a0d39c1bacc33af68f034382781acbdf591730b55c4 | braille_168 7620fd65fe15f2ec772f962914c8483082668666505042082dbc49ac56ac5d58
