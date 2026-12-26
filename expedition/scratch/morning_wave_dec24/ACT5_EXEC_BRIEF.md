# Exec Digest: Act 5 SOP-27 Peel (`weft#527`) & Act 6 `PY-Gauge`
Full: `SOP27_WHY_PEEL_ACT5_WEFT527.md` (`136` matched `1.51M`-param fits; `FAIL` reset vs `S8192`, `PASS` recovery/Eng `L2`/horizon).

## 1. Exact 3-Term Decomposition (`S2048 -> Reset_NoL2 -> Reset_L2 -> Doc_L2`)
- **Eng 256 (`160B`):** `S2048=3.0152, S8192=2.7236`; `D_sym=-0.0836, D_L2=+0.1222, D_hor=+0.5035 (92.89%)`; vs `S8192`: Doc `+0.2505`, Reset **`-0.2530`**.
- **CPy 256 (`160B`):** `S2048=2.7033, S8192=2.4565`; `D_sym=+0.1799, D_L2=-0.0619 (flip!), D_hor=+0.5000 (80.90%)`; vs `S8192`: Doc `+0.3712`, Reset **`-0.1288`**.
- **Eng 512 (`320B`):** `S2048=3.0014, S8192=2.6959`; `D_sym=-0.0240, D_L2=+0.1497, D_hor=+0.4348 (77.57%)`; vs `S8192`: Doc `+0.2550`, Reset **`-0.1798`**.

## 2. Four Peeled Bedrock Layers & Confounds
- **L1 Horizon (`77.6%-92.9%`) & `85.41%` Padding Confound:** `DocScope` lifts Eng hits `12x` (`4.17%->50.22%`, `96.4%-98.1%` `WARM/FAR`), carrying Pitman-Yor burstiness past resets. **Confounds:** (a) `160B` left `S8192` using `37.34/256=14.59%` of window (`85.41%` padding vs `~1,093B` mean); (b) **Astra R2 fix:** `L_0-L_C=I(X;C|H)+D_0-D_C`, needing unrelated-cache swap + byte-distance audit.
- **L2 Prior vs Cold-Start Tax:** `S8192` puts `69.46%` weights in embeds (`f=160` vs `1056`) yet wins reset via Zipf prior `P_0` (`ranks 257..8192`); `MTF` (`CLOSED=256, BASE=512`) pays `6.05`-tok `NEW..END` on `95.8%` of cold words.
- **L3 CPython Flips:** `D_sym=+0.180` from `3.61x` within-block hits (`98.2%` `HOT`) + indents. `D_L2=-0.0619` (`-0.0341` doc, despite `-26.7%` toks; shuffled control confirms merges hurt) = **Strike 14 `DCG-2` bracket-splitting** + `4.5x` `HOT` density (`4.53%` vs `0.68%`) fusing delimiters with mutable `HOT_k` ranks.
- **L4 Act 6 `PY-Gauge` (Eng Track):** Lexical backbone (`V=2048` or rank-32 `8192`, `<=20%` embeds) + `O(1)` cache `C_{<t}`: `P(w|h_t,C_{<t})=(1-g)P_base+g sum_r alpha(r|h_t)1[w=C_{<t}[r]]` + rank tag (add counts for `(3,1)` vs `(1,3)` & price `Md` reads, Astra R2).

## 3. Four RTX 3080 (`<30m`, `1.51M`) Kill Gates
1. **Cold-Start:** Reset `PY-Gauge <= 2.7236` (Eng) & `<= 2.4565` (CPy), `<=20%` embeds.
2. **Doc-Scope:** Beats `S8192` & `Doc_L2` (`<=2.373` Eng, `<=1.971` CPy, `p<0.001`).
3. **Gauge-Safe `L2`:** Banning `HOT_k`/delimiter merges flips CPy `D_L2 >= 0` (`>=+0.05` Eng).
4. **Confound Control:** Full `256`-tok sliding `S8192` + unrelated-cache swap + byte-distance audit: `>=+0.12` BPB retained on `>2KB` docs past window.
