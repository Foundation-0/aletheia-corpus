# SOP-27 Why-Peel Certificate: Decode-Fiber Invariance & Lineage Veto
Verdict: all 3 defects reproduced exactly (`207/64`, `10647/2048`, `63/64`) by a pure-Python `Fraction` probe (`CUDA_VISIBLE_DEVICES="" python3 -I -B`) against the inbound oracle. S1 = prototype dispatch debt, not hardware. S2 = impossibility for any 16-code symmetric `0`-free quantizer. S3 = one study lineage wearing 3 corpus roots.
## S1 — Fused PTX LUT omission (207/64, 16/16 wrong)
1. Why only fused+custom wrong? Expand/CPU path relabels correctly (report:15, residual 0); fused returns the *default-table* value.
2. Why? `runtime.py:73` kernel args `(X,D,Q,S,Y)` — no `LUT`; call site `runtime.py:232-242` passes none. Loads use PTX `_level` (`runtime.py:37-58`; `prmt` constants = 8 positive Gaussian centroids, sign via `shr/xor` `:42-49`) at `runtime.py:94-95`.
3. Why fatal? Decode is a fiber bundle over codes `q ∈ {0..15}^n` with `S_16` acting `(q,L)->(π(q),L∘π⁻¹)`; invariance `D(π(q),L∘π⁻¹)=D(q,L)` needs `L` as argument. Omitting it freezes section `L=GAUSSIAN` (`runtime.py:8-25`, default `:193-197`), silently corrupting any non-default table, e.g. per-projection sidecar in `.lut` (`lut4.py:317-323`).
4. Why debt not hardware? Sibling `lut4.py:48-49` ships the same kernel with `tl.load(LUT+(byte&15))` (`lut4.py:71-80`, call `:217-228`); `_expand` loads `LUT+code` in both files (`runtime.py:103-115`). A 16-entry `tl.load` fits the same Triton kernel — existence proof; `shfl.sync.idx` broadcast is an unneeded alternative.
Exact (probe + audit `test_...py:331-353`): `π(i)=5i+3 mod 16`, code 2: oracle `-207/128` vs fused `+207/128`, gap `207/64`, mismatches `16/16`; default table exact.
Minimal fail-closed guard (interim): cache `self._is_gaussian_lut = torch.equal(self.lut, _GAUSSIAN_F16)` wherever `.lut` is set; fused branch requires it, else `F.linear(x, self.rows(...))` (LUT-aware `_expand`) or, in strict mode, `raise ValueError("non-default LUT: table-unaware fused kernel")`. Permanent: port `lut4.py:48-80` into `runtime.py`, delete/gate `_level`.
## S2 — Midpoint tie asymmetry (10647/2048, 63/64 fail oddness)
1. Why? At rotated `x=0` both signs store code 7 (bytes `0x7f`/`0x70`, `test_...py:285-292`); end-to-end (fp16 fit `s=329/128`, Walsh, signs `i%5==0`) gap `10647/2048` — reproduced exactly.
2. Why code 7? `lut4.py:190-196` midpoint edges + `torch.bucketize`; oracle tie = lowest index (`test_...py:128`, bytes match). `0` equidistant from `±c0`, `c0=263/2048`.
3. T4 obstruction (proof): symmetric `L=-L`, `0∉L`, `|L|=16`, any deterministic `Q` with `Q(-x)=-Q(x)` needs `Q(0)=-Q(0) ⇒ 0∈L`. Contradiction. Parity-per-index doesn't escape: `Q_i(0)` is still one nonzero value.
4. Hadamard shield/hole: `quantize` always rotates first (`lut4.py:194`). Exact: `H([8,0^63])/8=±1` everywhere (no ties); but `H([8,8,0^62])/8` = 32×`0` + 32×`2` — cancellation (also all-zero blocks, post-rotation padding) recreates exact-zero ties.
Exact Fraction table (rotated fixture `[8,0^63]`, fit pre-fp16; DC = Σ decoded zero coords):

| Cure | fit `s` | DC | `<dec,1>` | failures |
|---|---:|---:|---:|---:|
| Lower-bin (current) | 91684864/35672863≈2.570 | -741760992/35672863≈-20.79 | ≈-13.77 | 63/64 |
| Toward/away-zero | same | same ≈-20.79 | same | 63/64 |
| Parity `(i&1)` | same | +11773984/35672863≈+0.33 | ≈+7.35 | 63/64 |
| Signed-zero+toward0 | 4096/1399≈2.928 | 0 | 8 exact | 0/64 |

`||dec||²≈56.18` for every Gaussian16 cure: parity cancels DC (`63·c0·s→1·c0·s`) not energy, and restores no oddness (probe: 30/30 nonzero-midpoint contexts still fail); toward-zero fixes all 14 nonzero midpoints, still dies at 0. Only signed-zero (16 codes, 15 distinct: `±c1..±c7,±0`; toward-zero ties) is exactly odd, DC 0, exact on fixture — dropping `±c0`; its KL cost is uncertified.
## S3 — Corpus roots ≠ study lineages (3/3 roots, 1/3 lineages)
1. Why vetoed? Study scope merges splits sharing `study` (`lineage_applicability_gate.py:105-106`); all LFM3 splits carry `study=freeze` (`:290-291`) → 1 group.
2. Why 3 roots? Corpus scope merges only root/artifact (`:104`): `wiki`+`long` = 2 windows of WikiText-2 (`:283`), +GSM8K, +ARC.
3. T4 bedrock: non-exchangeability — one lineage shares selection/stopping filtration (Dory holdouts pre-assessed → `inapplicable`, `:257-259`). Exhaustive matched-null (`:163-197`): clones naïve-pass 4/8, 16/32 but gate 0; independent roots 1/8, 1/32.
Minimal protocol (+2 lineages): each needs root AND artifact AND study id distinct from LFM3/Dory/each other (any shared key merges, `:104-110` — fresh study on WikiText-2 still merges). E.g. held-out code-completion + held-out biomedical QA. Before scoring: pin corpus/tokenizer hashes, disjoint offsets, frozen candidate-vs-A plan, strict `gain>0`; fresh lock; independent pipeline; `applicable=True`.
## T1–T4 verdict table

| # | T1 prototype/structure | T2 representation swap | T3 dual/quotient flip | T4 bedrock |
|---|---|---|---|---|
| S1 | CERTIFIED debt (`lut4.py` counterexample) | CERTIFIED `S_16` section-freeze | CERTIFIED relabel broken, 207/64 | CERTIFIED exact; GPU exec `FALSE_BEDROCK_SUSPECT` (CPU PTX model only) |
| S2 | CERTIFIED tie-rule choice | CERTIFIED parity≠oddness (DC≠energy) | CERTIFIED `Q(0)=0∈L` contradiction | CERTIFIED impossibility; signed-zero KL `FALSE_BEDROCK_SUSPECT` |
| S3 | CERTIFIED roots≠lineages | CERTIFIED splits→roots→lineages counts differ | CERTIFIED clones inherit sign (`:178-183`) | CERTIFIED null counts; new independence `FALSE_BEDROCK_SUSPECT` until preregistered |

## Action plan — `Moissanite-Labs/kernels` hardening PR
1. Port LUT-aware kernel (`lut4.py:48-80`) into `runtime.py`; delete `_level` or gate behind Gaussian equality; ship the fail-closed guard above until then.
2. Tests: port relabel suite (π=5i+3; custom `unpack_tables` LUT fused==expand==oracle BF16 16/16; ties `0x7f/0x70`; Hadamard-cancellation fixture); run hardware `verify_lookup` (`lut4.py:326-339`) — so far CPU-modeled only.
3. Quantizer: document worst-case DC `63·c0·s`, or adopt signed-zero+toward-zero after KL revalidation; never claim oddness for parity/toward-zero.
4. Lineage: file 2 preregistrations (code, biomedical) pre-scoring; LFM3 promotion stays vetoed until gate=`accepted`, `effective_study_lineages>=3`.
