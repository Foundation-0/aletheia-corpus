# Wave-11 Final Closure Receipt (`sleep_paper`)

- **Scope:** Folded live flagship Hugging Face release `https://huggingface.co/ahrazzle/SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit` (`6b07447a844f`) + companion repo receipt `Moissanite-Labs/siliquant#173` (`454e3ab`, `sha256:4cba3907b0f4`, `12/12` CI GREEN, `10/10` mutants, `30/30` live Hub files bit-exact vs `SHA256SUMS`), closing all active experiment slots:
  - **Online $O(d\log d)$ FWHT Activation Rotation:** `36x FwhtSymInt4Experts` (`14.3438 GiB`) + `4x SymInt8Experts` (`3.0938 GiB`) + `40/40` untouched BF16 routers + CPU-pinned `SymInt8Embedding` PLE (`19.67 GiB` CPU RAM); `43.20 GiB` weights across 11 shards; `23.532 GiB` GPU VRAM (`24.135 GiB` peak) — completely eliminates the BF16 weight fold-back router tax (`siliquant#170`);
  - **Cold Uploaded-Shard Verification (`delta = +0.000000`, `5.3s` load):** Disjoint WT2 `PPL = 9.7502` (beats BF16 `9.7696`), `KLD = 0.068006` (`-36.8%` vs unrotated `0.107644`, `-29.4%` vs weight-folded `0.096349`, `top1 = 86.85%`), `12/12` prompts, `12/12` high-res OCR (beats BF16 `11/12`);
  - **Triton W4A16 GEMV, Vision Guard, & NVML:** `6.86 tok/s` (`2.23x` PyTorch `3.08 tok/s`, `40L` top-1 match); `345 KB` Schmitt Multi-Band Vision Guard (`12/12` OCR, `0/12` FPR, `3/3` static latched, `-93.75%` chatter, white-box PGD caveat); `10 Hz` NVML `141.31 W` decode (`11.99 J/tok`, `0.0834 tok/J`) / `3.51 J/tok` full verify (board-only GPU power).
- **Deliverables & SHA-256:**
  - `PAPER_DRAFT.tex`: `8e3d9d203787f06fa57ee999d67c2671132691fb1c73a277ae26e72ec951a82a`
  - `PAPER_DRAFT.md`: `a812b8c90fd7e62195105a80f80dd5476d7e036dbe748237069f1702659bab7a`
  - `REFERENCES.bib`: `f5b48f99a42c635151b16266dc548d00d76c9846f876b99601736db760101c82`
  - `EVIDENCE_LEDGER.md`: `870f03378ed92670ad682bccc07ae3485eba93d2c83efc8f7a4d5abc54beb1a8`
- **Closure Checks (`rg` & Structural):** `0` active/pending experiment placeholders across all 5 files; `71/71` `\cite` keys (`0` missing/unused), `28/28` labels, `17/17` refs, balanced envs, `0` backticks in `.tex`; `RG_EXIT=1` (`0` internal IDs, `0` local host paths, `0` AI/CLI names).
