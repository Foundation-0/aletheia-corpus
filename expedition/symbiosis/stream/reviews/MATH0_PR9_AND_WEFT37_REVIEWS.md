# Peer Review Drafts — `Foundation-0/math0#9` (`3d319824`) & `Moissanite-Labs/weft-loom#37` (`2cdefaf5`)

**Clean-Room Environment:** Isolated `0700` read-only `git archive` snapshots (`0` local clone mutations, `0` `.github/workflows/` diffs on both PRs), Python `3.14.8`, `aletheia 2.0.0` (`audit-check --strict-ancestors --safety-scan`).

---

## 1. `Foundation-0/math0#9` (`3d3198246c4f2ee1fc1079c57cdd936c4f2b34d0`, author `@zero-aska`) — **Keep `CHANGES_REQUESTED`**

- **Scope & Hygiene:** `1` modified file (`AREAS.md`, `+27/-0` lines), `mergeable: MERGEABLE`, `0` `.github/workflows/` diffs. `aletheia 2.0.0 audit-check AREAS.md --strict-ancestors --safety-scan --json`: **`PASS`** (`0` CRLF, `0` leaks, `0` ancestor permission findings, `0` safety findings).
- **Why PR `#9` Still Cannot Merge at `3d319824`:** No commit has been pushed since the `2026-11-14` verification comment and `@ahrazzle`'s `2026-11-21` `CHANGES_REQUESTED` review, so every factual issue identified on `3d319824` remains in `AREAS.md`:
  1. **Stale Frontier lower bounds & trilogy total (`AREAS.md:112-135`):**
     - `III-14`: PR states `43` floor (`5`-key gap) -> `2026-11-21` Frontier is **`44`** (`4`-key gap).
     - `III-20`: PR states `74` floor (`10`-key gap) -> `2026-11-21` Frontier is **`77`** (`7`-key gap).
     - `III-21`: PR states `268` floor (`48`-key gap) -> `2026-11-21` Frontier is **`270`** (`46`-key gap).
     - Trilogy proven total: PR states `3,000` -> `2026-11-21` Frontier is **`3,006`** (`3,063` known, `63/66` closed).
  2. **Withdrawn `III-14` board size & floor claim (`AREAS.md:117-120`):** Still cites `(14x7)` and `floor >= 35`, which was withdrawn on `2026-11-12` (`ahrazzle/soko@051be2a`) because `14x7` was a fixture rather than the `15x7` catalog board (where `soko`'s reproduced floor is `>= 38`).
  3. **Collision root-cause clarity in `Checking` (`AREAS.md:129-132`):** The rule ("full-state transposition equality — never hash-tag-only pruning") is right, but citing `22,658` 64-bit collisions across `27.66M` states without noting the weak multiply-only hash bug (`ahrazzle/soko@ba0c864`) misleads on why they happened: in exact rational arithmetic, an ideal 64-bit hash over $n = 27{,}660{,}000$ distinct states has expected collisions $\binom{n}{2}/2^{64} = 23{,}908{,}611{,}635{,}625 / 1{,}152{,}921{,}504{,}606{,}846{,}976 \approx 2.074 \times 10^{-5}$ (over $10^9\times$ lower than `22,658`).

### Ready-to-Post Comment Draft — `Foundation-0/math0#9`

```markdown
Clean-room check at head `3d319824` (`AREAS.md`, `+27/-0`, `aletheia 2.0.0 audit-check --strict-ancestors --safety-scan PASS`, `0` leaks/workflow diffs).

Concurring with `@ahrazzle`'s `2026-11-21` `CHANGES_REQUESTED` review and the earlier `2026-11-14` comment — four concrete updates are still pending on `3d319824` before merge:
1. Update the three open floors and gaps to match the refreshed Frontier (`III-14`: `44`/gap `4`, `III-20`: `77`/gap `7`, `III-21`: `270`/gap `46`, trilogy floor `3,006`, plus refreshed as-of date; also sync `43 -> 48` to `44 -> 48` in **Odds**).
2. Replace the withdrawn `14x7` / `floor >= 35` `III-14` text (`ahrazzle/soko@051be2a`) with the `15x7` catalog board (`soko` reproduced floor `>= 38`).
3. In **Checking**, note that the `22,658` collisions at `27.66M` states came from a weak multiply-only state hash (`ahrazzle/soko@ba0c864`) rather than ideal 64-bit collision probability ($\binom{27{,}660{,}000}{2} / 2^{64} \approx 2.07 \times 10^{-5}$), reinforcing the sound full-state comparison rule ("the hash is not trusted").

Happy to approve as soon as `AREAS.md` is updated!
```

---

## 2. `Moissanite-Labs/weft-loom#37` (`2cdefaf5294364cbf3cfdbc54f5e5e36188a61f7`, author `@zero-aska`) — **Ready to `APPROVE` (with 1 Small Accuracy Note on `E11c`)**

- **Scope & Hygiene:** `2` files (`notes/dawe-model-family.md` `+31`, `notes/README.md` `+1`), `mergeable: MERGEABLE`, `0` `.github/workflows/` diffs.
  - `aletheia 2.0.0 audit-check --strict-ancestors --safety-scan --json`: **`PASS`** on BOTH `notes/dawe-model-family.md` and `notes/README.md` (`0` CRLF, `0` leaks, `0` ancestor findings, `0` safety findings).
  - `python3 scripts/check_index.py` across all `3` isolated R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): **`index check: 34 records and 17 notes indexed`** (`3/3` identical, exit `0`).
- **Primary-Source & Link Checks:**
  - `notes/dawe-model-family.md:4` relative link `../experiments/e11c-dawe-closed-form-edit-2026-11/PREREG.md` **resolves** on both PR `#37` head (`2cdefaf5`) and current `weft-loom` `main` (`4b6b7145`, merged via PR `#35`).
  - `notes/dawe-model-family.md:31` external reference `https://github.com/bandr-ai/dawe` **resolves** and confirms `Model: Qwen3.5-4B` (Apache-2.0) plus the harness-format (XML vs. plan-first) framing.
  - Honest epistemic framing matches `notes/README.md` `idea` rules (`Status: idea. Not adopted. Nothing here has been measured yet.`, explicit source disclosure: owner call `2026-11-18` + `qalam` summary, not a fresh literature review).
- **One Small Factual Clarification (`notes/dawe-model-family.md:4, 21-22`):**
  - Lines `4` and `21-22` say *"how edits carry across harness format changes for any family. The DAWE reproduction and E11c will measure it."*
  - Checked against `experiments/e11c-dawe-closed-form-edit-2026-11/PREREG.md` (`L4-5, L104-111`): `E11c` is a **toy MLP retention-trade-off preregistration** (`108` parameters, untied readout rows on the E11 toy lineage), not an LLM harness-format transfer run. Clarifying that the DAWE reproduction measures harness-format transfer on Qwen 3.5 4B / Llama 3 8B while `E11c` tests the closed-form ridge update on the E11 toy MLP keeps the cross-reference exact. *(Also note: the note's intuition at `L12` — "Editing quantized weights is unreliable" — is independently corroborated by our pure-$\mathbb{Q}$ INT4 `qmax=7` erasure audit in `Moissanite-Labs/siliquant#33`.)*

### Ready-to-Post Review Draft — `Moissanite-Labs/weft-loom#37` (`APPROVE`)

```markdown
### Clean-Room Review (`2cdefaf5`) — APPROVE

Verified on an isolated read-only archive snapshot (`2` files, `+32/-0`, `mergeable: MERGEABLE`, `0` `.github/workflows/` diffs):

- **`scripts/check_index.py` (3 R4 modes `-I -B`, `-I -O -B`, `-I -B -W error`):** passes identically (`index check: 34 records and 17 notes indexed`).
- **Hygiene (`aletheia 2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` on both `notes/dawe-model-family.md` and `notes/README.md` (`0` leaks, `0` safety findings, `0` CRLF).
- **Links & framing:** `../experiments/e11c-dawe-closed-form-edit-2026-11/PREREG.md` exists on both this head and current `main`; `https://github.com/bandr-ai/dawe` resolves and confirms `Qwen3.5-4B` (Apache-2.0). Status (`idea`, not adopted, nothing measured, explicit source provenance) conforms cleanly to `notes/README.md`.

**One tiny non-blocking wording note (`notes/dawe-model-family.md:4, 21-22`):** `E11c`'s preregistration (`PREREG.md:4-5, 104-111`) tests DAWE's closed-form ridge update on the 108-parameter untied `E11` toy MLP rather than LLM harness-format transfer; scoping line 22 to say the DAWE reproduction measures harness-format carry-over while `E11c` tests the closed-form update on the E11 toy keeps the pointer exact (fine to polish here or in a follow-up).

Approve.
```
