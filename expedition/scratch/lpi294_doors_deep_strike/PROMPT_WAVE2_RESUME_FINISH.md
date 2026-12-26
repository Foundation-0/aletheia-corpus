STOP running additional grep/search scripts! You already extracted and read the primary treatises and Fuat Sezgin GAS mathematics/optics passages in this session.

Immediately synthesize what you have ALREADY found on disk and write ALL THREE required output files NOW in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/`:

1. `NEW_MANUSCRIPT_CANDIDATES.json`:
   - Schema: `{"schema": "lpi294.new_manuscript_candidates.v1", "candidates": [...]}`
   - Include **8 to 14 genuinely NEW** exact-integer algebraic objects (`kind` in `["poly", "sym_matrix", "sequence"]`) strictly derived from primary texts you ALREADY read in this session (e.g. al-Biruni `Istikhraj al-Awtar` / `Amr al-Zilal`, al-Karaji, Ibn Sahl / al-Quhi, Thabit ibn Qurra, Ibrahim ibn Sinan, al-Khazini, Ibn al-Banna, al-Buzjani, al-Kashi, Sharaf al-Din al-Tusi, Ibn al-Haytham, al-Farisi — ONLY scholars whose passages you actually inspected on disk!).
   - Zero ID collisions with `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ALGEBRAIC_OBJECTS_PURE_MATH.json`.
   - Exact schema:
     - `poly`: `"coeffs": [c0, c1, ..., cd]` (ascending integer coeffs, `1 <= deg <= 8`, `coeffs[-1] != 0`, `|c_i| <= 10^6`)
     - `sym_matrix`: `"dim": n` (`2 <= n <= 8`), `"entries": [...]` (`n*n` ints, strictly symmetric `M[i][j] == M[j][i]`)
     - `sequence`: `"terms": [...]` (`8..16` exact integers)
   - Every candidate MUST include `"id"`, `"scholar_or_domain"`, `"century_ce"`, `"kind"`, `"description"`, `"source_file"`, `"source_lines"`.

2. `SAVANT15_MANUSCRIPT_EXCAVATION.md`:
   - Corpus inventory (exact files inspected; honestly note primary texts vs catalog stubs).
   - Full dossier for each candidate: exact relative file path + line numbers + **verbatim quote** from disk + English translation + bare coordinate-free operator (`Stage A -> B`) + exact integer encoding + predicted modern frontier match or honest disanalogy.
   - Public-ready prose: ZERO internal IDs (`LPI-*`, `SOP-*`, `Track S*`), ZERO `/home/` paths, ZERO private repo names.

3. Run a quick Python validation script confirming:
   - `NEW_MANUSCRIPT_CANDIDATES.json` parses cleanly, 0 ID collisions, every poly/matrix/sequence passes schema checks.
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/SAVANT15_MANUSCRIPT_EXCAVATION.md` prints `ok=True`.

4. Write `RECEIPT_WAVE2_SAVANT15.md` (`<=20` lines) with counts, candidate IDs, SHA-256 hashes, and `audit_hygiene.py` verdict, then finish immediately!
