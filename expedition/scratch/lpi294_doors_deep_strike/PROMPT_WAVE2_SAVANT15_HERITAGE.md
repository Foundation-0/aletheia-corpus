# Wave 2: Full-Text Primary-Source Manuscript Excavation Across Islamic Scientific Heritage (4M-Context Zero-Skim Sweep)

## Objective
Leverage your full 4M-token context window to perform a deep, **zero-skim primary-source manuscript excavation** across the classical Arabic & Persian scientific corpus on disk, targeting **unexcavated mathematical, optical, and mechanical operators** NOT yet present in our 22-object algebraic sieve, and extracting **8 to 14 genuinely NEW exact-integer algebraic objects** ready to pipe straight into our compiled C11 exact algebraic-DNA sieve (`hist_alg_sieve`).

## Exact Disk Paths to Excavate
1. **Primary Heritage Corpus (`[REDACTED_SECRET:unix_home_path]/hf-datasets/islamic-scientific-heritage-text/`):**
   - `03_mathematics/` (236 files, ~7.0 MB total — focus deeply on):
     - `sharaf_al_din_al_tusi_d609h/`
     - `abu_al_wafa_al_buzjani_328_388h/`
     - `ghiyath_al_din_al_kashi_d832h/`
     - `abu_bakr_al_karaji_d410h/`
     - `ghiyath_al_din_omar_khayyam_439_515h/`
     - `nasir_al_din_al_tusi_597_672h/`
     - `abu_al_rayhan_al_biruni_362_440h/`
     - `thabit_ibn_qurra_al_harrani_221_288h/`
     - `ibrahim_ibn_sinan_ibn_thabit_296_335h/`
     - `abu_nasr_mansur_ibn_ali_ibn_iraq_d427h/`
     - `ibn_al_banna_al_marrakushi_654_721h/`
     - `abu_yusuf_yaqub_ibn_ishaq_al_kindi_d256h/`
     - `kushyar_ibn_labban_al_jili_d420h/`
     - `ibn_al_haim_al_ishbili_753_815h/`, `ibn_al_yasmin_al_fasi_d601h/`, `ibn_durayhim_wa_ibn_dunaynir_7th_8th_h/`
     - `openiti_classical_mathematics/`, `british_library_mathematics_manuscripts/`
   - `04_optics_mechanics_chemistry/` (152 files, ~0.25 MB total — read thoroughly!):
     - `al_hasan_ibn_al_haytham_354_430h/`
     - `kamal_al_din_al_farisi_665_718h/`
     - `ibn_sahl_wa_al_quhi_4th_century_h/` (HIGH PRIORITY: anaclastic conic/Snell ratios, al-Quhi paraboloid center-of-gravity & heptagon/trisection!)
     - `abd_al_rahman_al_khazini_480_550h/` (hydrostatic specific-gravity moment balances!)
     - `banu_musa_ibn_shakir_d265h/`, `badi_al_zaman_al_jazari_530_602h/`, `thabit_ibn_qurra_al_harrani_221_288h/`
   - `04_physics_optics/` (check `openiti_classical_physics_optics/` and `british_library_optics_mechanics/` for primary treatises of Ibn al-Haytham / al-Farisi / Ibn Sahl).
2. **Existing Project Meshes & Deduplication Baseline:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ALGEBRAIC_OBJECTS_PURE_MATH.json` (22 historical + 14 modern objects ALREADY sieved — DO NOT duplicate any of those 22 IDs or identical polynomials/matrices/sequences!).
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/bayt-al-hikma/raw-arabic-scientific-mesh/` (check if any unmined Arabic treatises or marginalia complement the heritage dataset).

## Strict Scholarly & Mathematical Discipline
1. **ZERO HALLUCINATED QUOTES OR EQUATIONS:** Every candidate operator MUST be grounded in an ACTUAL file you read on disk, with exact relative path inside the corpus, line numbers, and a **verbatim quote** (Arabic script or exact text from the file + faithful English translation). If a scholar's folder only contains catalog/metadata or biographical notes rather than mathematical equations, state that honestly and look in `openiti_classical_mathematics/` or `openiti_classical_physics_optics/` or `raw-arabic-scientific-mesh/` for the primary mathematical text!
2. **EXACT COORDINATE-FREE EXTRACTION (Law 5 — ZERO VOCABULARY SMUGGLING):**
   For each unearthed passage, strip historical terminology to the bare mathematical object:
   - Exact integer polynomial `coeffs` (ascending powers `[c_0, c_1, ..., c_d]`, `1 <= deg <= 12`, primitive over `Z`, non-zero leading term, coefficients bounded so `__int128` discriminant/resultant cannot overflow — ideally `|c_i| <= 10^6` and `deg <= 8`), OR
   - Exact integer symmetric matrix `sym_matrix` (`dim` in `2..8`, row-major integer `entries` of length `dim*dim`, strictly symmetric `M[i][j] == M[j][i]`), OR
   - Exact integer sequence `sequence` (`terms`: `8..16` exact integers, e.g., combinatorial, figurate, difference-table, continued-fraction convergent, or moment sequences).
   Every single coefficient, matrix entry, or sequence term MUST be derived rigorously and verified by a short Python check (no hand-arithmetic mistakes!).
3. **HIGH-VALUE TARGETS TO HUNT FOR (IF PRESENT IN THE PRIMARY FILES ON DISK):**
   - **Ibn Sahl / al-Quhi** (`ibn_sahl_wa_al_quhi_4th_century_h`): exact hyperbola/ellipse refractive eccentricity / anaclastic conic equation, al-Quhi's heptagon construction / trisection cubic / paraboloid center-of-gravity rational ratios (`3/4`, `2/3`, `5/8` vs Archimedes).
   - **al-Biruni** (`abu_al_rayhan_al_biruni_362_440h`): nonagon chord cubic (`x^3 - 3x - 1 = 0` or `x^3 - 3x + 1 = 0`, `2 cos(2pi/9)` — cyclic `C_3` ramified at `p = 3`!), spherical/chord interpolation difference tables (`al-Qanun al-Mas'udi` second-order differences!), shadow/secant identities.
   - **al-Karaji** (`abu_bakr_al_karaji_d410h`): sum of cubes `(sum k)^2 = sum k^3`, sum of squares / fourth powers, binomial-coefficient table (`al-Bahir` / `al-Fakhri`), polynomial extraction & irrational quadratic/biquadratic identities.
   - **Ibrahim ibn Sinan** (`ibrahim_ibn_sinan_ibn_thabit_296_335h`): quadrature of the parabola via affine-invariant triangle exhaustion sequences (`1, 1/4, 1/16, ...` -> exact rational ratios / recurrence), projective/conic-drawing invariants.
   - **Thabit ibn Qurra** (`thabit_ibn_qurra_al_harrani_221_288h`): amicable-number generator sequence (`p = 3*2^{n-1}-1, q = 3*2^n-1, r = 9*2^{2n-1}-1`), generalized Pythagorean/secant theorem, paraboloid/sector slicing sequences, Menelaus transversal ratio invariants.
   - **al-Khazini** (`abd_al_rahman_al_khazini_480_550h`): multi-pan hydrostatic specific-gravity balance linear-algebra / rational-barycenter matrix (`Mizan al-Hikma`).
   - **Ibn al-Banna / Ibn al-Yasmin / Ibn Durayhim**: combinatorial counting sequences (`C(n, k)` / permutations / figurate sums / cryptographic letter-frequency matrices), continued-fraction / irrational root recurrences.
   - **Sharaf al-Din al-Tusi / Omar Khayyam / al-Buzjani / al-Kashi / Ibn al-Haytham / al-Farisi**: ANY second-tier or unmined cubic/quartic cases, marginalia, maximum-condition polynomials, spherical/trigonometric identities, or optical caustic/refraction polynomials NOT already in the 22-object baseline!
   - **Abu Nasr ibn Iraq / Kushyar ibn Labban**: spherical polar-triangle duality matrix / sexagesimal interpolation difference operator.

## Required Output Files (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/`)

1. **`NEW_MANUSCRIPT_CANDIDATES.json`**:
   Strict JSON object:
   ```json
   {
     "schema": "lpi294.new_manuscript_candidates.v1",
     "candidates": [
       {
         "id": "unique_snake_case_id",
         "scholar_or_domain": "Scholar Name",
         "century_ce": 10,
         "kind": "poly",
         "description": "Concise exact math description + primary treatise title",
         "source_file": "relative/path/inside/islamic-scientific-heritage-text/or/bayt-al-hikma",
         "source_lines": "L123-L145",
         "coeffs": [...]
       }
     ]
   }
   ```
   (Use `"coeffs"` for `kind == "poly"`, `"dim"` + `"entries"` for `kind == "sym_matrix"`, `"terms"` for `kind == "sequence"` — exact same schema as `ALGEBRAIC_OBJECTS_PURE_MATH.json`!)
   Verify with Python that `NEW_MANUSCRIPT_CANDIDATES.json` parses cleanly, has ZERO ID collisions with `ALGEBRAIC_OBJECTS_PURE_MATH.json`, every `sym_matrix` is strictly symmetric with `len(entries) == dim*dim`, every `poly` has `coeffs[-1] != 0` and `len(coeffs) >= 2`, and every `sequence` has `>= 8` integer terms!

2. **`SAVANT15_MANUSCRIPT_EXCAVATION.md`**:
   Comprehensive primary-source excavation report with:
   - Corpus inventory summary (exact files inspected, which folders had rich mathematical primary texts vs bibliographic/catalog stubs — zero fake claims!).
   - Detailed dossier for EVERY extracted candidate (`8–14` candidates):
     - Exact file path + line numbers + verbatim quote from disk + English translation
     - Exact bare coordinate-free mathematical object (`Stage A -> B`)
     - Exact integer encoding (`poly`/`sym_matrix`/`sequence`) + algebraic invariants (degree, roots/discriminant/Galois group if poly; eigenvalues if matrix; difference vanishing order / recurrence if sequence)
     - Predicted modern frontier target(s) from the 14 modern objects in `ALGEBRAIC_OBJECTS_PURE_MATH.json` (or genuinely NEW modern class if it sits outside the 14!) AND honest disanalogy / falsification check.
   - Summary table of **unexcavated doors** spotted in the manuscripts that warrant a future formal proof or C/Lean strike.
   - Clean public-ready prose (zero internal IDs like `LPI-*`/`SOP-*`, zero `/home/` paths, zero private repo names!). Check with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/SAVANT15_MANUSCRIPT_EXCAVATION.md`

3. **`RECEIPT_WAVE2_SAVANT15.md`** (`<=20` lines):
   - Total files inspected, primary-text vs catalog-stub breakdown
   - Count of validated new candidates (`poly` / `sym_matrix` / `sequence`)
   - List of all new candidate IDs (1 line per 3-4 IDs)
   - SHA-256 hashes of `NEW_MANUSCRIPT_CANDIDATES.json` & `SAVANT15_MANUSCRIPT_EXCAVATION.md` + `audit_hygiene.py` verdict.
