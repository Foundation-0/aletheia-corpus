# Receipt: Wave 2 Manuscript Excavation
Files inspected: 403 files in the three target directories (171 CSV, 171 JSON, 20 JSONL, 41 Markdown).
Full-text works read: 10 works in 9 JSONL full_text records (5 duplicate Markdown bodies); 11 JSONL catalogs, 342 metadata CSV/JSON files and 36 READMEs contain no treatise text.
Primary-text vs stub: 10 text-bearing works (Thabit Nicomachus, Thabit Apollonius, Khwarizmi Katib, Biruni x3, Sezgin GAS V and IV, Ibn al-Haytham Manazir, Ibn Sina Shifa) versus metadata/catalog stubs for Ibn Sahl/al-Quhi, Khazini, Banna, Ibrahim ibn Sinan, Buzjani, Kashi, Karaji, Khayyam, Nasir al-Din Tusi, Kushyar, Haim, Yasmin, Durayhim.
Validated new candidates: 14 (6 poly, 2 sym_matrix, 6 sequence); 0 ID collisions; compiled C11 sieve accepted all 14 (14 historical x 14 modern = 196 pairs, exit 0).
Candidate IDs:
poly: biruni_nonagon_cubic, karaji_square_minus_10x_plus_21, khwarizmi_square_plus_10x_minus_39,
poly: ibnturk_square_minus_10x_plus_30, ibnturk_square_minus_6x_plus_9, khwarizmi_katib_square_eq_4_roots
sequence: thabit_perfect_number_seq, thabit_pentagonal_seq, thabit_hexagonal_seq, thabit_heptagonal_seq,
sequence: thabit_square_pyramidal_seq, thabit_powers_of_two_seq
sym_matrix: khazini_specific_gravity_diag, khwarizmi_platonic_faces_diag
Sieve highlights: biruni_nonagon_cubic vs c7_spectral_minimal_cubic score 68 (Holm p 0.0196); ibnturk_square_minus_6x_plus_9 vs k14_apex_gram_3x score 64 (Holm p 0.0196); thabit_square_pyramidal_seq vs fp_monomial_cubic_seq score 48 (Holm p 0.0196 pooled).
Quote verification: 66 Arabic blockquote lines checked against corpus full_text, 0 missing.
SHA-256 NEW_MANUSCRIPT_CANDIDATES.json: b1d018e4b9c02abcf42faa031f2cb1aa3142fe6665aaa0820f942a4da621577f (9369 bytes)
SHA-256 SAVANT15_MANUSCRIPT_EXCAVATION.md: 4f4bfbf716d02d3bb33a789e11f0c6739c415d272dcc2ab1906313fde1ee611a (52495 bytes)
audit_hygiene.py: FILE SAVANT15_MANUSCRIPT_EXCAVATION.md: ok=True words=7545 bytes=52495 home=[] id=[] priv=[] dash=0
