# LOGVINOVICH REPO INVENTORY — T0 Harvest (SOP-9 / SOP-10)

Harvest date: 2026-12-31 (session T0). Working dir:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_motifs_surgery_duodecimal/duodecimal_nt/`

## 1. Target repo: `Dr-Logvinovich/solved-number-theory-problems`

- URL: https://github.com/Dr-Logvinovich/solved-number-theory-problems (public, `isPrivate=false`)
- Clone: `logvinovich_repo/` (HEAD `fa0c3bd05ecaa8fa5ac547928c03e1e67c5d89d1`, 2026-12-31 22:47:14 +0300, 15 commits, all "Add files via upload" / "Update README.md")
- License: MIT. Languages per GitHub metadata: C (primary), Python, LaTeX, **Lean 4 advertised in repo description but ZERO `.lean` files present in the tree** (discrepancy noted).
- **SOP-9 result:** branches = `main` ONLY (no non-main branches); pull requests = **0 total** (open or closed, `state=all`). Nothing hidden in branches/PRs.

### Problem registry (4 folders, all "digit sum 4" family, base 10 → base 12)

| # | Folder | Main theorem | Method | Artifacts |
|:-:|:---|:---|:---|:---|
| 01 | `01_fourth_power_digit_sum_4/` | `n^4 ≠ 10^a+10^b+10^c+1`, `s_10(n^4) ≠ 4` (sharp family) | Minimal 5-prime cover on (Z/24Z)^3 (13,824 ordered cells) + secondary 9-prime cover on (Z/72Z)^3 | `fourth_power_digit_sum4_prover.py` v1.0.2 (15/15 self-tests), `independent_auditor.py`, `proof_certificate_M24_P5.json` (cert SHA `bcbbe7cb...`), proof PDF+TEX, README. DOI 10.13140/RG.2.2.15610.73922 |
| 02 | `02_higher_powers_digit_sum_4/` | `s_10(n^k) ≠ 4` for all `3 ≤ k ≤ 18` + Galois classification of `α^4` over Q(√2,√3,√5) | Exact mod-9 dichotomy (3∤k) + 6 irredundant 3D torus covers for k ∈ {4,5,7,11,13,17} (21 Lucas primes, 155,565 cells) + Galois descent | `higher_powers_digit_sum4_prover.py` v1.0.0 (16/16), `independent_auditor.py`, `proof_certificate_higher_powers_s4.json` (`7243aabe...`), PDF+TEX. DOI 10.13140/RG.2.2.25047.92322 |
| 03 | `03_all_powers_digit_sum_4/` | **Base-10 complete closure: `s_10(n^k) ≠ 4` for ALL k ≥ 3** (sharp at k=2) | Laurent(2008)+Bugeaud(2002) ceiling K0(10)=7725 (7 branches closed for q ≥ 7727) + complete 3D torus registry, 973 primes 19 ≤ q ≤ 7723, 4,945 distinct Lucas primes | `all_powers_digit_sum4_verifier.py` v1.0.0 (15/15), `witnesses_19_7723_FINAL_973.csv` (SHA `6e142b8f...`), `independent_auditor_p03_v3.c`, `torus_inf_sieve_v1_1.c`, `torus_finisher_v2.c`, `torus_ultra_finisher_v3.c`, `merge_witnesses.py`, `clean_room_audit_log_973.txt` (973/973 PASSED, 17,458.92s), cert `d515013c...`. DOI 10.13140/RG.2.2.14313.12641 |
| 04 | `04_duodecimal_all_powers_digit_sum_4/` | **Base-12 complete closure: `n^k ≠ 12^a+12^b+12^c+12^d`, `s_12(n^k) ≠ 4` for ALL k ≥ 3** (sharp at k=2: 2²=4₁₂, 13²=121₁₂, 42²=1030₁₂, 145²=10201₁₂, 1729²=1002001₁₂) | Pillar I: (v2,v3) invariant `v2−2v3` kills all c=0 branches ∀k≥3 + mod-11 kills 5\|k + 12^c\|(y−1) kills Branch 4 ∀q≥7. Pillar II: irredundant 5-prime covers k=3 (M=18, {19,37,157,1801,80749}, 5,832 cells) & k=4 (M=8, {5,13,29,89,233}, 512 cells), 6,344 cells → 0 survivors. Pillar III: independence-free ceiling K0(12)=7367 (4\|12 ⇒ Bugeaud g=1, C=66.8 unconditional; Laurent Cor.2 Table 1 (m,C2)=(10,25.2)); SUM=0.999614744616<1 at q=7369, 60-digit. Pillar IV: 934-prime registry 7 ≤ q ≤ 7351, 4,752 entries / 4,749 distinct Lucas primes, 3 single-prime knockouts (q=47→659, q=353→4943, q=3061→477517) | `duodecimal_all_powers_digit_sum4_verifier.py` v1.0.1 (16/16 self-tests, 60-digit Decimal), `witnesses_B12_7_7351.csv` (SHA-256 `e3d4139b8655ded6a2669581e9ddc3e642117bbd8bce26cdd7653a390208cf38`), `proof_certificate_duodecimal_all_powers_s4.json` (internal cert SHA `a87405852c0fb0e3aad983f1facfaa9860152eb1fcf9f4042205b706e602df4a` = SHA-256 of canonical JSON body excluding the hash field — verified), `independent_auditor_p04_B12.c`, `torus_prover_B12_v1.c` (933/934 in 13,749.1s), `torus_B12_finish_6791.c` (q=6791, M=217312, 1,257.5s), `clean_room_audit_log_B12_934.txt` (SHA `c507f315...`, claims 934/934 PASSED 0 gaps 0 survivors 16,358.69s/4 threads), proof PDF+TEX, README. DOI 10.13140/RG.2.2.21915.30249 |

### PDF vs repo (Problem 04) — diff verdict

- `[REDACTED_SECRET:unix_home_path]/Downloads/duodecimal_all_powers_digit_sum4_proof.pdf` SHA-256 = `664205c33b996b80a4279dcb5e61f3d4544d7f4eb810280cd55eb2ea2cee7e8f`
- repo `04_duodecimal_all_powers_digit_sum_4/duodecimal_all_powers_digit_sum4_proof.pdf` SHA-256 = **identical** `664205c3...` → **byte-identical PDFs; `pdftotext -layout` outputs diff-clean (0 lines)**.
- Raw text saved to `duodecimal_pdf_t0.txt` (31,316 B, 466 lines).
- **Extraction caveat:** `pdftotext` flattens superscripts, e.g. tex `$12^7-1 = 11·659·4943$` renders as "127 − 1 = 11 · 659 · 4 943" in the text layer. The underlying identities are EXACT (verified: 12^7−1 = 35,831,807 = 11·659·4943, all three factors prime; 12^13−1 = 106,993,205,379,071 = 11·477,517·20,369,233, all factors prime; 659−1=2·7·47; 4943−1=2·7·353; 477517−1=2²·3·13·3061). Not a source defect — an extraction artifact to remember when diffing PDF text vs .tex.
- Cert-file SHA vs internal field: file SHA-256 = `1cceef1b...` ≠ internal `a8740585...` — **by design** (internal field = SHA-256 of `json.dumps(body, sort_keys=True)` with the `sha256_certificate` key removed; recomputation matches exactly). CSV SHA and audit-log SHA match their claimed values exactly.

## 2. SOP-10: all public repos of `Dr-Logvinovich` (19 total, all `isPrivate=false`)

Link DAG (author → repos → adjacency to number theory / this portal):

```
Dr-Logvinovich (ORCID 0009-0007-2040-6955, Kobrin BY)
├── solved-number-theory-problems  ★ TARGET — 4 digit-sum-4 problems (base 10 ×3, base 12 ×1)
├── klein-v4-mirror-primes         ★★ ADJACENT NT — sparse binary prime architectures (Logvinovich & Perez):
│                                    14 deterministic modes, 11 Level-A theorems, 41/41 Zero-RNG C99/GMP
│                                    self-tests, 18 proven records up to 2,007-digit carry-free Goldbach
│                                    on 2^6665; Pocklington/Morrison/Proth/Riesel cubic-band certificates,
│                                    covering-system "dead-floor" theorems, 2-adic shielding, OEIS A080790/A002487.
│                                    → same machinery family as BBM "perfect powers with few binary digits"
│                                      and the torus/covering-system method of Problems 01–04.
├── round-square                   ★ ADJACENT (formal methods) — Lean 4 zero-axiom proof
│                                    (RoundSquare_v21.lean, 224 print-axioms checks) of a "Yang–Mills mass-gap
│                                    incompatibility" theorem on R^4 + spectral gap on S^4×T^3; Zenodo DOIs.
│                                    Physics-flavored, NOT number theory; but it is the author's Lean 4
│                                    infrastructure (relevant because solved-number-theory-problems
│                                    advertises Lean 4 yet ships no .lean files).
├── IT3-Solar-System-Quantum-Architecture  · mentions Q(√2,√3,√5) number field (same field as Problem 02's
│                                    Galois classification) + MPCORB audit; HTML. Mildly adjacent.
├── IT3-Topological-Periodic-Matrix         · periodic-table topology (Z=172 ceiling), PyQt6. Not NT.
├── codon-torus-syntax                      · genomics (100 RefSeq genomes, codon torus T_4^3, Klein V4)
├── gnathostome-v4-codon-torus             · genomics (541 jawed vertebrates)
├── hiv-codon-torus                         · genomics (HIV-1 lentiviruses)
├── human-t2t-torus-atlas                   · genomics (T2T-CHM13v2.0, 24 chromosomes)
├── keto-amino-codon-diode                  · genomics (genetic code diode, ClinVar)
├── klein-sex-mirror-audit                  · genomics (25 human chromosomes)
├── klein-v4-dna-archive-and-forensics      · genomics (DNA archives, SARS-CoV-2 forensics)
├── longevity-codon-torus                   · genomics (longevity, ancient DNA)
├── mito-torus-atlas                        · genomics (chrM atlas)
├── mito-torus-atlas-part2                  · genomics (chrM part 2)
├── onco-codon-torus                        · genomics (TCGA cancers)
├── ribo-triframe-mrna-compiler             · genomics (mRNA compiler)
├── toric-v4-dna-storage                    · genomics (DNA storage)
└── virome-oncogenomics-torus               · genomics (viral mimicry)
```

**SOP-10 verdict:** 19/19 public repos enumerated. Only `solved-number-theory-problems` is pure number theory; `klein-v4-mirror-primes` is the one genuinely adjacent NT portal (binary-digit primes, covering systems, carry-free Goldbach — direct conceptual overlap with the digit-sum/torus program and with BBM-style few-digit perfect powers); `round-square` supplies Lean 4 formal-proof infrastructure; `IT3-Solar-System-Quantum-Architecture` reuses the Q(√2,√3,√5) field. The remaining 15 are Klein-V4 codon-torus genomics repos (same author's zero-RNG verification style, different domain). No additional hidden number-theory portals found.

## 3. Problem 04 claim catalog (what the independent audit must re-derive)

1. **Pillar I:** (a) s_12(N)=4 ⇒ N = 12^a+12^b+12^c+12^d (repetition allowed); (b) v2−2v3 invariant ∈ {2,1,−2} for the three c'=0 branches, 0 for c'≥1 ⇒ c'≥1, k|d, y=|n|/12^{d/k}, gcd(y,12)=1, y≥2; (c) mod 11: {r^5 mod 11}={0,1,10}, 4 ∉ ⇒ 5∤k necessary; (d) prime q≥7: 12^c|(y−1) via x→x^q automorphism on (Z/4^c)×,(Z/3^c)× (gcd(q,φ)=1), y≥12^c+1≥13; Branch 4 dead since (12^a+1)^7 > 3·12^a+1.
2. **Pillar II:** k=3 cover {19,37,157,1801,80749} on (Z/18Z)^3: 5,832 ordered cells → 0 survivors (0 retained as cube), drop-one survivors {19:48, 37:102, 157:69, 1801:36, 80749:12}; k=4 cover {5,13,29,89,233} on (Z/8Z)^3: 512 cells → 0, drop-one = 12 each; all p ≡ 1 mod k, ord_p(12) | M (orders ∈ {6,9,18} / {2,4,8}); Lucas generators {19:2, 37:2, 157:5, 1801:11, 80749:2, 5:2, 13:2, 29:2, 89:3, 233:3}.
3. **Pillar III:** θ12(q) = log3/(q·log13−log4) + (25.2·log12/q)·(1+log4/(q·log13−log4))·max{log(2q/log12)+0.38, 10}²; θ12(7369) < 0.849892; Branch-5 b/a < (1/q)(1+log4/(q·log13−log4)) < 0.000136, sum < 0.850028; Bugeaud m=12^c, g=1, C=66.8: ν_{12^c}(y^q−(12^c+1)) ≤ 66.8/(c·log12)^4 · M_c(q)² · log y · log(12^c+1); β1(7369) < 0.149723 (c=1), β2(7369) < 0.145384 (c≥2, max at c=2); sums: c=1 → 0.999614744616 < 1, c≥2 → 0.995274959944 < 1; switch points: H crosses 10 between q=18715/18716; M̃1 crosses 4·log12 between 11285/11286 (paper, (q+1)-version; verifier asserts q-version at 11286/11287 — minor internal inconsistency, both hold); q_crit = 226,726,090 with c≥2 large-q bound < 4.73e-6 < 1e-5; monotonicity checkpoints q ∈ {7369, 10^4, 1.5·10^4, 5·10^4, 10^5, 10^6, 10^8, 10^12} all sum < 1; no primes in (7351, 7369); 7351 and 7369 both prime.
4. **Pillar IV:** CSV SHA-256 `e3d4139b...`; 934 rows = exactly the primes in [7,7351]; 4,752 entries / 4,749 distinct; every p > 3 with q | p−1; M = lcm(ord_p(12)); min p = 23 (q=11), max p = 5,248,816,753 (q=6961, isqrt 72,448); max M = 7,281,414,000 (q=6421); histogram {1:3, 3:64, 4:410, 5:202, 6:103, 7:51, 8:47, 9:25, 10:11, 11:8, 12:6, 13:2, 14:1, 21:1} (min 1, median 4, mean 5.09, max 21); single-prime rows exactly q ∈ {47,353,3061} with (p, ord) = (659,7), (4943,7), (477517,13); double-appearance primes exactly {659, 4943, 477517} (4,752 = 4,749 + 3); Remark 1 identities 12^7−1 = 11·659·4943, 12^13−1 = 11·477517·20369233; direct 0-survivor checks for the 3 single-prime knockouts; progressive-lifting (Lemma 2) spot audits for q ∈ {7,11,13,17,19,23,29,43}; clean-room C11 log claims 934/934 PASSED.
5. **Case-division soundness:** every k ≥ 3 has 3|k, 4|k, 5|k, or a prime divisor q ≥ 7; exponent-divisor reduction (d|k and no solution for exponent d ⇒ none for k) via n^k = (n^{k/d})^d.
6. **Sharpness (k=2):** s_12(n²)=4 for n ∈ {2, 13, 42, 145, 1729}.

## 4. Files harvested to this directory

- `duodecimal_pdf_t0.txt` — raw pdftotext -layout of the Downloads PDF (31,316 B).
- `logvinovich_repo/` — full clone (15 commits, main only).
- `LOGVINOVICH_REPO_INVENTORY.md` — this file.
- (pending) `verify_duodecimal_audit.py` — zero-shared-code exact audit.
- (pending) `DUODECIMAL_LOGVINOVICH_T0_REPORT.md`, `DUODECIMAL_LOGVINOVICH_RECEIPT.md`.
