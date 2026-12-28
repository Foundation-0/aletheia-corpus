# Flash Audit Verdict — Exact MatMul Circuits + Two-Buffer Tile Scheduler (blinded)
Independent adversarial re-verification. Zero GPU, read-only source tree; builds ran in an isolated
temp copy (removed after audit); source re-verified intact (76/76) post-audit. Blinded report.
1. Manifest & integrity — PASS. `sha256sum -c SHA256SUMS`: 76/76 OK. Zero extra/unverified files
   (only SHA256SUMS itself unlisted), zero __pycache__/.pyc, zero /home/ paths, zero secrets.
2. Clean rebuild & exact reproduction — PASS. In the isolated copy: verify.sh (full, incl. Lean),
   search.sh, offline.sh all exit 0; regenerated artifacts byte-identical (cmp) to results/.
   A from-scratch Python parser independently re-verified all 14 circuits (Brent equations on every
   basis triple), counts matching README exactly: 3x3 int 23/55, 2x4x4 26/81, 3x4x4 38/122, 4x4 int
   49/155, 4x4 dyadic 48/200 + 4 halvings, 4x4 F2 47/177, 47/169, 47/166, symmetric 32/152, 32/121,
   30/186. A from-scratch re-implementation of the 32-bank scheduler confirmed: zero read/write
   replays for stride-13 and XOR layouts on all 5 shapes x 2 packings; 128x64 pack-8 finish 1,830
   (stride-13/XOR) vs 3,622 (linear) vs 2,342 (raw golden-angle); 450 profiles; zero consumer
   bubbles when fetch fits compute; slow-latency bubbles (12,992). Offline CPU assembly: 18
   instances, zero spills (no GPU used, as claimed).
3. Adversarial tamper & negative tests — PASS. Sign flip, addition-gate corruption, and output-tap
   corruption in circuit files each trigger an explicit runtime_error abort (exit 134) under -O3.
   Bank-schedule tamper (stride 13 to 12) triggers an invariant failure (exit 2); even stride is
   rejected by validation; a one-coefficient tamper in the Lean module makes lake build --wfail
   fail. Zero bare assert() in sources; all checks are throwing require/check, immune to NDEBUG.
4. Lean 4.37.1 fresh replay & axiom audit — PASS. lake build --wfail OK; fresh verbose checker
   replay passes for Circuits, Dial, Parity. `import Init` only; zero sorry, axiom, native_decide,
   Mathlib, admit. Axiom dependencies limited to propext, Classical.choice, Quot.sound; no sorryAx.
5. Claims honesty — PASS. Every README table row matches independently verified counts. The
   "177 vs 178" external baseline was spot-checked against the public issue tracker: confirmed
   (178 XORs for the released maps; 166 under a different basis). Docs disclaim world records,
   separate proven fixed-map minima (55, 155) from open global minima, state no GPU was run, label
   the laptop-GPU bank geometry a model assumption, and mark the mobile shader path uncompiled.
   SOURCES.md separates reproduced literature circuits (source SHA-256 + licenses) from locally
   improved counts and schedules. No overclaiming found.
6. Prose & privacy gate — FAIL. Scripted gate: all 4 markdown files PASS, 0 failures / 0 warnings;
   zero em dashes; zero /home/ paths in markdown. However: (a) SOURCES.md:42 cites an internal
   workspace path containing lowercase internal study slugs ("scratch/<sprint-slug>/...");
   (b) the internal study slug is embedded as identifiers across the package — uppercase macro
   prefixes in two src files and the shader header (also at HARDWARE.md:97), a shader kernel name,
   and the Lean package name in lakefile.toml / lake-manifest.json; (c) two markdown files contain
   .html anchor URLs (vendor doc links), against the zero-.html-links criterion.
7. Ship readiness & target — target confirmed, NOT ready to ship. Canonical target per the package's
   own integration docs: the silikernels kernel repository, cuda/ tree (sm_80/sm_86/sm_90);
   companion codec and load-control repos are secondary. Exact org handle not stated inside the
   package — confirm before push. Blockers: rename slug-derived identifiers, remove the internal
   path from SOURCES.md, replace .html anchor URLs. Advisories (disclosed in docs): shader path
   uncompiled (no SDK), codec bridge test needs an external repo (not run here), device bank
   geometry unverified, clock model omits issue/queue/cache costs.
OVERALL VERDICT: FAIL (6/7)
