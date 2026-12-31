# Fix receipt: quadratic beta bundle R1, all 10 findings closed and resealed
P1-1: opening claim scoped to metallic units beta^2=m*beta+1 (norm -1) in MANUSCRIPT.md and README.md,
  with the norm-+1 contrast (beta=phi^2, beta^2=3*beta-1; 0 and beta-2 both fixed in one class) in both.
P1-2: Schmidt 1980 and Ito & Rao 2005 (Proc. AMS 133, 953-964, DOI 10.1090/S0002-9939-04-07794-9, verified)
  credited at the domain criterion, attribution, and rational section; bijection and Smith count named elementary.
P2-1: conductor proof now covers p|f with p not dividing q (contributes factor 1 to f/gcd(f,B/q)).
P2-2: grid extended to odd h<=25 (f=75025=5^2*3001 tests v_p(f)>=2 and partial cancellation); witnesses
  (25,5)=(75025,4,15005,20), (25,25)=(75025,4,3001,100) match hand computation; rows 1,089->1,287.
P2-3: probe adds (m,q,n)=(1,4,3); new single-engine faults D/g->D and dropped cancellation, both caught.
P2-4: faults split into 18 count-changing and 12 endpoint-fixture trials; rows 2-7 verified fixture-only
  on the full grid with fixtures disabled (byte-identical reports in both engines).
P2-5: dedicated GuardReject in engines and mutator; 4 clean-mirror acceptances first; all 56 guard
  controls require the exact intended message.
P2-6: scanner requires parse_float and parse_constant=reject_float; sample updated, 2 negative controls
  added (source rejections 54->56).
P2-7: timeout control requires message "child deadline"; mutator limit raised to OUTER_SECONDS.
P2-8: harness failures exit 1 RUN-ERROR; runner exit 12 limited to the path/file/source stage only.
Verification: 3 modes (plain, -O, -W error) exit 0, empty stderr, identical stdout SHA-256
  172fdd1418a7d7767df3188a894a6cd3cbfc8e7b41de186ce0fa129bd535a2cc; RO 0444/0555 copy matched, removed.
Seal: manifest 8/8 SHA-256 LF-only; apros --dupes --strict 0 failures 0 warnings on README.md and
  MANUSCRIPT.md; PYCACHE=0; 9 files; no home paths, internal IDs, or vendor names.
Counts: fixed 2,880; conductor 1,287; report SHA-256 9f2e33ba919c4a6a5a49576d0eb696459e0766f06c8434ef556adbef355a45bd; 30 semantic (18 count + 12 endpoint), 34 certificate, 28 crash trials, crash_as_kill=0.
