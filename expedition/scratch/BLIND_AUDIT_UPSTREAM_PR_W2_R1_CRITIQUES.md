# Blinded External Panel Critiques (`AUDIT-UPSTREAM-PR-W2-R1`)

- **Date (UTC):** `2026-12-05T21:40Z`
- **Directive:** `council-upstream-w2` (`#6883`, `SOP-11` / `SOP-23` / `SOP-24` / `H4` Zero-Claude Tier-P1 Panel, `$0.00` push)
- **Blinded Prompt:** `$HOME/.cache/aletheia-snaps/upstream_w2_audit/r1/PROMPT_BLIND.md` (`40` L, `5,858 B`, `sha256:d56232388c91204c332e8610ad03795ed682dc0e834892bd3e264efb2b6d8e03`, `aletheia audit-check --safety-scan --include-host-hygiene PASS`)
- **Snapshot Manifest:** `$HOME/.cache/aletheia-snaps/upstream_w2_audit/r1/snap/MANIFEST.md` (`49` L, `3,902 B`, `sha256:65670e30a3bf235cb77f255f6d1480da0945bf60b518e117021fd4f86d57cebd`, `aletheia audit-check --safety-scan --include-host-hygiene PASS`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --cwd <ro-snap> --prompt PROMPT_BLIND.md --timeout 600` (`route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=315.4s`, `log=18,086 B` / `301 L` (`sha256:35cd0dec11f6bf7cf4a403490b1c2ab08989e72c4f9bdf2c7c769a3648d5019d`), `homing=ORBITING p_fail=0.20 score=+0.60`
- **Raw Verdict:** `HVM2`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|3`) | `lean-stochastic-thermodynamics`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|2`) | `ProbFormer_public`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|5`) | `nanocast`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|3`) | W1 Polish: `CLOSED` | Public Hygiene: `0|0|1`

````markdown
AUDIT RESULT — snapshot `snap/` (read-only, no execution performed)

VERDICTS
  HVM2                       P0 0 | P1 0 | P2 3   CLEAR_FOR_PI_SIGNOFF
  lean-stochastic-thermo     P0 0 | P1 0 | P2 2   CLEAR_FOR_PI_SIGNOFF
  ProbFormer_public          P0 0 | P1 0 | P2 5   CLEAR_FOR_PI_SIGNOFF
  nanocast                   P0 0 | P1 0 | P2 3   CLEAR_FOR_PI_SIGNOFF
  W1 polish (RSInfer, Kindelia)        closed (0 findings)
  Public hygiene             P0 0 | P1 0 | P2 1 (Kindelia draft H1)

No P0/P1 found. Everything below is non-blocking. Compile/pytest claims were
not reproduced (tooling forbidden in this audit); mathematical claims were
re-derived by hand, and the nanocast parameter count was recomputed exactly.

====================================================================
1. HVM2 (HigherOrderCO/HVM2)
====================================================================
R1 P1 closure: VERIFIED (both files)
  - guard before dlsym: src/run.c:709-712, src/run.cu:825-828. `dl == NULL`
    returns inject_io_err_type()/gnet_inject_io_err_type(); no dlsym(NULL).
  - symbol.buf: allocated at run.c:714 / run.cu:830, freed at run.c:719 /
    run.cu:835, i.e. before both the dlerror branch and func(...). No path
    after allocation escapes without free (readback_tup failure allocates
    nothing).
  - port type: IOError/Type (inject_io_err_type) on invalid/closed/OOB handle. Correct.
  - io_dl_open: run.c:664-667 / run.cu:777-781 test elem_len != 2 || tag != NUM
    before elem_buf[1]; str.buf freed at run.c:688 / run.cu:802 on the
    full-array path and at 678/792 on the dlopen-failure path. No leak.
  - book_init: DL_CLOSE -> io_dl_close in both (run.c:767, run.cu:880);
    run.cu signature now (GNet*, Port), matching FFn.func.
  - Run-off loops now bounded by FILE_POINTERS_LEN / DYLIBS_LEN (run.c:386,391,
    487,674; run.cu:500,505,603,788); readback_file/readback_dylib upper-bound
    checks present in both.
  - io_close: NUM check, idx<3 guard, slot cleared before fclose, errno returned
    (run.c:512-528; run.cu:628-644). No ferror-after-fclose, no use-after-free.

P2-1 (hardening) run.c:717-724 / run.cu:833-840: after a clean dlsym,
  `func` is not checked for NULL. glibc can return NULL with dlerror()==NULL
  for a symbol whose value is 0, then `func(...)` is a NULL call.
  Minimal fix: `if (func == NULL) return inject_io_err_str(net, "null symbol");`
  after the dlerror check (both files).

P2-2 (cosmetic parity) run.c:665-667 omits the stderr diagnostic that
  run.cu:779 prints for the io_dl_open tuple/type rejection. Draft claims
  parity only for readback_file/io_dl_close, so no false claim; add the same
  fprintf for symmetry.

P2-3 (documented trade-off) run.c:742-748 / run.cu:858-864: the DYLIBS slot is
  NULLed before dlclose; if dlclose fails the handle is unrecoverable and
  leaks. Draft states the clear-before-close intent explicitly, so this is
  accepted behaviour, not a claim error.

Draft accuracy: HVM2_PR_DRAFT.md matches the code. Checked each count:
  sizeof(FILE_POINTERS)=2048 bytes vs 256 slots (8x), 253 user slots 3..255,
  256 dylib slots 0..255, dlsym(NULL)->RTLD_DEFAULT, and the verification
  bullets (harness scoped to run.c; run-cu not executed) are consistent and
  honestly scoped. Tone is factual, no blame, no internal IDs.

====================================================================
2. lean-stochastic-thermodynamics
====================================================================
R1 P1 closure: VERIFIED — no remaining claim that TURBound/TURStatement is
unproved anywhere.
  - lean/StochasticThermodynamics.lean:115-120 (TURBound docstring),
    124-142 (TURStatement docstring, "this file does not prove" now applies
    only to FluctuationStatement at 146-159), 218-223, 232-237 (algebra
    theorems), 585-586, 643-644. All "no theorem proves TURBound" text is gone.
  - README.md:8, 38-39, 44-45, 49, 61, 66: scope is consistently "3-state
    unicyclic proved; general multi-cycle open".
  - GAP.md:5 (G1) replaced the old "No theorem proves TURBound" sentence;
    G8:12 and Non-claims:16-18 agree.

Mathematics re-derived (not compiled):
  - Kirchhoff weights t0..t2 (L389-395) are exactly the in-tree sums for
    p0:0->1, p1:1->2, p2:2->0, q0:1->0, q1:2->1, q2:0->2; verified against
    enumeration.
  - steadyCurrent = (p0p1p2 - q0q1q2)/Z (L438-439) equals F_i-B_i on all three
    edges: expanded numerator p0*t0 - q0*t1 = p0p1p2 - q0q1q2. Verified.
  - master_equation_stationary (L460-465) is exactly (in - out) per state and
    is proved by reducing each edge current to J. Sound, not vacuous.
  - diffusionVar (L531-533) checked numerically by hand at three rate sets
    (all-ones: 2/9; p=(2,2,2),q=1: 1/3; p=(2,3,5),q=1: 0.44786) against
    sum_e (F_e+B_e)c_e^2 using c0..c2 (L519-521): agreement to 5 digits in all
    three, and sum c_i = 1 exactly. This is Koza's 2D; the symmetric case
    (2/9) equals the exact variance rate of the cycle current.
  - turBound (L587-622) is the standard chain: entropyTerm_ge_sq_div gives
    2J^2/(F+B) <= sigma_e, summation gives 2J^2*sum 1/a <= sigma; weighted
    Cauchy-Schwarz gives 1 <= 2D*sum 1/a; multiply. No step assumes what it
    proves; hv is strict positivity from diffusionVar_pos, so no division by
    zero or vacuity.
  - turStatement (L645-648) instantiates tur_ratio_form with sigma>0 (from
    entropyRate_pos under hJ), v>0, m!=0. Statement form matches.
  - toOffDiagFluxData F_pos/B_pos bullet order (L485-500) matches the
    fin_cases order (0,1),(0,2),(1,0),(1,2),(2,0),(2,1) — checked, correct.
  - `push Not` at L175 and L325 is the right v4.36 spelling; the branches then
    use x<y / y<x as needed.

P2-1 (semantic wording) lean:128-129, 530-533 and README:45 call v the
  "current variance", but diffusionVar is 2D, the asymptotic variance *rate*
  (Var(J_T)/T). The inequality proved is the correct steady-state TUR
  (sigma*2D >= 2J^2), so this is prose only. Minimal fix: say "current
  variance rate (2D)" once in the TURBound docstring.

P2-2 (convention) entropyTerm_diag_zero (L269-276) and h00 (L512) are
  load-bearing on Lean's totalized 0/0 = 0 and Real.log 0 = 0 for the
  F i i = B i i = 0 case. True along the diagonal, but it is a Lean
  convention, not the analytic zero-flux limit that GAP.md:9 (G5) keeps open.
  Suggestion: one clause in the docstring noting the totalized-division
  convention.

Draft accuracy: title, the G8/G1 split, the 12 theorems (6 old + 6 new:
offDiagEntropyProduction_nonneg, entropyTerm_ge_sq_div,
master_equation_stationary, offDiagEntropyProduction_eq_two_mul_entropyRate,
turBound, turStatement) and the push Not change all match the patch exactly.
Scope language ("OffDiagFluxData still requires 0 < F i j for every i != j")
is accurate.

====================================================================
3. ProbFormer_public
====================================================================
Math of _query_key_attention_variance / _query_key_attention_cov: CORRECT
(first order), re-derived symbolically:
  Let a_ij = softmax, delta a_ij = a_ij (delta s_ij - sum_m a_im delta s_im),
  delta s_ij = scale q_i.delta k_j. With per-key independent key noise
  Cov(delta k_j, delta k_j') = kv_j [j=j'],
    Cov(u_j,u_j') = z_j [j=j'] - a_j z_j - a_j' z_j' + sum_m a_m^2 z_m,
    z_j = scale^2 sum_d q_id^2 kv_jd  (code: zk).
  Multiplying by v_j v_j' a_j a_j' and summing gives exactly
    sum_j w_j (v_j - m_i)^2,  w_j = a_ij^2 z_j,  m_i = sum_j a_ij v_j,
  which is the code's `wk @ v0^2 - 2 m0 (wk @ v0) + m0^2 sum(wk)` with
  v0 = v - mean(v), m0 = a@v0. Factor of scale, d_h^{-1/2}, and the diagonal
  vs per-key split are all right. Constant V gives v0 = 0 -> exactly 0.0
  (with vv = 0), and v_j -> v_j + c cancels exactly in exact arithmetic
  (fp32 leaves ~1e-6 residue for c = 50, matching the test tolerance).
  Query Jacobian: J_q = scale (sum_j a v0 (x) k0 - m0 (x) kbar)
  = scale sum_j a_ij (v_j - m_i) k_j^T exactly, and Var = sum J_q^2 qv. Correct.
  Cov: cov_k = sum_j wkcov_j (vc_j - mc0)(vu_j - mu0) with
  wkcov = ac*au*scale^2*(qc*qu)@kcov^T; the four terms at diagonal.py:242-247
  are exactly that expansion (the -mc0/-mu0 assignment looks swapped but is
  symmetric, so the sum is identical). cov_q = sum jq_c jq_u qcov. Correct.
  No negative artifacts (clamp_min(0), _cov bound), no shape/dtype/device
  mismatch found: qv.unsqueeze(-2) broadcasts (q,dv,dk) against (q,1,dk);
  reference=True only reduces head_chunk 4->1, which is exactly equivalent.
Integration: sd3.py:126 call signature unchanged; the 15-tuple order and the
chunk indices (0,3,6,9,12) still select q/v rows correctly; flux.py:167-170
passes (q,k,value,qv,kv,vv,chunk,reference) in signature order. img_diversify
L164-166 now matches candidate_seed's (seed,self.seed,step,tag,index) slot
usage; keys are colon-delimited so (seed,self.seed,step) tuples cannot
collide, token vs statistics tags differ, and every generator is a private
CPU Generator, so determinism per image seed holds and nothing touches the
sampler RNG.

P2-1 (stale doc) backbones/flux.py:1-5 still says the descriptor "omits ...
  QK ... covariance", which now misdescribes the new per-key QK term (the
  operator includes QK propagation and still omits only the Q-K cross
  covariance and cross-channel/token terms supported). Minimal fix: update
  that sentence.

P2-2 (dead code) moments/diagonal.py:210-217 `_softmax_var` / `_softmax_cov`
  are now unused by any caller or test (flux.py no longer imports them).
  Delete or mark deprecated so the old (buggy) rule cannot be reintroduced.

P2-3 (vacuous test) tests/test_probformer.py:309-310:
  `if "diffusers" not in sys.modules: assert "diffusers" not in sys.modules`
  can never fail. Assert before importing any probformer submodule (or use
  `pytest.importorskip` semantics) to make the lazy-import claim real.

P2-4 (naming) img_diversify.py:164 passes self.seed into the parameter named
  `step` (noise.py:5 signature `auxiliary_seed(seed, step, inner, kind)`),
  whereas img_refine.py:146 puts self.seed in the first slot. Correct today,
  but keyword arguments would remove the trap.

P2-5 (claim scope) GainCache only reclaims an expired tile when the *same*
  key is looked up again (flux.py:52-54). A dead weight that is never
  re-requested (or a weight mutated in place, i.e. new _version) stays counted
  in self.bytes until LRU eviction. Bounded by the cache limit, so not a leak
  in the strict sense, but "prevents self.bytes leakage" is narrower than it
  reads; eviction of dead entries (or a weakref callback) would close it.

Draft accuracy: item 1 reproduces the code's decomposition exactly (including
the J^Q = d_h^{-1/2} sum a (v-m) k^T formula); 6 tests exist and match the
described coverage; GainCache item describes the actual id-reuse overwrite
bug (old code added bytes without subtracting). The 32.02x/156.81x and
0.9975x/1.88% figures are receipt-attested only (test bounds are 0.96-1.04 /
5%, so the numbers are not independently checkable here).

====================================================================
4. nanocast
====================================================================
5 asserts replaced, and no bare assert remains in any runtime src file
  (checked all eight: gfs_snapshot 105/110/159, data_prep 175, model 150;
  train.py, eval_wb2.py, export_onnx.py, physics.py, checkpoint.py contain
  none). Messages are informative and the raise happens on the same branch as
  the old assert, so valid paths are unchanged.

Checkpoint compatibility: PRESERVED, bit-for-bit.
  - No new Parameter/Buffer; self.lat_pad_mode is a plain str attribute, so
    state_dict keys/shapes are identical (strict load proves it in the test).
  - Init path is untouched when diag_bias_init == 0.0 (model.py:187-189 skips
    the fill; both nn.init.zeros_ calls unchanged, no extra RNG draws), so
    initialized values are identical.
  - Forward path is untouched at the default: model.py:203-207 takes the same
    F.pad(..., mode="replicate") branch, and the crop at :224-225 is unchanged.
  - sphere_pad_v2 was refactored to delegate to sphere_pad_lat(x,p,p); for
    p=1 it yields the identical rows (x[1], x[h-2]) and identical lon wrap, so
    the stem/conv path is bit-identical.

sphere_pad_lat geometry: correct.
  - North: row i in [1..pad_top], emitted top-down as x[pad_top]..x[1] so the
    topmost pad row is the mirror of the farthest row; reflection across the
    pole maps lat 90-k*d to 90+k*d. South: x[h-2] first, then h-3, etc.
  - Longitude roll uses half = w//2 on the mirrored rows only, exactly 180 deg
    for even w; all indices are non-negative slices (ONNX/WebGPU safe, loop
    unrolled at trace time).
  - pad_top == 0 and pad_bot == 0 both handled (early return, empty lists).

Parameter count: RECOMPUTED EXACTLY. For g2_40m_v2 (dims 64/160/320/512,
blocks 1/2/3/2, 6 attention blocks, bn, c_prog=44, two_step):
  stem 54,208; enc 74,048+923,200+5,534,400+9,442,304; downs 41,120+205,120+
  655,872; bot_pos 245,760; bot_attn 15,771,648; ups 357,920; dec 6,531,648;
  head 26,093  =>  39,863,341. Matches test L42 and the draft.
  softplus(0) = ln 2 = 0.6931, and the zero-weight head makes next_prog==x_prog
  exactly, as the test asserts.

P2-1 (edge case) model.py:18-32: if pad_top > img_h (only possible for a
  synthetic img_h < 3 with div=8), x[i:i+1] yields a zero-height row instead
  of raising; the result has the wrong padded height and the crop at 224-225
  silently misaligns. Minimal fix: raise ValueError when pad_top > img_h or
  pad_bot > img_h (or when w is odd, since half*2 != w).

P2-2 (plumbing) train.py:263-266, export_onnx.py:38-40 and eval_wb2.py:71-74
  never pass lat_pad_mode/diag_bias_init, and train.py stores vars(args) in the
  checkpoint. Consequence: the new mode can only be selected by calling
  build_model directly, and a model built with "spherical" would be exported/
  evaluated with "replicate" padding (no error, wrong numbers). The draft's
  "new training runs can opt into lat_pad_mode='spherical'" overstates what the
  shipped scripts expose. Fix: add the two arguments to train.py (and write
  them into args), then read them in export_onnx.py/eval_wb2.py.

P2-3 (test-claim) draft L22 says the tests cover "all 5 ValueError/RuntimeError
  guards"; the tests actually cover 4 of the 5 replaced asserts (grid, NaN,
  data_prep grid, divisibility) plus the new lat_pad_mode guard. The
  subsampled-shape guard at gfs_snapshot.py:110-111 is untested. Either add
  the case (a 361x720 payload that subsamples oddly) or say "the replaced
  guards exercised in CI". Note also that the audit brief's `create_model`
  does not exist; the factory is build_model.

Draft accuracy otherwise: assert inventory, -O rationale, replicate-vs-
spherical description (pad_top=3/pad_bot=4, 121->128), softplus note, param
count and mocked eccodes/xarray tests all match the patch.

====================================================================
5. W1 polish + public hygiene
====================================================================
RSInfer: CLOSED.
  - Count: the patch adds 9 new CASES (4 mutable_global, 5 graph_outside_plan)
    plus 1 new negative function test_immutable_tuple_constants_and_unrelated_
    local_calls_pass -> "9 positive and 1 negative" (RSInfer_PR_DRAFT.md:23) is
    now exact, and the old flat "10" is gone.
  - EOF blank line: context/RSInfer/tests/units/core/test_manifest.py ends at
    line 171 on the final assert, and RSInfer.patch ends at line 223 on that
    same content line; no trailing empty line remains in either.
  - Code spot-check: paired unpacking, starred-target => always_mutable,
    walrus recursion in _mutable, and fixed-point alias tracking (with scope
    isolation via _walk_scope_nodes) all behave as the draft describes.
Kindelia: CLOSED. L10 and L14 now say `Cargo.toml` on the `legacy` branch, and
the title/body ask for confirmation respectfully.

Hygiene scan of all 12 public artifacts (HVM2 patch+draft, lean patch+draft,
RSInfer patch+draft, Kindelia, ByTheirOwnMaking patch+draft, ProbFormer
patch+draft, nanocast patch+draft):
  - 0 raw home paths (/home/, /Users/, $HOME, C:\...), 0 usernames, 0
    secrets/tokens, 0 AUDIT-/SOP-/EXP- IDs, 0 receipt/process references.
  - Tone is factual and contributor-respectful in every draft (no blame, no
    "obviously wrong"), and each draft's verification section honestly scopes
    what was not run (GPU run-cu, onnxruntime/S3/WB2, GPU checkpoints).
  - W1-P2 (hygiene), upstream_prs_w1/kindelia_Kindelia_ISSUE_DRAFT.md:1: the
    draft H1 carries the internal gate label "(Gate-0 License Clarification)".
    It is not in the posted Title or Body, but the file itself is a public
    artifact. Minimal fix: "# Issue Draft: kindelia/Kindelia (license
    clarification)".
  - Pre-existing upstream text only (not introduced here, no action needed):
    the lean module docstring L48-51 and README:94 still point at
    "the expansion run workspace, file evidence/audit-v7.txt".

====================================================================
Bottom line
====================================================================
All four Wave-1/Wave-2 targets are CLEAR_FOR_PI_SIGNOFF: every Round-1 P1 is
closed in code and in prose, the ProbFormer Q+K operator is the exact
first-order delta-method result (including the paired CFG cross term) and
vanishes exactly on constant V, the nanocast defaults are bit-identical for
pretrained checkpoints and the 39,863,341 count is exact, and the Lean 3-state
TUR chain is sound. The 14 P2 items are polish: 3 in HVM2 (NULL-symbol call,
one missing diagnostic, documented dlclose trade-off), 2 in Lean (v = 2D
wording, totalized 0/0 note), 5 in ProbFormer (stale docstring, dead helpers,
vacuous test, seed-slot naming, cache-reclaim scope), 3 in nanocast
(pad>img_h, train/export plumbing, guard-count claim), and 1 hygiene (Gate-0
label).

session_id: local-c7964de7c181cfee214685c4ecbc38446edda91a10c4d4853c9191735431f5cd
````

---

## Panel B — `vibe` (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --cwd <ro-snap> --prompt PROMPT_BLIND.md --timeout 480` (`--enabled-tools read_file`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=113.6s`, `69` JSON msgs, `13` assistant text turns, `raw_log=460,115 B` (`sha256:7cb29774801005c423e989d6bb3bdde465c028f72c3f10a060bcad546ebe7d27`), `extracted=4,595 B` / `31 L` (`sha256:1db93fa70ac05643af46ce5c74a8d97f1ae3fe8b39654dbec168573a5aa7245b`), `homing=ORBITING p_fail=0.20 score=+0.61`
- **Raw Verdict:** `HVM2`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|1`) | `lean-stochastic-thermodynamics`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|0`) | `ProbFormer_public`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|0`) | `nanocast`: `CLEAR_FOR_PI_SIGNOFF` (`0|0|0`) | W1 Polish & Hygiene: `CLEAR` (`0|0|0`)

````markdown
All files read and cross-checked. Here is the audit report.

# Pre-Signoff Audit Report

## 1. Verdicts

| Target | P0 | P1 | P2 | Verdict |
|---|---|---|---|---|
| HVM2 | 0 | 0 | 1 | CLEAR_FOR_PI_SIGNOFF |
| lean-stochastic-thermodynamics | 0 | 0 | 0 | CLEAR_FOR_PI_SIGNOFF |
| ProbFormer_public | 0 | 0 | 0 | CLEAR_FOR_PI_SIGNOFF |
| nanocast | 0 | 0 | 0 | CLEAR_FOR_PI_SIGNOFF |
| W1 polish & hygiene | 0 | 0 | 0 | CLEAR |

## 2. Itemized findings

**HVM2** — R1 P1 closure verified in both `context/HVM2/src/run.c` (L703-720, L663-694) and `src/run.cu` (L817-838, L776-805):
- `io_dl_call`: `dl == NULL` guard precedes `dlsym` in both files (run.c L710-712, run.cu L826-828); `free(symbol.buf)` sits after `dlerror()` on both error and success paths; returns `inject_io_err_type` — no `dlsym(NULL)`/`RTLD_DEFAULT` possible.
- `io_dl_open`: `tup.elem_len != 2 || get_tag(tup.elem_buf[1]) != NUM` checked before reading `lazy`; `str.buf` freed on dlopen-fail, dlopen-success, and full-table paths.
- `io_close`/`io_dl_close` clear the slot before closing (no double-close), guard `idx` bounds, reject fds 0-2; `book_init` wires `DL_CLOSE → io_dl_close` in both files; loop bounds use `FILE_POINTERS_LEN`/`DYLIBS_LEN`.
- P2 (non-blocking): `run.c` `io_dl_open` omits the stderr diagnostic line that `run.cu` has (`io_dl_open: expected (String, Num) 2-tuple`) — cosmetic parity only; the PR draft's parity claim covers `readback_file`/`io_dl_close`, which do match.
- `HVM2_PR_DRAFT.md` accurately describes every hunk and its verification claims; tone respectful.

**lean-stochastic-thermodynamics** — no docstring in `StochasticThermodynamics.lean`, `README.md`, or `GAP.md` still claims `TURBound`/`TURStatement` is unproved; all now state 3-state unicyclic rings are proved (`Unicyclic3Rates.turBound`/`turStatement`) while general multi-cycle graphs remain open (G1/G4). `push_neg` → `push Not` applied at both sites. Math spot-check: Kirchhoff weights `t₀..t₂`, edge-current equalities, `diffusion_martingale_eq`, and the TUR chain (`entropyTerm_ge_sq_div` → `cauchy_schwarz_three` → `turBound`) are algebraically consistent; 12 `#print axioms` lines match README's "twelve" claim. PR draft matches the patch.

**ProbFormer_public** — delta-method math in `_query_key_attention_variance`/`_query_key_attention_cov` (diagonal.py L220-251) is exact to first order: centering `v`/`k` by their key-mean is valid because `Σⱼ aᵢⱼ = 1` (partition of unity), so constant `V` gives `v0 = 0` → variance exactly `0.0`, shift-invariance under `vⱼ ↦ vⱼ + c` holds, `clamp_min(0)` on `var_k` guards negative artifacts, `scale = d_h^{-1/2}` factors and the paired CFG `cov_q = Σ_d jq_c·jq_u·qcov_d` are correct. `attention_variance` (flux.py L152-176) integrates it identically to `attention_moments_eager`; sd3.py call site (L126) is signature-compatible. `img_diversify.py` L164-166 now passes `self.seed` into `auxiliary_seed(self.token_seed, self.seed, step, "flux-diversity-token")` — matches the `candidate_seed` pattern (both 0) with a distinct `kind` string, so no collision with `img_refine.py` and determinism preserved. `GainCache.linear` (flux.py L52-55) pops the stale weakref entry and subtracts its bytes before reinserting — no leak, no KeyError. Lazy `__getattr__` in `__init__.py` has no circular import; `__all__` intact. PR draft claims match the patch.

**nanocast** — all 5 bare asserts replaced with `ValueError`/`RuntimeError` (gfs_snapshot.py L106/L111/L160, data_prep.py L176, model.py `img_w % div`); no remaining bare `assert` in any runtime `src/` file (physics.py, train.py, eval_wb2.py, export_onnx.py, checkpoint.py all clean). `sphere_pad_lat` (model.py L18-34) uses only positive indices, correct 180° roll (`w//2`) at both poles, handles `pad_top == 0`/`pad_bot == 0`; defaults `lat_pad_mode="replicate"` + `diag_bias_init=0.0` preserve state_dict keys, init values, and forward outputs bit-for-bit (test asserts `torch.equal` after `load_state_dict`). `softplus(0) ≈ 0.6931` note and `39,863,341` param count in the draft are accurate.

**W1 polish / hygiene** — RSInfer draft's "9 positive and 1 negative" matches the patch (9 CASES entries + 1 new test fn); patch has no trailing blank line; kindelia issue correctly cites `Cargo.toml` on the `legacy` branch and is respectful. No raw home paths, secrets, internal IDs, or disrespectful tone anywhere in `upstream_prs_w1/*` or `upstream_prs_w2/*` (internal receipt file excluded as instructed).

No blocking findings; all four Wave targets are clear for PI signoff.
````
