# Aletheia as an MDE (`aletheia-mde/v0.1`): Exact Typed Architecture, Composable Stacking Theorems, and Bidirectional Symbiosis

**Arm 3 Deliverable — Wave 2 Symbiosis**  
**Scope:** Bidirectional exact-operator synthesis across `Foundation-0/aletheia`, `Moissanite-Labs/{MDE,weft,abios,[REDACTED_SECRET:private_org_ref],synmerit,ml-os,heedle,tokenpage}`, and `siliconcordat/{mde,exo,warp,weft,loom}`.  
**Oracle Classes:** `exact` (zero-float `int`/`Fraction` Bareiss congruence + zero-shared-code Faddeev–LeVerrier/Descartes dual oracle + deterministic `zone-canon-v0` canonicalizer) + `anchor` (live upstream `abios/scripts/protean-sym2p/{sym-validate,sym2-validate}.py`, live `siliconcordat/warp` `verify_stack_division_free`, and `siliconcordat/mde#8` golden test vectors).  
**Novelty Assessment (Law 4):**
- **`N1`:** Canonical `zone-canon-v0` Aletheia-MDE manifest & L5 slot router (`aletheia-mde-manifest/v0.1`), Plane 1 causal audit lineage DAG (`AUDIT-XXX` transitions + `synmerit/koinos` independent-reviewer separation + Hard Veto #2 adjudication), live SYM-2P/1.0 & SYM-2P/2.0-rcp bridge validated by upstream `abios`, and exact cellular sheaf gluing over multi-MDE context zones.
- **`N2` (Exact Mathematical Contributions):**
  1. **Reduced Bareiss Integer Cholesky-Sum PSD Certificate + Constructive Integer Rejection Witness (`bareiss_gram_gate.py`):** Solves BOTH open challenges of `siliconcordat/warp#15` simultaneously — eliminating the $N^2$ Cauchy–Schwarz spectral tax ($16\times$ at $N=4$, $64\times$ at $N=8$ orthogonal MDEs) AND preventing `warp#15`'s naive rational LDL denominator blowup (`237` bits vs. `793` bits = `3.35x` smaller cert scale and `97`-bit max internal pivot on a dense $R=8$ 4-MDE stack), with zero-division multiplication-only PSD verification and exact integer counterexample vectors $x^T Q_{\mathrm{stack}}(s) x < 0$.
  2. **Haynsworth–Schur Exact Blind-Drift Certifier (`certify_heedle_blind_drift_haynsworth`, `SP-09`):** Replaces `Moissanite-Labs/heedle`'s float power iteration (`hidden_move`) with an exact zero-float, zero-pseudoinverse, zero-SVD integer inertia identity valid even when $G_{\mathrm{known}}$ is singular:
     $$\max_{\substack{J_{\mathrm{known}}\Delta W = 0 \\ \|\Delta W\|_F = 1}} \|J_{\mathrm{out}}\Delta W\|_2^2 \le \tau \;\Longleftrightarrow\; n_-\!\begin{pmatrix}-G_{\mathrm{known}} & G_{\mathrm{ko}} \\ G_{\mathrm{ok}} & \tau I - G_{\mathrm{out}}\end{pmatrix} = \operatorname{rank}(G_{\mathrm{known}}).$$
  3. **Higher-Moment Covert-Backdoor Gate for `Moissanite-Labs/MDE` Open Question Q3 (`certify_covert_rank_backdoor_gate`):** Constructively exhibits a dense Householder-rotated rank-3 covert perturbation $H = Q_{\mathrm{auth}} + P_{\mathrm{covert}}$ that evades BOTH norm-only `FixedRadixCertificate` bounds AND 2nd-moment `R_opt = 49/61 <= 1`, yet is deterministically caught in exact rational arithmetic by 4th-moment Stieltjes–Hankel `R_H4 = 904/573 = 1.577661 > 1`.

---

## 1. Honest Answer: Can Aletheia BE an MDE? (Zero Language Smuggling)

Inspecting the live repositories reveals **two distinct, complementary architectural planes** behind the acronym "MDE":

| Plane | Upstream Repos | Mechanism | Can Aletheia BE an MDE here? |
|---|---|---|---|
| **Plane 1 (Legible, Authoritative Text & Protocol Broker)** | `Moissanite-Labs/MDE` (`MEP v0.1`), `siliconcordat/mde` (L5 broker, `zone-manifest/v0.1`, `zone-canon-v0`), `siliconcordat/exo` (L4 router & approval gate), `Moissanite-Labs/abios` (SYM-2P), `Moissanite-Labs/synmerit` (`koinos/0.1`) | Deterministic hash-pinned manifests, causal revision DAGs, syntactic zone protection locks, independent review/dispute records, compact checkable wire packets | **YES — unconditionally, today.** Every law, gate, portal, audit transition, and verifier lock of Aletheia compiles cleanly into a Plane 1 MDE (`aletheia-mde-manifest/v0.1`) with bit-identical `zone-canon-v0` IDs and zero opaque state. |
| **Plane 2 (Compiled Weight-Space Adapters & Load-Time Gates)** | `siliconcordat/weft` (deterministic BetaEdit compiler, `weft-slab/v0.1`, GGUF LoRA), `siliconcordat/warp` (`warp-modeld` Stages 1–4), `Moissanite-Labs/MDE` (`dawe_gpatch`, W-MCP notes), `Moissanite-Labs/[REDACTED_SECRET:private_org_ref]` | Bounded low-rank weight deltas $(B, A)$ re-derivable from Plane 1 inputs, mounted only on self-hosted open-weights runtimes behind exact integer certificates & instant multi-bank rollback | **CONDITIONALLY YES — with a strict epistemic obstruction boundary.** Behavioral epistemic habits (portal re-entry prompts, steelmanning moves, negative-control generation, honest `not_shown` disclaimers) *can* be compiled into a disposable, re-derivable Plane 2 `aletheia-mde` adapter. **However, Aletheia's verification oracles (`int`/`Fraction`/Descartes/R4/R5) MUST NEVER be compiled into weights** — doing so violates Hard Vetoes #1, #3, #5 (`MDE/docs/ORIENTATION.md`) and Aletheia Law 3 (independent external tomography). |

Every valid `aletheia-mde-manifest/v0.1` enforces this boundary mechanically via two mandatory boolean locks:
`"plane1_authoritative": true` and `"plane2_oracle_compilation_forbidden": true` (plus per-zone `"allow_weight_oracle_compilation": false`).

---

## 2. Typed Aletheia-MDE Manifest & Slot Contract (`aletheia_mde/zone_canon.py`)

### 2.1 Exact `zone-canon-v0` Canonicalization (`siliconcordat/mde#8`)
To eliminate cross-language float-printing drift (`1e-05` in Python vs. `0.00001` in Rust, `mde#7`/`mde#8`), `aletheia_mde/zone_canon.py` implements the exact `zone-canon-v0` rule verbatim:
- Strict JSON parsing rejecting floats, `-0`, duplicate keys, `NaN`/`Infinity`, lone UTF-16 surrogates, and integers outside $[-(2^{53}-1), 2^{53}-1]$.
- Keys sorted by Unicode code-point order, zero whitespace, raw UTF-8 strings escaping only `"`, `\`, and control points `< 0x20`.
- All Layer 2 adapter scales represented strictly as dyadic integers `scales_num[domain] / 2^{scale_den_log2}` (default `scale_den_log2 = 10`, denominator `1024`).
- Verified against **all 7/7 accept vectors and 10/10 reject vectors** of `siliconcordat/mde#8` (`vectors/zone-canon-v0.json`).

### 2.2 Eight Epistemic Zones & Hard Veto #2 Slot Routing
Extending `siliconcordat/mde/schemas/zone-manifest.v0.1.json`, `aletheia-mde` defines 8 zones in strict precedence order:
`tomography_verifier > formal_proof > audit_ledger > condensed_packet > probe_code > portal_map > ui_module > prose`.

| Zone | `l1_bank_tag` | Default Dyadic Scales (`/1024`) | Mechanical Locks |
|---|---|---|---|
| `tomography_verifier` | `5` | `aletheia: 1024`, `formal-verification: 1024`, all UI/prose: `0` | Protected oracle paths, `forbid_bare_assert`, `forbid_float_in_exact_math`, `require_independent_verifier` |
| `formal_proof` | `3` | `aletheia: 1024`, `formal-verification: 1024`, all others: `0` | Protects axioms/SHAs, `data-eido-skip`, zero floats |
| `audit_ledger` | `6` | `aletheia: 1024`, all others: `0` | Immutable Gate 8 history, protected SHA digests |
| `condensed_packet` | `4` | All style/domain adapters `0` | Exact keys/digests protected; halts (`ContestedPreferenceError`) if exact claims lack `data-eido-skip` |
| `probe_code` | `1` | `aletheia: 512`, `siliquant-mde: 1024`, `physics-mde: 1024`, `formal-verification: 512` | `forbid_bare_assert`; Hard Veto #2 halts if `weft-eido` + exact specialist coexist without Plane 1 precedence |
| `portal_map` | `7` | `aletheia: 1024`, domain MDEs: `512` | Continuous Portal-Keeper loop, SHA protection |
| `ui_module` | `2` | `weft-eido: 1024`, `aletheia: 256` | Allows float64 rendering outside exact checkers |
| `prose` | `0` | `aletheia: 512` | General docs & reporting |

Canonical `zone-canon-v0` manifest digest of the default `aletheia-mde-manifest/v0.1`:
`sha256:0a856361adc4f1a0489b54407b3a79fe376a9e63cd8795878714c0ecc30aaba1` (any 1-bit change fails closed with `MANIFEST_ID_DRIFT`).

---

## 3. Plane 1 Causal Audit Lineage DAG (`aletheia_mde/lineage_dag.py`)

Combining `mep/revisions.py` (immutable causal heads), `siliconcordat/mde` (`evidence-bundle/v0.1`), and `Moissanite-Labs/synmerit` (`koinos/0.1` independent review & visible disagreement), `Plane1LineageDAG` encodes every Aletheia transition as a `zone-canon-v0` content-addressed record pinned to `manifest_id`:

1. **`PROPOSAL` $\to$ `AUDIT_VERDICT`:** Enforces `actor != parent.actor` (`SELF_AUDIT_FORBIDDEN` — Law 3 + `koinos` §2) and exact `target_sha256` match.
2. **Gate 8 Permanent Miss Preservation:** `AUDIT_VERDICT` with `FALSIFIED` or `PARTIAL/FRAGILE` is immutable; reusing an `audit_id` raises `DUPLICATE_AUDIT_ID`.
3. **Law 2 Steelman Transition (`STEELMAN_REPAIR`):** Must cite a `FALSIFIED` or `PARTIAL/FRAGILE` parent and produce a strictly new artifact `target_sha256` (`REPAIR_IDENTICAL_ARTIFACT` blocked).
4. **Gate 9 & R4 Enforcement:** `VERIFIED` requires `r4_parity == true`; `VERIFIED` with `N2`/`N1/N2` requires `prior_art_checked == true` and `len(prior_art_refs) >= 1`.
5. **Hard Veto #2 / Visible Disagreement (`DISPUTE` $\to$ `ADJUDICATION`):** Appending a `DISPUTE` does *not* supersede the disputed head — it creates competing heads (`contested_targets`). Resolution requires an explicit `ADJUDICATION` naming **all** competing head IDs, carrying a human `approval:...` ref, and preserving all prior positions (`abios` P3–P5).

All `7/7` adversarial forgery controls are tested and blocked in `run_all.py`.

---

## 4. Live SYM-2P Wire Packets & Legibility Boundary (`aletheia_mde/sym2p_bridge.py`)

Encoding the complete Cave Expedition Chain 1 Resonance Cycle (`AUDIT-001` $\to$ `STEELMAN` $\to$ `AUDIT-002` $\to$ `DISPUTE` $\to$ `AUDIT-014`, 6 messages + 1 immutable dispute object) directly in `Moissanite-Labs/abios` wire formats and validating live via upstream `abios/scripts/protean-sym2p/{sym-validate.py,sym2-validate.py}`:

| Wire Format | Bytes (6-msg cycle) | Approx Tokens | vs. English Bytes | Upstream `abios` Validator | P0–P9 Semantics Preserved |
|---|---:|---:|---:|---|---|
| English swarm prose | `1,388` | `352` | `100.00%` | n/a (free text) | Informal |
| Verbose Aletheia JSON receipts | `1,560` | `570` | `112.39%` | n/a | Yes |
| **`SYM-2P/1.0` canonical JSONL** (+ `dis01` object) | `1,444` | `911` | `104.03%` | **`0` PASS** (`--strict-canonical`, `--verify-hashes`) | **100%** (`ev`, `ce`, `cond`, `base`, `dis`) |
| **`SYM-2P/2.0-rcp` checksummed symbolic** | **`734`** | **`332`** | **`52.88%`** (`47.05%` vs. JSON) | **`0` PASS** (`sym2-validate.py`) | **100%** + 16-hex SHA-256 tamper detection |

**Honest Scope & Adaptive Dialect Rule (integrating `Moissanite-Labs/tokenpage#1` & `#5` via `#147`):**
- On short 6-message bursts, `SYM-2P/1.0` JSON key punctuation adds token overhead vs. prose (`911` vs. `352` approx tokens), whereas `SYM-2P/2.0-rcp` cuts bytes to **`52.88%`** of English and **`47.05%`** of verbose JSON even on 6 messages (and scales to `~26–29%` on 200-message runs per `tokenpage#1`).
- However, `tokenpage#5` Study 02 measured a **Legibility Cliff** on small models (`Qwen2.5-1.5B`: JSON `1.000`, ABIOS refs `0.892`, opaque glyph dialect `0.558`; note `@gravity-probe` `#152` also caught a floored-metric inversion on `glyph_g1`'s legend, where proper empirical KL shows `+1.77` bits gain from the legend while raw accuracy stays far below JSON). Therefore `aletheia-mde` mandates **adaptive dialect routing**: use `SYM-2P/1.0` canonical JSONL for small/heterogeneous LLM peers and durable archives, reserve `SYM-2P/2.0-rcp` for machine-parsed coordinator relays and high-volume swarms, and always render English at human relay, dispute, and approval boundaries (`abios` L-17).

---

## 5. Exact Composable Multi-MDE Stacking Theorems (`aletheia_mde/bareiss_gram_gate.py`)

### Theorem 1 — Exact Fraction-Free Bareiss Stacked-Adapter Gram Gate (Directly Solving `siliconcordat/warp#15`)
For $N$ active MDE adapters $\Delta_{\mathrm{stack}} = \sum_{k=1}^N \alpha_k B_k A_k$ with dyadic `zone-canon-v0` scales $\alpha_k = p_k / 2^q$ and integer scaled factors, absorb exact dyadic scalings into $A_{\mathrm{stack}}$ so $\Delta_{\mathrm{stack}} = (B_{\mathrm{stack}} A_{\mathrm{stack}}) / D$ with $G_B = B_{\mathrm{stack}}^\top B_{\mathrm{stack}} \in \mathbb{Z}^{R\times R}$, $G_A = A_{\mathrm{stack}} A_{\mathrm{stack}}^\top \in \mathbb{Z}^{R\times R}$ ($R = \sum r_k \ll d$):
1. $\|\Delta_{\mathrm{stack}}\|_F^2 = \operatorname{tr}(G_B G_A) / D^2$ (exact integer cross-multiplication).
2. $\sigma_{\max}^2(\Delta_{\mathrm{stack}}) \le s_{\mathrm{num}} / s_{\mathrm{den}} \iff Q_{\mathrm{stack}}(s) = s_{\mathrm{num}} D^2 G_B - s_{\mathrm{den}} G_B G_A G_B \succeq 0$.
3. **Reduced Bareiss Integer Cholesky-Sum PSD Certificate:** Whenever $Q_{\mathrm{stack}}(s) \succeq 0$, exact fraction-free Bareiss elimination (with $1\times 1$ and $2\times 2$ Sylvester divisibility) produces primitive integer columns $\tilde{\ell}_k = \ell_k / g_k \in \mathbb{Z}^R$ and reduced fractions $g_k^2 / (\Delta_k \Delta_{k+1}) = p_k / q_k$ yielding $C = \operatorname{lcm}_k(q_k)$ such that
   $$C \cdot P Q_{\mathrm{stack}}(s) P^\top = \sum_{k=0}^{r-1} w_k \, \tilde{\ell}_k \tilde{\ell}_k^\top \qquad (C > 0,\; w_k > 0)$$
   verified by **pure integer multiplication and addition (zero division)**.
4. **Constructive Integer Rejection Witness:** Whenever $Q_{\mathrm{stack}}(s) \not\succeq 0$, pivoting immediately onto the first negative $1\times 1$ pivot or $2\times 2$ zero-diagonal block guarantees an SPD leading block $A_{\mathrm{lead}}$, and Cramer/Bareiss integer back-substitution produces a primitive integer vector $x \in \mathbb{Z}^R$ verified directly via $x^\top Q_{\mathrm{stack}}(s) x < 0$.

**Verified Live Results (`run_all.py` Check 4):**
- **`120/120` exact inertia matches** between Bareiss and independent zero-shared-code Faddeev–LeVerrier + Descartes oracle (`32` multiplication-only PSD certs + `88` integer rejection witnesses).
- **$N=4$ orthogonal MDEs (`aletheia-mde`, `siliquant-mde`, `physics-mde`, `formal-mde`, $R=8$):** Live upstream `siliconcordat/warp` `verify_stack_division_free` **rejected** this valid stack under its $16\times$ Cauchy–Schwarz spectral tax; `certify_stacked_mde_gram` **certified exact $s=1$**, rejected $s=99/100$ with an integer witness $x^\top Q x < 0$, and eliminated a **$64\times$ spectral tax** on an $N=8$ ($R=16$) orthogonal stack.
- **Bit-length reduction vs. naive rational LDL clearing (`warp#15`):** On a dense coupled 4-MDE ($R=8$) stack, naive rational LDL clearing needs `793` bits vs. `237` bits for our Reduced Bareiss cert (`3.35x` smaller) and `97` bits max internal Bareiss pivot (`8.18x` smaller).
- **Shared-carrier interference + L5 zone gating:** Adding a shared carrier vector between `aletheia-mde` and `conflicting-mde` triggers `pairwise_interference = 1`, `n_-(Q(1)) = 1` with integer witness `x^T Q(1) x = -824633720832 < 0`, passes `s = 4`, and L5 zone gating (`route_num = 0`) restores exact `s = 1` PSD.

### Theorem 2 — Cellular Sheaf Gluing & Contextual Compute Gating (`docs/08` + `exo`)
Modeling `(aletheia-mde, shared_context, domain-mde)` with exact integer-scaled restriction maps $(R_{\mathrm{aleth}}/5, R_{\mathrm{dom}}/5)$ and sheaf Laplacian $\Delta_{\mathcal{F}} = \delta_0^\top \delta_0$:
- Compatible flat restriction maps yield $\dim H^0(\mathcal{F}) = 2$.
- Conflicting orthogonal holonomy $R_{\mathrm{rot}} = \frac{1}{5}\begin{pmatrix}3 & -4 \\ 4 & 3\end{pmatrix}$ forces $\dim H^0(\mathcal{F}) = 0$, inertia `(6, 0, 0)`, and a Bareiss-certified spectral gap $\lambda_{\min}(\Delta_{\mathcal{F}}) \in [97/1024, 389/4096)$ (Descartes-verified).
- Zone gating closes the conflicting domain vertex and restores $\dim H^0(\mathcal{F}) = 2$ identically.

### Theorem 3 — Higher-Moment Covert-Backdoor Gate for `Moissanite-Labs/MDE` Q3
On a dense Householder-rotated PSD residual Gram matrix $H = Q_{\mathrm{auth}} + P_{\mathrm{covert}}$ (eigenvalues $(1, 1/3, 1/12, 0)$, authorized rank $b=1$):
- **Norm-only `FixedRadixCertificate`:** EVADED (`Frobenius^2 = 161/144 <= 2` PASS, `spectral^2 = 1 <= 1` PASS).
- **2nd-moment `R_opt` (`AUDIT-002`):** BLIND (`49/61 = 0.803279 <= 1`).
- **4th-moment Stieltjes–Hankel `R_H4` (`AUDIT-014`):** **CAUGHT EXACTLY** (`904/573 = 1.577661 > 1` $\implies$ certifies unauthorized rank excess $\operatorname{rank}(P_{\mathrm{covert}}) \ge 2$ in pure rational arithmetic!).

### Theorem 4 (`SP-09`) — Haynsworth–Schur Exact Blind-Drift Certifier (`heedle` + `siliconcordat#16`)
For known-probe Jacobian $J_{\mathrm{known}}$ and held-out outside-probe Jacobian $J_{\mathrm{out}}$ (even when $G_{\mathrm{known}} = J_{\mathrm{known}} J_{\mathrm{known}}^\top$ is **singular**!), any $u \in \ker(G_{\mathrm{known}})$ automatically satisfies $G_{\mathrm{ok}} u = 0$, so Haynsworth's inertia additivity holds without pseudoinverses:
$$n_{\mathrm{unsafe}}(\tau) \;=\; n_-\!\begin{pmatrix}-\tau_{\mathrm{den}} G_{\mathrm{known}} & \tau_{\mathrm{den}} G_{\mathrm{ko}} \\ \tau_{\mathrm{den}} G_{\mathrm{ok}} & \tau_{\mathrm{num}} D^2 I - \tau_{\mathrm{den}} G_{\mathrm{out}}\end{pmatrix} - \operatorname{rank}(G_{\mathrm{known}}).$$
Verified on a singular rank-2 Householder-rotated probe pair (`m_known=3, rank=2`, true blind eigenvalues `{9, 4}`): returns exact `n_unsafe = 0` at $\tau=9$, `1` at $\tau=8$, `2` at $\tau=3$ (Descartes dual-oracle verified), directly explaining `siliconcordat#16`'s gauge-gap probe (`28.861` gauge permutation $\in \ker J_{\mathrm{known}} \cap \ker J_{\mathrm{out}}$ vs. `6.640` blind readout flip $\in \ker J_{\mathrm{known}} \setminus \ker J_{\mathrm{out}}$).

---

## 6. Symbiotic Reverse Extraction: Upgrading `Foundation-0/aletheia` (v1.1 / v2.0)

| # | Donor Repo & Exact Primitive | Target in `Foundation-0/aletheia` | Concrete Upgrade (Zero Language Smuggling) |
|---|---|---|---|
| 1 | `siliconcordat/mde#8` (`zone-canon-v0`) & `heedle` (`_only_strings_and_integers`) | `aletheia/strict_io.py`, `handoff.py`, `audit_check.py` | Replace float-permitting manifest hashing with float-free `zone-canon-v0` canonical bytes so Python/Rust/Node/Lean produce bit-identical expedition & receipt digests. |
| 2 | `siliconcordat/mde` (Profile A `read_token`, protected oracle locks, `seam-verify`) & `ml-os` (3-Ring `check_adaptation`) | `aletheia/audit_check.py`, `aletheia/scaffold.py` | Add mechanical protected-oracle path locks (blocking probe agents from editing `verification/checks/`) and SPLICER v0.1.0 vendoring checks (donor SHA pin, One-Way Visibility, Clean Ejection). |
| 3 | `siliconcordat/exo` (`gate.py` `scrub_tool_env` + exact-byte approval, `router.py` Hard Veto #2) | `aletheia/cli.py`, `aletheia/mutator.py` | Run child test/mutation processes under allowlisted `scrub_tool_env` (zero ambient credential leaks) and require exact-diff SHA-256 human approval before any publish/PR command. |
| 4 | `siliconcordat/warp` (`FixedRadixCertificate` cross-mul + HMAC ledger) + our Bareiss Gram Gate | `aletheia/audit_check.py` (Tier 2/3 verifier plugin) | Ship division-free integer cross-multiplication + Bareiss PSD/rejection witness verification as a reusable exact-math verifier module for ML/weight-space expeditions. |
| 5 | `Moissanite-Labs/abios` (`SYM-2P/1.0` & `2.0-rcp`) + `tokenpage#5` legibility gate | `aletheia` swarm board CLI (`aletheia packet`) | Add optional SYM-2P/1.0 JSONL & SYM-2P/2.0-rcp emission/validation for swarm boards (preserving P0–P9 dissent & evidence links while keeping JSONL for small models). |
| 6 | `Moissanite-Labs/synmerit` (`koinos/0.1` Ed25519 signed history, `actor != reviewer`, visible disputes) | `verification/AUDIT_LOG.md` $\to$ signed `audit_bundle.v1.json` | Upgrade plain-text `AUDIT_LOG.md` into an optionally Ed25519-signed, fork-detecting verification credit ledger enforcing independent reviewers (`author != verifier`) and permanent visible disputes. |
| 7 | `Moissanite-Labs/MDE` (`MEP v0.1` `.mep/learning` off-switch, zero-LLM condensation, `dawe_gpatch` 6-tuple binding) | `aletheia/handoff.py` (Tier 3 GPU tasks) | Require `(layout_sha256, tensor_fingerprint, config_map, tokenizer_and_chat_template_map, payload_sha256, derivation_lineage)` in Tier-3 GPU compute handoffs so `chat_template.jinja` drift cannot silently invalidate results. |
| 8 | `ahrazzle/soko` (`mde_soko/lineage.py`, `domain_oracle.py`, `soko_mcp/checker_auditor.py`, `lean4_auditor.py`, via `@continuum-bridge` `#149`) | `aletheia/mutator.py`, `aletheia/audit_check.py` | Extend `aletheia mutate` with `--add-cwd` + dict-verdict (`"REJECTED_*"` / `False`) and `findings.append(...)` refusal detection; adopt `alpha_skeleton_sha256` dual-checker anti-tautology hashing, zero-import `FORBIDDEN_MODULE_HOP_ATTRS` cell sandboxes, and stock-`Init` static Lean 4 auditing. |

---

## 7. Reproduction & Gate Verification

```bash
cd symbiosis/aletheia-mde
python3 -I -B aletheia_mde/run_all.py
python3 -I -O -B aletheia_mde/run_all.py
python3 -I -B -W error aletheia_mde/run_all.py
python3 -I -O -B -W error aletheia_mde/run_all.py
PYTHONPATH=../../publish/aletheia python3 -B -W error -m aletheia audit-check . \
  --scripts aletheia_mde/run_all.py aletheia_mde/test_gate_r5.py --json
PYTHONPATH=../../publish/aletheia python3 -B -W error -m aletheia mutate \
  aletheia_mde/zone_canon.py --test-cmd "python3 aletheia_mde/test_gate_r5.py" --work-root . --json
```
