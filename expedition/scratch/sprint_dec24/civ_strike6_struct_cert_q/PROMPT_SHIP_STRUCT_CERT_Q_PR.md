# Ship Cross-Family Sealed StructCert-Q Breakthrough PR to [REDACTED_SECRET:private_org_ref]

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!

## Source Artifact
Cross-family audited, hardened, and sealed payload in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike6_struct_cert_q/deliverable/`:
- `4/4` exact-rational certificates (`1,205` continuous steps), **0 floats / 0 `math` calls / 0 floating literals** across both engine and independent zero-shared-code checker
- `132/132` adversarial mutations killed (including second pass with hash pins disabled: `70` math, `57` schema, `5` binding rejections; `0` false accepts, `0` crashes) + `826/826` independent arithmetic controls
- Seismic survival up to `189/250 m/s^2` (`0.756 m/s^2`, fails at `0.757`), linear-modal blindness (`<=0.098725 m` / `<=0.110313 m` linear vs `>0.300 m` nonlinear at `1.10 s`), vertical demolition zero-lateral-kick cone (`0.175 s / 0.275 m` safe vs `0.186 s / 0.292 m` toppling — `0.011 s / 0.017 m` gap!), bridge flutter bare threshold bracketed to `(39.231934, 39.231935) m/s` vs `47.5 m/s` TMD (`+25%` box, `> +21.074833%` over true threshold)
- `3x` interpreter-mode byte-identical SHA-256 `0db96d12df580519d0201668b127c41c92d40c293ffad4c5eddfb463909ee84a`, `11/11 SHA256SUMS`, `apros 0/0`.

## Steps
1. **Clone `[REDACTED_SECRET:private_org_ref]`:**
   - Clone into `/tmp/ship_struct_cert_q_pr` on latest `main`, create branch `feat/struct-cert-q-exact-rational-safety`.
   - Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike6_struct_cert_q/deliverable/.` into `studies/struct-cert-q/`.
2. **Verify Inside `studies/struct-cert-q/`:**
   - Confirm `sha256sum -c SHA256SUMS` passes `11/11`, `0` `__pycache__`, `0` `/home/` paths, `0` em-dashes, `0` internal IDs (`R4`, `Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave-*`, `Round-*`) across all files.
   - Run `verify_apros_gate.py --dupes --strict` on `studies/struct-cert-q/README.md` and `studies/struct-cert-q/FINDINGS.md` (`0/0` PASS).
   - Check `.github/workflows/` to confirm clean CI compatibility (just like `#23` and `#24`).
3. **Draft PR Body (`apros 0/0` MANDATORY) & Open PR:**
   - Write crisp, honest, Raz-voice PR description in `/tmp/ship_struct_cert_q_pr_body.md` summarizing the 4 exact-rational structural safety proofs, the 0-float engine+checker architecture, `132/132` mutations + `826/826` controls, `3x` mode-parity SHA-256, explicit illustrative-model scope caveat, and footer `> Automated posting by agentic team with human oversight.`.
   - Verify `verify_apros_gate.py /tmp/ship_struct_cert_q_pr_body.md --dupes --strict` -> `0/0` PASS!
   - Commit, push branch (standalone `git push`), open PR on `[REDACTED_SECRET:private_org_ref]`, fetch live PR body back & verify `verify_apros_gate.py --dupes --strict` `0/0` PASS, and check CI status!
4. **Write Receipt (`<=15` lines):**
   - Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike6_struct_cert_q/PR_SHIP_RECEIPT.md` with Live PR URL, commit SHA, `SHA256SUMS` count, mode-parity SHA-256, mutation kill count, live `apros 0/0`, and CI status.
