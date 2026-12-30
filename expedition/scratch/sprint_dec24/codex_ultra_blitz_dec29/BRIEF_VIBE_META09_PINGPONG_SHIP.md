# Vibe Flash Ping-Pong Critic + math0 PR Shipper: PQC ML-KEM & ZK Poseidon2 Circuit Soundness (`META-09`)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta09_pqc_zk_circuit_soundness_braid`

## Part 1: Mistral-5-Flash Adversarial Ping-Pong Critique (write BEFORE PR packaging)
Read `META09_PQC_ZK_CIRCUIT_SOUNDNESS_BRAID_REPORT.md`, `CryptoCircuitSoundness.lean`, and `verify_meta09_exact.py`.
Write `PINGPONG_CRITIQUE_META09.md` (concise, exact, adversarial) covering:
1. **Exactness & Constant-Time/Overflow Audit**:
   - Verify the Plonky3 Poseidon2 depth reduction (`4 -> 3`) and Horizen Labs Poseidon2 depth reduction (`5 -> 4`) attain the proven lower bound in the binary-addition model, and explicitly audit the gate-count trade-off vs depth gain.
   - Verify the ML-KEM inverse NTT Barrett reduction cut (`896 -> 48`, `18.67x`) has ZERO signed `int16` overflow across ALL adversarial inputs (`[-3328, 3328]` or full FIPS 203 domain), preserves exact equivalence mod `3329`, and remains strictly constant-time!
2. **Upstream Civilizational Impact Assessment (SOP-23 — DO NOT open 3rd-party PRs without PI sign-off!)**:
   - Evaluate whether Plonky3 (`Plonky3/Plonky3`), Horizen Labs (`HorizenLabs/poseidon2`), and `pq-crystals/kyber` or `mlkem-native` are clean candidates for third-party upstream PRs (noting exact real-world benchmark impact and any caveats).
3. **Surgical Round-2 Amplification Targets**:
   - Does the same exact lazy-Barrett carry-budgeting + depth-optimal addition-chain operator apply to **ML-DSA (Dilithium, $q=8380417$)**, **Falcon ($q=12289$)**, or **BabyBear/KoalaBear/Goldilocks Poseidon2 width-16/24**? Give exact target specs!

## Part 2: Ship Verified PR to `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-meta09` (NEVER `/tmp`!). Create branch `feat/pqc-zk-circuit-soundness`.
2. Check existing `studies/` layout in `Foundation-0/math0` and stage ONLY clean study files into `studies/pqc-zk-circuit-soundness/` (include `CryptoCircuitSoundness.lean`, `verify_meta09_exact.py`, R4/data/cert files, `lakefile.lean`, `lean-toolchain`, `SHA256SUMS`, clean `README.md`; exclude `*.log`, `*.olean`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_META09.md`, `__pycache__`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py" --dupes --strict <files>` and confirm `0` failures! Scrub any internal IDs/host paths inside committed comments/docs (re-verify after edits!).
4. **3× R4 Parity + Lean 4.37.1 Verification (on exact committed bytes)**:
   - Run `verify_meta09_exact.py` under `-I -B`, `-I -O -B`, `-I -B -W error` (1 pass each mode, confirm `18,840` mutations rejected per run & byte-identical parity).
   - Run Lean build & fresh kernel replay via:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh CryptoCircuitSoundness'`
     (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe). Delete `.lake/` and `lake-manifest.json` before `git add`.
   - Regenerate & verify `SHA256SUMS`.
5. Push branch, open PR via `gh pr create --repo Foundation-0/math0`, verify live PR title/body with `verify_apros_gate.py --dupes --strict` (`0` failures), confirm `headRefOid` matches local HEAD, delete `$HOME/.cache/pr_stage/math0-meta09`, and write `MATH0_META09_PR_RECEIPT.md` in the workspace.
