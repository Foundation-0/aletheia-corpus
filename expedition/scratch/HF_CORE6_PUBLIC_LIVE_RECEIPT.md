# Core-8F Hugging Face Live Public Release Receipt (`2026-12-05`)

- **Timestamp (UTC):** `2026-12-05 16:12Z`
- **Action:** Flipped all `6/6` R2-cleared Core-8F `.slqw v5` model repositories under `ahrazzle/*` from `private=True` to `private=False` at their exact pre-flip pinned commit SHAs (`0` repo content mutations).
- **R2 Clearance Reference:** `verification/reports/AUDIT_HF_CORE6_SOP13_R2_DEC05.md` (`sha256:6b5a8a3bd36ea18b7a11c719eb08f6e30af2b8470a13c3f307f2cf4dffc55225`, verdict `CLEAR_FOR_PUBLIC_HF`, `P0: 0 | P1: 0`).
- **Spend & Jobs:** `$0.00` HF Jobs spend (`hf jobs ps --format json` = `[]`, `--namespace ahrazzle` = `[]`); `0` weight downloads (`WEIGHTS=0`).
- **Combined Fleet Status:** **`8/8` Core-8F Models Live Public (`private=False`, `HTTP 200`)**.

---

## 1. Flipped Core-6 Repositories (Exact Pinned SHAs & Post-Flip State)

| # | Model Repository & Live Public URL | Exact Pinned 40-Char Commit SHA (Pre-Flip == Post-Flip) | Visibility Transition | Hub `config` / `config.json` |
| :-: | :--- | :--- | :---: | :---: |
| 1 | [`ahrazzle/siligptoss-20b-v2`](https://huggingface.co/ahrazzle/siligptoss-20b-v2) | `fba8bacbd4e742decb2943f6ef2c39da15530411` | `private=True -> False` (`gated=False`) | `True` / `True` |
| 2 | [`ahrazzle/silimistral-24b-v2`](https://huggingface.co/ahrazzle/silimistral-24b-v2) | `480215a1741a7bcc6cd4a251124fa1c3697b9ce4` | `private=True -> False` (`gated=False`) | `True` / `True` |
| 3 | [`ahrazzle/silinemotron35-30b-v2`](https://huggingface.co/ahrazzle/silinemotron35-30b-v2) | `556f806b83833913454b0dbaa8113488923acae2` | `private=True -> False` (`gated=False`) | `True` / `True` |
| 4 | [`ahrazzle/silimuse-30b-v2`](https://huggingface.co/ahrazzle/silimuse-30b-v2) | `32db33cb5924e1d9dcb9148485220c60f1f594b6` | `private=True -> False` (`gated=False`) | `True` / `True` |
| 5 | [`ahrazzle/siligemma4-31b-v2`](https://huggingface.co/ahrazzle/siligemma4-31b-v2) | `6360825406960129360e8dc44e2044533dd52bb1` | `private=True -> False` (`gated=False`) | `True` / `True` |
| 6 | [`ahrazzle/siliqwen4-v2-b2pro`](https://huggingface.co/ahrazzle/siliqwen4-v2-b2pro) | `2c8db33296c32d73eb0b976e2a16dde9ef47cfdc` | `private=True -> False` (`gated=False`) | `True` / `True` |

---

## 2. Unauthenticated Post-Flip HTTP `200` Verification Matrix (`0` Auth Headers)

Verified with `HF_HUB_DISABLE_IMPLICIT_TOKEN=1` + `HfApi(token=False).model_info(...)` and unauthenticated `urllib` + `curl` (`0` `Authorization` headers):

| Repository | `/api/models/*` (`private`) | Repo Page (`HEAD` / `curl`) | `README.md` (`raw` / `resolve`) | `LICENSE` (`raw` / `resolve`) | `SHA256SUMS` (`raw` / `resolve`) | `verification_receipt.json` (`raw` / `resolve`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `ahrazzle/siligptoss-20b-v2` | `200` (`false`) | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` |
| `ahrazzle/silimistral-24b-v2` | `200` (`false`) | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` |
| `ahrazzle/silinemotron35-30b-v2` | `200` (`false`) | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` |
| `ahrazzle/silimuse-30b-v2` | `200` (`false`) | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` |
| `ahrazzle/siligemma4-31b-v2` | `200` (`false`) | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` |
| `ahrazzle/siliqwen4-v2-b2pro` | `200` (`false`) | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` | `200` / `200` |

---

## 3. Complete `8/8` Core-8F Public Lineup Confirmation

In addition to the `6/6` newly flipped repositories above, both previously published Core-8F repositories were verified live public via unauthenticated `HfApi(token=False).model_info(...)` and `curl`:

| # | Existing Public Core-8F Repo | Exact 40-Char Commit SHA | `private` | Repo Page / `README.md` (`HTTP`) |
| :-: | :--- | :--- | :---: | :---: |
| 7 | [`ahrazzle/SilInkling-2.0`](https://huggingface.co/ahrazzle/SilInkling-2.0) | `72792978f55a44b7625a73a808d2f6435db8736a` | `False` | `200` / `200` |
| 8 | [`ahrazzle/SiliGoedel-V3`](https://huggingface.co/ahrazzle/SiliGoedel-V3) | `c2ad878f6155c53a1d09b4a9c635df07e38ff9de` | `False` | `200` / `200` |

---

## 4. Guardrail & Hygiene Verification

- **HF Visibility API Method:** `huggingface_hub==2.4.0` `HfApi.update_repo_settings(repo_id=..., private=False, repo_type="model")` executed after per-repo pre-flip SHA and `private=True` assertions; `0` file commits or repo content edits performed.
- **Weight & Spend Invariant:** `0` weight blobs downloaded (`WEIGHTS=0`), `0` `.slqw`/`.slqi`/`.slhs`/`.slgb`/`.safetensors` files in `$HOME/Projects/expedition`, `0` weight files in `scratch/` and `verification/`, and `hf jobs ps` = `[]` (`$0.00`).
- **Python & Repo Hygiene:** All checks executed under `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `PYTHONDONTWRITEBYTECODE=1`; `0` `__pycache__` directories or `.pyc` files in `scratch/`, `verification/`, and `publish/aletheia-s168-velocity-engine/`.
