# `apros` Global Skill Installation & Aletheia External-Writing Gate Receipt

- **Date (UTC):** `2026-12-05`
- **Standing Order:** Install `$HOME/Documents/apros/apros/` as a canonical global skill and enforce **`apros` (`SOP-24` / `CS-35`)** on **all external writing** (*"nothing should go out without this"*).
- **Backup Dir:** `$HOME/Projects/expedition/scratch/apros_wire_backup/` (all 5 modified files backed up pre-edit).

## 1. Installed Global Skill Paths

- **Canonical Global Skill Dir:** `$HOME/.gemini/config/skills/apros/` (clean copy excluding `.DS_Store`; frontmatter `name: apros` matches folder with `0` `agy` warnings; `description` declares mandatory external-writing scope + `Alias: raz-prose.`; body & `references/source-examples.md` preserved verbatim).
- **Workspace Mirror Symlink:** `$HOME/.agents/skills/apros -> $HOME/.gemini/config/skills/apros` (mirrors `aletheia-hf-publish`; Antigravity deduplicates by resolved path).
- **Link & Loader Check:** `0` broken relative links (`references/source-examples.md` verified); strict `agy plugin validate --strict --json` harness on installed `apros` -> `RC=0`, `findings=[]`.

## 2. Modified Files, Exact Byte Sizes & SHA-256

| Artifact | Bytes | Cap Check | SHA-256 |
|---|---:|---|---|
| `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` | `23847` | PASS (`153 B` headroom `< 24000 B`) | `9c105b9c44ebfcf0671ba881098ff37a5514afb55611e4386b39d49917f9387b` |
| `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` | `23297` | PASS (`703 B` headroom `< 24000 B`) | `52804d8bc453062cb3ea51b36b99e9bd8723d79fab80a65d83cc35095d0ca118` |
| `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/QUICK_REFERENCE.md` | `22022` | N/A | `523a791a8205e13aa304c0022e8acc071a869c5dfb51f553e24bab165e798dec` |
| `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md` | `15697` | N/A | `27424bf839714bc5afa44df084e2bfbc1f068fa421886d45fced4821477f0b2f` |
| `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` | `11293` | N/A | `6cde12dcaf59074d2939fb53497167b54b65dd265e2b6ef5ee166019a25c9119` |
| `$HOME/.gemini/config/skills/apros/SKILL.md` | `9516` | N/A | `6d5d1c6942fbb030b91e1fe7d411cf2350396e7ee4a76cce3b3abb69266bb6f6` |
| `$HOME/.gemini/config/skills/apros/references/source-examples.md` | `11496` | N/A | `d3f95bf2a8a539b9bf1a6818eef465561273432f8e6213855d4c02bb7521c659` |

## 3. Verification Verdicts

- **`agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research`:** **`PASS`** (`skills 1 · agents 0 · rules 1 · hooks 3 · mcpServers 0 · sidecars 0`, `0` errors, `0` warnings).
- **`reanchor_receipt.py`:** `AGENTS.md: 23847 B (headroom 153 B of <24000)`.
- **Plugin Test Suites:** `test_sop12_guard.py` (`4/4 OK`) & `test_context_hygiene.py` (`62/62 OK`).
- **`aletheia audit-check <path> --safety-scan --include-host-hygiene`:** **`PASS`** on all 7 plugin/skill files (`leaks=0`, `safety=0`, `crlf=0`) and on this receipt.
- **Zero-Regression Check:** All 24 `AGENTS.md` laws/SOPs, all 21 `SKILL.md` §4 rules, all CLI/SOP tokens preserved; `0` host-path literals.

## 4. `apros` Core Writing Rules & Checklist (12-Line Summary)

1. **Register first:** Match current audience, medium, and purpose (`informal typed`, `exploratory`, `composed research/application`, or `dictation/minimal edit`); consult `references/source-examples.md` for the matching register.
2. **Reconstruct thought before phrasing:** Privately identify the claim, causal relations, tension/consequence, and practical/exploratory destination before drafting.
3. **Lead with a real proposition:** Start directly with the argument or concrete observation; cut stock professional preambles, flattering summaries, and forced conclusions.
4. **Carry reasoning structurally:** Use truthful subordinate links (`because`, `as`, `therefore`, `whose`, `if`, `perhaps`, `i suspect`) for actual dependencies—never as decorative style tokens.
5. **Preserve distinctions & uncertainty:** Keep intent vs. implementation, hypothesis vs. result, and capability vs. cost distinct; mark uncertainty economically (`could`, `i suspect`, `I hypothesize`) without repetitive disclaimers.
6. **Earn length through specificity:** Permit both one-sentence practical decisions and information-dense paragraphs earned via dependencies and concrete mechanisms, never abstract noun accumulation.
7. **Reject generic founder/researcher boilerplate:** Never flatten Raz's reasoning into stock competency catalogues, symmetrical slogan contrasts, or "connecting these questions" filler; keep authorial agency (`I`/`we`) accurate and retain British/international spellings (`endeavours`) where present.
8. **Content is not a style bag:** Use recurring topics (provenance, governance, symbiosis, entropy) and analogies only when doing real conceptual work for the task.
9. **Profile & identity surfaces:** Chain antithetical aphorisms with a comma in flowing prose; keep identity lines verb-free/gloss-free/locative-free unless place is the point; render bare bold `>` aphorisms on own lines; extend work chains through hardware/infrastructure; cut page-narrating signpost sentences; keep alt text to one idea.
10. **5-Point Release Gate — Meaning, Voice & Density:** Verify all claims/qualifiers remain intact with zero invented results, prose moves like the matching register/audience/length, and every clause adds substance.
11. **5-Point Release Gate — Fidelity & Privacy:** Verify hypotheses/brainstorming never harden into facts/authorizations and zero unrelated biography or private example phrases leak into new drafts.
12. **Clean delivery & revision learning:** Return prose cleanly without self-assessed fidelity scores, keep sending/publishing authorization separate, and treat explicit Raz corrections as primary evidence over untouched assistant text.
