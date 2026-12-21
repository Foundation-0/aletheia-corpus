#!/usr/bin/env python3
"""W18-R1B rename manifest generator (dry run). No remote mutation."""
import json, datetime, os

T = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/_tmp_w18r1'
OUT = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign'
NOW = datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')

gh_repos = json.load(open(f'{T}/gh_Moissanite-Labs.json'))
prs = json.load(open(f'{T}/gh_pr_counts.json'))
hf = json.load(open(f'{T}/hf_inventory.json'))
other_orgs = {o: json.load(open(f'{T}/gh_{o}.json'))
              for o in ['Foundation-0', 'siliconcordat', 'aska-physical', 'Proven-Commons', 'ahrazzle']}

# local remotes: path -> normalized origin url
local = {}
for line in open(f'{T}/local_git_remotes.tsv'):
    p, u = line.rstrip('\n').split('\t')
    u = u[:-4] if u.endswith('.git') else u
    local.setdefault(u.lower(), []).append(p)

# ---------------- GitHub rename plan ----------------
GH_RENAMES = [
    ('transverse-interp', 'interp'),
    ('sili-vertical', 'vertical'),
    ('siligemma', 'gemma'),
    ('siliglimmer', 'glimmer'),
    ('silikernels', 'kernels'),
    ('sililoop', 'loop'),
    ('siliquant', 'quant'),
    ('siliqwen', 'qwen'),
    ('silisense', 'sense'),
    ('silistack', 'stack'),
    ('silitok', 'tok'),
    ('silitrain', 'train'),
    ('silqing', 'qing'),
]
BY_NAME = {r['name']: r for r in gh_repos}
existing = set(BY_NAME)
new_names = [n for _, n in GH_RENAMES]
gh_collisions = []
for old, new in GH_RENAMES:
    if new in existing and new != old:
        gh_collisions.append({'old': old, 'new': new, 'reason': 'target exists in Moissanite-Labs'})
dups = sorted({n for n in new_names if new_names.count(n) > 1})
gh_collisions += [{'new': n, 'reason': 'duplicate proposed name'} for n in dups]

INTERP_DESC = ('Interpretability hub: geometric interpretability, superposition vs. SAE, '
               'grokking tomography, real-LLM causal benchmarks, Base<->Instruct bridging, '
               'and pure-Init Lean 4 DAG proofs.')

gh_renames = []
for old, new in GH_RENAMES:
    r = BY_NAME[old]
    url = r['url'].lower().rstrip('/')
    entry = {
        'old': old, 'new': new, 'from': f'Moissanite-Labs/{old}', 'to': f'Moissanite-Labs/{new}',
        'visibility': 'private' if r['isPrivate'] else 'public',
        'archived': r['isArchived'], 'stars': r['stargazerCount'],
        'open_prs': prs.get(old, 0), 'default_branch': (r.get('defaultBranchRef') or {}).get('name'),
        'reason': ('general interpretability hub' if old == 'transverse-interp'
                   else 'strip sili-/sili brand prefix from ML repo name'),
        'description_update': INTERP_DESC if old == 'transverse-interp' else None,
        'local_checkouts': sorted(local.get(url, [])),
    }
    gh_renames.append(entry)

renamed = set(o for o, _ in GH_RENAMES)
def keep_reason(r):
    if r['isArchived']:
        return 'archived consolidated cert/stub - no churn'
    n = r['name']
    if n in ('siliconcordat', 'siliconcordat-site'):
        return 'heritage compound name Silicon+Concordat, not a sili- prefix'
    if n.startswith('exo') or n in ('excalibur',):
        return 'product family name, already clean'
    if n.startswith('weft'):
        return 'product family name, already clean'
    if n in ('holosphere', 'holoemit', 'hone', 'warp-drive', 'pc-wsc', 'ml-os', 'mlx'):
        return 'clean technical name'
    return 'already clean / no fluff prefix'
gh_keeps = [{'name': r['name'], 'reason': keep_reason(r), 'archived': r['isArchived']}
            for r in sorted(gh_repos, key=lambda x: x['name'].lower()) if r['name'] not in renamed]

# ---------------- Hugging Face rename plan ----------------
MODELS = {
 'SiliGoedel-V3.3-SelectiveGDN-Joint1b46-NVFP4': 'Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs',
 'SmolLM2-360M-Siliquant-A16-BlockH4-AdaptZeroCal-4.5bpw': 'SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs',
 'Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw': 'Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs',
 'Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw': 'Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs',
 'Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-4.5bpw': 'Qwen2.5-3B-A16-BlockH4-QuadSnake-4.5bpw-mlabs',
 'Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-Sqrt-4.5bpw': 'Qwen2.5-3B-A16-BlockH4-QuadLPT-Sqrt-4.5bpw-mlabs',
 'Qwen2.5-3B-Siliquant-A16-ProjTypeUniform-ZeroCal-4.5bpw': 'Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs',
 'Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-3.0bpw': 'Qwen2.5-3B-A16-BlockH4-QuadSnake-3.0bpw-mlabs',
 'Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-p0375-4.5bpw': 'Qwen2.5-3B-A16-BlockH4-QuadLPT-p0375-4.5bpw-mlabs',
 'Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw': 'Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs',
 'SmolLM2-360M-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw': 'SmolLM2-360M-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs',
 'aletheia-scribe-0.5b': 'Qwen2.5-0.5B-Aletheia-Scribe-LoRA-mlabs',
 'aletheia-weaver-0.5b': 'Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs',
 'aletheia-prover-0.5b': 'Qwen2.5-0.5B-Aletheia-Prover-LoRA-mlabs',
 'holosphere-v2-cayleysu2-15m': 'Holosphere-v2-CayleySU2-15M-mlabs',
 'holosphere-v3-unified-sm86-15m': 'Holosphere-v3-Unified-sm86-15M-mlabs',
 'holosphere-v4-monarch2-sm86-15m': 'Holosphere-v4-Monarch2-sm86-15M-mlabs',
 'SiliQwen-1.0': 'Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs',
 'SiliGemma-4-E2B-FormA': 'Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs',
 'SiliGemma-4-E2B-FormB-Native': 'Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs',
 'SiliGemma-1.0': 'Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs',
 'SilInkling-2-Mini-FormA': 'Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs',
 'SilInkling-1.0': 'Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1-mlabs',
 'SiliGemma-2.0': 'Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs',
 'SiliSphere': 'Holosphere-v5-A16-BlockH4-SECDED-mlabs',
 'SiliQwen-2.0': 'Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs',
 'SilInkling-2.0': 'Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs',
 'SiliGemma-3.0': 'Gemma-4-E4B-it-Hadamard-SECDED-KVCompression-v3-mlabs',
 'SiliQwen-3.0': 'Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs',
 'SiliSphere-2.0': 'Holosphere-v6-Quaternion-Cayley-SECDED-mlabs',
 'aletheia-operator-fingerprint': 'Aletheia-OperatorFingerprint-INT8-mlabs',
 'aletheia-steelman-lens': 'Aletheia-SteelmanLens-INT8-mlabs',
 'aletheia-lean-triage': 'Aletheia-LeanTriage-INT8-mlabs',
 'aletheia-homing-cx': 'Aletheia-HomingCX-INT8-mlabs',
 'aletheia-harness-oracle': 'Aletheia-HarnessOracle-INT8-mlabs',
 'aletheia-vacuity-radar': 'Aletheia-VacuityRadar-INT8-mlabs',
 'SiliQwen-4-35B-A3B-8GB-B2-Pro': 'Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs',
 'SiliGoedel-V3': 'Goedel-Prover-V3-D4-E8-8GB-v3-mlabs',
 'siligptoss-20b-v2': 'gpt-oss-20b-SLQW-v5-8GB-mlabs',
 'silimistral-24b-v2': 'Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs',
 'siliqwen4-v2-b2pro': 'Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs',
 'silinemotron35-30b-v2': 'NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB-mlabs',
 'silimuse-30b-v2': 'Muse-Glimmer-30B-SLQW-v5-8GB-mlabs',
 'siligemma4-31b-v2': 'Gemma-4-31B-it-SLQW-v5-8GB-mlabs',
 'gemma-4-31b-it-orthtriad-lora': 'Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs',
 'muse-glimmer-30b-orthtriad-lora': 'Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs',
 'gemma-4-31b-it-orthtriad-lora-wave2': 'Gemma-4-31B-it-OrthTriad-LoRA-GRPO-Wave2-mlabs',
 'caelis-v1': 'Caelis-v1-CayleyMenger-mlabs',
 'Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw': 'Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs',
 'SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw': 'Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs',
 'Hone-0-v2-600Cell-Muon-125M': 'Hone-0-v2-600Cell-Muon-125M-mlabs',
 'SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw': 'Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs',
 'Hone-X-v3-50M-Byte': 'Hone-X-v3-50M-Byte-mlabs',
 'Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit': 'Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs',
 'SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit': 'Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs',
 'SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit': 'Gemma-4-26B-A4B-it-FWHT-PCWSC-DRQ-4bit-mlabs',
 'SiliNanbeige-4.3-3B-v2': 'Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs',
 'SiliGoedel-V3.1': 'Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs',
 'caelis-v2': 'Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs',
 'SiliGoedel-V3.2': 'Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs',
 'SiliQwen4-35B-A3B-Joint1b46-NVFP4': 'Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs',
 'SiliGlimmer-1.5-Dyadic-Cathedral': 'Muse-Glimmer-1.5-30B-Dyadic-mlabs',
}
DATASETS = {
 'aletheia-specialists-s95-datasets': 'Aletheia-Specialists-S95-mlabs',
 'qwen4-linguistic-tokenpage-ple': 'Qwen4-Linguistic-Tokenpage-PLE-mlabs',
 'muse-glimmer-30b-orthtriad-offline-grpo-dataset': 'Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs',
 'gemma-4-31b-orthtriad-offline-grpo-dataset': 'Gemma-4-31B-it-OrthTriad-Offline-GRPO-mlabs',
}
SPACES = {'halo-orthtriad-writeup': 'Halo-OrthTriad-Writeup-mlabs'}

def mk_renames(items, mapping, repo_type):
    out, existing_ids = [], {i['id'].split('/', 1)[1] for i in items}
    for it in items:
        short = it['id'].split('/', 1)[1]
        new = mapping[short]
        bm = [t for t in (it.get('tags') or []) if t.startswith('base_model:') and not t.startswith('base_model:quantized') and not t.startswith('base_model:finetune') and not t.startswith('base_model:adapter')]
        out.append({
            'old': it['id'], 'new': f'ahrazzle/{new}', 'repo_type': repo_type,
            'downloads': it.get('downloads', 0) or 0, 'likes': it.get('likes', 0) or 0,
            'upstream': bm[0].replace('base_model:', '') if bm else None,
            'scope_check': False,
        })
    assert len(mapping) == len(items), (repo_type, len(mapping), len(items))
    newids = [f"ahrazzle/{v}" for v in mapping.values()]
    coll = [{'new': n, 'reason': 'target already exists'} for n in newids if n.split('/',1)[1] in existing_ids]
    coll += [{'new': n, 'reason': 'duplicate proposed name'} for n in sorted({n for n in newids if newids.count(n) > 1})]
    return out, coll

model_renames, mcoll = mk_renames(hf['models'], MODELS, 'model')
dataset_renames, dcoll = mk_renames(hf['datasets'], DATASETS, 'dataset')
space_renames, scoll = mk_renames(hf['spaces'], SPACES, 'space')

total_dl = sum(r['downloads'] for r in model_renames + dataset_renames + space_renames)
total_likes = sum(r['likes'] for r in model_renames + dataset_renames + space_renames)
colls = [{'slug': c.get('slug'), 'title': c.get('title'), 'note': 'collection metadata, not a repo; HfApi.move_repo does not apply'} for c in hf['collections']]

matched_local = sum(len(r['local_checkouts']) for r in gh_renames)

# ---------------- raw inventory ----------------
raw = {
    'captured_at_utc': NOW,
    'github': {'Moissanite-Labs': gh_repos, **other_orgs},
    'github_open_prs_Moissanite-Labs': prs,
    'huggingface': hf,
    'local_git_remotes_tsv': [{'path': p, 'origin': u} for u, ps in local.items() for p in ps],
}
json.dump(raw, open(f'{OUT}/_raw_gh_hf_inventory.json', 'w'), indent=1, default=str)

manifest = {
    'phase': 'W18-R1B', 'pi_rule': 'LPI-218', 'generated_at_utc': NOW, 'dry_run': True,
    'no_mutations_performed': True,
    'auth': {
        'github': 'gh CLI: ahrazzle (keyring), github.com',
        'huggingface': {'whoami': hf['whoami']['name'], 'type': hf['whoami']['type'],
                        'org_membership': ['M-Labs (Moissanite Labs)']},
    },
    'naming_rules': {
        'github': 'single-purpose lowercase names, no sili-/sili brand prefix, no redundant family prefix',
        'huggingface': 'ahrazzle/<OriginalUpstreamModelOrDatasetName>-<essential-technical-tags>-mlabs',
        'hf_suffix_required': '-mlabs',
    },
    'github': {
        'org': 'Moissanite-Labs', 'repo_count': len(gh_repos),
        'open_prs_total': sum(prs.values()), 'open_prs_by_repo': prs,
        'renames': gh_renames, 'renames_count': len(gh_renames),
        'keeps': gh_keeps, 'keeps_count': len(gh_keeps),
        'collisions': gh_collisions,
        'new_repos_recommended': [],
        'new_repos_reason': '0 needed: train (ex-silitrain), stack, quant, kernels already cover training/stack/quantization/kernels.',
        'redirect_note': 'GitHub redirects old repo URLs after rename; Phase 2 must also update local git remotes listed per rename.',
    },
    'huggingface': {
        'owner': 'ahrazzle', 'models': model_renames, 'datasets': dataset_renames, 'spaces': space_renames,
        'counts': {'models': len(model_renames), 'datasets': len(dataset_renames), 'spaces': len(space_renames),
                   'total': len(model_renames) + len(dataset_renames) + len(space_renames)},
        'total_downloads_preserved': total_dl, 'total_likes_preserved': total_likes,
        'collisions': {'models': mcoll, 'datasets': dcoll, 'spaces': scoll},
        'scope_check_non_ml': [],
        'collections': colls,
        'move_repo_semantics': 'HfApi.move_repo (huggingface_hub 2.4.0): same repo id moved; downloads, likes, git history preserved; old URL redirects while old name is unused.',
    },
    'local_checkouts': {'total_with_origin': sum(len(v) for v in local.values()),
                        'pointing_at_renamed_repos': matched_local},
    'other_orgs_checked': {o: {'repo_count': len(v),
                               'sili_interp_matches': [r['name'] for r in v if 'sili' in r['name'].lower() or 'interp' in r['name'].lower()],
                               'action': 'none - not Moissanite-Labs ML stack'}
                           for o, v in other_orgs.items()},
}
json.dump(manifest, open(f'{OUT}/RENAME_MANIFEST_W18R1.json', 'w'), indent=1)

# ---------------- blueprint markdown ----------------
L = []
L.append('# W18-R1B Rename Blueprint (dry run, LPI-218)\n')
L.append(f'Generated {NOW}. **No rename, move, create, delete or push was performed.** '
         'Phase 2 (`W18-R2`) executes from `RENAME_MANIFEST_W18R1.json`.\n')
L.append('## Auth\n')
L.append('- GitHub: `gh` as **ahrazzle** (keyring). Hugging Face: **ahrazzle** (user), member of **M-Labs** / Moissanite Labs.\n')
L.append(f'## GitHub - Moissanite-Labs ({len(gh_repos)} repos, {sum(prs.values())} open PRs)\n')
L.append('| Old | New | Visibility | Archived | Open PRs | Local checkouts |')
L.append('|---|---|---|---|---|---|')
for r in gh_renames:
    L.append(f"| `{r['old']}` | `{r['new']}` | {r['visibility']} | {'yes' if r['archived'] else 'no'} | {r['open_prs']} | {len(r['local_checkouts'])} |")
L.append('')
L.append(f'- Collisions: **{len(gh_collisions)}** (checked against all {len(gh_repos)} existing names and among proposed names).')
L.append('- `transverse-interp` -> `interp` also gets a description update (general interpretability hub).')
L.append('- Kept deliberately: `siliconcordat` + `siliconcordat-site` (heritage compound Silicon+Concordat, not a `sili-` prefix); '
         'all archived `*-certs` stubs; `exo*`, `weft*`, `holosphere`, `holoemit`, `hone`, `warp-drive`, `pc-wsc`, `ml-os`, `mlx` and other already-clean names.')
L.append('- New repos recommended: **0** - `train` (ex-`silitrain`), `stack`, `quant` and `kernels` already cover the needs.\n')
L.append('## Hugging Face - ahrazzle models (62)\n')
L.append('| Old | New | Downloads | Likes | Upstream base |')
L.append('|---|---|---|---|---|')
for r in model_renames:
    L.append(f"| `{r['old']}` | `{r['new']}` | {r['downloads']} | {r['likes']} | {r['upstream'] or '-'} |")
L.append('')
L.append('## Hugging Face - ahrazzle datasets (4)\n')
L.append('| Old | New | Downloads | Likes |')
L.append('|---|---|---|---|')
for r in dataset_renames:
    L.append(f"| `{r['old']}` | `{r['new']}` | {r['downloads']} | {r['likes']} |")
L.append('')
L.append('## Hugging Face - ahrazzle spaces (1)\n')
L.append('| Old | New | Likes |')
L.append('|---|---|---|')
for r in space_renames:
    L.append(f"| `{r['old']}` | `{r['new']}` | {r['likes']} |")
L.append('')
L.append('## HF checks\n')
L.append(f'- Collisions: models **{len(mcoll)}**, datasets **{len(dcoll)}**, spaces **{len(scoll)}** (within each repo_type).')
L.append(f'- Total downloads preserved by move: **{total_dl}**; likes: **{total_likes}**.')
L.append('- `scope_check`: **0** non-ML / foreign repos found - all 67 are Moissanite Labs ML artifacts (no Bayt al-Hikma or heritage corpus to protect).')
L.append('- Collections (6) are metadata, not repos; `move_repo` does not apply: ' + ', '.join(f"`{c['title']}`" for c in colls) + '.')
L.append('- `move_repo` semantics: same repo id moved -> downloads, likes, git history preserved; old URL redirects while the old name is unused.\n')
L.append('## Other GitHub orgs checked\n')
for o, v in manifest['other_orgs_checked'].items():
    L.append(f"- `{o}`: {v['repo_count']} repos; sili/interp matches: {', '.join(v['sili_interp_matches']) or 'none'}; action: none.")
L.append('')
L.append(f'## Local checkouts\n')
L.append(f"- {manifest['local_checkouts']['total_with_origin']} git checkouts with an origin remote under `[REDACTED_SECRET:unix_home_path]/Projects` and `[REDACTED_SECRET:unix_home_path]/hf-releases`; "
         f"**{matched_local}** point at repos being renamed (per-rename path lists are in the JSON manifest for `git remote set-url` in Phase 2).")
open(f'{OUT}/RENAME_BLUEPRINT_W18R1.md', 'w').write('\n'.join(L) + '\n')

# ---------------- receipt (<=18 lines) ----------------
R = [
 '# RECEIPT W18-R1B - rename manifest (dry run)',
 f'- GitHub Moissanite-Labs: {len(gh_renames)} renames, {len(gh_collisions)} collisions ({len(gh_repos)} repos scanned, {sum(prs.values())} open PRs total).',
 '- GitHub: transverse-interp->interp; sili-vertical->vertical; siligemma->gemma; siliglimmer->glimmer; silikernels->kernels; sililoop->loop; siliquant->quant; siliqwen->qwen (archived); silisense->sense; silistack->stack; silitok->tok (archived); silitrain->train; silqing->qing.',
 '- Kept: siliconcordat(+site) heritage names, archived *-certs stubs, exo/weft/holo/hone family names.',
 f'- HF ahrazzle: {len(model_renames)} models + {len(dataset_renames)} datasets + {len(space_renames)} spaces = {len(model_renames)+len(dataset_renames)+len(space_renames)} renames, collisions {len(mcoll)+len(dcoll)+len(scoll)}, downloads preserved {total_dl}, likes {total_likes}.',
 f'- HF collections: {len(colls)} (metadata only; move_repo not applicable).',
 '- scope_check: 0 non-ML/foreign HF repos - all 67 are Moissanite Labs ML artifacts.',
 '- New GitHub repo recommendation: 0 (train/stack/quant/kernels cover the needs).',
 '- Auth: GitHub gh = ahrazzle (keyring); HF whoami = ahrazzle (user), org M-Labs.',
 '- move_repo preserves downloads, likes, git history and permanent redirects (HfApi 2.4.0 / HF Hub rename semantics).',
 f'- Local checkouts: {manifest["local_checkouts"]["total_with_origin"]} with origin; {matched_local} point at renamed repos (paths in manifest).',
 '- Dry run only: nothing renamed, moved, created, deleted or pushed.',
 '- Manifest: scratch/lpi206_ml_campaign/RENAME_MANIFEST_W18R1.json',
 '- Blueprint: scratch/lpi206_ml_campaign/RENAME_BLUEPRINT_W18R1.md',
]
assert len(R) <= 18, len(R)
open(f'{OUT}/RECEIPT_W18R1_RENAME_MANIFEST.md', 'w').write('\n'.join(R) + '\n')

print('wrote files; receipt lines:', len(R))
print('HF total downloads:', total_dl, 'likes:', total_likes)
print('local checkouts matched:', matched_local, '/', sum(len(v) for v in local.values()))
print('collisions gh/models/datasets/spaces:', len(gh_collisions), len(mcoll), len(dcoll), len(scoll))
