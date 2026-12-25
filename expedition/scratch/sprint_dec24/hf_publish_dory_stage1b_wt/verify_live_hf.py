from hashlib import file_digest
import json
from pathlib import Path
import re
import sys
from urllib.request import urlopen

from huggingface_hub import HfApi, get_hf_file_metadata, hf_hub_download, hf_hub_url

repo_id, staged = sys.argv[1], Path(sys.argv[2])
api = HfApi()
model = api.model_info(repo_id, token=False, files_metadata=True)
if model.private or not model.config or not model.sha:
    raise SystemExit('Public visibility, parsed config or revision missing')
remote = {f.rfilename: f for f in model.siblings}
local = {str(p.relative_to(staged)) for p in staged.rglob('*') if p.is_file()}
if remote.keys() - local - {'.gitattributes'} or local - remote.keys():
    raise SystemExit(f'File listing differs: {remote.keys() ^ local}')
manifest = (staged / 'SHA256SUMS').read_bytes()
files = {}
for line in manifest.decode().splitlines():
    checksum, filename = line.split('  ', 1)
    files[filename.removeprefix('./')] = checksum
for name in ('model.safetensors', 'mtp4_sidecar_w8.safetensors'):
    info = get_hf_file_metadata(hf_hub_url(repo_id, name, revision=model.sha), token=False)
    if info.etag != files[name] or info.size != (staged / name).stat().st_size:
        raise SystemExit(f'Weight metadata mismatch: {name}')
for name in sorted(local - {'model.safetensors', 'mtp4_sidecar_w8.safetensors'}):
    downloaded = Path(hf_hub_download(repo_id, name, revision=model.sha, token=False))
    if name == 'SHA256SUMS':
        if downloaded.read_bytes() != manifest:
            raise SystemExit('Live SHA256SUMS differs')
    else:
        with downloaded.open('rb') as handle:
            if file_digest(handle, 'sha256').hexdigest() != files[name]:
                raise SystemExit(f'Live file checksum mismatch: {name}')
    if name == 'README.md':
        readme = str(downloaded)
with urlopen(f'https://huggingface.co/{repo_id}', timeout=25) as response:
    html = response.read().decode()
with urlopen(f'https://huggingface.co/api/models/{repo_id}', timeout=25) as response:
    api_response = json.load(response)
tracking = re.search(r'(?:&quot;|")trackDownloads(?:&quot;|"):\s*(true|false)', html)
tracking_enabled = tracking.group(1) == 'true' if tracking else api_response.get('trackDownloads') is True
if not tracking_enabled or 'Downloads are not tracked' in html:
    raise SystemExit('Hub download tracking not confirmed')
print(json.dumps({
    'repo': model.id, 'commit': model.sha, 'private': model.private,
    'trackDownloads': tracking_enabled, 'files': len(remote),
    'total_bytes': sum(x.size for x in remote.values()),
    'sha256_manifest_entries': len(files), 'readme_local_copy': readme,
}, indent=2))
