from pathlib import Path
s=(Path.home()/'hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/qwen35_spheremap.py').read_text()
s='''"""Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4 text-only inference.
Use load_packed(folder, "cuda") with torch.inference_mode(), text token IDs
and Transformers 5.24. CPU (including Apple hosts) uses a slow torch reference.
CUDA keeps W8 PLE in pinned host RAM. Avoid moving the loaded model via .to().
"""
'''+s[s.index('import json'):]
s=s[:s.index('    if kind == 8:')]+'''    if kind == 2:
'''+s[s.index('        coarse = data.reshape'):]
s=s[:s.index('        if KIND == 8:')]+'''        if KIND == 2:
'''+s[s.index('            step = lane[None, :]'):]
s=s[:s.index('            # Untied')]+'''            # One symmetric scale per vocab row. Match the embedding cast.
            s = tl.load(SCALE + row).to(tl.float32)
            for start in range(0, K, BLOCK):
                j = start + tl.arange(0, BLOCK)
                value = tl.load(DATA + row * K + j, j < K, 0).to(tl.float32)
                w = (value * s).to(X.dtype.element_ty)
                x = tl.load(X + m * K + j, j < K, 0).to(tl.float32)
                acc += x * w.to(tl.float32)
'''+s[s.index('        y = tl.sum(acc, 0)'):]
s=s.replace('rows * (K // 64) + start // 64','rows').replace(').to(tl.float16)\n            x = tl.load',')\n            x = tl.load').replace('group per row','chunk per row')
s=s.replace('        aux = self.aux[start:end]', '''        if self.kind == 8:
            return (self.data[start:end].float() * self.scales[start:end,None].float()).to(dtype or self.dtype)
        aux = self.aux[start:end]''')
Path('gemma4_spheremap.py').write_text(s[:s.index('class PackedEmbedding')])
