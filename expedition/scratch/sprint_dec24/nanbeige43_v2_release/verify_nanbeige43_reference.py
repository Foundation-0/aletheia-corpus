"""Replay SOP-13 with upstream from_pretrained and logits_to_keep, no decoder hooks."""
from pathlib import Path
import json
import subprocess
import time
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))

import eval_nanbeige43_v2 as ev
import nanbeige_spheremap as sp
from quantize_nanbeige43_v2 import ROOT, SNAP, require, gpu_setup, cleanup, write_json
import torch
from transformers import PreTrainedTokenizerFast


@torch.inference_mode()
def verify(uuid):
    sp.verify_assets(SNAP)
    _, cls = sp.local_model_types(SNAP)
    # Use the verified fast tokenizer directly. Rebuilding it via the slow
    # SentencePiece extension crashes under Python -W error. The exact token
    # digest and NLL must still match the recorded upstream corpus.
    tok = PreTrainedTokenizerFast(tokenizer_file=str(SNAP / "tokenizer.json"))
    model = cls.from_pretrained(SNAP, local_files_only=True, dtype=torch.bfloat16,
                                attn_implementation="sdpa").eval()
    require(sum(t.numel() for t in model.parameters()) == sp.PARAMS, "incomplete load")
    # Keep both vocabulary matrices in their source BF16 representation. Move only
    # the selected embedding rows to CUDA so all 22 decoder layers can stay resident.
    for layer in model.model.layers:
        rope = layer.self_attn.rotary_emb
        require(torch.equal(rope.inv_freq, rope._compute_inv_freq(device="cpu")), "RoPE frequency drift")
    with ev.Sampler(uuid) as sampler:
        model.model.layers.cuda()
        model.model.norm.cuda()
        model.lm_head.cuda()
        losses, first, tokens = [], [], []
        for text in ev.CORPUS:
            ids = tok(text, return_tensors="pt").input_ids
            tokens.append(ids[0].tolist())
            embeds = model.model.embed_tokens(ids).cuda()
            for offset in range(0, ids.shape[1]-1, ev.CHUNK):
                labels = ids[0, offset+1:offset+1+ev.CHUNK].cuda()
                positions = torch.arange(offset, offset+len(labels), device="cuda")
                out = model(inputs_embeds=embeds, use_cache=False, logits_to_keep=positions)
                scores = ev.checked(out.logits[0])
                require(scores.shape == (len(labels), 166144), "logit chunk")
                loss = torch.nn.functional.cross_entropy(scores, labels, reduction="sum")
                losses.append((loss.item(), len(labels)))
                if offset == 0:
                    first.append(torch.nn.functional.cross_entropy(scores[:1].double(), labels[:1]).item())
        result = {**ev.perplexity(losses), "token_ids_sha256": ev.digest_json(tokens)}
        recorded = sp.read_json(ROOT / ev.RECEIPT)["arms"][ev.REFERENCE]["corpus"]
        print(result, recorded, flush=True)
        require(result == recorded, "independent BF16 replay mismatch")
        peak = torch.cuda.max_memory_allocated()/2**20
        sampler.through(time.monotonic())
        board = max(s.memory_mib for s in sampler.samples)
        require(max(peak, board, torch.cuda.max_memory_reserved()/2**20) < 8192, "VRAM")
    return {"revision": sp.REV, "first_prediction_nll_per_passage": first, "corpus": result,
            "method": "Pinned fast tokenizer and upstream from_pretrained, all decoder layers resident, CPU embedding lookup, logits_to_keep <= 8",
            "peak_allocated_mib": peak, "peak_sampled_board_mib": board, "matches_streaming": True}


if __name__ == "__main__":
    gpu_setup()
    torch.use_deterministic_algorithms(True)
    uuid = subprocess.check_output(["nvidia-smi", "--id=0", "--query-gpu=uuid",
                                    "--format=csv,noheader"], text=True, timeout=10).strip()
    result = verify(uuid)
    result["post_cleanup_allocated_bytes"] = cleanup()
    if "--stdout" in sys.argv:
        print(json.dumps(result, sort_keys=True, allow_nan=False))
    else:
        write_json(ROOT / "bf16_replay.json", result)
