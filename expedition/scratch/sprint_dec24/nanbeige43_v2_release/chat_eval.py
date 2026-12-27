"""Read-only evaluation. Run via bash run_chat_eval.sh."""
import sys, time, subprocess, hashlib
from pathlib import Path
from datetime import datetime, timezone
sys.path.insert(0, str(Path(__file__).resolve().parent))
import eval_nanbeige43_v2 as e
import torch, transformers
from transformers import AutoTokenizer

prompts = [
    "Compute 17 + 25 and state only the final integer.",
    "Solve 3x + 7 = 28 for x. Give a brief derivation and the final value.",
    "Write a concise Python function `is_prime(n: int) -> bool` that handles n <= 1.",
    "If all blips are zogs and no zogs are trams, can any blip be a tram? Answer yes or no and explain in one sentence.",
    "In two sentences, explain why rotating a weight matrix with a Hadamard transform reduces 4-bit quantization error.",
]
dialogue = [dict(role=role, content=content) for role,content in [
    ("user", "Our neighborhood library wants to start a seed exchange this spring. We have one empty drawer near the front desk and a small group of volunteers. How should we organize it?"),
    ("assistant", "Use a few cardboard dividers to separate vegetables, herbs, and flowers. Within each section, sort the packets alphabetically by plant name. Ask donors to label each envelope with the variety, the year the seeds were collected, and any planting instructions. Leave a stack of empty envelopes and a pencil beside the drawer. A volunteer can check the labels once a week and set aside any packets that are damp or damaged."),
    ("user", "Some visitors have never grown anything before. Can you draft a short sign that explains how to take part and makes it clear that returning seeds is optional?"),
    ("assistant", "Welcome to the library seed exchange! Open the drawer and choose a packet you would like to grow. If you only need a few seeds, take an empty envelope and copy the name and planting instructions onto it. Please leave the rest for another gardener. You can bring seeds from your harvest to share in the fall, but you are welcome to take seeds even if you have none to give. Ask at the front desk if you need help getting started."),
]]
tier = e.TIERS[1]
folder = e.ROOT / tier
work = Path(sys.argv[1])

def measure(arm, uuid, tok, inputs, dialogue_ids):
    torch.cuda.reset_peak_memory_stats()
    with e.Sampler(uuid) as s:
        model = e.reference() if arm == e.REFERENCE else e.sp.load_packed(folder, "cuda")
        model.eval()
        ids = torch.tensor([dialogue_ids], device="cuda")
        rows, losses, past = [], [], None
        for i in range(0, len(dialogue_ids)-1, 8):
            target = ids[0,i+1:i+9]
            out = model.model(input_ids=ids[:,i:i+len(target)], past_key_values=past, use_cache=True)
            past = out.past_key_values
            logits = e.checked(e.sp.project(model, out.last_hidden_state[0]))
            losses.append((torch.nn.functional.cross_entropy(logits.double(),target,reduction="sum").item(),len(target)))
            rows.append(logits.cpu())
        del out, past, logits
        score = e.perplexity(losses)
        print(arm,score)
        batch = [torch.tensor([p],device="cuda") for p in inputs]
        e.greedy(model,batch[0],2,None)
        torch.cuda.synchronize()
        start = time.monotonic()
        outputs = []
        for i,p in enumerate(batch,1):
            outputs.append(e.greedy(model,p,96,tok.eos_token_id))
            print(arm,i,len(outputs[-1][0]),outputs[-1][0][-1])
        torch.cuda.synchronize()
        end = time.monotonic()
        s.through(end)
        samples = tuple(s.samples)
        n = sum(len(x[0]) for x in outputs)
        stats = e.energy(samples,start,end,n,s.source)
        stats.update(window="five greedy generations including prefill and any EOS",seconds=end-start,
                     generated_tokens=n,decode_tok_s=(n-5)/sum(x[2] for x in outputs))
        lo = max(i for i,x in enumerate(samples) if x.t<=start)
        hi = next(i for i,x in enumerate(samples) if x.t>=end)
        stats.update(trace_columns=e.Sample._fields,trace_time_origin="generation start, seconds",
                     trace=[x._replace(t=x.t-start) for x in samples[lo:hi+1]])
        examples = {}
        for i,(tokens,pre,dec) in enumerate(outputs,1):
            text = tok.decode(tokens,skip_special_tokens=False)
            repeats = any(tokens[j:j+k]==tokens[j+k:j+2*k]==tokens[j+2*k:j+3*k]
                          for k in range(1,len(tokens)//3+1) for j in range(len(tokens)-3*k+1))
            examples[f"P{i}"] = dict(prompt=prompts[i-1],token_ids=tokens,completion=text,
                final_answer=text.partition("</think>")[2].removesuffix(tok.eos_token).strip(),
                stop="eos" if tokens[-1]==tok.eos_token_id else "length",triple_repeat=repeats,
                prefill_seconds=pre,decode_seconds=dec)
        result = dict(corpus=score,examples=examples,nvml_telemetry=stats,nan_logits=0,inf_logits=0,
            peak_allocated_mib=torch.cuda.max_memory_allocated()/2**20,
            peak_reserved_mib=torch.cuda.max_memory_reserved()/2**20,
            peak_sampled_board_mib=max(x.memory_mib for x in s.samples))
    return result,rows

@torch.inference_mode()
def run():
    props = e.gpu_setup()
    torch.manual_seed(e.SEED)
    torch.use_deterministic_algorithms(True)
    uuid = subprocess.check_output(["nvidia-smi","--id=0","--query-gpu=uuid","--format=csv,noheader"],text=True).strip()
    digest = e.sha256(folder/"model.safetensors")
    e.require(digest==e.read_json(folder/"quant_manifest.json")["model_sha256"],"packed SHA")
    for name in ["tokenizer.json","tokenizer_config.json","nanbeige_spheremap.py"]:
        src = e.HERE if name.endswith(".py") else e.SNAP
        e.require(e.sha256(src/name)==e.sha256(folder/name),name)
    tok = AutoTokenizer.from_pretrained(e.SNAP,local_files_only=True)
    inputs = [tok.apply_chat_template([dict(role="user",content=p)],tokenize=True,add_generation_prompt=True) for p in prompts]
    ids = tok.apply_chat_template(dialogue,tokenize=True,add_generation_prompt=False)
    e.require(len(ids)>200 and tok.eos_token_id==166101,"chat protocol")
    data = dict(model=e.REPO,revision=e.REV,source_sha256=e.SHARDS,model_sha256=digest,
        gpu=props.name,uuid=uuid,torch=torch.__version__,transformers=transformers.__version__,
        timestamp_utc=datetime.now(timezone.utc).isoformat(),arms={},
        protocol=dict(template_sha256=hashlib.sha256(tok.chat_template.encode()).hexdigest(),
        tokenizer=type(tok).__name__,add_generation_prompt=True,thinking="template default",
        prompt_ids=inputs,greedy=True,max_new_tokens=96,eos=166101,streamed_bf16_layers=22-e.RESIDENT_LAYERS,
        dialogue=dialogue,dialogue_ids=ids,chunk_tokens=8,scoring="All next tokens including system, user, assistant and formatting. Cached causal chunks. NLL and BF16-to-IH4 KL in nats. Top-1 agreement with BF16."))
    for arm in [e.REFERENCE,tier]:
        print("Starting",arm,len(ids)-1)
        result,rows = measure(arm,uuid,tok,inputs,ids)
        data["arms"][arm] = result
        result["post_cleanup_allocated_bytes"] = e.cleanup()
        if arm==e.REFERENCE:
            ref = rows
        else:
            data["comparison"] = e.compare_logits(ref,rows)
        e.write_json(work/"run.json",data)

if __name__=="__main__":
    run()
