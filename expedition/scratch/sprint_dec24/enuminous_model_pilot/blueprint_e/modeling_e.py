"""Shared model entry points for supervised training, scoring, and cold reloads."""
from contextlib import nullcontext
from decimal import Decimal
import math
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

import torch
from torch.nn import functional as functional
from transformers import AutoModelForCausalLM, AutoTokenizer

from build_partitions_e import arc_fields
from common_e import BASE, CFG, DOMAINS, HERE, ROOT, emit, read_json, require
from lora_e import install, uninstall
from mbpp_sandbox import extract_python, verify

NUMBER = re.compile(r"(?m)^####[ \t]*([-+]?(?:\d[\d,]*(?:\.\d+)?|\.\d+))[ \t]*$")
LABEL = re.compile(r"[ \t\n]*([A-E])(?:[.)])?[ \t\n]*", re.ASCII)


def load_model(path, dtype, device):
    model = AutoModelForCausalLM.from_pretrained(path, dtype=dtype, local_files_only=True,
                                                  trust_remote_code=False, use_safetensors=True)
    require(type(model).__name__ == "Qwen2ForCausalLM" and model.config.model_type == "qwen2", "model must be vanilla Qwen2")
    return model.to(device).eval()


def load_tokenizer():
    tokenizer = AutoTokenizer.from_pretrained(BASE, local_files_only=True, trust_remote_code=False)
    require(tokenizer.chat_template and tokenizer.pad_token_id is not None, "base chat and pad tokens are required")
    return tokenizer


def exercise(row, domain):
    if domain == "math":
        prompt = row["question"] + "\nSolve the problem and end your response with #### <number> on its own line."
        return prompt, row["answer"]
    if domain == "sci":
        choices, labels, keys = arc_fields(row)
        options = [f"{label}. {item[1]}" for label, item in zip(labels, choices, strict=True)]
        prompt = "\n".join([row["question"], *options, "Reply with only the letter of the correct choice."])
        return prompt, labels[keys.index(row["answerKey"])]
    require(domain == "code", f"unknown task domain: {domain}")
    return row["text"] + "\nReturn the Python function and any required imports.", row["code"]


def prompt_ids(tokenizer, prompt):
    result = tokenizer.apply_chat_template([dict(role="user", content=prompt)], tokenize=True,
                                           return_dict=False, add_generation_prompt=True)
    require(isinstance(result, list) and result, "chat prompt must produce token IDs")
    return result


def labeled(tokenizer, prompt, completion):
    start = prompt_ids(tokenizer, prompt)
    full = tokenizer.apply_chat_template([dict(role="user", content=prompt),
                                          dict(role="assistant", content=completion)], tokenize=True,
                                         return_dict=False, add_generation_prompt=False)
    require(full[:len(start)] == start, "chat template assistant prefix drift")
    stop = len(full) - 1 - full[::-1].index(tokenizer.eos_token_id)
    require(stop > len(start), "empty assistant answer")
    # Trim the assistant terminator so every scored label belongs to the raw answer.
    return full[:stop], [-100] * len(start) + full[len(start):stop]


def supervise(rows, domain, tokenizer):
    prompts_and_answers = [exercise(row, domain) for row in rows]
    return [labeled(tokenizer, prompt, answer) for prompt, answer in prompts_and_answers]


def batches(rows, size):
    for index in range(0, len(rows), size):
        yield rows[index:index + size]


def tensors(rows, pad, device):
    width = max(len(tokens) for tokens, _ in rows)
    ids = torch.full((len(rows), width), pad, dtype=torch.long)
    mask = torch.zeros_like(ids)
    labels = torch.full_like(ids, -100)
    for i, (inputs, target) in enumerate(rows):
        count = len(inputs)
        ids[i, :count] = torch.tensor(inputs)
        mask[i, :count] = 1
        labels[i, :count] = torch.tensor(target)
    return tuple(tensor.to(device) for tensor in (ids, mask, labels))


def forward_hidden(model, ids, mask):
    return model.model(input_ids=ids, attention_mask=mask, use_cache=False).last_hidden_state


def loss_values(model, hidden, labels):
    target = labels[:, 1:]
    active = target != -100
    logits = model.lm_head(hidden[:, :-1][active])
    return functional.cross_entropy(logits.float(), target[active], reduction="none")


def forward_train(model, row, pad, device):
    ids, mask, labels = tensors([row], pad, device)
    require(ids.shape[1] <= CFG["train"]["max_tokens"], "training sequence exceeds the pinned token budget")
    context = torch.autocast("cuda", dtype=torch.bfloat16) if device.type == "cuda" else nullcontext()
    with context:
        hidden = forward_hidden(model, ids, mask)
        return loss_values(model, hidden, labels).mean()


def schedule_training(examples):
    settings = CFG["train"]
    plans = {}
    for domain in DOMAINS:
        rng = random.Random(settings["seed"] + DOMAINS.index(domain))
        take = settings["steps"][domain] * settings["accumulate"]
        pool = list(range(len(examples[domain])))
        require(0 < len(pool) <= take, "optimizer schedule cannot cover the locked training split")
        draws = []
        while len(draws) < take:
            rng.shuffle(pool)
            draws.extend(pool)
        plans[domain] = [(domain, i) for i in draws[:take]]
    # Fairly interleave at microbatch granularity while preserving matched exposure.
    keyed = sorted((step / len(plans[domain]), domain, index)
                   for domain in DOMAINS for step, (_, index) in enumerate(plans[domain]))
    plans["joint"] = [(domain, index) for _, domain, index in keyed]
    require(len(plans["joint"]) == settings["steps"]["joint"] * settings["accumulate"], "joint step budget drift")
    return plans


def train_adapter(model, tokenizer, examples, schedule, device):
    cfg = CFG["train"]
    torch.manual_seed(cfg["seed"])
    targets = install(model, cfg["rank"], cfg["alpha"])
    model.activation_checkpointing_enable(activation_checkpointing_kwargs=dict(use_reentrant=False))
    model.train()
    optimizer = torch.optim.AdamW([param for param in model.parameters() if param.requires_grad], lr=cfg["lr"])
    try:
        for batch in batches(schedule, cfg["accumulate"]):
            optimizer.zero_grad(set_to_none=True)
            for domain, index in batch:
                loss = forward_train(model, examples[domain][index], tokenizer.pad_token_id, device)
                (loss / len(batch)).backward()
            torch.nn.utils.clip_grad_norm_(optimizer.param_groups[0]["params"], 1.0, error_if_nonfinite=True)
            optimizer.step()
            del loss
        return {key + "." + factor: getattr(adapter, factor).detach().to("cpu", dtype=torch.bfloat16).contiguous()
                for key, adapter in targets.items() for factor in ("a", "b")}
    finally:
        model.activation_checkpointing_disable()
        uninstall(model)
        model.eval()


def row_chunks(active, count):
    start, end = 0, 0
    for index, value in enumerate(active, start=1):
        end += value
        if index % count == 0 or index == len(active):
            yield start, end
            start = end


class Scorer:
    def __init__(self, model, tokenizer, records, device, *, domains=DOMAINS):
        self.model = model
        self.pad = tokenizer.pad_token_id
        self.device = device
        self.rows = {}
        for domain in domains:
            examples = supervise(records[domain], domain, tokenizer)
            ordered = sorted(enumerate(examples), key=lambda item: (len(item[1][0]), item[0]))
            groups = []
            for batch in batches(ordered, CFG["eval"]["batch"]):
                indices, rows = zip(*batch, strict=True)
                lengths = [sum(label != -100 for label in labels[1:]) for _, labels in rows]
                groups.append((indices, lengths, tensors(rows, self.pad, device)))
            self.rows[domain] = groups
        windows = []
        for row in records["gen"]:
            ids = tokenizer.encode(row["text"], add_special_tokens=False)[:CFG["data"]["gen_tokens"]]
            require(len(ids) == CFG["data"]["gen_tokens"], "generalization token window shortened")
            windows.append((ids, ids))
        self.gen = [tensors(batch, self.pad, device) for batch in batches(windows, CFG["eval"]["batch"])]
        self.teacher = []

    @torch.inference_mode()
    def nll(self):
        result = {}
        for domain, groups in self.rows.items():
            rows = {}
            for indices, lengths, (ids, mask, labels) in groups:
                hidden = forward_hidden(self.model, ids, mask)
                target = labels[:, 1:]
                active = target != -100
                inputs, targets = hidden[:, :-1][active], target[active]
                nll = []
                for vector, gold in zip(inputs.split(64), targets.split(64), strict=True):
                    logits = self.model.lm_head(vector)
                    nll.append(functional.cross_entropy(logits.float(), gold, reduction="none"))
                values = torch.cat(nll)
                local = torch.stack([values[start:end].mean() for start, end in row_chunks(lengths, 1)]).tolist()
                rows.update(zip(indices, local, strict=True))
            result[domain] = [rows[i] for i in range(len(rows))]
        return result

    @torch.inference_mode()
    def generalization(self, *, record_teacher=False):
        nll, kl = [], []
        if record_teacher:
            require(not self.teacher, "teacher generalization reference already recorded")
        width = CFG["data"]["gen_tokens"] - 1
        chunk_size = 64
        number = 0
        for ids, mask, _ in self.gen:
            hidden = forward_hidden(self.model, ids, mask)[:, :-1].flatten(0, 1)
            gold = ids[:, 1:].reshape(-1)
            nll_tokens, kl_tokens = [], []
            for vectors, targets in zip(hidden.split(chunk_size), gold.split(chunk_size), strict=True):
                logits = self.model.lm_head(vectors)
                log_probs = logits.float().log_softmax(dim=-1)
                nll_tokens.append(-log_probs.gather(1, targets[:, None]).squeeze(1))
                if record_teacher:
                    self.teacher.append(logits.cpu())
                else:
                    ref = self.teacher[number].to(self.device, dtype=torch.float32)
                    ref_log = ref.log_softmax(dim=-1)
                    kl_tokens.append((ref_log.exp() * (ref_log - log_probs)).sum(dim=-1))
                    number += 1
            nll.extend(torch.cat(nll_tokens).reshape(-1, width).mean(dim=1).tolist())
            kl.extend([0.0] * len(ids) if record_teacher else
                      torch.cat(kl_tokens).reshape(-1, width).mean(dim=1).clamp_min(0).tolist())
        require(record_teacher or number == len(self.teacher), "teacher KL store length drift")
        return dict(gen_nll=nll, kl_rows=kl)


def greedy(model, tokenizer, prompts, max_new_tokens, device):
    outputs = {}
    prepared = [(index, prompt_ids(tokenizer, prompt)) for index, prompt in enumerate(prompts)]
    ordered = sorted(prepared, key=lambda entry: (len(entry[1]), entry[0]))
    for batch in batches(ordered, CFG["eval"]["batch"]):
        width = max(len(ids) for _, ids in batch)
        tokens = torch.full((len(batch), width), tokenizer.pad_token_id, dtype=torch.long)
        mask = torch.zeros_like(tokens)
        for i, (_, ids) in enumerate(batch):
            tokens[i, -len(ids):] = torch.tensor(ids, dtype=torch.long)
            mask[i, -len(ids):] = 1
        with torch.inference_mode():
            generated = model.generate(input_ids=tokens.to(device), attention_mask=mask.to(device),
                                       do_sample=False, max_new_tokens=max_new_tokens, use_cache=True,
                                       pad_token_id=tokenizer.pad_token_id)
        for index, decoded in zip((i for i, _ in batch),
                                  tokenizer.batch_decode(generated[:, width:], skip_special_tokens=True), strict=True):
            outputs[index] = decoded
    return [outputs[index] for index in range(len(prepared))]


def greedy_answer(text, row, domain):
    if domain == "math":
        match = NUMBER.findall(text)
        target = NUMBER.findall(row["answer"])
        require(len(target) == 1, "GSM8K reference must have a single #### number")
        return len(match) == 1 and Decimal(match[0].replace(",", "")) == Decimal(target[0].replace(",", ""))
    if domain == "sci":
        match = LABEL.fullmatch(text)
        return match is not None and match[1] == exercise(row, domain)[1]
    require(domain == "code", "unexpected execution domain")
    return verify(extract_python(text), row["test_list"], row["test_setup_code"])


@torch.inference_mode()
def probe(model, ids):
    token_ids = torch.tensor([ids], device=next(model.parameters()).device)
    return model(input_ids=token_ids, use_cache=False).logits[0].float().cpu()


def cold_worker(request_file, response_file):
    spec = read_json(request_file)
    torch.set_num_threads(2)
    model = load_model(spec["checkpoint"], getattr(torch, spec["dtype"]), torch.device("cpu"))
    logits = probe(model, spec["ids"])
    emit(Path(response_file), dict(logits=logits.tolist(), parameters=sum(p.numel() for p in model.parameters()),
                                   layers=model.config.num_hidden_layers, architecture=type(model).__name__))


def cold_reload(model, checkpoint, ids, *, inputs_dtype):
    require(checkpoint.resolve().is_relative_to(ROOT.resolve()), "checkpoint must be outside the workspace")
    model.save_pretrained(checkpoint, safe_serialization=True)
    base = probe(model, ids)
    with tempfile.TemporaryDirectory(prefix="lpi420-e-cold-", dir=ROOT) as name:
        request, response = Path(name) / "request.json", Path(name) / "response.json"
        emit(request, dict(checkpoint=str(checkpoint), ids=ids, dtype=inputs_dtype))
        child_env = dict(os.environ, CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1")
        flags = ["-I", "-B", *(["-O"] if sys.flags.optimize else [])]
        for warning_filter in sys.warnoptions:
            flags.extend(("-W", warning_filter))
        subprocess.run([sys.executable, *flags, str(HERE / "pilot_e_stage1.py"), "--cold-worker",
                        str(request), str(response)], cwd=name, env=child_env, check=True, timeout=240)
        result = read_json(response)
    require(result["architecture"] == "Qwen2ForCausalLM"
            and result["parameters"] == sum(p.numel() for p in model.parameters())
            and result["layers"] == model.config.num_hidden_layers, "cold model topology drift")
    value = (base - torch.tensor(result["logits"], dtype=torch.float32)).abs().max().item()
    require(math.isfinite(value), "nonfinite cold-reload difference")
    return value
