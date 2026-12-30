"""CPU-only LoRA, projection, safetensors, and measured-schema replay checks."""
import argparse
from collections import Counter
from pathlib import Path
import random
import statistics
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_e import CFG, DET, DOMAINS, EVIDENCE, FREEZE, FULL, ROOT, SEEDS, SPEC, TEACHER
from common_e import canonical, digest, emit, file_hash, offline, pinned_import, require, seeded_arm, verify_operators
from search_e import COORDS, Zoo, primary_arms, search


def fixture_witness():
    tag = dict(math="gsm", sci="arc_easy", code="mbpp")
    sources, parts = {}, {}
    for split, suffix, count in (("cal", "validation", 24), ("test", "test", 150)):
        for domain, key in tag.items():
            name = key + "_" + ("train" if domain == "math" and split == "cal" else suffix)
            sources[name] = digest(("synthetic " + name).encode())
            parts[f"{split}_{domain}"] = [dict(source=name, index=i) for i in range(count)]
    parts["test_gen"] = [dict(index=i) for i in range(96)]
    return dict(partitions=parts, source_sha256=sources)


def fixture_calibration(mode, gains):
    target = tuple((i * 3 + i // 5) % 6 / 4 for i in range(COORDS))
    error = statistics.mean((value - expected)**2 for value, expected in zip(gains, target, strict=True))
    loss = (1.01 if mode == "joint" else 0.971) + .03 * error + (.001 if mode == "raw" else 0.0)
    return dict(nll={domain: loss + i * .0001 for i, domain in enumerate(DOMAINS)}, kl=.005 + .01 * error)


def fixture_measured(witness, frozen):
    selected = {DET, *(seeded_arm(FULL, seed) for seed in SEEDS)}
    primary = primary_arms(frozen["search"]["models"])
    arms = {}
    for arm in (TEACHER, *frozen["search"]["models"]):
        high = arm in selected
        nll = 1.0 if arm == TEACHER else .45 if high else .90
        count = 110 if high else 100
        kl = 0.0 if arm == TEACHER else .01 if high else .03
        arms[arm] = dict(nll={d: [nll] * len(witness["partitions"][f"test_{d}"]) for d in DOMAINS},
                         gen_nll=[1.0] * 96, kl_rows=[kl] * 96)
        if arm in primary:
            arms[arm].update(correct={d: [True] * count + [False] * (150 - count) for d in DOMAINS},
                             chat={key: 2 if high else 1 for key, _ in CFG["chat"]["prompts"]})
    return arms


def fixture_hardware():
    return dict(merge_abs=0.0, cold_reload_abs=0.0, prefill_ratio=1.0, decode_ratio=1.0,
                peak_gib=5.5, exit_allocated_bytes=0, weights_in_workspace=0,
                parameters=CFG["base"]["parameters"], architecture="Qwen2ForCausalLM",
                trust_remote_code=False, nvml={name: dict(prefill_j_per_token=.02, decode_j_per_token=.03)
                                               for name in (TEACHER, DET)}, attribution_verified=True)


def replay_smoke(directory):
    from zoo_replay_e import decision, verify_run

    upstream = pinned_import("rsi", "rsi.experiment")
    rng = random.Random(420)
    policy = upstream.Policy()
    mutations = [upstream.mutate(policy, rng) for _ in range(42)]
    require(all(sum(x != y for x, y in zip(policy.as_dict().values(), p.as_dict().values(), strict=True)) == 1
                for p in mutations), "pinned RSI single-field reference changed")
    dev = upstream.generate_cases(128, 420, "scaffold-reference", "uniform")
    _, timeline = upstream.hillclimb(policy, dev, 42, 421)
    require(len(timeline) == 42 and all(isinstance(item["accepted"], bool) for item in timeline),
            "pinned RSI reference hillclimb changed")
    witness = fixture_witness()
    zoo = Zoo(witness, ("cal", "test"))
    teacher = dict.fromkeys(DOMAINS, 1.0)
    frozen = dict(search=search(fixture_calibration, zoo, teacher), teacher_calibration=teacher,
                  spec_sha256=file_hash(SPEC), witness_sha256=CFG["data"]["witness"])
    metrics = fixture_measured(witness, frozen)
    hardware = fixture_hardware()
    expected = decision(zoo, witness, frozen, metrics, hardware)
    require(expected["outcome"] == "PROMOTE", f"synthetic positive control failed: {expected['gates']}")
    negative = decision(zoo, witness, frozen, metrics, dict(hardware, decode_ratio=.97))
    require(negative["outcome"] == "DO_NOT_PROMOTE" and not negative["gates"]["gate5"],
            "operational negative control did not veto promotion")
    primary = primary_arms(frozen["search"]["models"])
    transcripts = {arm: dict(generation={d: ["fixture"] * 150 for d in DOMAINS},
                             chat={key: "fixture" for key, _ in CFG["chat"]["prompts"]}) for arm in primary}
    emit(directory / FREEZE.name, frozen)
    emit(directory / EVIDENCE.name, dict(metrics=metrics, hardware=hardware, evaluation_once=True,
                                         transcripts=transcripts, primary_arms=primary,
                                         frozen_sha256=file_hash(directory / FREEZE.name),
                                         witness_sha256=CFG["data"]["witness"]))
    emit(directory / "decision_e.json", expected)
    sha = verify_run(directory, witness)
    return dict(proposals=frozen["search"]["proposals"], calls=len(frozen["search"]["trace"]),
                control_proposals=dict(Counter(row["arm"] for row in frozen["search"]["trace"]
                                               if row["kind"] == "proposal")),
                decision_sha256=sha, synthetic_gates=expected["gates"],
                heldout_scored_arms=len(metrics), primary_generation_arms=primary, upstream_rsi_iterations=len(timeline))


def torch_smoke(directory):
    import torch
    from torch.nn import functional as F
    from transformers import Qwen2Config, Qwen2ForCausalLM

    from lora_e import LoRALinear, dense_projection, factor_gram, install, mixing, uninstall
    from modeling_e import cold_reload, forward_train, labeled, load_tokenizer

    torch.set_num_threads(2)
    torch.manual_seed(420)
    device = torch.device("cpu")
    config = Qwen2Config(vocab_size=128, hidden_size=32, intermediate_size=64, num_hidden_layers=2,
                         num_attention_heads=4, num_key_value_heads=2, tie_word_embeddings=True,
                         pad_token_id=0, bos_token_id=1, eos_token_id=2)
    model = Qwen2ForCausalLM(config)
    targets = install(model, 16, 32)
    require(len(targets) == 14 and all(isinstance(layer, LoRALinear) for layer in targets.values()),
            "multi-layer LoRA coverage drift")
    tokenizer = load_tokenizer()
    ids, labels = labeled(tokenizer, "Compute one plus two.", "The answer is three.")
    prompt = sum(label == -100 for label in labels)
    require(0 < prompt < len(ids) and labels[:prompt] == [-100] * prompt
            and labels[prompt:] == ids[prompt:], "assistant mask drift")
    sample = [i % config.vocab_size for i in ids], [i % config.vocab_size if i != -100 else i for i in labels]
    model.activation_checkpointing_enable(activation_checkpointing_kwargs=dict(use_reentrant=False))
    model.train()
    optimizer = torch.optim.SGD([p for p in model.parameters() if p.requires_grad], lr=.05)
    for _ in range(2):
        loss = forward_train(model, sample, 0, device)
        require(torch.isfinite(loss).item(), "nonfinite checkpointed loss")
        loss.backward()
        require(all(p.grad is not None and torch.isfinite(p.grad).all().item()
                    for p in model.parameters() if p.requires_grad), "LoRA backward produced invalid gradients")
        optimizer.step()
        optimizer.zero_grad(set_to_none=True)
    model.activation_checkpointing_disable()
    model.eval()
    merge_abs, max_pair, max_norm, factor_error = 0., 0., 0., 0.
    with torch.no_grad():
        for target in targets.values():
            factors = [(target.a, target.b)]
            factors.extend((torch.randn_like(target.a) * .06, torch.randn_like(target.b) * .06) for _ in range(2))
            deltas = [target.scale * (right @ left) for left, right in factors]
            projection = dense_projection(deltas)
            raw_norms = torch.stack([delta.double().norm() for delta in deltas])
            flat = projection.flatten(1)
            inner = flat @ flat.T
            max_norm = max(max_norm, float((flat.norm(dim=1) - raw_norms).abs().max()))
            max_pair = max(max_pair, float((inner - torch.diag(inner.diag())).abs().max()))
            gram = factor_gram(factors) * target.scale**2
            coeff = mixing(gram)
            predicted = coeff @ torch.stack([delta.flatten().double() for delta in deltas])
            factor_error = max(factor_error, float((predicted - flat).abs().max()))
            x = torch.randn(5, target.base.in_features)
            merged = target.base.weight.clone()
            runtime = target(x)
            for gain, (left, right), delta in zip((1., .5, 1.25), factors, deltas, strict=True):
                merged.add_(delta, alpha=gain)
                if gain != 1.:
                    runtime += gain * target.scale * F.linear(F.linear(x, left), right)
            algebraic = F.linear(x, merged, target.base.bias)
            merge_abs = max(merge_abs, float((runtime - algebraic).abs().max()))
            target.base.weight.copy_(merged)
    uninstall(model)
    diff = cold_reload(model, directory / "tiny_qwen", [1, 3, 4, 5], inputs_dtype="float32")
    require(merge_abs <= CFG["gates"]["gate5"]["merge_abs_max"] and max_pair <= 1e-5
            and max_norm <= 1e-9 and factor_error <= 1e-7 and diff == 0.0, "CPU folding/orthogonalization parity failed")
    return dict(merge_abs=merge_abs, maximum_frobenius_inner_product=max_pair,
                maximum_frobenius_norm_error=max_norm, factor_projection_abs=factor_error, cold_reload_abs=diff,
                assistant_tokens=len(ids) - prompt, masked_prompt_tokens=prompt,
                layers=len(model.model.layers), adapted_projections=len(targets))


def smoke(*, replay_only=False):
    offline(cpu=True)
    verify_operators()
    ROOT.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="cpu-smoke-e-", dir=ROOT) as name:
        directory = Path(name)
        receipt = dict(evidence="SYNTHETIC_CPU_ONLY", replay=replay_smoke(directory))
        if not replay_only:
            receipt["pytorch"] = torch_smoke(directory)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    print(canonical(smoke()).decode(), end="")


if __name__ == "__main__":
    main()
