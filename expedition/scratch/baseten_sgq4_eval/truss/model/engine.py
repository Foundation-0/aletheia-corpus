from typing import Any
def _build_vllm_llm(model_dir: str) -> tuple[Any, bool]:
    """Initialize Qwen4 vLLM engine with explicit CPU-PLE offload & flashinfer autotune disabled."""
    from vllm import LLM  # type: ignore[import-not-found]

    llm_kwargs: dict[str, Any] = {
        "model": str(model_dir),
        "trust_remote_code": True,
        "dtype": "bfloat16",
        "tensor_parallel_size": 1,
        "gpu_memory_utilization": 0.88,
        "max_model_len": 8192,
        "enable_prefix_caching": True,
    }
    engram_offload_explicit = False
    try:
        from vllm.engine.arg_utils import EngineArgs  # type: ignore[import-not-found]
        ea_fields = set(getattr(EngineArgs, "__dataclass_fields__", {}).keys())
        if "language_model_only" in ea_fields:
            llm_kwargs["language_model_only"] = True
        if "disable_flashinfer_autotune" in ea_fields:
            llm_kwargs["disable_flashinfer_autotune"] = True
        if "engram_config" in ea_fields:
            for mod_path in ("vllm.config", "vllm.config.engram", "vllm.config.model"):
                try:
                    _ec_mod = __import__(mod_path, fromlist=["EngramConfig"])
                    _EngramConfig = getattr(_ec_mod, "EngramConfig", None)
                    if _EngramConfig is not None:
                        llm_kwargs["engram_config"] = _EngramConfig(cpu_offload=True)
                        engram_offload_explicit = True
                        break
                except Exception:
                    continue
        if "kernel_config" in ea_fields:
            try:
                from vllm.config import KernelConfig as _KernelConfig  # type: ignore[import-not-found]
                llm_kwargs["kernel_config"] = _KernelConfig(enable_flashinfer_autotune=False)
            except Exception:
                try:
                    from vllm.config.kernel import KernelConfig as _KernelConfig  # type: ignore[import-not-found]
                    llm_kwargs["kernel_config"] = _KernelConfig(enable_flashinfer_autotune=False)
                except Exception:
                    pass
    except Exception:
        pass

    try:
        llm = LLM(**llm_kwargs)
    except TypeError as _llm_te:
        msg_te = str(_llm_te)
        dropped_any = False
        if "kernel_config" in llm_kwargs and "kernel_config" in msg_te:
            llm_kwargs.pop("kernel_config", None)
            dropped_any = True
        if "engram_config" in llm_kwargs and "engram_config" in msg_te:
            llm_kwargs.pop("engram_config", None)
            engram_offload_explicit = False
            dropped_any = True
        if dropped_any:
            llm = LLM(**llm_kwargs)
        else:
            raise
    return llm, engram_offload_explicit

def _format_qwen4_chat_prompt_ids(
    tok: Any,
    prompt_text: str,
    *,
    max_input_tokens: int = 7168,
) -> list[int]:
    """Encode prompt with Qwen4 native chat template (`reasoning_effort='off'`) and length clamp."""
    messages = [{"role": "user", "content": prompt_text}]
    ids: list[int] | None = None
    if hasattr(tok, "apply_chat_template"):
        for extra_kwargs in (
            {"reasoning_effort": "off", "enable_thinking": False},
            {"enable_thinking": False},
            {},
        ):
            try:
                out = tok.apply_chat_template(
                    messages,
                    add_generation_prompt=True,
                    tokenize=True,
                    **extra_kwargs,
                )
                if isinstance(out, dict) or hasattr(out, "get"):
                    out = out.get("input_ids", out)
                if hasattr(out, "tolist"):
                    out = out.tolist()
                if isinstance(out, list) and out and isinstance(out[0], list):
                    out = out[0]
                if isinstance(out, list) and all(isinstance(x, int) for x in out):
                    ids = [int(x) for x in out]
                    break
            except (TypeError, ValueError, KeyError, AttributeError):
                continue
    if ids is None:
        enc = tok.encode(prompt_text)
        if hasattr(enc, "tolist"):
            enc = enc.tolist()
        ids = [int(x) for x in enc]
    if len(ids) > max_input_tokens:
        if max_input_tokens >= 128:
            # Preserve chat system/user prefix tokens (first 64) + tail context/theorem
            ids = ids[:64] + ids[-(max_input_tokens - 64) :]
        else:
            ids = ids[-max_input_tokens:]
    return ids
