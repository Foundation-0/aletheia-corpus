from vllm import ModelRegistry


def register() -> None:
    ModelRegistry.register_model(
        "ReasoningLMForCausalLM",
        "superintelligence_vllm.modeling_superintelligence:SuperintelligenceForCausalLM",
    )
