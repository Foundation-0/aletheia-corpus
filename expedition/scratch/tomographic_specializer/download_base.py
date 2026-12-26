import huggingface_hub
p = huggingface_hub.snapshot_download(
    "thinkingmachines/Inkling-2-Mini-Base",
    allow_patterns=["model.safetensors", "config.json", "tokenizer.json",
                    "tokenizer_config.json", "special_tokens_map.json", "chat_template*"],
)
print(p)
