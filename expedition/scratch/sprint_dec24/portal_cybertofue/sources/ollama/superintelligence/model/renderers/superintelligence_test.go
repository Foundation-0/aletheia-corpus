package renderers

import (
	"testing"

	"github.com/ollama/ollama/api"
)

func TestSuperintelligenceRenderer(t *testing.T) {
	r := &SuperintelligenceRenderer{}

	cases := []struct {
		name  string
		msgs  []api.Message
		think *api.ThinkValue
		want  string
	}{
		{
			name:  "default medium effort",
			msgs:  []api.Message{{Role: "user", Content: "2+2?"}},
			think: nil,
			want:  "<|system|>Reasoning effort: medium<|end|><|user|>2+2?<|end|><|assistant|>",
		},
		{
			name:  "disabled thinking maps to none",
			msgs:  []api.Message{{Role: "user", Content: "Hi!"}},
			think: &api.ThinkValue{Value: false},
			want:  "<|system|>Reasoning effort: none<|end|><|user|>Hi!<|end|><|assistant|>",
		},
		{
			name:  "high effort with custom system prompt",
			msgs:  []api.Message{{Role: "system", Content: "Be concise."}, {Role: "user", Content: "Solve x^2=4"}},
			think: &api.ThinkValue{Value: "high"},
			want:  "<|system|>Reasoning effort: high\n\nBe concise.<|end|><|user|>Solve x^2=4<|end|><|assistant|>",
		},
		{
			name: "multi-turn strips prior thinking",
			msgs: []api.Message{
				{Role: "user", Content: "2+2?"},
				{Role: "assistant", Thinking: "2+2=4", Content: "4"},
				{Role: "user", Content: "And +1?"},
			},
			think: &api.ThinkValue{Value: "low"},
			want:  "<|system|>Reasoning effort: low<|end|><|user|>2+2?<|end|><|assistant|>4<|end|><|user|>And +1?<|end|><|assistant|>",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := r.Render(tc.msgs, nil, tc.think)
			if err != nil {
				t.Fatalf("Render error: %v", err)
			}
			if got != tc.want {
				t.Fatalf("got:\n%q\nwant:\n%q", got, tc.want)
			}
		})
	}
}
