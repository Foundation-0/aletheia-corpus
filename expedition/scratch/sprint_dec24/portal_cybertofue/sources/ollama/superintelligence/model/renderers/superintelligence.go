package renderers

import (
	"fmt"
	"strings"

	"github.com/ollama/ollama/api"
	"github.com/ollama/ollama/types/model"
)

type SuperintelligenceRenderer struct{}

func (r *SuperintelligenceRenderer) LeadingBOS() string { return "" }

func (r *SuperintelligenceRenderer) Thinking() *model.Thinking {
	return &model.Thinking{
		Values:   []any{false, "low", "medium", "high"},
		Disabled: []string{"none"},
		Default:  "medium",
	}
}

func superintelligenceEffort(think *api.ThinkValue) string {
	resolved := ResolveThinking(think, (&SuperintelligenceRenderer{}).Thinking())
	if resolved == nil {
		return "medium"
	}
	switch v := resolved.Value.(type) {
	case bool:
		if !v {
			return "none"
		}
		return "medium"
	case string:
		switch strings.ToLower(v) {
		case "none", "low", "medium", "high":
			return strings.ToLower(v)
		}
	}
	return "medium"
}

func (r *SuperintelligenceRenderer) Render(messages []api.Message, _ []api.Tool, think *api.ThinkValue) (string, error) {
	if len(messages) == 0 {
		return "", fmt.Errorf("superintelligence: expected at least one message")
	}
	for _, m := range messages {
		if len(m.Images) > 0 {
			return "", fmt.Errorf("superintelligence: text-only messages required")
		}
	}

	effortLine := "Reasoning effort: " + superintelligenceEffort(think)
	var systemContent string
	rest := messages
	if messages[0].Role == "system" {
		systemContent = messages[0].Content
		rest = messages[1:]
	}
	if systemContent == "" {
		systemContent = effortLine
	} else if !strings.Contains(strings.ToLower(systemContent), "reasoning effort:") {
		systemContent = effortLine + "\n\n" + systemContent
	}

	var b strings.Builder
	b.WriteString("<|system|>")
	b.WriteString(systemContent)
	b.WriteString("<|end|>")

	for _, m := range rest {
		switch m.Role {
		case "system":
			b.WriteString("<|system|>")
			b.WriteString(m.Content)
			b.WriteString("<|end|>")
		case "user":
			b.WriteString("<|user|>")
			b.WriteString(m.Content)
			b.WriteString("<|end|>")
		case "assistant":
			b.WriteString("<|assistant|>")
			content := m.Content
			if idx := strings.LastIndex(content, "</think>"); idx >= 0 {
				content = strings.TrimLeft(content[idx+len("</think>"):], " \t\r\n")
			}
			b.WriteString(content)
			b.WriteString("<|end|>")
		}
	}

	b.WriteString("<|assistant|>")
	return b.String(), nil
}
