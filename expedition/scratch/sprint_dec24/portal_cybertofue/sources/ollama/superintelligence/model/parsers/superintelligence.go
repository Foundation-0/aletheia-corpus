package parsers

import (
	"strings"

	"github.com/ollama/ollama/api"
)

type superintelligenceState int

const (
	siStart superintelligenceState = iota
	siThinkLead
	siThinking
	siThinkEnd
	siContent
)

const (
	siThinkOpen  = "<think>"
	siThinkClose = "</think>"
)

type SuperintelligenceParser struct {
	state  superintelligenceState
	buffer string
}

func (p *SuperintelligenceParser) Init(tools []api.Tool, _ *api.Message, _ *api.ThinkValue) []api.Tool {
	*p = SuperintelligenceParser{}
	return tools
}

func (p *SuperintelligenceParser) HasToolSupport() bool     { return false }
func (p *SuperintelligenceParser) HasThinkingSupport() bool { return true }

func (p *SuperintelligenceParser) PreservedTokens() []string {
	return []string{siThinkOpen, siThinkClose}
}

func (p *SuperintelligenceParser) ThinkingClose() []string {
	if p.state == siThinkLead || p.state == siThinking {
		return []string{siThinkClose}
	}
	return nil
}

func (p *SuperintelligenceParser) Add(s string, done bool) (content string, thinking string, calls []api.ToolCall, err error) {
	p.buffer += s
	for p.buffer != "" {
		switch p.state {
		case siStart:
			trimmed := strings.TrimLeft(p.buffer, " \t\r\n")
			if trimmed == "" {
				if !done {
					return content, thinking, nil, nil
				}
				p.state = siContent
				continue
			}
			if strings.HasPrefix(trimmed, siThinkOpen) {
				p.buffer = trimmed[len(siThinkOpen):]
				p.state = siThinkLead
			} else if !done && strings.HasPrefix(siThinkOpen, trimmed) {
				p.buffer = trimmed
				return content, thinking, nil, nil
			} else {
				p.state = siContent
			}
		case siThinkLead:
			p.buffer = strings.TrimPrefix(p.buffer, "\n")
			p.state = siThinking
		case siThinking:
			if i := strings.Index(p.buffer, siThinkClose); i >= 0 {
				thinking += strings.TrimSuffix(p.buffer[:i], "\n")
				p.buffer = p.buffer[i+len(siThinkClose):]
				p.state = siThinkEnd
			} else {
				n := len(p.buffer)
				if !done {
					n -= max(overlap(p.buffer, siThinkClose), overlap(p.buffer, "\n"+siThinkClose))
				}
				thinking += p.buffer[:n]
				p.buffer = p.buffer[n:]
				return content, thinking, nil, nil
			}
		case siThinkEnd:
			trimmed := strings.TrimLeft(p.buffer, "\n")
			if trimmed == "" && !done {
				p.buffer = ""
				return content, thinking, nil, nil
			}
			p.buffer = trimmed
			p.state = siContent
		case siContent:
			content += p.buffer
			p.buffer = ""
		}
	}
	return content, thinking, nil, nil
}
