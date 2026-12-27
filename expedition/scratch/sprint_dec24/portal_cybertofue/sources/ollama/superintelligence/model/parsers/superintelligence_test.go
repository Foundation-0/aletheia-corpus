package parsers

import (
	"strings"
	"testing"
)

func TestSuperintelligenceParser(t *testing.T) {
	cases := []struct {
		name         string
		input        string
		wantThinking string
		wantContent  string
	}{
		{
			name:         "effort none empty think",
			input:        "<think></think>\n\nHello! How can I help you today?",
			wantThinking: "",
			wantContent:  "Hello! How can I help you today?",
		},
		{
			name:         "effort medium reasoning",
			input:        "<think>\n4 * 3 = 12\n6 * 1.50 = 9\n12 + 9 = 21\n</think>\n\n\\boxed{21}",
			wantThinking: "4 * 3 = 12\n6 * 1.50 = 9\n12 + 9 = 21",
			wantContent:  "\\boxed{21}",
		},
		{
			name:         "effort medium reasoning with spm leading space",
			input:        " <think>\n4 * 3 = 12\n6 * 1.50 = 9\n12 + 9 = 21\n</think>\n\n21",
			wantThinking: "4 * 3 = 12\n6 * 1.50 = 9\n12 + 9 = 21",
			wantContent:  "21",
		},
		{
			name:         "plain content without think tag",
			input:        "Direct answer",
			wantThinking: "",
			wantContent:  "Direct answer",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var p SuperintelligenceParser
			p.Init(nil, nil, nil)
			var gotContent, gotThinking strings.Builder
			for i := 0; i < len(tc.input); i++ {
				c, th, _, err := p.Add(tc.input[i:i+1], i == len(tc.input)-1)
				if err != nil {
					t.Fatalf("Add error: %v", err)
				}
				gotContent.WriteString(c)
				gotThinking.WriteString(th)
			}
			if gotThinking.String() != tc.wantThinking {
				t.Fatalf("thinking got %q, want %q", gotThinking.String(), tc.wantThinking)
			}
			if gotContent.String() != tc.wantContent {
				t.Fatalf("content got %q, want %q", gotContent.String(), tc.wantContent)
			}
		})
	}
}
