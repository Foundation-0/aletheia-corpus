<img src="assets/computer-use.png" width="112" alt="Computer Use app icon">

# Computer Use

Let a local CLI agent work with Mac apps through clicks, typing and screenshots.

## Quick start

On your Mac, enable Computer Use in the ChatGPT/Codex desktop app first.
Have your CLI agent installed, along with Node.js 20 or newer, npm, Python 3
and Xcode Command Line Tools.

Clone this repository and install:

```sh
git clone https://github.com/ashhart/ComputerUse.git
cd ComputerUse
./bin/computer-use install --all
export PATH="$HOME/.local/bin:$PATH"
./bin/computer-use permissions --screen
```

Enable **Accessibility** and **Screen Recording** for **Computer Use** in System
Settings, then start a new agent session. Add the PATH line to your shell config
if `~/.local/bin` is not already there, and keep the checkout in place.

For OMP, run:

```sh
omp
```

Then ask:

> Use Computer Use to open Calculator and verify that 1 + 2 equals 3.

Approve the app-access prompt when it appears and use a model that accepts
images. In OMP or Pi, `/computer-use status` checks the connection and
`/computer-use stop` stops control.

The installer also registers Pi when installed and sets up OpenCode; restart
either agent to load its tools. For other clients, see [MCP setup](#other-mcp-clients)
or [shell commands](#agents-with-shell-tools-only).

## Requirements

Computer Use connects to the runtime installed by the ChatGPT/Codex desktop app.
It supports OMP and Pi extensions, an OpenCode plugin, standard MCP clients, and
a shell command for agents without plugin or MCP support.

The installed vendor runtime is required and is not bundled. All routes require
macOS 14.4 or newer, Xcode Command Line Tools, Python 3, Node.js 20 or newer, and
npm. The agent must be able to receive images or open local screenshot files.
Chrome additionally requires the official browser extension connection.

## Install from this checkout

```sh
npm install
./bin/computer-use install --all
```

This builds `~/Applications/Computer Use.app`, links the command at
`~/.local/bin/computer-use` and the shared skill, registers
OMP and Pi when their commands are on PATH, and writes the OpenCode plugin.
It prints an MCP server entry for other clients. Restart the agent after setup.
Use `--omp`, `--pi`, or `--opencode` instead of `--all` to select one integration.
Without a flag, `install` sets up the app, command and shared skill.
Keep `~/.local/bin` on your shell's PATH so MCP clients can start the command.

Request the macOS permissions:

```sh
./bin/computer-use permissions --screen
```

Enable Accessibility and Screen Recording for Computer Use in System Settings,
then restart the connection. The vendor helper keeps its own permissions.

```sh
./bin/computer-use status
./bin/computer-use verify
```

### OMP and Pi

OMP discovers the `omp.extensions` package entry; Pi discovers `pi.extensions`.
Install from GitHub with:

```sh
omp plugin install github:ashhart/ComputerUse
pi install git:github.com/ashhart/ComputerUse
```

For the current checkout, use `omp plugin install /path/to/computer-use` or
`pi install /path/to/computer-use`. In either agent, run `/computer-use setup`
if the native app has not been built yet.

### OpenCode

```sh
./bin/computer-use install --opencode
```

The installer writes `~/.config/opencode/plugins/computer-use.js`, respecting
`XDG_CONFIG_HOME`. The loader imports the adapter from this checkout, so keep
the checkout in place. Restart OpenCode after installation. Permissions use
OpenCode's native approval UI and permission rules.

### Other MCP clients

```sh
./bin/computer-use config
```

Merge the printed server entry into the client's MCP configuration. It uses
absolute paths to Node.js and the server, so it does not depend on the client's
working directory. Configuration keys differ between clients; the command and
arguments are portable. For OpenCode's MCP format, use `config --opencode`.
Choose either the OpenCode plugin or its MCP configuration to avoid duplicate tools.

`computer-use mcp` now exposes the same named tools as the extensions. The
adapter supplies connection/request metadata, preserves images and API text,
and handles approvals. Clients with MCP form elicitation display their own
approval UI; other clients get a macOS dialog. Denials and UI failures do not
trigger a second approval route. No OMP or Pi approval store is reused.

MCP has no standard agent-turn hook. This adapter ends its indicator stream after each tool
call and keeps JavaScript bindings for the connection. Disconnecting stops the
runtime. The advanced `mcp-raw` command preserves the previous unadapted transport
for applications that implement metadata, approvals and lifecycle themselves.

### Agents with shell tools only

```sh
./bin/computer-use skill
./bin/computer-use run --code 'await cua.getState();'
./bin/computer-use run --file action.js --output ./observations
```

The command prints JSON. Image blocks contain absolute `path` values pointing
to private local screenshot files; the agent must open those files to see them.
Without `--output`, images go into a temporary directory whose paths appear in
the result. These files remain available after the command exits.

Each invocation starts a fresh JavaScript session. For several calls sharing
bindings, use `run --steps steps.json`, where the file contains an ordered array
of JavaScript strings. Read the API documentation from an initial observation
before writing action steps. The first cell initializes the app or browser;
later cells can use its bindings and derive targets from fresh observations.
A failed cell stops the sequence. The adapter's indicator stream and connection
stop on completion or cancellation. Approvals use macOS dialogs.

This supports CLI agents that can run local commands and view image files.
Text-only agents, remote machines without access to this Mac, and clients that
discard screenshots cannot perform the full computer-use workflow.

## Everyday use

Ask OMP, Pi, OpenCode, or an MCP-enabled agent to use Computer Use and describe the result you want:

> Use Computer Use to inspect Calculator and tell me its current result.

> Use Computer Use to open a new draft in ZCode, type "Testing Computer Use",
> and leave it unsent.

The native extensions display activity and ask for app access when needed. Depending
on the runtime's request, you can allow an action once, allow it for the session,
or choose Always allow.

| OMP / Pi command | Purpose |
| --- | --- |
| `/computer-use status` | Connect to the runtime and show its status. |
| `/computer-use stop` | Disconnect and stop control. |
| `/computer-use reset` | Reset the runtime's JavaScript session. |
| `/computer-use setup` | Build the app and link the skill. |
| `/computer-use browser status` | Check Chrome setup. |
| `/computer-use browser setup` | Open the official browser setup page. |

Stopping clears session approvals. OMP saves Always allow choices in `~/.omp/computer-use-approvals.json`.
Pi uses `~/.pi/agent/computer-use-approvals.json`, respecting `PI_CODING_AGENT_DIR`.
To revoke these choices, stop control, delete the appropriate file, and restart
the agent. OpenCode manages its own permissions. MCP and shell sessions do not
save permanent approvals.

### The capture indicator

While controlling a desktop app, Computer Use starts a ScreenCaptureKit stream
for its visible window. macOS draws the small capture indicator in the title bar
and controls its appearance and menu.

This indicator stream captures no audio and discards its frames locally. It
stops at turn end, cancellation or disconnect. The adapter also notifies the
installed vendor client that the turn ended, releasing its mouse control and
sharing indicator. macOS may take a moment to remove the pill.
The computer-use runtime separately returns screenshots to the agent as part
of its observations.

Screen Recording permission is required for the indicator. If capture fails
after an app action, the adapter reports that the action completed without an
indicator and blocks further desktop actions on that connection. Fix the
permission issue, then stop and restart control.

## Chrome

Complete browser setup through the installed ChatGPT/Codex app's
**Settings > Computer Use**, including its Chrome extension. You can open setup
from OMP or use the terminal commands from this checkout:

```sh
./bin/computer-use browser status
./bin/computer-use browser setup
./bin/computer-use browser launch https://example.com/
```

If the runtime returns `Browser is not available: chrome`, complete the official
extension setup and retry. Launching Chrome and controlling a page are separate
steps; browser actions remain unverified until the connection works.

## Use with another agent

[client.mjs](client.mjs) exports `createComputerUse()` for JavaScript integrations.
Your application supplies its session, turn and call IDs, a confirmation UI,
and a callback for activity updates.

Include `getComputerUseInstructions()` in the model's instructions and pass tool
results back with their images and API documentation intact. Await `endTurn()`
when a turn finishes and `stop()` when the session closes. Browser calls use
`surface: "browser"` and the instructions from `getComputerUseBrowserInstructions()`.

The extensions and MCP adapter register `computer_use`, `computer_use_browser`,
`computer_use_browser_setup` and `computer_use_reset`. The standard MCP entry point is `./bin/computer-use mcp`.
Use the direct API when you need to supply actual host session and turn IDs.

## Development

To build the app and link the checkout into OMP:

```sh
./bin/computer-use install --omp
```

The automated checks use isolated approval stores and temporary directories:

```sh
npm test
npm run test:package
node tests/pi-integration.mjs --load-only
node tests/opencode-integration.mjs --load-only
```

The load-only checks need the corresponding CLI on PATH and the installed
runtime. They test package discovery and connection without controlling apps.

Live checks need the installed runtime and macOS permissions. They interact with
Calculator or Chrome:

```sh
npm run test:capture
npm run test:desktop
npm run test:omp
npm run test:chrome
npm run test:pi
npm run test:opencode
```

The OMP check drives Calculator through the plugin's command route without an
LLM request. The native checks cover indicator ownership, placement and cleanup.

`./bin/package-computer-use` copies the files listed in `package.json` to
`~/plugins/computer-use`. Add `--zip` to also create `dist/computer-use.zip`.
The package excludes vendor runtimes, local configuration and diagnostic captures.

## Verification

The automated checks cover approval refusal, cancellation, image delivery,
session separation, installation and shell batches. Run them with `npm test`.

Live Calculator checks are available for each integration:

```sh
npm run test:omp
npm run test:pi
npm run test:opencode
npm run test:portable
```

The checks calculate `1 + 2 = 3`, verify the returned app state and native
capture indicator, and stop the connection. Pi and OpenCode also check screenshot
delivery; OpenCode uses a local model fixture to exercise its tool-call loop.
The portable check covers MCP over stdio and the shell adapter's screenshot files.
These checks require Accessibility and Screen Recording for Computer Use.
Chrome control remains unverified.

## Current limits

Local builds use an ad hoc signature. Rebuilding can invalidate macOS permission
grants, even when System Settings still shows the app as enabled. Recheck
permissions after a rebuild. Stable signing and notarization remain distribution
work.

Scrolling, dragging, concurrent desktop sessions, multiple displays, full-screen
placement and the macOS Stop Sharing control still need live coverage.

## Compatibility references

- [OpenCode plugins](https://opencode.ai/docs/plugins/) and [MCP configuration](https://opencode.ai/docs/mcp-servers/).
- [Pi extensions](https://github.com/earendil-works/pi/blob/main/packages/coding-agent/docs/extensions.md) and [package discovery](https://github.com/earendil-works/pi/blob/main/packages/coding-agent/docs/packages.md).
- [MCP tool results](https://modelcontextprotocol.io/specification/2025-06-18/server/tools) and [elicitation](https://modelcontextprotocol.io/specification/2025-06-18/client/elicitation).
