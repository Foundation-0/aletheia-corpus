<p align="center">
  <img src="docs/assets/swipeship-icon.png" alt="SwipeShip icon" width="160">
</p>

<h1 align="center">SwipeShip</h1>

<p align="center">
  <strong>An open-source iPhone swipe remote for steering Codex decisions.</strong>
</p>

SwipeShip turns deliberate product, design, and implementation choices into swipe cards on a paired iPhone. Codex sends a structured decision request through a local bridge and MCP server, the phone answers with a yes/no swipe, and Codex receives JSON it can act on.

> **Status:** SwipeShip is an early alpha build. It works as a local demo and development prototype, but the setup is still hands-on and the integration surface may change.

> **Using an agent?** Start with [AGENTS.md](AGENTS.md). It has the shortest setup path, project map, validation commands, and the rules for using SwipeShip decisions while working on this repo.

## Why This Exists

AI coding agents are good at execution, but they still need human taste and direction. Some choices are not “right or wrong” in code; they are product calls:

- Should this MVP stay local-first?
- Should setup use QR pairing?
- Should this be a plugin instead of a slash command?
- Should the agent ask fewer, higher-quality questions?

SwipeShip makes those moments fast. The agent asks a constrained question, your phone shows a card, and one swipe sends the decision back into the coding session.

I used SwipeShip to make decisions while building SwipeShip: local-first architecture, one open-source repo, QR plus pairing code, hiding long bridge tokens, and packaging the Codex side as a plugin.

## Demo

[Watch the demo on LinkedIn](https://www.linkedin.com/posts/justinwetch_using-swipeship-to-build-swipeship-got-ugcPost-7460736906146775040-qYgR/)

The demo shows SwipeShip being used to build SwipeShip, but the core loop is broader: any Codex session can turn product, design, or implementation calls into swipeable phone cards.

## Screenshots

<p align="center">
  <img src="docs/assets/screenshots/swipeship-demo-overview.jpg" alt="Using SwipeShip to build SwipeShip" width="720">
</p>

<p align="center">
  <em>Using SwipeShip to build SwipeShip: Codex queues product decisions while the paired iPhone shows swipe cards.</em>
</p>

<p align="center">
  <img src="docs/assets/screenshots/swipeship-product-decision.jpg" alt="SwipeShip product decision card for a meditation app" width="720">
</p>

<p align="center">
  <em>A regular app-building decision rendered as a swipe card: accept, reject, undo, or comment from the phone.</em>
</p>

<p align="center">
  <img src="docs/assets/screenshots/swipeship-decision-card.jpg" alt="SwipeShip decision card on iPhone" width="720">
</p>

<p align="center">
  <em>A SwipeShip architecture decision rendered the same way while dogfooding the tool.</em>
</p>

## How It Works

```text
Codex session
  -> MCP tool: request_swipe_decision
  -> bridge/mcp-server.mjs
  -> ~/.codex-swipe-remote/runtime.json
  -> local bridge HTTP endpoint
  -> iOS app over WebSocket
  -> swipe yes/no
  -> bridge response
  -> MCP JSON result
  -> Codex
```

The MVP has three pieces:

1. **iOS app**: SwiftUI swipe interface for reviewing pending decision cards.
2. **Bridge**: local Node.js WebSocket/HTTP server that owns phone pairing and pending cards.
3. **MCP server**: stdio process registered with Codex so normal Codex sessions can call the bridge.

The bridge is the runtime owner. Codex does not talk directly to the phone; Codex calls the MCP tool, the MCP server reads the active bridge runtime file, and the bridge pushes cards to the paired iOS app.

MCP is used for deliberate product, design, or implementation decisions. Built-in Codex command/file approvals are a separate bridge path and should not depend on assistant prose.

## Quick Start

Install dependencies:

```bash
npm install
```

Start the local bridge:

```bash
npm run bridge
```

Open `SwipeShip.xcodeproj` in Xcode, build/run the iOS app, and pair it with the URL and six-digit code printed by the bridge.

Register the MCP server with Codex:

```bash
npm run codex:mcp:add
```

Check setup:

```bash
npm run doctor
```

Then ask Codex to use SwipeShip for a product or UX decision.

## iOS Signing Note

To run SwipeShip on a physical iPhone, open `SwipeShip.xcodeproj` in Xcode and select your own development team for signing. A simulator build does not require this. Public distribution through TestFlight or the App Store requires an Apple Developer Program membership.

## Pairing

When the bridge starts, it prints:

- a LAN pairing URL
- a six-digit pairing code
- a browser pairing page
- a QR code for the pairing page
- the local health URL

The phone should use the pairing URL/page plus the six-digit code. The long token URL is an implementation detail and should not be typed manually.

If the bridge restarts, the token and pairing code change. Re-pair the phone after a restart.

For UI-only testing without launching a live Codex app-server process:

```bash
npm run bridge:mock
```

## MCP Tools

### `swipe_remote_status`

Reports whether the bridge is running, whether a phone is connected, the pending card count, and current pairing information.

Use this before blocking on a phone decision when setup might be stale.

### `request_swipe_decision`

Sends a yes/no decision card to the paired phone and blocks until the phone answers or the request times out.

Required fields:

- `question`
- `summary`

Optional fields:

- `details`
- `contextFiles`
- `recommendedAction`
- `allowComment`
- `timeoutSeconds`

Return shape:

```json
{ "decision": "yes", "comment": "optional note" }
```

or:

```json
{ "decision": "no" }
```

Consumers should treat the returned JSON as authoritative and should not parse assistant prose.

## Bridge HTTP Contract

The MCP server calls:

- `GET /health`
- `POST /mcp/request_swipe_decision`

Expected bridge responses:

- `200 { "decision": "yes" | "no", "comment"?: string }`
- `409 { "error": "no_phone_connected" }`
- `408 { "error": "decision_timeout" }`
- `401 { "error": "unauthorized" }`

## Runtime File

The bridge writes runtime state to:

```text
~/.codex-swipe-remote/runtime.json
```

That file includes:

- `bridgeUrl`
- `token`
- `shortUrl`
- `pairingCode`
- `pid`
- `startedAt`

It is written with owner-only permissions. Do not commit this file or copy its token into issues, screenshots, or docs.

## Codex Plugin

The repo includes a first-pass Codex plugin scaffold at:

```text
plugins/swipeship
```

The plugin packages the Codex-facing behavior:

- a skill that teaches Codex when and how to ask phone decisions
- MCP server configuration for `swipe-remote`
- setup/status instructions
- plugin metadata and assets

MCP itself is not a slash-command system. A command like `/SwipeShip` should be treated as product shorthand. The practical implementation is a Codex plugin/skill named SwipeShip plus MCP tools.

## Alpha Limits

- Local-network only.
- No hosted relay.
- No push notifications.
- No account system.
- Phone cards are structured data, not free-form assistant text.
- Restarting the bridge rotates the token and pairing code.
- The iOS app must be rebuilt to include new asset catalog images such as `codex_remote`.

## Security And Privacy

This is a local-network alpha.

Private LAN IP addresses such as `192.168.x.x`, `10.x.x.x`, and `172.16-31.x.x` are not public internet addresses. They can reveal that the bridge was run on a home or office network, but they are usually not sensitive on their own. Still, screenshots and docs should use placeholders like `192.168.1.10`.

The sensitive values are:

- bridge tokens
- active pairing codes
- runtime files
- terminal screenshots that show full token URLs
- Xcode `xcuserdata` and `*.xcuserstate` files
- machine-local absolute paths when publishing examples

Before publishing logs or screenshots, check:

```bash
rg -n "token|pairCode|192\\.168|10\\.|172\\.|/Users|xcuserdata|runtime.json" .
```

Expected source references to `token`, `pairCode`, and `runtime.json` are okay when they are code paths or documentation. Live generated values are not.

See [docs/security.md](docs/security.md) for more detail.

## Troubleshooting

### Port 8765 Is Already In Use

`npm run bridge` attempts to take over an existing SwipeShip bridge process on the same port. If another process owns the port, use:

```bash
SWIPE_REMOTE_PORT=8766 npm run bridge
```

### Phone Says Bridge Unavailable

Check:

```bash
npm run codex:mcp:status
npm run doctor
curl -s http://127.0.0.1:8765/health
```

Then confirm the phone is on the same network and re-pair with the current pairing code.

### MCP Call Blocks Forever

Use `swipe_remote_status` or:

```bash
curl -s http://127.0.0.1:8765/health
```

Confirm `phoneConnected` is `true`.

## Test Plan

Lightweight checks:

```bash
npm run check
swiftc -parse SwipeShip/ViewModels/DecisionViewModel.swift SwipeShip/Models/Decision.swift SwipeShip/Models/BridgeMessage.swift SwipeShip/Services/RemoteDecisionService.swift
```

Manual acceptance:

1. Run `npm run bridge`.
2. Pair the iOS app.
3. Run `npm run codex:mcp:status`.
4. Start a fresh Codex session.
5. Ask Codex to send a `request_swipe_decision` card.
6. Swipe on the phone.
7. Confirm Codex receives structured JSON.

## Contributing

This is an early alpha, so small, concrete issues are most useful: setup failures, pairing bugs, confusing copy, security concerns, and screenshots or logs that show where the flow breaks.

## Credits

Built by [Justin Wetch](https://justinwetch.com).

Justin Wetch is an internationally bestselling published author and creative technologist from Anchorage, Alaska.

## License

MIT
