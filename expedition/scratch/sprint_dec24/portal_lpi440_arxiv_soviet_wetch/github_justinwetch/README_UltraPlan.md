![UltraPlan banner](banner.png)

# UltraPlan

UltraPlan is a small but powerful addition to native Plan mode for working with agents. Plan mode helps keep the agent on rails, but if you’ve ever used it for long or difficult tasks, you know you constantly end up with ‘fake work’: work that’s called complete but really a demo, bugs and dysfunction that were papered over by an agent eager to call it done— one way or another, you constantly have to check and verify that what the agent claims got done, actually got done. UltraPlan is built to fix that by turning your intention into a series of “verified chunks”. By breaking down a larger plan into smaller chunks that must be independently adversarially verified against your intentions in order to proceed, you catch fake work and fake progress early. Catch the fake progress on chunk two and it costs you nothing. Let it ride for ten chunks and you find out at the worst possible time that your dashboard analytics were actually placeholders. Native plan mode just lists what the agent intends to do. UltraPlan defines what counts as done, and refuses to call it done without proof.

## Invoke it

You invoke it as a slash command. Everything after `/ultraplan` is raw planning
intent; UltraPlan sharpens it before any work starts. Enter native Plan Mode,
then run:

```text
/ultraplan migrate the login flow to OAuth
```

## Install

Want Codex, Claude, or another agent to install it for you? Paste this into a
fresh thread:

```text
Set up UltraPlan from https://github.com/justinwetch/UltraPlan.git. Once it is installed, tell me how to invoke it in this environment.
```

## How it works

1. Everything after `/ultraplan` is treated as raw intent, not the final plan.
2. UltraPlan turns it into an **Intent Grading Contract**, a pass/fail
   definition of done. Work that looks useful but misses what you actually
   asked for fails.
3. It splits the work into verified chunks, each with its own scope, steps,
   and required evidence.
4. After you accept the plan, it executes one chunk at a time, running an
   **Evidence Loop**: the agent inspects the real thing it made (runs the
   command, hits the endpoint, screenshots the page) rather than rereading
   its own source code, and revises from what it finds.
5. A separate sub-agent reviews each chunk **adversarially**, trying to
   reject it by hunting for fake progress, paper-over fixes, and placeholder
   behavior. A pass advances; a revise or block does not.

If you give UltraPlan a deadline, a time limit, or a minimum work window, it
carries that into the plan and the review, and treats idling or burning time to
satisfy the clock as a failure rather than a finish.

## How it relates to UltraGoal

UltraPlan and [UltraGoal](https://github.com/justinwetch/UltraGoal) are siblings.

UltraGoal turns a lazy goal into a real working contract: what done means, what's
in scope, how to verify it, before the agent starts moving.

UltraPlan turns a rough planning request into a plan that has to prove itself:
every chunk of work produces real evidence and survives adversarial review before
it counts as done.

## Requirements

UltraPlan runs inside native Plan Mode and uses sub-agents to verify work.

- Enter native Plan Mode first, then invoke `/ultraplan`. Invoked outside Plan
  Mode, UltraPlan fails closed and tells you to enter Plan Mode first.
- Hosts without sub-agent review can draft an UltraPlan but can't complete its
  execution chunks. Rather than pass self-review off as real adversarial review,
  UltraPlan tells you what's blocked.

## What is in this repo

This repo is intentionally small.

```text
UltraPlan/
├── README.md
├── banner.png
├── LICENSE
├── .gitignore
├── ultra-plan-skill.zip
└── .agents/skills/ultra-plan/
    ├── SKILL.md
    ├── agents/openai.yaml
    └── references/plan-rubric.md
```

The zip is the portable artifact. The `.agents/skills/ultra-plan/` folder is the
same skill unpacked, kept in the repo for direct inspection without unzipping. It
also keeps changes reviewable in Git.

## Regenerate the skill zip

After editing the source, rebuild the zip:

```bash
cd .agents/skills
zip -qr ../../ultra-plan-skill.zip ultra-plan
```

## License

[MIT](LICENSE).
