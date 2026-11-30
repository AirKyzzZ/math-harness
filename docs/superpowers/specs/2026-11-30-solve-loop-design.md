# Solve loop (plan 3)

Approved in conversation on 2026-11-30. It refines the main spec's solve loop with the lessons of the 2026-11-27 to 11-30 trial (`maths/trials/2026-11-27/findings.md`).

## Why
Four days of trial showed that hand-picking does not find an unsolved problem that is in reach: the easy Erdős pool is already harvested, and most open statements need new mathematics. The realistic path to a first verified result that nobody else has is volume behind a strict filter: many cheap, unattended Claude attempts over low-attention catalogue statements, accepted only by gates the agent cannot touch. The solve loop turns Maxime's Claude quota into those attempts.

## Goals, as PRs in this order
1. **`mh solve <id> [--rounds N] [--budget MIN] [--agent claude]`**: rounds on one catalogue statement. Each round runs a headless agent in an attempt workspace, with the frozen challenge read-only, the solution seeded from the previous round, and `NOTES.md` carried over. Then `mh check` runs (own origin). The loop stops at the first accepted round. Every round is recorded in `~/.mh/solves/<id>/<stamp>/rounds.jsonl`, with transcripts kept outside the workspace.
2. **Vacuity gate and prior-work check** on accepted rounds, before anything can say "verified candidate".
3. **`mh run --queue …`**: unattended processing of the catalogue with a daily budget, resume after interruption, and a pause on quota or auth errors.
4. **Cross-audit** of accepted candidates by a second model family (`agy`, used sparingly given its quota).
5. **The interactive `mh` prompt (TUI, style A)**: `/solve`, `/run`, `/status`, `/results`.

## Rules carried over from the trial
- The agent's own "solved" is ignored. Only the gate decides.
- The workspace holds no logs, so the agent cannot read its own transcript.
- Web tools are off for solving (`--tools` without WebFetch or WebSearch). Permission mode is `dontAsk`, with an allowlist (lake, lean, file tools, lean-lsp MCP).
- Errors are classified: `could_not_run` (agent auth, quota or config), `no_solution` (`sorry` left), `rejected` (gate), `could_not_check` (`GateCouldNotStart`), `accepted`.
- The gate is unchanged. The loop never edits the comparator, the permitted axioms or the challenge.

## Non-goals for PR 1
The queue, the vacuity gate, audits and the TUI. No Codex or agy solving.

## Approaches
- **Chosen: a thin loop over the `claude` CLI**, as in the main spec. The trial runner is promoted into the package.
- An own agent loop on the API: rejected by the main spec (it needs API keys and is much more code).

## Left to the builder
The prompt wording (based on the trial's COMMON.md), and the workspace layout. Workspaces point Lake at the template's packages with `packagesDir`, so nothing gets copied. The gate always builds in a fresh directory regardless.
