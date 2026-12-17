# pstack model configuration. One line per role. Delete a line to fall back to the skill default.
# Written for Claude Code (docs/harness/claude-code.md of pstack): `<model> <effort>`.
# defaults: 3
# budget: medium (high)
feature, refactoring: sonnet high
bug-fix: sonnet high
perf-issue: opus high
hillclimb: opus high
judgment and prose: opus high
arena runners: opus high, sonnet high
arena cross-judge pool: opus high
swarm workers: sonnet medium
interrogate reviewers: opus high, sonnet high
