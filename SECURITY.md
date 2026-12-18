# Security policy

## Reporting a vulnerability

Report a vulnerability privately through GitHub:
[Report a vulnerability](https://github.com/helix-aero/proj-rs/security/advisories/new)
(Security tab, then "Report a vulnerability"). Please do not open a public issue
or pull request for it.

Include the affected version or commit, the input that triggers the problem
(a transformation string, a file, a command line), and what you observed. A
reproduction as a failing test is the fastest way to a fix.

The maintainer acknowledges a report within a few days, says whether it is
accepted, and credits the reporter in the advisory unless asked otherwise.

## Scope

In scope: memory safety, panics or hangs reachable from untrusted input
(PROJ strings, WKT, PROJJSON, grid and `proj.db` files, command-line
arguments), and the C API in `capi/`.

Out of scope: numerical differences from PROJ 9.9.0 (open a normal issue with
the expected values), and vulnerabilities in PROJ itself.

## Supported versions

Fixes land on `main`. The latest published release receives them.
