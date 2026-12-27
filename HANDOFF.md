# Handoff

For whoever continues this work, person or AI. It holds what the reports do not say: how the work is done here, where it stands, and what to try next. The reports are the authority on the mathematics. If this page disagrees with one, trust the report and correct this page.

## How we work

The repository belongs to Parker Grootenhuis, who asks the questions, runs the large computations, and merges.

- **Answer first, in plain words.** Short replies, often read on a phone. Explain a term the first time it is used.
- **Explore first, then ask before a pull request.** Not every idea needs to go in.
- **One topic per pull request,** each from a fresh branch off an up-to-date `main`. The owner merges, deletes branches and closes issues.
- **Run the checks before opening one:** `bash scripts/check_all.sh fast`.
- **Label every claim** as in [CONVENTIONS.md](CONVENTIONS.md). A proof nobody else has reviewed is a "Theorem, draft proof". Claim no priority.
- **Say truthfully who did what:** Parker, ChatGPT, or which Claude session. Commit trailers follow [AGENTS.md](AGENTS.md).
- **Write numbers into pages from the program's output,** not from memory. Print bounds rounded up.
- **Never rewrite the history of `main`.**
- Ask before downloading files or deleting anything.

## Where it stands

Paused on 26 December 2026 at a natural stop. Simulation is no longer the obstacle: [rings.cpp](research/sandpile-source/code/rings.cpp) reaches ring 2,000 in 3 minutes. What is left, from [issue 123 of the earlier repository](https://github.com/ParkerGrootenhuis/sequence-dynamics-research/issues/123):

- **What sets the second beat, 0.7280?** It is strongest along [two funnels beside the axis](research/sandpile-source/RING_2000.md). The funnel's upper corner does not have this number.
- **Is there a definition of the gateway that follows an exact floor rule?** The present one cannot.
- **A second term for a(n)**: [what it needs](research/sandpile-source/MASS_LAW.md#what-it-says-about-the-distance).
- **The solid patch behind the flat side**: prove that it is always there. Its least depth stays near 10 up to ring 2,000.
- Not started: rigorous bounds for the constant C, and other rules in one dimension that might follow Pell's equation.
- The [limit proof](research/sandpile-source/LIMIT_PROOF.md) needs a reader more than new results.

## Tools

- C++ programs need g++. On Windows, WSL is the simplest way to have it.
- Python packages for the checks are pinned in [scripts/requirements-checks.txt](scripts/requirements-checks.txt).

[Overview](README.md) · [Results](research/sandpile-source/README.md) · [Conventions](CONVENTIONS.md)
