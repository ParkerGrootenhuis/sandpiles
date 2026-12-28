# Sandpiles

**Pour sand on one spot and never stop. How fast does the pile spread?**

Take an infinite square grid with an endless supply of sand on one square. At every step, each square holding 4 or more grains topples: it loses 4 grains and gives one to each neighbour. When does the sand first reach distance n?

1, 5, 16, 36, 66, 101, 160, 218, 285, 374, … ([OEIS A328506](https://oeis.org/A328506))

![The pile when it reaches distance 300, after 746,851 steps](research/sandpile-source/data/ring300.png)

*Distance 300, step 746,851. Pale: empty. Light, middle and dark blue: 1, 2 and 3 grains. Orange to dark red: 4 or more, about to topple.*

The proofs have [not been peer reviewed](#how-this-research-was-produced). Each result says how far it has been checked.

## What is known

| Question | Answer | Status | Page |
|---|---|---|---|
| How fast does it spread? | It takes of the order of n² ln n steps to reach distance n | **Theorem** | [Results](research/sandpile-source/README.md) |
| Can the time be counted exactly? | Yes: an exact identity gives the number of steps from where the grains lie | **Theorem** | [The identity](research/sandpile-source/README.md#the-identity) |
| Do small disturbances grow? | No, never | **Theorem** | [Middle and edge](research/sandpile-source/README.md#small-disturbances-do-not-grow) |
| What shape does it tend to? | The same as the classic sandpile, and a(n) ~ C n² ln n | **Theorem, draft proof** | [Limit proof](research/sandpile-source/LIMIT_PROOF.md) |
| How large is C? | Between about 1.22 and 1.24 | **Empirical** | [The constant](research/sandpile-source/README.md#results) |
| How does the time depend on the number of grains? | t = (N/4π)(ln N + B) + o(N), with B about 0.222 | **Theorem, draft proof**; the value of B is measured | [Mass law](research/sandpile-source/MASS_LAW.md) |
| And in three or more dimensions? | The limit is the classic one there too | **Theorem, draft proof** | [All dimensions](research/sandpile-source/ALL_DIMENSIONS.md) |
| And on a line? | An exact formula for every arrival time | **Theorem**, [checked by Lean](research/sandpile-source/lean/README.md) | [Exact arrival times](research/sandpile-source/LINE_EXACT.md) |

**On a line** each site needs only two grains to topple. Sand first reaches site n at step 1, 3, 6, 10, 15, 22, 29, 38, 48, 59, … Two walkers on each side of the source decide which sites topple. The wait for the next site is almost always odd, and the exceptions, at sites 2, 4, 9, 21, 50, …, come from Pell's equation p² − 2k² = ±1. [Watch the walkers](https://parkergrootenhuis.github.io/sandpiles/research/sandpile-source/media/two-walkers.html), or see the [video](research/sandpile-source/media/two-walkers.mp4).

**Still open:** the exact value of C, the limiting outline, and why the times between rings have a [regular beat](research/sandpile-source/RING_2000.md). There is a [longer list](research/sandpile-source/README.md#open).

**For mathematicians:** what would help most is a reader for the [limit proof](research/sandpile-source/LIMIT_PROOF.md).

## Repository layout

```
README.md                   this guide
CONVENTIONS.md              status labels, folder template
HANDOFF.md                  how we work, where things stand, what to try next
AGENTS.md                   instructions for AI assistants
research/sandpile-source/   the project: pages, code, data, pictures
scripts/                    the checks, and tools for links and references
```

## Reproducing results

```sh
python3 -m pip install -r scripts/requirements-checks.txt   # pinned numpy and scipy
scripts/check_all.sh          # every check; needs g++, about a minute
scripts/check_all.sh --list   # what they are
```

The checks are declared in [scripts/checks.tsv](scripts/checks.tsv). They test the statements in small cases, and are not part of the proofs. The [project page](research/sandpile-source/README.md#reproducing) lists every program and how long it takes.

## How this research was produced

This is independent, exploratory research. **It has not been peer reviewed.**

Much of the work was carried out with AI assistants, ChatGPT and Claude, working from the author's questions; commits they helped with are marked as such in the history. A "Theorem" here means a proof written out in the reports. It does not mean an independently verified result. Before relying on one, read its proof and rerun the checks. Corrections and independent verifications are welcome: please open an issue.

The project began in December 2026 as a folder of [sequence-dynamics-research](https://github.com/ParkerGrootenhuis/sequence-dynamics-research) and moved here on 27 December with its history. Each older commit names the original it came from. Issue numbers in pages and older commits refer to that repository.

## Licence and citation

Text and data are licensed under CC BY 4.0, and code under the MIT licence; see [LICENSE](LICENSE). To cite this repository, use [CITATION.cff](CITATION.cff).
