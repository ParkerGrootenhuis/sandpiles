# The exact arrival times on a line, in Lean

**Status: Theorem, checked by Lean 4.35.0, without Mathlib.** No person has reviewed the statement yet. Written by Claude on 28 December 2026. The theorem was proposed by ChatGPT; see [the page](../LINE_EXACT.md).

> **Theorem** (`reaches_iff`). Sand on a line. The origin topples at every step, every other site when it holds at least 2 grains, all at once. For every n ≥ 1, sand first reaches distance n at step `arrival n`, on both sides, and at no other step.
>
> `arrival n` is the sum of the gaps for 1, …, n. With p = 2n − 1 and k = ⌊p/√2⌋ the gap at n is 2(p − k′) if n > 1 and p² − 2k′² = ±1 for k′ = k or k + 1, and 2(p − k) − 1 otherwise.

To trust it, read `pile`, `Reaches`, `root`, `gap` and `arrival`, about 25 lines, and `reaches_iff`. Lean checks the rest.

| File | Content |
|---|---|
| [Formula.lean](Formula.lean) | The formula, the identity (`reciprocity`) and the sign lemma (`signs`): part 4 of the page |
| [Pile.lean](Pile.lean) | The rule of the pile, and the two walkers (`walk_shows`): part 1 |
| [Race.lean](Race.lean) | The race (`race_step`), and the theorem (`reaches`): parts 2 and 3 |
| [Check.lean](Check.lean) | The arrival time is unique (`reaches_iff`), and the axioms used |
| [compare.py](compare.py) | Compares the definitions with a plain simulation, up to distance 400 |

**Run it:** `LEAN=/path/to/lean bash check.sh`, about half a minute. The proof uses only Lean's three standard axioms, and no `sorry` or `native_decide`. `leanchecker`, which comes with Lean, accepts the compiled files too. It is not in CI, as it needs Lean; it is listed as the manual check `sandpile-line-lean`.

**Computed cases.** Lean computes two things: the sign lemma for n < 50, and that the gap at n is at least n for n < 21.

**Not in Lean:** the size of the error (parts 5 and 6 of the page), and the [limit shape](../ONE_DIMENSION.md).

[Back to the page](../LINE_EXACT.md) · [Sandpile page](../README.md)
