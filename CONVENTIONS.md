# Conventions

## Status labels

Every claim in a report carries one of these labels.

| Label | Meaning |
|---|---|
| **Theorem** | Proved, either by hand or by a certificate whose checker is included. |
| **Finite** | Exhaustively or exactly computed for a stated finite range (for example "all rows up to 2×10⁹"). |
| **Empirical** | Observed in simulation or sampling; not exhaustive. |
| **Heuristic** | A plausibility argument, not a proof. |
| **Conjecture** | Stated without proof. |

A project's status in the [overview](README.md) is one of: **Proved**, **Reconstructed**, **Open**, **Exploratory** or **In progress**. Say what is open, not only what is proved.

## Folder template

```
research/<project-name>/     lowercase words joined by hyphens
  README.md                  rule, status, file table, how to run the checks
  <TOPIC>.md                 further pages, one topic each
  code/                      programs (C, C++, Python); no compiled binaries
  data/                      small saved outputs and tables (keep files under about 1 MB)
```

## Adding a project

1. Create `research/<project-name>/` with a README following the template.
2. Add it to the overview in [README.md](README.md).
3. Work on a branch and merge it with a pull request; delete the branch after merging.
4. Add each runnable check to [scripts/checks.tsv](scripts/checks.tsv) so it runs in CI. Use `fast` only for checks that finish in a minute or two. They may use g++ and the pinned Python packages.
5. Do not commit generated files that can be rebuilt (binaries, long dumps, large block tables). Say in the README how to regenerate them.

## Large files

Do not commit archives or files over about 10 MB. Commit the program and the inputs that produce such a file, and its SHA-256 digest.
