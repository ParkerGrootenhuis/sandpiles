# Repository scripts

The scripts themselves need only the Python standard library and bash. Some checks they run need g++ or the pinned packages in `requirements-checks.txt`.

| File | Purpose |
|---|---|
| [check_all.sh](check_all.sh) | Run the checks declared in `checks.tsv`. `scripts/check_all.sh --list` shows them all |
| [checks.tsv](checks.tsv) | The list of checks: tier, name, working directory, command. Add a row when you add a checker |
| [expect.sh](expect.sh) | Require (or forbid) a pattern in a check's output, for checkers that print a verdict but exit 0 either way |
| [requirements-checks.txt](requirements-checks.txt) | Pinned third-party packages some checks need |
| [audit_links.py](audit_links.py) | Fail if any relative Markdown link does not resolve |
| [audit_refs.py](audit_refs.py) | Fail if a page names a file that its project does not contain, unless it is in the baseline |
| [known_missing.txt](known_missing.txt) | The baseline for `audit_refs.py` (empty now) |

They come from [sequence-dynamics-research](https://github.com/ParkerGrootenhuis/sequence-dynamics-research), where this project began.

[Back to the overview](../README.md)
