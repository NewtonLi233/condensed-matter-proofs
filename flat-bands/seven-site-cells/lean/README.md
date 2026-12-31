# Lean check

`SingleCell.lean` contains the main theorems. The files in `SingleCell/` contain the steps of the proof.

| File | Content |
|---|---|
| `Basic.lean`, `Model.lean` | Simple graphs, periodic lattices of any dimension, states confined to one cell |
| `Restriction.lean` | A confined state is an eigenvector of the graph inside the cell |
| `Witness.lean` | The seven-site chain and its two states |
| `Conjugate.lean` | One energy brings the other |
| `Bounds.lean`, `Cliques.lean`, `Obstruction.lean` | The six-site exclusion |

Run `lake exe cache get` and then `lake env python scripts/verify.py` in this folder. The script compiles all files in a new temporary folder and lists the axioms of every theorem. Its result is written to `proof-check.json`. The file `receipt.json` is the result of a rebuild on Windows on 31 December 2026.
