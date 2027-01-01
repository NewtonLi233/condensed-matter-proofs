# Lean check

| Files | Content |
|---|---|
| `FullRange/Basic`, `Local` | Pair counts and the local inequalities |
| `FullRange/Tail`, `Hard` | Pairs of the same color and the bound for narrow Gaussians |
| `FullRange/Soft`, `Rigidity`, `Plateau` | The Fourier part as an assumption, the three crystals, the combined energy bound |
| `FullRange/Defect`, `SmallSupport` | At least two new pairs, at most four moved charges |
| `FullRange/Polynomials`, `Small`, `SecondLevel` | Polynomial comparisons and the order of the two lowest costs |
| `FullRange.lean` | Summary theorem `fullrange_certificate` |

The properties of the interaction enter through the structures `Core`, `Soft` and `Model`. That the screened repulsion has these properties is shown in the written proof, not in Lean.

Run `lake exe cache get` and then `lake env python scripts/verify.py` in this folder. The script compiles all files in a new temporary folder and lists the axioms of every theorem. Its result is written to `proof-check.json`. The file `receipt.json` is the result of a rebuild on Windows on 1 January 2027.
