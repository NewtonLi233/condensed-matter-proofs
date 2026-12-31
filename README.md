# Condensed-matter proofs

Short proofs about models in condensed matter physics.

Each entry takes one precise question, answers it, and gives everything needed to check the answer: a written proof, Lean 4 source for the parts that were formalized, and the scripts behind every number and figure.

## Entries

### Flat bands

| Entry | Result | Lean 4 | Date |
|---|---|---|---|
| [Exact flat bands with two sites per cell](flat-bands/two-site-chains/) | With equal positive hopping $`J`$ and no on-site energies, a flat band at $`-nJ`$ exists for every integer $`n\ge 2`$. It needs at least $`2n^2-n`$ neighbors per site on average, and this minimum is reached. | Main theorems | 2026-12-31 |

Entries are grouped by topic, one folder per topic. New topics are added as new folders.

## What an entry contains

| Path | Content |
|---|---|
| `README.md` | The question, the result, why it works, and what is not proved |
| `PROOF.md` | The full argument, readable on GitHub |
| `paper/` | LaTeX source, PDF and figures, if there is a paper |
| `lean/` | Lean 4 source, pinned versions and a checking script |
| `data/` | Numbers used in the figures and the script that generates them |

## How far to trust an entry

- **Lean 4** means that the statement was compiled without `sorry` and without extra axioms. Each entry lists which statements this covers.
- **Written proof** means that the argument is in the text only.
- The entries are research notes. They have not been peer reviewed, unless an entry says otherwise.
- AI tools are used for searching, proving and writing. Each entry says which tool did what.

Found a gap or an earlier reference? Please open an issue.

## License

Code, meaning the Lean and Python files, is under the [MIT License](LICENSE). Text, papers, figures and data are under [Creative Commons Attribution 4.0](LICENSE-CC-BY-4.0).
