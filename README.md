# Condensed-matter proofs

Short proofs about models in condensed matter physics.

Each entry takes one precise question, answers it, and gives everything needed to check the answer: a written proof, Lean 4 source for the parts that were formalized, and the scripts behind every number and figure.

## Entries

<table>
<tbody>
  <tr>
    <th align="left" width="25%">Entry</th>
    <th align="left" width="49%">Result</th>
    <th width="12%">Lean&nbsp;4</th>
    <th width="14%">Date</th>
  </tr>
  <tr>
    <td colspan="4"><b>Flat bands</b></td>
  </tr>
</tbody>
<tbody>
  <tr>
    <td><a href="flat-bands/two-site-chains/">Exact flat bands with two sites per cell</a></td>
    <td>With equal positive hopping <i>J</i> and no on-site energies, a flat band at &minus;<i>nJ</i> exists for every integer <i>n</i>&nbsp;&ge;&nbsp;2. It needs at least 2<i>n</i><sup>2</sup>&nbsp;&minus;&nbsp;<i>n</i> neighbors per site on average, and this minimum is reached.</td>
    <td align="center">Main theorems</td>
    <td align="center">2026&#8209;12&#8209;31</td>
  </tr>
</tbody>
<tbody>
  <tr>
    <td><a href="flat-bands/seven-site-cells/">Two flat-band energies that need seven sites in one cell</a></td>
    <td>For the energies (&minus;1&nbsp;&plusmn;&nbsp;&radic;17)/2, an eigenstate confined to one cell requires at least seven sites per cell, and seven are enough. An odd number of sites can therefore give new flat-band energies.</td>
    <td align="center">Main theorems</td>
    <td align="center">2026&#8209;12&#8209;31</td>
  </tr>
  <tr>
    <td colspan="4"><b>Spin models</b></td>
  </tr>
</tbody>
<tbody>
  <tr>
    <td><a href="spin-models/local-energy-redundancy/">How many ways can the local energy be rewritten?</a></td>
    <td>Local energies can be changed without changing any total energy. For binary spins in two dimensions, cluster geometry fixes how fast the number of such changes grows. For full hexagons the number is exact.</td>
    <td align="center">Main theorems</td>
    <td align="center">2026&#8209;12&#8209;31</td>
  </tr>
  <tr>
    <td colspan="4"><b>Charge order</b></td>
  </tr>
</tbody>
<tbody>
  <tr>
    <td><a href="charge-order/cheapest-rearrangements/">The cheapest ways to rearrange a charge crystal</a></td>
    <td>In the triangular charge crystal at one-third filling, moving one charge costs the least energy. Moving three charges around a hexagon comes second, before any move of two. This holds for every distance of the screening gates.</td>
    <td align="center">Key steps</td>
    <td align="center">2027&#8209;01&#8209;01</td>
  </tr>
</tbody>
<tbody>
  <tr>
    <td><a href="charge-order/triangular-stripes/">Six stripes at half filling of the triangular lattice</a></td>
    <td>If charges on a half-filled triangular lattice repel each other as 1/<i>r</i><sup>&alpha;</sup> with &alpha;&nbsp;&gt;&nbsp;2, exactly six patterns have the lowest energy, and all of them are straight stripes. The same holds between two metal gates at any distance.</td>
    <td align="center">Main theorems</td>
    <td align="center">2027&#8209;01&#8209;02</td>
  </tr>
</tbody>
</table>

<!-- GitHub shades every second row of a tbody. A topic row shares a tbody with the row above it, all other rows have their own. -->

Entries are grouped by topic, one folder per topic. New topics are added as new folders.

## What an entry contains

| Path | Content |
|---|---|
| `README.md` | The question, the result, why it works, and what is not proved |
| `PROOF.md` | The main argument, readable on GitHub |
| `paper/` | LaTeX source, PDF and figures, if there is a paper |
| `lean/` | Lean 4 source, pinned versions and a checking script |
| `data/` | Numbers used in the figures, and the scripts that generate or check them |

## How far to trust an entry

- **Lean 4** means that the statement was compiled without `sorry` and without extra axioms. Each entry lists which statements this covers.
- **Written proof** means that the argument is in the text only.
- The entries are research notes. They have not been peer reviewed, unless an entry says otherwise.
- AI tools are used for searching, proving and writing. Each entry says which tool did what.

Found a gap or an earlier reference? Please open an issue.

## License

Code, meaning the Lean and Python files, is under the [MIT License](LICENSE). Text, papers, figures and data are under [Creative Commons Attribution 4.0](LICENSE-CC-BY-4.0).
