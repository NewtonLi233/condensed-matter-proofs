# Lean check

Start with `Stripe/Crystals.lean`, which contains the main theorem `universal_crystals` and the definition `CertifiedCrystals` of what it states.

| Files | Content |
|---|---|
| `Model`, `Gaussian`, `Gas*`, `KGas*` | The lattice gas, its Fourier form and the patterns |
| `Shell`, `Direct*`, `Chamber`, `Poisson*`, `Scalar*`, `Vertical*`, `Horizontal*`, `Unified` | Lower bound at the edge midpoint *M* for every Gaussian |
| `KTrig`, `KBase`, `KGeometry`, `KDirect`, `KOrbit`, `KMesh`, `Triad*`, `KUnified` | Lower bound at the corner *K* for every Gaussian |
| `Mixture`, `MixMeasure`, `KMixture`, `BlendDef` | From one Gaussian to sums of Gaussians |
| `Gap*`, `Charge*`, `Sectors`, `Complement`, `Flip`, `Five` | The five fillings and the charge gaps for one charge per site |
| `Hubbard*`, `Triple*`, `Full*` | Several charges per site |
| `Law*`, `KLaw*`, `AtomicLaw*`, `Box*`, `KBox`, `Interval`, `Ising` | Translation-invariant states, open boxes, intervals of the chemical potential, Ising model |
| `Power`, `Gate*`, `Offset*`, `Smear*` | Powers, metal gates and Gaussian charges |
| `Neutral*`, `KNeutral*`, `Local*` | Coulomb repulsion with a background, finite changes of a pattern |
| `Crystals` | Main theorem |

Run `lake exe cache get` and then `lake env python scripts/verify.py` in this folder. The script compiles all files in a new temporary folder, replays every declaration with the Lean kernel (`scripts/Replay.lean`) and lists the axioms of every theorem. Its result is written to `proof-check.json`. The file `receipt.json` is the result of a rebuild on Windows on 2 January 2027.
