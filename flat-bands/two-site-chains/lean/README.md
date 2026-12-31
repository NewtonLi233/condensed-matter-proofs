# Formal checks

The base project consists of FlatBand.lean and the eight modules in FlatBand/. The original sources are unchanged. A tenth module, Comparison.lean, adds six lemmas for the two chains with cell range ten. See windows.json for the per-declaration axiom dependencies and hashes.

- The base checks include both real-space and Bloch flatness, graph validity, the sharp lower bound on mean degree, the elementary construction, the lower bounds on range and the exact gap for the range-seven example.
- The six new lemmas verify the two controls, their spectral formula, pointwise positive splitting for the first, and the respective splittings 3 and 0 at a primitive cube root. They use the algebraic condition 1 + z + z² = 0.
- The growth upper bound based on the published difference-triangle result, the compactness/dilation argument, Taylor expansion, and ring formula are explained in the Letter. They are outside this formalization.

With elan, Git and Python available, fetch the dependencies inside this directory with `lake exe cache get`, then run `lake env python check.py`. The script checks the revisions in lake-manifest.json and uses a new temporary directory for all ten project modules. It writes replay.json. A prepared library tree may instead be specified in FLATBAND_LIBS with its matching compiler in LEAN_BIN. The supplied receipt was made on Windows with a prepared import tree and the pinned 4.19.0 toolchain. No cluster login is needed.
