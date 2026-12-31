# Lean development

This directory formalizes a question posed by Ronceray and Le Floch in [Phys. Rev. E 100, 052150 (2019)](https://doi.org/10.1103/PhysRevE.100.052150), [Sec. II.E](https://arxiv.org/pdf/1908.04285#page=8). The results concern the dimension of the space of energy displacements. They do not solve the separate problem of the existence of long-range geometrical frustration.

## Rebuild

Use Python 3.10 or newer, Git and Elan with Lean 4.19.0. Run these commands from the extracted directory. The first run fetches the exact Git revisions and their mathlib cache. The checker itself runs offline.

```sh
elan toolchain install leanprover/lean4:v4.19.0
python -X utf8 -B scripts/prepare.py
python -X utf8 -B scripts/verify.py --label rebuild
```

A second copy can use `python -X utf8 -B scripts/prepare.py --seed PATH` with a complete local source checkout at PATH. The seed must have the same lockfile revisions. Its built project modules are never copied. The verifier creates a new temporary output tree. It can run when the normal Lake build tree is empty. Its two outputs are `evidence/rebuild.json` and `evidence/rebuild_kernel.log`.

An ordinary Lake build is supported after cache preparation. For an editor session, run `lake build LEL` to put normal project objects on the Lake search path. The strict audit uses the toolchain in the default Elan home directory and checks the pinned revisions. Keep `lake-manifest.json` unchanged. A short local extraction path is convenient on Windows.

The file `receipt.json` is the result of a full rebuild on Windows on 31 December 2026.

## Proof guide

All names below are in namespace `LEL`. Import `LEL` to see all the files. No numerical file is read by a proof.

| Question | Where to look |
|---|---|
| What is a displacement? | `Model.lean` defines `window`, `total`, `NullEnergy`, `delta`, `dimD`. The side length of `Torus n` is **n+1**. |
| Which configurations are tested? | `single_torus_test`, `hex_test`, `null_iff_finite_quotients`, `null_iff_thermodynamic`, `NullEnergy.foelner_uniform` |
| Is the definition the covariance prescription? | `orbit_labelGauge_dim`, `structureMean_orbit`, `orbit_covariance_nullity`, `C6_covariance`, `D6_covariance` |
| What is invariant? | `null_iff_balanced`, `invariant_expand_iff`, `dimension_sum` |
| Is the general exponent geometric? | `distinguishes_pair_iff`, `positive_iff_pair`, `pair_overlap_bounds`, `pair_overlap_rate_error`, `pair_overlap_rate_iff` |
| Which geometric assumptions matter? | `connected_C6`, `connected_D6`, `rotational_connected_log_eventually`, `foelner_log_rate`, `thin_log_rate`, `mirror_max_eq`, `mirror_dim_bound` |
| Which rates can occur? | `connected_spectrum` and `unrestricted_spectrum` give sharp intervals for common D6/C6 examples. The two `one_group_*` results also apply separately. |
| How does one count all radii? | `canonical_id` through `canonical_swap`, `char_canonical`, six `char_*` lemmas, `exact_C6`, `exact_D6`, `structures_C6`, `structures_D6` |
| What are the limits and small cases? | `HexResults.lean` proves the logarithmic rate, constants, second term, fraction, and small checks. `LEL.lean` proves the full rows for 37 and 61 sites. |

## Trust boundary

The Lean proofs use constructive reasoning, classical choice and standard mathlib results. The audit rejects placeholder proofs, custom axioms and native decision procedures in the project. It elaborates every source under `--trust=0 -DwarningAsError=true`, replays the logical declarations using `Lean.Environment.replay` into an environment containing the external dependencies, collects the axioms of **all** replayed constants and checks the named public theorems individually. Each proof may depend only on `propext`, `Classical.choice` and `Quot.sound` as axioms. Ordinary `decide` reduces within the kernel.

Compiler-generated executable helpers are not logical declarations and are listed as `NONLOGICAL`. Identical automatically-generated equations are listed as `IDENTICAL` and replayed once after checking the type and proof. The method reuses the Lean kernel and the pinned imported libraries. It is not an independent reimplementation of Lean. The JSON distinguishes source statements from compiler-generated auxiliaries.

The project was produced with AI assistance. Mathematical correctness of the stated formal results, fidelity of the physical definitions, and novelty relative to the literature are separate questions.
