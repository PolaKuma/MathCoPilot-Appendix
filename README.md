# MathCoPilot Lean Appendix

[![Lean CI](https://github.com/PolaKuma/MathCoPilot-Appendix/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/PolaKuma/MathCoPilot-Appendix/actions/workflows/lean-ci.yml)
[![Deploy documentation](https://github.com/PolaKuma/MathCoPilot-Appendix/actions/workflows/deploy-pages.yml/badge.svg)](https://github.com/PolaKuma/MathCoPilot-Appendix/actions/workflows/deploy-pages.yml)
[![Documentation](https://img.shields.io/badge/doc--gen4-browse-0b6bcb)](https://polakuma.github.io/MathCoPilot-Appendix/docs/)
[![Lean](https://img.shields.io/badge/Lean-4.28.0-blue)](https://github.com/leanprover/lean4)

This repository releases the Lean 4 sources accompanying
[MathCoPilot: An Interactive System for Human-AI Symbiotic Paradigm of Mathematical Research](https://arxiv.org/abs/2607.14582).
It contains the formalized knowledge-base case study and the two discontinuous
Galerkin (DG) theorem developments used in the paper.

## Browse the documentation

The generated documentation uses the same
[doc-gen4](https://github.com/leanprover/doc-gen4) interface as ReasBook:

**<https://polakuma.github.io/MathCoPilot-Appendix/docs/>**

It provides a searchable module tree, rendered declarations and docstrings,
import relationships, and links back to the corresponding GitHub source.

## Source snapshot

The original appendix snapshot is Git commit `87a5f53`. The current sources
include statement corrections, proof repairs, and reusable foundations. See
[Source alignment review](EnumerationTheory/Documents/SEMANTIC_AUDIT.md) and the
[textbook source index](reports/source-coverage.tsv).

The paper's Table 3 reports the narrower post-deployment snapshot comprising
the two DG workloads and textbook Chapters 0--4:

| Workload | Lean files | Lean LoC |
|---|---:|---:|
| DG-1 | 8 | 3,917 |
| DG-2 | 12 | 3,948 |
| Chapter 0 | 32 | 13,395 |
| Chapter 1 | 10 | 5,538 |
| Chapter 2 | 265 | 92,024 |
| Chapter 3 | 15 | 6,261 |
| Chapter 4 | 54 | 15,070 |
| **Paper reporting snapshot** | **396** | **140,153** |

Those figures reproduce Table 3 exactly. They count the workload bodies and
exclude aggregate entry modules. The committed [source manifest](reports/source-integrity.json) records the current
file counts, line counts, and SHA-256 digests. Verify it with:

```bash
python3 scripts/source_integrity.py
```

## Repository layout

```text
DG/                           DG public entry points and module guide
DG/Exp1/                      Upwind method and error estimates
DG/Exp2/                      Gauss–Radau projection and Sobolev estimates
DG/DGFoundation/              Shared interval, Sobolev, and polynomial definitions
DG/DGVerification/            Axiom checks for both experiments
EnumerationTheory/Lean/       Chapter 0--9 formalization source tree
EnumerationTheory/Lean/TextbookFoundation/  Shared dynamics definitions
EnumerationTheory/share/Lean/ Explicit shared formalization boundaries
EnumerationTheory/Documents/  Source alignment and staging notes
reports/                      Source index, integrity manifest, and build results
scripts/                      Reproducibility utilities
```

See the [DG module guide](DG/README.md) for the experiment entry points.

`Textbook.lean` imports the Chapter 0–9 sections of *Ergodic Theory and Its
Applications*. The foundations follow the dependency direction used by
[Paper2Lean](https://github.com/TTony2019/OptPaper), with the existing Lean
namespaces retained for the shared declarations.

## Reproduce the Lean build

The project is pinned to Lean 4.28.0 and matching Mathlib/doc-gen4 releases.

```bash
lake exe cache get
lake build AuditExp1Exp2 Textbook Chapter02.AllModules
```

On Windows, run `chcp 65001` before `lake update` if the local console still
uses a legacy code page.

The DG audit entry prints the axioms of the public theorems:

```bash
lake env lean DG/DGVerification/Axioms.lean
```

Generate the documentation for both libraries with:

```bash
lake build EnumerationTheory:docs DG:docs
```

## Verification status

- DG-1 records the printed quantifiers in
  [`Exp1.theorem1AsStated`](DG/Exp1/Estimates/SobolevSpace.lean). The proved version
  fixes the time horizon in
  [`Exp1.sobolev_global_main_theorem_DGSpace`](DG/Exp1/Estimates/SobolevSpace.lean).
  The full projection estimate (6) is proved in
  [`Exp1.projectionEstimate6`](DG/Exp1/Estimates/ProjectionApproximation.lean).
- DG-2 proves the reference and physical cell estimates in
  [`Exp2.standard_main_theorem`](DG/Exp2/Sobolev/StandardSpace.lean).
- Chapters 2 and 4 use the documented literature axioms. The correct
  Hausdorff-dimension statement in Chapter 3 is open. Chapters 5–9 retain the
  prior proof placeholders.
- [`VERIFICATION.md`](EnumerationTheory/Lean/VERIFICATION.md) gives the
  build targets and proof boundaries.

## Citation

Citation metadata is provided in [`CITATION.cff`](CITATION.cff). When
referencing a particular artifact state, cite both the release tag and its Git
commit.

## License

Released under the Apache License 2.0. See [`LICENSE`](LICENSE).
