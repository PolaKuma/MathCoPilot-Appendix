# Discontinuous Galerkin

| Directory | Contents |
|---|---|
| [Exp1/Method](Exp1/Method) | Periodic mesh, upwind formulation, projection, and Gronwall energy estimate |
| [Exp1/Estimates](Exp1/Estimates) | Global error, Sobolev formulation, and the full projection estimate (6) |
| [Exp2/Projection](Exp2/Projection) | Gauss–Radau moments, affine scaling, finite coordinates, and Bramble–Hilbert approximation |
| [Exp2/Sobolev](Exp2/Sobolev) | Weak primitives, endpoint traces, and the standard Sobolev formulation |
| [DGFoundation](DGFoundation) | Shared interval geometry, weak derivatives, and polynomial spaces |
| [DGVerification](DGVerification) | Axiom checks for both experiments |

The public Lean entry modules are [`Exp1`](Exp1.lean) and [`Exp2`](Exp2.lean).
For the source-facing statements, see [DG-1's fixed-time theorem](Exp1/Estimates/SobolevSpace.lean)
and [DG-2's reference and physical estimates](Exp2/Sobolev/StandardSpace.lean).
The [source alignment review](../EnumerationTheory/Documents/SEMANTIC_AUDIT.md) records the PDF
statements and the proofs.

```bash
lake build DG
lake env lean DG/DGVerification/Axioms.lean
lake build DG:docs
```
