# Lean build and proof status

The project uses Lean **4.28.0**, Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, and doc-gen4 `a41d5ebebfa77afe737fec8de8ad03fc8b08fdff`. The [build report](../../reports/build-verification.json) records the checked targets and printed axiom lists. The [source manifest](../../reports/source-integrity.json) records the audited tree's file hashes.

## Entry points

- `Textbook` imports Chapters 0–9's textbook-facing sections. `Chapter00` through `Chapter09` are individual chapter entries. `Chapter02.AllModules` also checks the chapter's complete support tree.
- `TextbookFoundation.MeasurePreservingSystem`, `TextbookFoundation.TopologicalSystem`, and `TextbookFoundation.NilSystems` contain the shared system definitions. The earlier chapter imports remain available for downstream code.
- `DGFoundation.IntervalSobolev` and `DGFoundation.Polynomial` contain the shared DG foundations. `AuditExp1Exp2` checks the DG public results, the reference moments and trace, and the physical projection's polynomial degree, moments, and trace.

The checks used the pinned Mathlib cache and these commands:

```bash
python3 scripts/source_integrity.py
lake build AuditExp1Exp2 Textbook Chapter02.AllModules
lake env lean DG/DGVerification/Axioms.lean
lake env lean EnumerationTheory/Lean/Tests/General/FinalStatementAudit.lean
lake env lean EnumerationTheory/Lean/Tests/General/AxiomAudit.lean
lake build EnumerationTheory:docs
lake build DG:docs
```

## Proof status by chapter

The axiom audit checks theorem declarations in the public section modules. It
checks 902 declarations. Of these, 566 require only standard axioms, 322
depend on `sorryAx`, one depends on the Chapter 2 literature axiom, and 13
depend on the Chapter 4 literature axiom. The direct `sorry` counts below also
include placeholders outside those theorem declarations.

The counts are direct `sorry` positions in the matching chapter source directory. A theorem may also depend on an earlier open declaration or a literature axiom.

| Chapter | Direct `sorry` | Open statements and external inputs |
|---|---:|---|
| 00 | 0 | |
| 01 | 0 | |
| 02 | 0 | `MathCopilotPrior.bergelsonHostKra_multipleKhintchine` |
| 03 | 0 | Littlewood exceptional-set dimension is an open `Prop` |
| 04 | 0 | `MathCopilotPrior.chapter04_results`; Haar group skew-product representation is an open `Prop` |
| 05 | 63 | |
| 06 | 44 | |
| 07 | 132 | |
| 08 | 29 | |
| 09 | 56 | |
| **Total** | **324** | |

DG-1 records Theorem 1 with the quantifier order printed in the PDF. The verified main estimate uses a fixed time horizon. Equation (6) is proved with both norms, and the spatial jump identity in equation (10) is checked separately. The Gronwall estimate integrates the time-dependent forcing from equation (13) before applying the projection estimate (7).

The two explicit literature inputs live under [`share/Lean`](../share/Lean). The Chapter 2 character-density and torus spectral bridges in `NLFirst_Pfd28c3cf0fb145e58f2b0f19d4e83368_Chapter02.lean` are proved theorems. `#print axioms` for the DG declarations reports `propext`, `Classical.choice`, and `Quot.sound`.

See the [source alignment review](../Documents/SEMANTIC_AUDIT.md) for the changed statements, PDF page references, and remaining audit work. Lean compilation and source-semantic review are tracked as distinct checks.
