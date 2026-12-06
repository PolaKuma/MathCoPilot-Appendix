import Lake

open Lake DSL

package «MathCoPilotAppendix» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.28.0"

require «doc-gen4» from git
  "https://github.com/leanprover/doc-gen4" @ "v4.28.0"

lean_lib Shared where
  srcDir := "EnumerationTheory"
  roots := #[`share]

@[default_target]
lean_lib EnumerationTheory where
  srcDir := "EnumerationTheory/Lean"
  roots := #[
    `Chapter00,
    `Chapter01,
    `Chapter02,
    `Chapter03,
    `Chapter04,
    `Chapter05,
    `Chapter06,
    `Chapter07,
    `Chapter08,
    `Chapter09,
    `Textbook,
    `TextbookFoundation.MeasurePreservingSystem,
    `TextbookFoundation.NilSystems,
    `TextbookFoundation.TopologicalSystem
  ]
  globs := #[
    `Chapter00,
    `Chapter01,
    `Chapter02,
    `Chapter03,
    `Chapter04,
    `Chapter05,
    `Chapter06,
    `Chapter07,
    `Chapter08,
    `Chapter09,
    `Textbook,
    .submodules `MCMC,
    .submodules `TextbookFoundation
  ]

@[default_target]
lean_lib DG where
  srcDir := "DG"
  roots := #[`Exp1, `Exp2, `AuditExp1Exp2]
  globs := #[
    `Exp1,
    `Exp2,
    `AuditExp1Exp2,
    .submodules `Exp1,
    .submodules `Exp2,
    .submodules `DGFoundation,
    .submodules `DGVerification
  ]
