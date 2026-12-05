# Chapter 3

```text
Chapter03/
├── Common.lean
├── Core.lean
├── AllSections.lean
├── Section01.lean … Section03.lean
├── ContinuedFractions/
└── LimitLaws/
```

`ContinuedFractions/` contains the Gauss-system and digit-frequency modules.
`LimitLaws/` contains metric, Lévy, and error-law support. Each directory has
an `All.lean` aggregate.

The Gauss digit shift and complete-quotient formulas are proved in Sections 1
and 2. Remark 3.1.9 records the Hausdorff dimension of Littlewood's exceptional
set as an open proposition. See [the verification manifest](../VERIFICATION.md).
