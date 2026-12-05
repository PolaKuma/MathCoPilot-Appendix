# MathCopilot Lean workspace

The organized Lean source tree is under [`Lean/`](Lean/README.md). Every
textbook chapter now has the same public shape:

```text
ChapterXX/
├── Common.lean
├── Core.lean
├── AllSections.lean
├── SectionNN.lean
├── <mathematical support areas>/All.lean
└── README.md
```

Stable imports are `Chapter00` through `Chapter09`; `Textbook` is the
end-to-end entry. Root-level probes were moved to `Lean/Tests/`, and generated
check reports are outside the source tree.

See the [source alignment review](Documents/SEMANTIC_AUDIT.md) for the
textbook cross-reference and statement corrections. The [verification
manifest](Lean/VERIFICATION.md) documents the Lean build and proof boundaries.
Chapter 2's BHK input is described in [the Chapter 2 staging notes](Documents/Chapter02_STAGE.md).
