# Lean source layout

The repository uses one stable entry point per textbook chapter. The source
root is deliberately limited to chapter entries, the textbook entry, and
documentation:

```text
Lean/
├── Chapter00.lean … Chapter09.lean
├── Textbook.lean
├── Chapter00/ … Chapter09/
├── TextbookFoundation/
├── Tests/
└── share -> ../share
```

Inside every `ChapterXX/` directory:

- `Common.lean` contains chapter-level definitions. Independent system definitions
  live under `TextbookFoundation/`.
- `SectionNN.lean` contains textbook-facing statements and proofs.
- `AllSections.lean` imports every section in that chapter.
- `Core.lean` imports reusable chapter support.
- support modules, when numerous, live in named mathematical subdirectories;
  each such directory has an `All.lean` aggregate.
- `README.md` documents the exact chapter map and preferred check targets.

Files under `Tests/` are compile probes, counterexample checks, and statement
audits. Generated checker JSON is stored outside the source tree under
`.mathcopilot/checks/`.

`Textbook.lean` remains the end-to-end textbook target. The individual
`ChapterXX.lean` files are the preferred targets for chapter-local validation.

## Verification and source review

The [verification manifest](VERIFICATION.md) records the Lean checks and proof
boundaries. The [source alignment review](../Documents/SEMANTIC_AUDIT.md) records
statement corrections against the May 2023 textbook.
