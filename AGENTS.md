# Instructions for automated contributors

This repository holds the records of the Open TANUKI catalogue, the JSON schemas
that define their format, and the tools that check them. Read
[Writing catalogue records](docs/catalogue.md) and [Checking the
catalogue](docs/validation.md) before changing anything, because the linter
enforces most of what they describe.

## How contributions arrive

New records reach this repository through the maintainers' tooling, which
screens each contribution before it allocates identifiers. The tooling then
writes the records, proves their claims in Lean, and runs the checks below. Hand
your work to that tooling in the form it asks for rather than writing records
here yourself, and leave commits, pushes, and every other change to the Git
history to the maintainers.

## What may and may not change

The rules below govern contributions made through the maintainers' submission
tooling. The maintainers themselves change the schemas, the tools, the tests,
the documentation, and the identifiers and revisions of records, so these rules
describe what a contribution may touch, not what the repository never changes.

- Records are added or changed only by the maintainers' tooling or by a
  maintainer. Never write a record, an identifier, or a revision by hand, since
  identifiers are allocated atomically for many contributors at once and a
  revision must name a commit that contains the cited proof.
- Never edit `schemas/`, `tools/`, `tests/`, `vocabulary/`, or `docs/`. They
  define what a valid record is, and a change there silently changes the
  meaning of every record.
- A circuit's program is exactly one text file in its record directory, and its
  Lean proof is generated from that file. Never edit a circuit file after it has
  been recorded; a different program is a new circuit.
- Every result carries evidence. A result that claims a proof in Lean cites the
  declaration that proves it, and nothing is recorded as established without a
  proof or a cited public source.

## Required checks

Run both commands from the repository root and require a clean result:

```sh
python -m tools.lint --strict --status
python -m unittest discover -s tests -v
```

With a checkout of the kernels repository beside this one, `python -m
tools.kernels` must also report that the manifests and the kernel records agree.
A check that fails is fixed in the contribution, never by weakening the check.

## Writing in records

Record prose is public mathematics. Write medium-length sentences joined by
real connectives, never a sentence of five or more clauses, and use the Oxford
comma. Define every symbol before the formula that uses it, and write
definitions with `\coloneqq`. State the mathematics directly, without naming
the project as an actor, and cite only published sources. Results with no
public source are original results of the catalogue, stated by their
mathematics alone, with no mention of private notes, drafts, or unpublished
work.
