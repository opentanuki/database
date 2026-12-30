# Open TANUKI Database

This repository holds the records of Open TANUKI, an open database for algebraic
complexity theory and arithmetic algorithms. Each record is a YAML file that
describes one thing, such as an algebra, a map on it, a bound on the cost of
computing that map, or a circuit that computes it, and the
[website](https://opentanuki.com/), the
[API](https://github.com/opentanuki/api), and the [Python
package](https://github.com/opentanuki/opentanuki) are all built from these
files.

The records are written for people to read and for programs to check. A JSON
schema fixes the format of each kind of record, and a linter checks every record
against its schema, the records it cites, and the mathematics it states, down to
evaluating every circuit file exactly. Results and circuits cite their Lean
proofs by repository, revision, and declaration, most of them in
[lean-proofs](https://github.com/opentanuki/lean-proofs), and verification
records say how to replay them.

The canonical source repository is
[github.com/opentanuki/database](https://github.com/opentanuki/database). The
[Open TANUKI repository](https://github.com/opentanuki/opentanuki) lists the
other repositories and holds the Python package, and the
[API](https://github.com/opentanuki/api) publishes these records for programs.

## What the records describe

Open TANUKI keeps mathematical things apart from the rules for computing them
and from claims about those computations, so that each can be cited and revised
on its own. Every record has a permanent identifier whose prefix names its kind:

| Record | Prefix | Directory | Describes |
|---|---|---|---|
| Domain | `D` | `domains/` | A ring or field of scalars, or a family or class of them |
| Object | `O` | `objects/` | A structure, such as the quaternions over a ring `R` |
| Family | `F` | `families/` | A group of objects, such as the Cayley-Dickson algebras, or a census of small algebras |
| Map | `M` | `maps/` | An operation on objects, such as quaternion multiplication |
| Model | `MOD` | `models/` | Which computations are allowed and when one is correct |
| Measure | `MEAS` | `measures/` | What a computation costs and how costs are compared |
| Problem | `Q` | `problems/` | One question about the cost of computing a map |
| Result | `R` | `results/` | One claim about that cost, with its evidence |
| Question | `QM` | `questions/` | A question about a measure as a whole, such as whether tensor rank is additive |
| Theorem | `T` | `theorems/` | A theorem that answers a question on a region of its cases, or bounds the constant it asks for |
| Algorithm | `A` | `algorithms/` | A procedure for computing a map |
| Circuit | `C` | `circuits/` | A fixed sequence of arithmetic operations that carries out an algorithm |
| Software | `S` | `software/` | A library, application, or other software project |
| Implementation | `I` | `implementations/` | Code that realizes an algorithm, alone or as part of a project |
| Kernel | `K` | `kernels/` | One native routine in the kernels repository |
| Verification | `V` | `verifications/` | A replayable check of other records |
| Reference | `P` | `references/` | A cited source |

References between records point from the more specific record to the more
general one. A result names its map, a circuit names its algorithm, and an
algorithm names the map it computes. Lists in the other direction, such as every
result on a map, are built by following these references backwards.

## An example record

This is the result that quaternion multiplication over the real numbers has
tensor rank 8, from `results/R000003.yml`:

```yaml
id: R000003
map: M000001
domain: D000001
assumptions:
  - {parameter: R, predicate: field}
model: {id: MOD000001, version: 1}
measure: {id: MEAS000001, version: 1}
relation: exact
value: 8
statement: >-
  Over the real numbers, the tensor rank of quaternion multiplication is $8$: a
  bilinear algorithm with eight products computes it, and no bilinear
  algorithm with seven products does.
status: established
review: accepted
problems:
  - {problem: Q000001, role: special-case}
evidence:
  - role: original-source
    citation:
      reference: P000005
      url: https://hdl.handle.net/1813/6458
      notes: Gives an algorithm with eight multiplications, which are necessary over noncommutative rings.
  - role: original-source
    citation:
      reference: P000006
      locator: Proposition 1.7
      notes: Proves that eight multiplications are necessary over the real numbers.
  - role: formalization
    citation:
      reference: P000004
      revision: 9605b4cb77dc06f4a57336fec5ab8e7316fd1ee6
      path: lean/QuaternionComplexity/TensorRank.lean
      declaration: QuaternionComplexity.tensorRank_real
  - role: verification
    verification: V000002
tags:
  - tensor-rank
  - lean
```

The model and the measure pin the exact rules under which the value holds, each
at a fixed version. The problem link says which question the result answers, and
the evidence runs from the original sources to the Lean declaration and the
verification that replays it.

## Repository layout

Each kind of record has its own directory, as in the table above, and the rest
of the repository defines and checks the records:

- `schemas/` holds a JSON schema for each kind of record, together with
  `common.schema.json` for the definitions that they share.
- `vocabulary/terms.yml` lists the accepted terms for parameter types, scalar
  types, and assumptions, and it suggests terms for tags, properties, and
  relationships.
- `docs/` holds the guides for writing and checking records.
- `tools/` holds the offline linter and its helpers, and `tests/` holds the test
  suite.

## Writing and checking records

New contributors should start with [Writing Open TANUKI
records](docs/catalogue.md), which explains how the kinds of record fit together
and how to write each one, with the quaternion records as worked examples.
[Checking Open TANUKI](docs/validation.md) then explains the linter and the
tests, which run on every push and pull request, and what their checks leave to
review. With Python 3.11 or newer, these commands install the dependencies and
check the whole repository:

```sh
python -m pip install -r requirements.txt
python -m tools.lint --strict --status
python -m unittest discover -s tests -v
```

## Licensing

Open TANUKI uses two licenses.

- **[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CONTENT)** covers original prose, artwork, and mathematical content, including articles, illustrations, diagrams, proofs, tables, and curated mathematical records, to the extent protected by copyright or database rights.
- **[MIT](LICENSE)** covers the technical implementation, including source code, code examples, scripts, stylesheets, schemas, templates, build tools, and configuration.

In files that combine both, the prose, artwork, and mathematical content remain under CC BY 4.0 and the code remains under MIT. For example, a chart's artwork and explanatory text use CC BY 4.0, while the code that renders it uses MIT.

When reusing CC BY 4.0 material, credit Open TANUKI and the identified creators, retain supplied notices, link to the [source](https://opentanuki.com/) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. Third-party materials retain their own licenses and attribution requirements.

## Attribution

Open TANUKI is created and maintained by Algebraity (Harrison Lemley). Every record credits the sources that it draws on in its evidence and its references.
