# Checking Open TANUKI

Two layers of checks keep the records of Open TANUKI consistent. The JSON
schemas in `schemas/` check each record on its own, rejecting a misspelled
field, a missing value, or a value of the wrong form. The Python tools apply
them offline, with every schema registered under its `$id` and the syntax of
formulas checked through the custom format `tanuki-expression`, which generic
schema validators ignore. The linter in `tools/` then checks the records as a
whole: the links between them, the parameter values they substitute, and the
costs that can be recomputed, none of which a schema can express.

This guide explains how to run both layers and why a run checks only what
changed, where files must be placed for the linter to find them, what the linter
checks, how to compare two straight-line programs exactly, and what the checks
leave to reviewers. It assumes familiarity with [Writing Open TANUKI
records](catalogue.md), which defines the records being checked.

## Running the checks

The tools need Python 3.11 or newer, and continuous integration runs them on
Python 3.12. From the repository root, these commands install the dependencies,
run the linter, and run the tests:

```sh
python -m pip install -r requirements.txt
python -m tools.lint --strict --status
python -m unittest discover -s tests -v
```

The linter prints one line for each error and warning, followed by a count, and
exits with a nonzero status when it finds an error. Its warnings report
questionable records rather than invalid ones: a term outside the suggested
vocabulary lists, a result with the scope of a problem that it does not link to,
two property assertions whose hypotheses might overlap, a circuit whose evidence
cites no formalization, or a kernel without a source revision. With `--strict`,
warnings fail as well. With `--status`, the linter also prints the overview
color of every object and map when there are no errors, and an optional
directory argument checks another checkout in place of the repository that
contains the tools.

A missing or invalid record causes further errors wherever it is referenced, so
the quickest way through a long report is to fix the first error in each record
and run the linter again.

## Rolling validation

The first run writes a private SQLite checkpoint of the checked records, and
every later run uses it to check only what changed since. The database and the
API can share one checkpoint for the same sources. It belongs outside the
checkout, in a directory writable only by the publisher, and a checkpoint
supplied by a contributor is never restored, because the checkpoint decides what
a run skips:

```sh
export TANUKI_VALIDATION_CACHE="$HOME/.cache/opentanuki/catalogue.sqlite3"
python -m tools.lint --strict --full
# after adding, editing, or removing files
python -m tools.lint --strict --append-only
```

The default location is under the user's cache directory, keyed by the path of
the checkout, and an explicit `--cache` overrides both the default and the
variable. With `--append-only` a run fails instead of falling back to a complete
audit, without either switch it audits everything automatically when the
checkpoint is absent or invalid, and `--full` checks everything on purpose.
Existing warnings stay visible and still fail strict mode, a failed run never
advances the checkpoint, and a file that changes while a run reads the records
is stored as unsettled, so the next run reloads it.

A run against the checkpoint reports the same errors and warnings, in the same
order, as a complete audit. It reloads every file added, edited, or removed
since the checkpoint was written, and the checkpoint also records what the check
of each record read: the identifiers it looked up, whether or not they existed,
the kinds of record it passed over, the open problems within its scope, and the
files it opened. Every unchanged record whose check read something that changed
is reloaded and checked again, and every other record is reused with its
warnings. A change to the schemas, the vocabulary, the scalar domains, or the
code that the linter imports makes the next run a complete audit.

A few checks need special handling. New evaluations of circuits are compared
with the cached values of the other circuits for the same map, and a
disagreement is reported on the later circuit of the pair. The graphs that must
stay acyclic are examined only when a checked record adds an edge, and a changed
record that takes the identifier or slug of an unchanged record later in path
order falls back to a complete audit, which reports the duplicate on the later
file. Taking the inventory of files and loading the index still grow with the
number of records. Verification evidence for new results comes from
`tools.verify_release` with one `--target` for each new identifier, whose Lean
replay cache is separate from this checkpoint.

Continuous integration restores the newest checkpoint and validates strictly.
When every changed file belongs to a record directory, the repository-wide tests
are skipped, and any other change runs the whole suite. The workflow runs once
for each push to the main branch and once for each pull request, and a passing
run that updates the checkpoint saves it to the Actions cache, where each pull
request keeps its own copies. A manual dispatch of the workflow audits the
checkout from scratch.

The kernel and implementation records can also be compared with the manifests of
the kernels repository. With a checkout of that repository beside this one, this
command reports every manifest without matching records and every record without
a matching manifest, as described in [Software, implementations, and
kernels](catalogue.md#software-implementations-and-kernels):

```sh
python -m tools.kernels
```

The expression evaluator can also run on its own, which is a quick way to check
a formula before writing it into a record. Given the formula and values for its
variables, it prints the exact result, which is `15/2` here:

```sh
python -m tools.expressions '3*n/2' n=5
```

## Where files go

The linter finds records by their location, so every YAML or JSON file in the
repository must be a record, a file that a record refers to, or one of the files
that define the records themselves:

- A record lives in its collection directory, such as `software/` or `kernels/`,
  either as a file named by its identifier or slug, such as
  `references/P000001.yml`, or as a file named after its kind inside a directory
  named by its identifier or slug, such as `maps/quaternion-squaring/map.yml`. A
  file named by an identifier must contain the record with that identifier.
- A model or measure has one directory per identifier and one file per version,
  such as `models/MOD000001/v1.yml`, as described in [Identifiers, versions, and
  history](catalogue.md#identifiers-versions-and-history).
- A file that a record refers to, such as a straight-line program, a circuit
  file, or a census table, lies inside the record's directory under its own
  name, and the linter validates every straight-line program that a record
  refers to.
- The schemas, `vocabulary/terms.yml`, and the GitHub workflow files define the
  records rather than belonging to them, and the linter skips Git metadata,
  Python caches, `.venv`, and `node_modules`.

Any other data file, including a record in a misspelled directory, is reported
as an error, so a misplaced record cannot pass unchecked.

## What the linter checks

Beyond the schemas, the linter checks that the records agree with one another
and with the files they refer to:

- **Files and identities.** Duplicate keys, identifiers, and slugs, the location
  of each file, unquoted dates, references to missing records or to records of
  the wrong kind, exact versions of models and measures, and cycles among
  dependencies, replacements, and the components of measures.
- **Parameters.** Parameter declarations and the values substituted for them,
  including bindings, concrete dimensions and bases, and conflicts between
  assumptions and fixed scalar domains.
- **Rules and claims.** Whether a model or measure admits the kind and arity of
  a map, cost keys against the operations of the model, Pareto components,
  constraint measures, the links between results and problems, and verification
  targets.
- **Circuit files.** The format, the constants and fields, the shape against the
  map's spaces, the divisions, the recomputed costs, and the correctness of
  every evaluable circuit, as described in [Circuit
  files](catalogue.md#circuit-files).
- **Families and groups.** The digest, columns, row count, and unique keys of
  every census table, and for every group with recorded characters that the
  multiplicities add up to the class number and the squared degrees to the
  order.
- **Software and kernels.** The subjects and parameter choices of support
  entries, featured links, matching algorithms and circuits, and processor and
  coefficient requirements. Native source paths and commit identifiers are
  checked for form only, and reviewers check the actual code at that revision.
- **Questions and theorems.** The coordinates of a question about a property are
  among its variables, a theorem answers it with a verdict, and a theorem on a
  question about a value states a bound. Each formula in a region uses the
  coordinates alone and is nondecreasing in them, the region is closed upward,
  closed downward, or a box, and beside an upward closure the region of a
  theorem with a witness starts at the witness's upper bounds. No lower bound of
  a constant exceeds an upper bound of it when both theorems hold over every
  domain or name a common one, a theorem's domains match the scalars of its
  question, and a formalization cites a declaration and a revision together, or
  neither and notes on what remains.
- **Equivalent maps.** An `isomorphic-to` relationship between two maps is
  declared on one of them only, and an identification keeps the number of
  inputs, identifies spaces of the same dimension, and gives a signed
  permutation of the basis or a square integer matrix with a nonzero determinant
  for each space.
- **External Lean proofs.** A citation marked `external` names a declaration of
  a formalization other than lean-proofs, and no passed run by Open TANUKI of a
  verification from that formalization covers the citing record.
- **Benchmarks.** Participants compute the benchmark's map, and a named kernel
  belongs to its implementation, accepts the input and output types, and agrees
  with any stated architecture, extensions, and source revision, while
  participant names, accuracy metrics, ratios, and interval endpoints are
  checked as well.
- **Assessments.** Every core problem and every cited result concerns the
  subject or an object that carries its questions, every cited result is active,
  established, accepted, and linked to a core problem, and explicit conflicts of
  scope are reported.

The linter also compares assertions of the same property with opposite values,
which contradict each other when some case satisfies both sets of hypotheses. It
recognizes identical conditions, integer intervals, fixed domains with known
characteristics, and a limited set of ring conditions, so it accepts assertions
about disjoint cases, such as the quaternions being commutative in
characteristic 2 and noncommutative over every other nonzero ring, while
rejecting assertions that overlap. When a custom predicate or another condition
that it cannot evaluate leaves the overlap uncertain, it reports a warning and
leaves the decision to a reviewer.

A reviewer who confirms that two sets of conditions exclude each other records
both under the object's slug in `disjoint_conditions` in
[vocabulary/terms.yml](../vocabulary/terms.yml), copying the property name and
the complete assumptions of the true assertion into `holds` and those of the
false assertion into `fails`. For example, a group cannot both be abelian and
have two elements that fail to commute. The review applies only to that pair and
becomes void when either list changes, other uncertain pairs still raise
warnings, and a review never overrides a contradiction that the linter detects.

## Comparing straight-line programs exactly

Two straight-line programs can compute the same polynomials with different
sequences of gates, and the helper `equivalent` in
[tools/programs.py](../tools/programs.py) decides whether they do by expanding
both into polynomials and comparing their outputs in order. It accepts two
division-free programs whose inputs have the same numbers of coordinates, and
the test suite uses it to check the [quaternion squaring
program](../maps/quaternion-squaring/square.yml) against the multiplication
table. This example, run from the repository root, compares squaring with the
identity over the field with two elements:

```python
from tools.programs import equivalent

x = {"inputs": [["x"]], "gates": [], "outputs": ["x"]}
square = {
    "inputs": [["x"]],
    "gates": [{"id": "s", "op": "multiply", "args": ["x", "x"]}],
    "outputs": ["s"],
}
assert equivalent(x, square, equality="pointwise", prime=2)
assert not equivalent(x, square, equality="formal", prime=2)
```

Formal comparison works over the rational numbers when `prime` is omitted and
over the field with `prime` elements otherwise, for any prime up to 2^31 - 1,
while pointwise comparison always needs a prime. Pointwise comparison is exact
because, over a field of order p, reducing every positive exponent e to 1 + ((e
- 1) mod (p - 1)) changes no value of a polynomial, including at zero, and two
reduced polynomials, whose degree in every variable is below p, agree everywhere
exactly when their coefficients agree.

The helper raises `UnsupportedProgram` for a program with symbolic constants or
for an expansion beyond its limits on inputs, gates, terms, degrees, or
coefficient sizes, and such an answer is inconclusive rather than negative.
Comparison over a general coefficient ring or over an extension field lies
outside its range.

## What remains for review

The checks establish that the records are well formed and consistent with one
another, not that their claims are true. The linter evaluates circuit files and
formulas within the limits stated above, but it does not run the replay commands
of verifications or benchmarks or check proofs. Reviewers therefore decide
whether a claim is correct, whether two different symbolic formulas are equal,
whether one domain is contained in another without a recorded relationship,
whether a constant is admissible, and whether a condition stated in words holds.
