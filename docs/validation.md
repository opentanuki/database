# Checking the catalogue

Two layers of checks keep the catalogue consistent. The JSON schemas in
`schemas/` check each record on its own, rejecting a misspelled field, a
missing value, or a value of the wrong form. The Python tools apply these
schemas offline, registering every schema under its `$id`, and they also check
the syntax of formulas through the custom `tanuki-expression` format, which
generic schema validators ignore. The linter in `tools/` then checks the
catalogue as a whole, including the links between records, the parameter
values they substitute, and the costs that can be recomputed, none of which a
schema can express.

This guide explains how to run both layers, where files must be placed for the
linter to find them, what the linter checks, how to compare two straight-line
programs exactly, and what the checks leave to reviewers. It assumes
familiarity with [Writing catalogue records](catalogue.md), which defines the
records being checked.

## Running the checks

The tools need Python 3.11 or newer, and the continuous integration runs on
Python 3.12. To install the dependencies and run the linter and the tests,
run the following commands from the repository root:

```sh
python -m pip install -r requirements.txt
python -m tools.lint --strict --status
python -m unittest discover -s tests -v
```

The linter prints one line for each error and warning, followed by a count, and
exits with a nonzero status when it finds an error. Its warnings report a term
outside the suggested vocabulary lists, a result that has the same scope as a
problem without linking to it, two property assertions whose hypotheses might
overlap, a circuit whose evidence cites no formalization, and a kernel without
a source revision, and `--strict` makes warnings fail as well. With `--status`, the
linter also prints the overview color of every object and map when there are no
errors, and an optional directory argument checks another checkout in place of
the repository that contains the tools.

A missing or invalid record causes further errors wherever it is referenced, so
the quickest way through a long report is to fix the first error in each record
and rerun the linter.

## Rolling validation

The first run creates a private SQLite checkpoint of checked records. The usual
command uses it automatically. Both the database and the API can share the same
checkpoint for the same sources. Keep it outside the checkout, in a directory
writable only by the publisher. Never restore a checkpoint supplied by a contributor.

```sh
export TANUKI_VALIDATION_CACHE="$HOME/.cache/opentanuki/catalogue.sqlite3"
python -m tools.lint --strict --full
# After adding a batch of files
python -m tools.lint --strict --append-only
```

The default location is under the user cache directory, keyed by checkout path.
An explicit `--cache` overrides the environment. `--append-only` fails if a compatible
checkpoint is unavailable. Omitting both switches allows an automatic full audit
when the baseline is absent or invalidated. `--full` deliberately checks everything.
Existing warnings remain visible and fail strict mode. Failed batches never
advance the checkpoint.

Add new records in new files, including fresh verification IDs for new proof
batches. Finish authoring and pinning a batch before validating it. Run
`tools.verify_release` with a repeated `--target` for the new IDs when creating
verification evidence. Its Lean replay cache is separate from catalogue validation.
Editing an earlier claim, extending an old verification in place, removing a
file, changing rules or adding scalar domains requires a fresh audit.

The checker looks up prior IDs, slugs, problem scopes and cached circuit values.
It applies schemas and record checks only to the added rows. Earlier references
cannot point into an unseen batch, so cycles through new IDs must be inside the
batch. Versioned replacement links are grouped by ID across versions. New
verifications must also respect existing external citations. New circuit
evaluations are compared with cached peers for the same map. File inventory,
loading the index, and optional overview generation still depend on catalogue size.

CI restores a checkpoint and runs strict validation. A data-only append with
a compatible checkpoint skips the repository-wide tests. Other changes run
the suite. A manual workflow dispatch audits the checkout from scratch.
Only successful runs on the main branch save checkpoints.

The kernel and implementation records can also be compared with the manifests
of the kernels repository. With a checkout of that repository beside this one,
the following command reports every manifest without matching records and every
record without a matching manifest, as described in [Software, implementations
and kernels](catalogue.md#software-implementations-and-kernels):

```sh
python -m tools.kernels
```

The expression evaluator can also be run on its own, which is a quick way to
check a formula before writing it into a record. Given the formula and values
for its variables, it prints the exact result, which is `15/2` for this
example:

```sh
python -m tools.expressions '3*n/2' n=5
```

## Where files go

The linter finds records by their location, so every YAML or JSON file in the
repository must be a record, a file that a record refers to, or one of the
files that define the catalogue itself:

- A record lives in its collection directory, such as `software/` or `kernels/`, either as a
  file named by its identifier or slug, such as `references/P000001.yml`, or as
  a file named after its type inside a directory named by its identifier or
  slug, such as `maps/quaternion-squaring/map.yml`. A file named by an
  identifier must contain the record with that identifier.
- A model or measure has one directory per identifier and one file per version,
  such as `models/MOD000001/v1.yml`, as described in [Identifiers and
  revisions](catalogue.md#identifiers-and-revisions).
- A file that a record refers to, such as a straight-line program or an
  article, lies inside the record's directory under its own name, such as
  `square.yml`, and the linter validates every straight-line program that a
  record refers to.
- The schemas, `vocabulary/terms.yml`, and the GitHub workflow files define
  the catalogue rather than belonging to it, and the linter skips Git metadata,
  Python caches, `.venv`, and `node_modules`.

Any other data file, including a record in a misspelled directory, is reported
as an error, so that a misplaced record cannot pass unchecked.

## What the linter checks

Beyond the schemas, the linter checks that the records agree with each other
and with the files they refer to:

- **Files and identities.** Duplicate keys, identifiers, and slugs, the
  location of each file, unquoted dates, references to missing records or to
  records of the wrong type, exact model and measure versions, and cycles among
  dependencies, replacements, and measure components.
- **Parameters.** Parameter declarations and the values substituted for them,
  including bindings, concrete dimensions and bases, and conflicts between
  assumptions and fixed scalar domains.
- **Rules and claims.** Whether a model or measure admits the kind and arity of
  a map, cost keys against the operations of the model, Pareto components,
  constraint measures, links between results and problems, verification
  targets, and the evidence cited by assessments.
- **Straight-line programs.** Inputs, constants, gate order, outputs, and
  permitted operations, both in records and in separate files, and the costs
  stated for circuits under a weighted-sum measure.
- **Software and kernels.** The subjects and parameter choices in support
  entries, featured links, matching algorithms and circuits, and processor
  and coefficient requirements. Native source paths and commit IDs are
  checked for form only. Reviewers check the actual code at that revision.
- **Questions and theorems.** The coordinates of a question about a property
  are among its variables, and a theorem answers it with a verdict, while a
  theorem on a question about a value states a bound. Each formula in a
  theorem's region uses the coordinates alone and is nondecreasing in them,
  and the region is closed upward, closed downward, or a box. A witness bounds
  every coordinate within the least values of the variables, and beside an
  upward closure its region starts at the upper bounds of the coordinates. The
  value of a bound is a formula without variables, and no lower bound of a
  constant exceeds an upper bound of it when both theorems hold over every
  domain or name a common one. A theorem's domains match the scalars of its
  question, and a formalization cites a declaration and a revision together,
  or neither and notes on what remains.
- **Equivalent maps.** An `isomorphic-to` relationship between two maps is
  declared on one of them only. An identification keeps the number of inputs,
  identifies spaces of the same dimension, and gives a signed permutation of
  the basis or a square integer matrix with a nonzero determinant for each
  space.
- **External Lean proofs.** A citation marked `external` names a declaration
  of a formalization other than lean-proofs, and no passed run by the
  catalogue of a verification from that formalization covers the citing
  record.
- **Benchmarks.** Participants must compute the benchmark's map. A named
  kernel must belong to the implementation, accept the input and output types,
  and agree with any specified architecture, extensions and source revision.
  The linter also checks participant names, accuracy metrics, ratios, and
  interval endpoints.

The linter also compares assertions of the same property with opposite values,
which contradict each other when some case satisfies both sets of hypotheses.
It recognizes identical conditions, integer intervals, fixed domains with known
characteristics, and a limited set of ring conditions, so it accepts assertions
about disjoint cases, such as the quaternions being commutative in
characteristic 2 and noncommutative over every other nonzero ring, while
rejecting assertions that overlap. When a custom predicate or another condition
that it cannot evaluate leaves the overlap uncertain, it reports a warning and
leaves the decision to a reviewer.

After confirming that two sets of conditions are mutually exclusive, record
both under the object's slug in `disjoint_conditions` in
[vocabulary/terms.yml](../vocabulary/terms.yml). Copy the property name and
the complete assumptions of the true assertion into `holds` and those of the
false assertion into `fails`. For example, a group cannot both be abelian and
have two elements that fail to commute. This review applies only to that pair.
Changing either list invalidates the review. Other uncertain pairs still raise
warnings, and a review cannot override a contradiction detected by the linter.

## Comparing straight-line programs exactly

Two straight-line programs can compute the same polynomials by different
sequences of gates, and the helper `equivalent` in
[tools/programs.py](../tools/programs.py) decides whether they do by expanding
both into polynomials and comparing their outputs in order. It accepts two
division-free programs whose inputs have the same numbers of coordinates, and
the test suite uses it to check the [quaternion squaring
program](../maps/quaternion-squaring/square.yml) against the multiplication
table. The following example, run from the repository root, compares squaring
with the identity:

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
because, over a field of order p, reducing every positive exponent e to
1 + ((e - 1) mod (p - 1)) changes no value of a polynomial, including at zero,
and two reduced polynomials, whose degree in every variable is below p, agree
everywhere exactly when their coefficients agree.

The helper raises `UnsupportedProgram` for a program with symbolic constants or
for an expansion beyond its limits on inputs, gates, terms, degrees, or
coefficient sizes, and such an answer is inconclusive rather than negative.
Comparison over a general coefficient ring or over an extension field is outside
its range.

## What remains for review

The checks establish that the records are well formed and consistent with each
other, not that their claims are true. The linter does not expand arbitrary
circuits, run the replay commands of verifications or benchmarks, or check
proofs, so reviewers decide whether a claim is correct, whether two different
symbolic formulas are equal, whether one domain is contained in another without
a recorded relationship, whether a constant is admissible, and whether a
condition stated in words is satisfied.
