# Preparing catalogue records

An object describes a construction. A map describes an operation with specified input and output spaces. A problem asks one question about that map under particular computational rules. A result states a claim, with evidence, that may contribute to several problems.

The [quaternions](../objects/quaternions/object.yml) and [quaternion multiplication](../maps/quaternion-multiplication/map.yml) are complete examples. The other identifiers in the examples below illustrate the format and need not refer to published records.

The [validation guide](validation.md) covers map kinds, polynomial equality, page assessments and cross-record checks.

## Identifiers, attribution and revisions

Give each record a permanent identifier. Write the number with exactly six digits up to 999999, then use its ordinary decimal spelling. For example, `O000004` and `O1000000` are valid. `O0000004` is an alias and is rejected. A slug is the human-readable part of a page URL and can change.

Record the people who prepared the entry in `contributors`. Use the authors and reference fields to credit the underlying research. A record without `lifecycle` is active. Preserve previous identifiers when merging a duplicate.

```yaml
contributors:
  - {given: Ada, family: Example, handle: ada}
lifecycle:
  status: merged
  date: '2026-12-21'
  reason: The two entries use the same defining multiplication table.
  replaced_by: O000004
```

For a discontinued record use `deprecated` and give a reason. A replacement, if present, must have the same record type. Retain the earlier record so old citations can still be interpreted.

A spelling correction or clearer explanation keeps the identifier. For a change in mathematical meaning, create a new object, map, domain or algorithm ID and keep the old definition. Apply the same rule to a new problem or a materially different claim. A later result can cite the earlier result in `supersedes`.

Models and measures have an explicit positive `version`. Store each definition separately, for example `models/MOD000001/v1.yml` and `measures/MEAS000001/v1.yml`. When the rules change, add `v2.yml` and retain `v1.yml`. Pin the exact version everywhere the rules are used, including a measure's list of compatible models and its component measures.

```yaml
model: {id: MOD000001, version: 1}
measure: {id: MEAS000001, version: 1}
```

The helper `read_definition("model", reference)` in [tools/catalogue.py](../tools/catalogue.py) resolves the requested file and checks its identity. A missing version is an error. The `v1` in a schema's `$id` identifies the file format independently of any model or measure version.

## Parameters and scalar domains

A parameter declaration specifies what kind of value is admissible. For example, `R: {type: commutative-unital-ring}` permits an arbitrary commutative ring with identity. A choice of scalars uses a domain ID. `D000001` denotes the real numbers and `D000002` the integers. The latter is the `coefficient_ring` for the integer structure constants in the quaternion table, even when working over the real numbers.

Set `base_ring` to the name of the distinguished scalar parameter. A featured specialization's `domain` selects its value. Use `parameters` for other choices. Give a text option as `{literal: normalized}`, a scalar domain as its ID, and a numerical formula as an expression object.

Supply `bindings` on every map space that refers to an object and on every `object-operation` definition. A binding tells how to fill one parameter of the referenced object at this occurrence. Even matching names need an explicit binding such as `{R: {parameter: R}}`. Use `{}` for a construction with no parameters.

For rectangular matrix multiplication, suppose `O000010` declares `R`, `rows` and `cols`. Each key on the left belongs to the matrix construction. On the right, `{parameter: K}` uses the field declared by the enclosing map.

```yaml
kind: multilinear
parameters:
  K: {type: field}
  n: {type: positive-integer}
  m: {type: positive-integer}
  p: {type: positive-integer}
base_ring: K
inputs:
  - {object: O000010, bindings: {R: {parameter: K}, rows: {parameter: n}, cols: {parameter: m}}}
  - {object: O000010, bindings: {R: {parameter: K}, rows: {parameter: m}, cols: {parameter: p}}}
output:
  object: O000010
  bindings: {R: {parameter: K}, rows: {parameter: n}, cols: {parameter: p}}
definition: {type: formula, expression: 'XY'}
```

Bindings and parameter assignments now share one value format.

| Meaning | YAML value |
|---|---|
| Existing parameter | `{parameter: R}` |
| Fixed scalar domain | `D000001` |
| Computed quantity | `{expression: "2*n"}` |
| Literal text | `{literal: normalized}` |
| Number or boolean | `4` or `true` |

When migrating older binding records, wrap a bare parameter name in `{parameter: …}` and remove the `domain` wrapper from fixed domain IDs. This change only affects values inside bindings and parameter assignments. A field such as `base_ring: R` still names a declaration directly.

The helper `bind_object(occurrence, construction, parameters)` checks that every object parameter is bound exactly once and computes the substitution for concrete map parameters.

Each assumption names its subject. All entries in a list must hold. Omission means the assertion covers every case allowed by the rest of the definition.

```yaml
assumptions:
  - {parameter: R, predicate: invertible, value: 2}
  - {parameter: S, predicate: equals-domain, domain: D000001}
```

The first condition says that 2 has a multiplicative inverse in `R`. Merely excluding characteristic two would allow the integers, where 2 has no inverse. Use `in-domain` for membership in a class or family. A `custom` predicate requires a written `condition` and human review before applying a result to another case.

The [vocabulary](../vocabulary/terms.yml) lists the accepted parameter types, scalar types and predicates. The other lists are suggested terms. Tests check the closed lists against the shared schema.

## Numerical formulas

Use a plain integer for a fixed count. For a formula in a dimension, finite cardinality, characteristic, cost, bound or auxiliary variable, supply `expression` and optionally `latex` for display.

```yaml
value:
  expression: '3*n/2'
  latex: '\frac{3}{2}n'
```

Write products explicitly. Variable names start with an ASCII letter and continue with letters, digits or underscores. The parser accepts spaces, integers, decimals such as `0.25`, parentheses, unary signs and the binary operators `+ - * / ^`. Powers associate to the right and bind more tightly than unary signs. Thus `-2^2` evaluates to −4. The supported functions are `min(x,y)`, `max(x,y)`, `floor(x)`, `ceil(x)`, `sqrt(x)`, `log2(x)` and `log(x,base)`.

Evaluation uses exact rational numbers. Integer and half-integer powers require a rational result. A logarithm requires an integer base greater than one and an integral result. Missing variables and undefined operations raise errors. Unsupported values such as `sqrt(2)` remain valid symbolic expressions and cannot be ranked by the exact evaluator. The parser limits input to 2048 characters, 512 tokens and nesting depth 64. Numerators and denominators have a limit of 8192 bits.

For an asymptotic result, put the comparison function in `value`, the kind of bound in `relation` and the limit in `asymptotic`. An evaluation at a particular value of `n` establishes no general ordering between two bounds. The mathematical formulas describing maps and algorithms remain display text.

## Problems, results and evidence

Give each problem a `name`, a `statement`, or both. For a feasibility problem, give explicit cost constraints or state the condition that an admissible computation must satisfy. A restriction such as requiring all gates to be additions can be meaningful without a numerical budget.

Store links from a result to the questions it addresses. The inverse list on a problem page can be built from these links. Explain any substitution or restriction that matters to the inference.

```yaml
problems:
  - {problem: Q000001, role: resolves}
  - problem: Q000002
    role: special-case
    justification: The proof covers real scalars only.
evidence:
  - {role: verification, verification: V000001}
```

Use `resolves` only for a complete answer, `lower-bound` or `upper-bound` for an applicable bound, and `partial-progress` for other contributions. A restricted result cannot by itself settle the general problem. Check the domain, parameter choices, assumptions, versions, constraints and limit before transferring a conclusion. An established, accepted result may settle a problem, either on its own or together with matching bounds. A link alone does not establish that implication.

For a feasibility question, an answer of `feasible` or `infeasible` concerns the existence of a computation satisfying all constraints. Omit `value` for both answers. Only the positive answer can cite a witnessing algorithm.

Use the optional result field `references` for background reading. The proof, derivation or verification supporting the claim belongs in the required `evidence` list. Results always specify `review`. The catalogue loader assigns `unreviewed` to algorithms and circuits when it is omitted.

Each evidence item contains one citation, derivation or verification ID. A verification specifies how to run a check. Only recorded runs describe its outcome. For one target retain `target`, `scope` and `runs[].outcome`. For several targets, share the source, checker and replay instructions. Give each target its own scope. A proof assistant also needs each declaration and formal statement. The following fragment illustrates two checks performed together.

```yaml
targets:
  - result: R000001
    scope:
      coverage: full
      statement: The decomposition reproduces every structure constant.
      correspondence: This establishes the claimed upper bound.
  - result: R000002
    scope:
      coverage: partial
      statement: The same decomposition uses eight terms.
      correspondence: Only the upper bound in the equality is checked.
runs:
  - date: '2026-12-21'
    origin: independent
    outcomes:
      R000001: {outcome: passed}
      R000002: {outcome: inconclusive, notes: The term count was not checked.}
```

For a SAT certificate, `sat.expected_result` defaults to `unsat`, meaning the Boolean formula has no satisfying assignment. This describes the goal of the check. A successful run still requires an explicit outcome.

Record an outcome for each target in every shared run. A successful run only supports the part of the target identified by its scope.

## Offline checks

GitHub Actions runs [catalogue validation](../.github/workflows/validate.yml) on every push and pull request. Both the strict linter and the test suite must pass for a successful run. The tests still run when linting fails.

To reproduce the checks locally, run these commands from the repository root. Use Python 3.12 to match the workflow. The tools support Python 3.11 or newer.

```sh
python -m pip install -r requirements.txt
python -m tools.lint --strict --status
python -m unittest discover -s tests -v
python -m tools.expressions '3*n/2' n=5
```

The last command prints `15/2`. The Python validator registers every schema locally under its canonical `$id`. It also checks the custom `tanuki-expression` format, which a generic editor may ignore. `validate(kind, record)` adds local checks such as basis length, contradictory properties under identical assumptions and coverage of run targets. These checks do not establish the truth of claims or resolve every cross-record dependency. No replay commands are executed by the validator.
