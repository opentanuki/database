# Polynomial maps, progress indicators and validation

## Classifying a map

Every map now requires `kind`. Mark existing linear and multilinear entries `multilinear`. The number of entries in `inputs` counts independent arguments. A single input can occur many times in the formula.

| Map | Independent inputs | Kind |
|---|---:|---|
| Quaternion conjugation | 1 | `multilinear` |
| [Quaternion multiplication](../maps/quaternion-multiplication/map.yml) | 2 | `multilinear` |
| [Quaternion squaring](../maps/quaternion-squaring/map.yml) | 1 | `polynomial` |

A polynomial map gives each output coordinate by a polynomial in the input coordinates. Use the more specific `multilinear` classification when the map is linear in each argument separately. For a polynomial map, specify equality and include known degree information.

```yaml
kind: polynomial
polynomial:
  equality: formal
  degree: 2
  multidegree: [2]
  homogeneous: true
```

**Formal equality** requires identical coefficients after collecting monomials in the chosen scalar ring. **Pointwise equality** requires the same value at every input. Over the field with two elements, squaring and the identity agree pointwise. Their formal polynomials differ. State the comparison in the map definition so a result always has a specified meaning.

Total degree is the largest sum of exponents in a monomial. Multidegree gives the maximum for each input group separately. For example, `x^2 + y^2` has total degree 2 and multidegree `[2, 2]`. Homogeneous means that all nonzero monomials have the same total degree. Degree metadata describes the given polynomials before pointwise simplification. Omit unknown or variable degrees or supply a parameter expression when available.

A polynomial definition may use a formula, an object operation, a recurrence, a generator or a division-free straight-line program. The [squaring program](../maps/quaternion-squaring/square.yml) is one way to specify the map. Its gate count makes no claim about optimality. A circuit being evaluated for cost belongs to an algorithm and can have its own `model` reference.

## Specifying the computational rules

A model describes the computations allowed for the problem. A measure describes what to count. Both can restrict `map_kinds`, `arities` and `polynomial_equalities`. For ordinary tensor rank, use `map_kinds: [multilinear]`. A bilinear decomposition model can additionally require `arities: [2]`. An unrestricted division-free circuit model might include these fields.

```yaml
map_kinds: [multilinear, polynomial]
polynomial_equalities: [formal, pointwise]
division_free: true
operations: [add, subtract, multiply, negate]
```

The same multiplication map can therefore be studied under several models. A lower bound tied to one model cannot automatically resolve a problem posed in another. The linter checks the model of the circuit and the models attached to each of its costs. The polynomial circuit format currently excludes `divide` and `inverse` gates. A constant fraction is admissible only when the model permits it and its denominator is a unit, meaning it has a multiplicative inverse in the scalar ring. General rational maps are outside this version.

### Counting scalar products in a circuit

Use the `multiply` gate for all products. A model listing only `multiply` counts every product together. Include `scalar-multiply` in the model's operations to distinguish multiplication with at least one input-independent operand. For example, if `c` and `d` are constants and `x` is an input, the gate for `(c+d)*x` counts as a scalar multiplication. When both operands depend on inputs the model must allow `multiply`.

The checker tracks dependencies through earlier gates. It treats an expression formed solely from constants as input-independent, including a product of two constants. It does not simplify input-dependent expressions such as `x-x`. A fused multiply-add remains a single `fma` gate.

For a scalar measure, the following example charges one unit for each product of two input-dependent quantities. The model must list each of these operations.

```yaml
costs: {multiply: 1, scalar-multiply: 0, add: 0, subtract: 0}
aggregation: Sum the weights of all gates in the program.
aggregation_rule: weighted-sum
```

Use `aggregation_rule: weighted-sum` for automatic checks of exact costs and finite bounds on an explicit straight-line program. Include a nonnegative weight for every operation used. The checker counts all gates, including unused gates, and requires exact numeric weights and a concrete claim after parameter substitution. Omit this optional rule for descriptive measures, asymptotic formulas or other aggregation procedures such as depth.

### Optional exact comparison

The comparison helper accepts two straight-line program documents with the same ordered input dimensions. It expands polynomials in independent coordinates and compares the ordered outputs. Run the following from the repository root.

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

For formal comparison, omit `prime` to use rational coefficients or give a prime up to 2^31 − 1 to compute over that prime field. For pointwise comparison, supply a prime. Over a field of order p, reducing every positive exponent e to 1 + ((e − 1) mod (p − 1)) preserves evaluations, including at zero. The resulting polynomials have degree below p in every variable, so they agree everywhere precisely when their coefficients agree.

The helper raises `UnsupportedProgram` for symbolic constants or expansions beyond its limits. A limit is inconclusive. This optional check covers neither general coefficient rings nor arbitrary field extensions. The catalogue linter checks structure and compatibility. It does not expand arbitrary circuits, execute contributor commands, or certify lower bounds.

## Assessing progress

Use `complexity_assessment` for the judgment displayed on the overview page. Use `specialized_assessments` for additional domains or parameter choices. Each specialization must fix at least one value. A scoped overview must display its scope beside the color. The same fields are available on objects and maps.

| Display | Status | Meaning |
|---|---|---|
| White | `nothing-known` | No applicable accepted, established result is recorded. |
| Red | `little-known` | Only preliminary results, elementary bounds or direct constructions are known. |
| Yellow | `significant-progress` | Substantial improvements are known, with important problems still open. |
| Green | `well-understood` | The principal questions are mostly or fully settled in the stated scope. |
| Unrated | `unassessed` | There is evidence to review and no applicable editorial judgment yet. |

Store only the three editorial judgments. White and unrated are derived. A green overview does not settle every individual problem. Choose the core questions for their mathematical significance and include important open problems. An assessment is a dated judgment, so adding a niche open problem never automatically lowers the rating.

The following fragment illustrates a possible record with synthetic question and result IDs.

```yaml
complexity_assessment:
  status: significant-progress
  domain: D000001
  date: '2026-12-21'
  core_problems: [Q000001, Q000002]
  based_on: [R000001]
  justification: >-
    The construction substantially improves the direct multiplication count.
    The minimum total number of gates remains open.
  remaining_questions: Determine whether the bound is optimal.
```

Each cited result must be active, established, accepted and explicitly linked to at least one listed core problem. A map assessment refers to that map. An object assessment may cover multiple maps using the object in their spaces, definition or associated objects. The linter checks these links and identifies explicit scope conflicts. Reviewers must still check applicability under custom assumptions, class membership and implications between different mathematical conditions.

Use `status_for(subject, records)` from `tools.assessments` for a validated overview, or pass `domain=` and `parameters=` to request a specific assessment. A specialization receives its own rating only on an exact scope match. `COLORS` translates status names for display. Public pages should also show the text label, evidence, assessment date and any remaining questions.

## Running the catalogue linter

Install the [validation dependencies](catalogue.md#offline-checks) and run from the root of a checkout.

```sh
python -m tools.lint --status
python -m tools.lint --strict
python -m unittest -v
```

An optional directory argument selects a data checkout. By default the linter uses the repository containing the tools. Errors give a nonzero exit status. Warnings identify new vocabulary, possible missing problem links with identical scope and unresolved overlaps between property assertions. Strict mode also fails on warnings. A suggested link never changes a record.

The linter inventories YAML and JSON files throughout the checkout. The following rules account for each data file.

- Use the plural directory for each record type. A flat record filename must match its ID or slug, as in `references/P000001.yml`. A nested record named after its type must have its ID or slug as the immediate parent directory, as in `maps/quaternion-squaring/map.yml`. A nested ID filename must match the ID in the file.
- Models and measures use the [versioned directory layout](catalogue.md#identifiers-attribution-and-revisions).
- Place local attachments inside the owning record's directory. Give them a distinct filename such as `square.yml` and reference it explicitly. The linter validates referenced straight-line programs and reports unclaimed data files, including files in misspelled directories.
- Known schemas, `vocabulary/terms.yml` and GitHub workflow configurations are separate from catalogue records. The inventory skips Git metadata, Python caches, `.venv` and `node_modules`.

Checks include the following.

- Duplicate keys, IDs and slugs, schema validity, typed record links, local files, exact definition versions and cycles in dependency, replacement and component graphs.
- Parameter declarations and substitutions, concrete dimensions and bases, known conflicts between assumptions and scalar domains, and consistency of repeated property assertions.
- Permitted map kinds, arities, model operations, cost keys, Pareto components, constraint measures, problem links, verification targets and assessment evidence.
- Straight-line program inputs, constants, gate order, outputs and allowed operations, including programs in separate files.
- Links among maps, algorithms, circuits and implementations, benchmark participant names, accuracy metrics, ratios and interval endpoints.

Opposite assertions for the same property conflict if their hypotheses apply in a common case. The checker recognizes identical conditions, elementary integer intervals, fixed domains with known characteristics and a limited set of ring conditions. Disjoint cases can coexist. If a custom predicate or another unsupported condition makes overlap uncertain, the linter asks for review. Keep the hypotheses explicit so that readers can distinguish the cases.

Fix the first reported issue in each record and rerun. A missing or invalid record can cause further errors wherever it is referenced. Some checks need mathematical review, especially equality of different symbolic formulas, implicit domain inclusions, admissibility of constants and proofs of optimality.
