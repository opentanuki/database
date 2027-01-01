# Writing Open TANUKI records

Open TANUKI, an open database for algebraic complexity theory and arithmetic
algorithms, consists of records, each a YAML file that states one precise piece
of knowledge, such as the definition of a map, the rules under which the cost of
computing it is counted, or a bound on that cost. A record refers to the records
it depends on by their permanent identifiers, and a JSON schema for each kind of
record, in `schemas/`, fixes the fields that the record may contain. The
description of each field in its schema is the reference for that field's exact
meaning.

This guide explains how to write records that say exactly what is intended. It
is best read through once before writing a first record and consulted part by
part afterwards. The [quaternions](../objects/quaternions/object.yml) and
[quaternion multiplication](../maps/quaternion-multiplication/map.yml) are
complete records worth reading alongside it, while the identifiers in its other
examples illustrate the format and do not refer to published records. Once
records are written, [Checking Open TANUKI](validation.md) explains how they are
checked.

The guide has thirteen parts:

1. **How the records fit together.** Eighteen kinds of record separate
   mathematical things, the rules for computing them, and claims about those
   computations.
2. **Identifiers, versions, and history.** Identifiers are permanent, models and
   measures are versioned, and retired records stay in place.
3. **Parameters, values, and assumptions.** Most records describe families of
   cases through parameters, bindings, and hypotheses.
4. **Numerical formulas.** Dimensions, costs, and bounds are written in a small
   language that the tools evaluate exactly.
5. **Objects.** An object record defines a structure, its properties with their
   proofs, its relationships, and its Lean definition.
6. **Maps.** A map is multilinear, polynomial, or rational, and its operation
   and equivalences connect it to other maps.
7. **Models and measures.** A model says which computations count and a measure
   what they cost, and the linter counts costs on circuit files.
8. **Problems and results.** A problem asks one question about a cost, and
   results answer it with evidence.
9. **Questions and theorems.** Questions about a measure as a whole are answered
   by theorems on regions of cases.
10. **Algorithms and circuits.** A circuit fixes every operation of an algorithm
    in a text file that the linter and Lean check.
11. **Software, implementations, and kernels.** Code is recorded from the
    project that supports a map down to one native routine.
12. **Verifications.** A verification records a check that anyone can repeat and
    what each run established.
13. **Complexity assessments.** Editors judge how well the questions about a map
    or object are understood, on the evidence of recorded results.

## How the records fit together

Open TANUKI separates mathematical things from the rules for computing them and
from claims about those computations, so that each can be cited and revised on
its own. Every record has a permanent identifier whose prefix names its kind,
and it lives in the directory named after that kind:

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
| Benchmark | `B` | `benchmarks/` | Measurements of the speed or accuracy of implementations |
| Reference | `P` | `references/` | A cited source |

References between records point from the more specific record to the more
general one. A map names the objects that supply its spaces, an algorithm names
the map it computes, a circuit or an implementation names its algorithm, a
result names its map, model, measure, and the problems it addresses, and a
theorem names the question it answers. Lists in the other direction, such as
every algorithm for a map, are built by following these references backwards,
and the featured lists on overview pages only choose and order entries from
them.

## Identifiers, versions, and history

An identifier consists of the prefix and a number, written with exactly six
digits up to 999999, as in `O000004`, and in ordinary decimal notation beyond
that, as in `O1000000`, so that every number has a single spelling and
`O0000004` is rejected. Identifiers are permanent, unlike the `slug`, the
readable part of a page address such as `quaternion-multiplication`, which can
change.

A record keeps its identifier through editorial changes, such as a corrected
spelling or a clearer explanation, but a change in mathematical meaning needs a
new record. A new object, map, domain, algorithm, problem, or result therefore
receives a new identifier, while the earlier record stays so that citations of
it can still be interpreted, and a result that corrects an earlier one lists it
in `supersedes`.

Models and measures are revised differently, because every claim depends on the
exact rules under which it was proved. Each model and measure has a positive
`version` and keeps each version in its own file, such as
`models/MOD000001/v1.yml`, so that a change of rules adds `v2.yml` beside the
earlier file. Every use of a model or a measure pins the version it means,
including the compatible models that a measure lists and the components of a
measure with several costs:

```yaml
model: {id: MOD000001, version: 1}
measure: {id: MEAS000001, version: 1}
```

The helper `read_definition("model", reference)` in
[tools/catalogue.py](../tools/catalogue.py) loads exactly the requested version
and checks that the file carries the same identifier and version. The `v1` in
the `$id` of each schema versions the file format and is unrelated to these
versions.

Two fields describe the history of a record rather than its mathematics. The
people who prepared or maintain a record are credited in `contributors`,
separately from the authors of the underlying work, who are credited through its
references. A record that is no longer current stays in place with a `lifecycle`
entry, which gives the reason and marks the record `deprecated` when it is
retired or `merged` when it duplicates another record. A merge also names the
record of the same kind that replaces it, and a record without `lifecycle` is
active:

```yaml
contributors:
  - {given: Ada, family: Example, handle: ada}
lifecycle:
  status: merged
  date: '2026-12-21'
  reason: The two entries use the same defining multiplication table.
  replaced_by: O000004
```

Dates such as `'2026-12-21'` are quoted, since YAML would otherwise read them as
dates rather than as the text that the schemas expect.

## Parameters, values, and assumptions

Most records describe a family of cases rather than a single one, such as
quaternion multiplication over every commutative ring with identity, and they do
so through named parameters. A parameter declaration gives the kind of value
that the parameter accepts, chosen from the parameter types in the
[vocabulary](../vocabulary/terms.yml), such as `R: {type:
commutative-unital-ring}` for an arbitrary commutative ring with identity or `n:
{type: positive-integer}`. When the admissible scalars form a narrower class,
the declaration also names the domain record of that class, as in `F: {type:
field, domain: D000010}` for the fields of characteristic 2, and a result that
depends on the restriction still states it in its assumptions. An object or a
map whose parameters include a ring or field names the one over which it is
defined in `base_ring`.

Wherever a value is assigned to a parameter, whether to fix it in a result or a
featured specialization or to fill it in a binding, the value takes one of these
forms:

| Value | YAML |
|---|---|
| Another declared parameter | `{parameter: R}` |
| A fixed scalar domain, by its identifier | `D000001` |
| A computed number | `{expression: '2*n'}` |
| A text option | `{literal: normalized}` |
| A number or boolean | `4` or `true` |

A field that names a declaration rather than assigning a value, such as
`base_ring: K`, takes the bare name instead.

A choice of scalars always uses the identifier of a domain record. The real
numbers are `D000001` and the integers `D000002`, and these identifiers serve
both as values, such as the base ring of a specialization to the real numbers,
and as the `coefficient_ring` of a definition, the ring in which its
coefficients are written. The quaternion construction, for example, gives
`D000002` as its coefficient ring, because its multiplication table has integer
entries, even when the quaternions are taken over the real numbers. The record
of a finite field with p^n elements, for n at least 2, also states its
`modulus`, the irreducible polynomial over the integers modulo p that presents
it, such as `x^3 + x + 1` for the field with 8 elements (`D000008`), so that
circuits over the field can name its elements.

### Bindings

A map takes its input and output spaces from objects, and a binding says which
member of the object's family each occurrence uses. The `bindings` of a space,
or of a definition of type `object-operation`, give a value for every parameter
of the referenced object, keyed by the object's parameter names even when the
names match, as in `{R: {parameter: R}}`, and they are `{}` for an object
without parameters. Suppose that a matrix object `O000010` declares `R`, `rows`,
and `cols`. The two inputs and the output of rectangular matrix multiplication
then bind these to the parameters of the map, and the three bindings differ only
in their dimensions:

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

The helper `bind_object(occurrence, construction, parameters)` in
[tools/catalogue.py](../tools/catalogue.py) checks that a binding names exactly
the parameters of the object and computes their values from concrete values of
the parameters of the map.

### Assumptions

A claim often holds only under further hypotheses, such as the invertibility of
2 in the base ring, and each hypothesis is written as an assumption that names
the parameter it constrains, a predicate from the vocabulary, and the value or
domain that the predicate needs. All the assumptions in a list must hold
together, and a record without assumptions covers every case that its parameters
allow:

```yaml
assumptions:
  - {parameter: R, predicate: invertible, value: 2}
  - {parameter: S, predicate: equals-domain, domain: D000001}
```

The first assumption states that 2 has a multiplicative inverse in `R`, which is
stronger than excluding characteristic 2, since the integers have characteristic
0 and 2 has no inverse there. The predicate `in-domain` states membership in a
family or class of domains, and `congruent` fixes the remainder of an integer
parameter, as in `{parameter: q, predicate: congruent, value: 1, modulus: 4}`
for q = 1 (mod 4), so that the tools can decide it. The predicate `injective`
states that a tuple parameter has distinct entries, such as the positions of a
sparse support, and the Lean statement assumes it as `Function.Injective`. The
predicate `custom` covers any other condition, which is then stated in words in
`condition` and must be checked by a reviewer before a claim is applied to
another case.

## Numerical formulas

Dimensions, orders, characteristics, costs, bounds, and the auxiliary quantities
of asymptotic claims often depend on parameters, so they are written in a small
expression language that the tools evaluate exactly. A fixed count is a plain
integer, and any other value is an object with the formula in `expression` and,
optionally, LaTeX for display in `latex`:

```yaml
value:
  expression: '3*n/2'
  latex: '\frac{3}{2}n'
```

The formulas that define maps and algorithms, such as `z \coloneqq xy`, are of a
different kind: they are written in LaTeX for display and never evaluated.

**Syntax.** A formula consists of integers, decimals such as `0.25`, variable
names, parentheses, the unary signs `+` and `-`, the binary operators `+`, `-`,
`*`, `/`, and `^`, and the functions `min(x,y)`, `max(x,y)`, `floor(x)`,
`ceil(x)`, `sqrt(x)`, `log2(x)`, `log(x,base)`, `logstar(x)`, `factorial(n)`,
and `gcd(a,b)`, with spaces allowed anywhere between them. The iterated
logarithm `logstar(x)` is the least j with x at most a tower of j twos, so
that `logstar(16)` is 3 and `logstar(17)` is 4. The forms `prod(i,a,b,f)` and
`sum(i,a,b,f)` are the product and the sum of `f` over the integers `i` from `a`
to `b`, so that the order of PSL(n+1, q) is
`q^(n*(n+1)/2)*prod(i,1,n,q^(i+1)-1)/gcd(n+1,q-1)`, where the index `i` is bound
inside the form and needs no declaration. A variable name starts with an ASCII
letter and continues with letters, digits, or underscores, and every product is
written with `*`, so that `2*n` is valid while `2n` is not. Powers associate to
the right and bind more tightly than unary signs, so `2^3^2` is 512 and `-2^2`
is -4.

**Evaluation.** Formulas are evaluated in exact rational arithmetic, so
`0.1+0.2` is exactly 3/10. A power needs an integer or half-integer exponent and
a rational result, and a logarithm needs an integer base greater than 1 and an
integral result, while a variable without a value, a division by zero, or
another undefined operation is an error. A formula outside the range of the
evaluator, such as `sqrt(2)`, remains valid and can be displayed, but it cannot
be evaluated and so cannot be compared with other values. A factorial accepts
arguments up to 2000 and a product or sum at most 10,000 terms, the parser
accepts at most 2048 characters, 512 tokens, and a nesting depth of 64, and
evaluation fails when a numerator or denominator would exceed 8192 bits.

**Asymptotic bounds.** An asymptotic claim gives its comparison function in
`value`, the kind of bound in `relation`, and the limit in `asymptotic`.
Comparing two such bounds is a mathematical question that evaluating them at a
particular size cannot settle, so the tools never order asymptotic bounds by
evaluation.

## Objects

An object record defines a structure, and its field `structure` names the kind
of structure, which fixes the vocabulary of its properties and the way its maps
are formed. Most objects are algebras over a base ring, the default, while the
other kinds are the sets with one operation (`magma`, `semigroup`, `monoid`,
`group`, `quasigroup`, `loop`, `quandle`, and `rack`), rings and fields, field
extensions, algebraic groups, and representations.

The `construction` says how to build the object for each admissible choice of
parameters, in the record, in a separate file, or both. Its `type` comes from
the construction types of the vocabulary, such as `generators-and-relations`,
`multiplication-table`, or `quotient`, and like every definition it names its
`coefficient_ring`. The quaternions, for example, are the quotient of the free
associative unital algebra on i and j by the relations that their squares are -1
and that they anticommute, written with integer coefficients. The fields `basis`
and `dimension` describe a free module of finite rank, and `order` gives the
number of elements of a finite structure, each as a number or as a formula in
the parameters.

The page of an object presents its definition in a fixed order, and each text
field owns one part of it, so that no fact trails the definition as an
afterthought. The `definition` of the construction says what the object is and
displays its defining formula. Its `elements` say how elements are written and
computed with: the basis or generators, the general element, and the products
or relations between them. The list `invariants` gives numerical and
descriptive data, such as a discriminant or a class number, each with its value
and a short reason. Properties, related structures, and history have their own
fields, the property assertions below, `relationships`, and the introduction on
the site. Every definition by a formula is displayed on its own line with
`\coloneqq`, and so are the main formulas, such as the general element and the
products of basis elements.

A property assertion states that an object has or lacks a property under stated
assumptions, and it carries the proof of that statement. Each entry of
`properties` names a property from the vocabulary, such as `associative` or
`moufang`, its `value`, any `assumptions` on the parameters, a short
`justification`, and a `proof`, which is either a node of a proof graph whose
Lean theorem proves the assertion or a theorem of an external formalization:

```yaml
properties:
  - property: unital
    value: true
    justification: The image of 1 is the multiplicative identity.
    proof: {graph: cayley-dickson-properties, node: quat-unital}
```

A property therefore has three answers rather than two, since the absence of an
assertion is not a denial: the quaternions are commutative in characteristic two
and noncommutative over the real numbers, and each case is a separate assertion
with its own assumptions.

The `relationships` of an object state how it is related to other objects. Each
entry gives a type from the vocabulary, the target object, `bindings` that
express the target's parameters in terms of this object's, any `assumptions`, a
one-sentence `description`, and optionally the `proof` of the relationship. A
relationship is stated by the more specific object and points to the more
general or more basic one. The quaternions are a `specialization-of` the
Cayley-Dickson algebras at n = 2, and the group algebra of a group states that
it is the `algebra-of` that group, which is how a group finds the algebra that
carries its complexity questions.

Every object and every map carries the Lean definition of what it describes in
`formalization`. The entry names the reference of the formalization, normally
lean-proofs (P000500), the commit that contains the definition, its module and
path, and the declarations with their line ranges and source text, which the
overview page shows beside the record. A new object or map is therefore written
together with its Lean definition, so that every claim about it can be stated
and proved against the same definition.

Featured lists choose among links that already exist rather than adding new
ones. `featured_maps` and `featured_software` order the maps and the projects
that an object's page shows first, and `featured_specializations` highlights
special cases, such as fixing n = 3 in R[x]/(x^n) to select R[x]/(x^3) over
every admissible base ring.

### Families and censuses

A family groups objects on one page. An object names the most specific families
it belongs to in `families`, and a family names the family that contains it in
`parent`, so the Cayley-Dickson algebras lie inside the hypercomplex algebras
and the quaternions need only name the first.

Some families have too many members for a record each, and such a family lists
its members in census tables instead, one table for each field of scalars and
one row for each isomorphism class. Two laws of dimension `d` over the field
with `q` elements are isomorphic when a simultaneous change of basis in both
inputs and the output carries one to the other, and each row holds the least
code in its class, as defined in [tools/census.py](../tools/census.py). A census
names its field, the matching domain, a gzip-compressed CSV table and its
SHA-256 digest, the number of rows, the key column, every column with its
meaning, and the program that produced the table:

```yaml
censuses:
  - field: 2
    domain: D000003
    table: census-2d-f2.csv.gz
    sha256: 24f3375d82d2985b5e856576aba32a49b5529de4240f36fab7dd2968501f0fe1
    members: 52
    key: code
    columns:
      code:
        description: Least code of the class.
      tr:
        quantity: tensor-rank
        description: Tensor rank of the product over the census field.
    generator: census-2d.c
```

A column with a `quantity` records a complexity value for the product of every
member, so the table is the evidence for each member's value. The linter checks
the digest, the columns, the row count, and that no code repeats, and the census
tool finds the class of any law and replays the whole table:

```sh
python -m tools.census lookup F000002 --field 7 1,0,0,0,0,0,0,0
python -m tools.census verify F000003
```

The first command accepts a census code or the coefficients in code order, and
the second needs NumPy. Censuses cover dimension two over the fields with at
most nine elements and dimension three over the field with two elements, and
larger cases are recorded only through bounds on whole families.

### Characters of finite groups

The complexity of the algebra of a finite group depends on its irreducible
complex characters, so the record of a finite group gives them in `characters`.
Each entry covers the parameters that satisfy its assumptions and states the
number of conjugacy classes, which is also the number of irreducible characters,
together with the character degrees and their multiplicities. The dihedral
groups need two entries, because their characters depend on the parity of n:

```yaml
characters:
  - assumptions:
      - {parameter: n, predicate: congruent, value: 0, modulus: 2}
    class_number: {expression: '(n+6)/2', latex: '(n+6)/2'}
    degrees:
      - {degree: 1, multiplicity: 4}
      - {degree: 2, multiplicity: {expression: '(n-2)/2', latex: '(n-2)/2'}}
    references: [P000871]
```

A family whose degrees have no closed form, such as the symmetric groups, whose
characters are indexed by the partitions of n, describes them in `description`
and lists exact data for some members in `values`. The linter checks that the
multiplicities add up to the class number and that the squared degrees, counted
with multiplicity, add up to the order of the group, both for every listed
member and for the formulas at small parameter values where the assumptions
hold.

## Maps

A map is an operation with specified input and output spaces over a common
scalar ring, and its `kind` places it in one of three classes, which decide the
computational rules that apply to it and how its definition is read. A
multilinear map is linear in each independent input while the others are fixed,
which includes linear maps with a single input, and a polynomial map gives each
output coordinate as an arbitrary polynomial in the input coordinates. A
rational map gives each output coordinate as a quotient of polynomials, defined
at the inputs where its denominators are invertible, such as the inverse of a
quaternion. The entries of `inputs` count independent arguments, so squaring has
one input even though that input occurs twice in its formula:

| Map | Independent inputs | Kind |
|---|---:|---|
| Quaternion conjugation | 1 | `multilinear` |
| [Quaternion multiplication](../maps/quaternion-multiplication/map.yml) | 2 | `multilinear` |
| [Quaternion squaring](../maps/quaternion-squaring/map.yml) | 1 | `polynomial` |

The more specific kind applies whenever it is true, so multiplication is
`multilinear` even though its output coordinates are also polynomials in its
inputs.

A polynomial map states under `polynomial` which equality defines it, since two
polynomials can agree as functions without being equal. Formal equality compares
coefficients after collecting monomials in the scalar ring, while pointwise
equality compares values at every input, and the two differ over finite fields:
over the field with two elements, `x^2` and `x` take the same value at every
input but are different polynomials.

The same section can give the degrees of the polynomials as written, before any
pointwise simplification. The total degree is the largest sum of exponents in
any monomial, and the multidegree gives this largest sum separately for each
input. The map is homogeneous when all its nonzero monomials have the same total
degree, so `x^2 + y^2`, with `x` and `y` from different inputs, has total degree
2 and multidegree `[2, 2]`. A degree that depends on the parameters is given as
a formula, and an unknown degree is omitted. The squaring map records all four
fields:

```yaml
kind: polynomial
polynomial:
  equality: formal
  degree: 2
  multidegree: [2]
  homogeneous: true
```

A polynomial map can be defined by a formula, an object operation, a recurrence,
a generator, or a division-free straight-line program in a separate file, such
as the [squaring program](../maps/quaternion-squaring/square.yml), which
specifies the map without claiming anything about the cost of computing it. A
multilinear map can also be defined by a matrix, a tensor, or a multiplication
table, but not by a straight-line program.

A rational map is defined like a polynomial map, except that a straight-line
program defining it may also divide. Its coordinates are compared as rational
functions, as elements of the field of fractions of the polynomial ring in the
input coordinates, so two rational maps are equal when their coordinates have
equal reduced fractions. A rational map is defined at every input where the
denominators of its coordinates are invertible, and its record has no
`polynomial` section.

### Standard operations

The operation of a map, given by `definition.operation` for an object operation
and by `operation` otherwise, classifies it across objects, so that the
commutators of all algebras form one class. The following names have fixed
meanings, and a map that fits one of them uses it:

| Operation | Map | Kind |
|---|---|---|
| `multiplication` | The product $(x, y) \mapsto xy$ of an algebra | multilinear |
| `bracket` | The bracket $(x, y) \mapsto [x, y]$ of a Lie algebra or Lie superalgebra | multilinear |
| `squaring` | $x \mapsto x^2 \coloneqq xx$ | polynomial |
| `commutator` | $(x, y) \mapsto xy - yx$ | multilinear |
| `associator` | $(x, y, z) \mapsto (xy)z - x(yz)$ | multilinear |
| `conjugation` | The standard involution $x \mapsto \bar{x}$ of an algebra with $x + \bar{x}$ and $x\bar{x}$ scalar | multilinear |
| `norm` | $x \mapsto x\bar{x}$ for such an algebra | polynomial |
| `inverse` | $x \mapsto x^{-1}$ where it exists | rational |
| `transpose`, `trace`, `determinant` | The transpose, trace, and determinant of a square matrix | multilinear, multilinear, polynomial |
| `frobenius`, `field-trace`, `field-norm` | The Frobenius map $x \mapsto x^q$, the trace, and the norm of a finite field extension of $\mathbb{F}_q$ | multilinear, multilinear, polynomial |
| `reversion`, `grade-involution`, `clifford-conjugation` | The three standard involutions of a Clifford algebra | multilinear |
| `group-involution` | The linear extension of $g \mapsto g^{-1}$ on a group algebra | multilinear |
| `fourier-transform` | An isomorphism of a split semisimple algebra onto a product of matrix algebras, such as the Fourier transform of a group algebra, the zeta transform of a semilattice algebra, or the diagonalization of a fusion algebra | multilinear |
| `anti-involution` | A standard anti-involution other than those above, such as the flip of a diagram algebra, $T_w \mapsto T_{w^{-1}}$ on a Hecke algebra, or $s \mapsto s^{-1}$ on the algebra of an inverse monoid | multilinear |
| `hadamard-product` | The entrywise product of an algebra of matrices closed under it, such as a Bose-Mesner algebra | multilinear |
| `p-map` | The map $x \mapsto x^{[p]}$ of a restricted Lie algebra | polynomial |
| `weight` | The weight homomorphism to the base ring of a baric algebra | multilinear |
| `evolution-operator` | The linear map $e_i \mapsto e_i^2$ of an evolution algebra in its natural basis | multilinear |
| `comultiplication`, `antipode` | The comultiplication $\Delta$ and the antipode $S$ of a Hopf algebra | multilinear |
| `killing-form` | $(x, y) \mapsto \operatorname{tr}(\operatorname{ad}_x \operatorname{ad}_y)$ on a Lie algebra | multilinear |
| `quadratic-representation`, `jordan-triple-product` | $(x, y) \mapsto 2x(xy) - x^2y$ and $(x, y, z) \mapsto (xy)z + x(yz) - (xz)y$ on a Jordan algebra | polynomial, multilinear |

### Equivalent maps

Two map records can describe the same map, as when the bracket of the Lie
algebra su(2) and the cross product of pure quaternions have the same
coordinates, or when two maps agree only over some base rings, such as split
octonion multiplication and octonion multiplication in characteristic 2. The
relationship `isomorphic-to` states that two maps agree after invertible linear
changes of the coordinates of their inputs and output. It is symmetric, so only
one of the two records declares it and the website shows it on both pages. Its
`bindings` give the target's parameters in terms of the declaring map, so that a
map can be equivalent to one member of a family, and its `assumptions` restrict
the base rings on which the two maps agree.

An `identification` makes the relationship exact. For this map f and the target
g with inputs x_1, ..., x_k, it names invertible linear maps P_1, ..., P_k of
the input spaces and P_0 of the output space with g(P_1 x_1, ..., P_k x_k) = P_0
f(x_1, ..., x_k). Its `type` is `identical` when every P_i is the identity, so
that the two maps agree coordinate by coordinate. It is `signed-permutation`
when each P_i sends every basis vector to a basis vector or its negative, and
the permutations are then listed under `inputs` and `output` as signed positions
counted from 1. Any other change is a `basis-change`, given by integer matrices
whose columns are the images of the basis vectors, or in words when it needs a
constant such as a square root of -1. Octonion multiplication in characteristic
2 declares its equivalence with split octonion multiplication, whose base ring
it binds to its own field:

```yaml
relationships:
  - type: isomorphic-to
    map: M001014
    bindings: {R: {parameter: F}}
    identification: {type: identical}
    description: >-
      Over a field of characteristic 2, where $-1 = 1$, the form of Zorn's
      product used here is the split octonion product, so octonion
      multiplication in characteristic 2 and split octonion multiplication
      have the same coordinates.
```

A result proved for one of two exactly equivalent maps is recorded for the other
map as a result of its own, so that every page and tool finds it without
following relationships. The copy states the claim for its own map over the base
rings where both the result and the equivalence hold, keeps the evidence of the
original, and lists the original in `dependencies`, and a derivation in its
evidence names the equivalence and the original result. The copy cites a
formalization only when Lean also proves that the two Lean definitions agree
under the identification, and a result is not copied when a result about the
other map already implies it.

Which results carry over depends on the identification. An identical
identification preserves every measure, since the two maps have the same
coordinates. A signed permutation preserves tensor rank, border rank, and the
costs under the bilinear, quadratic, and dyadic models and under straight-line
programs, which absorb sign changes in their coefficients, but not the costs
under straight-line programs with counted sign changes. A general change of
basis preserves tensor rank, border rank, and the number of products of a
quadratic algorithm.

## Models and measures

The cost of computing a map depends both on what counts as a computation and on
what is counted, so Open TANUKI records the two separately: a model states which
computations are allowed and when a computation is correct, and a measure states
how much a computation costs and how costs are compared. The same map can be
studied under several models, and a result that resolves or bounds a problem
names the same model and measure as the problem. The models and measures
themselves are records in `models/` and `measures/`, from bilinear algorithms
and tensor rank to straight-line programs, Waring decompositions, and their
counts.

A model or a measure can restrict the maps it applies to through `map_kinds`,
`arities`, and `polynomial_equalities`. Ordinary tensor rank applies only to
multilinear maps, for example, so a model or measure for it lists `map_kinds:
[multilinear]`, and a model of bilinear decompositions also requires `arities:
[2]`. A model of division-free circuits for both kinds of map might list these
fields:

```yaml
map_kinds: [multilinear, polynomial]
polynomial_equalities: [formal, pointwise]
division_free: true
operations: [add, subtract, multiply, negate]
```

A division-free model excludes the `divide` and `inverse` gates, and a constant
fraction such as one half is then admissible only when the constants of the
model allow it and its denominator is a unit, invertible in the scalar ring. A
map whose coordinates are rational functions, such as an inverse, needs a model
that allows division, and a circuit that divides states where its divisions are
defined, as [Circuit files](#circuit-files) describes.

### Counting operations on circuits

Many measures count multiplications, and some of them count a multiplication by
a constant, a scalar multiplication, separately from a product of two quantities
that both depend on the inputs. A circuit, whose file format [Circuit
files](#circuit-files) describes, is a list of lines, each of which multiplies
two earlier values, combines earlier values linearly with rational coefficients,
divides, or computes a fused multiply-add. The format gives no product,
quotient, or factor of a fused multiply-add a constant argument, so each of them
involves two input-dependent values. The one exception is a scaling `y = c * x`
by an algebraic constant or an element `c` of a finite field, which is a scalar
multiplication, and every other scalar multiplication occurs as a coefficient.
The linter reads these counts from a circuit file:

- **Products.** The number of product lines and fused multiply-add lines, other
  than scalings.
- **Additions and subtractions.** A combination of k terms, such as `y = a - 2*b
  + c` with k = 3, costs k - 1 of them, and a fused multiply-add costs one
  addition.
- **Scalar multiplications.** One for each coefficient other than 1 and -1, in
  combinations and in products alike, and one for each scaling, whose sign the
  scalar absorbs.
- **Negations.** A sign is free wherever a subtraction or a scalar
  multiplication absorbs it, since `-a + b` is the subtraction `b - a`, so a
  negation is counted only for a line whose coefficients all equal -1, such as
  `y = -a` or `y = -a - b`.
- **Divisions.** The number of quotient and reciprocal lines.
- **Depth.** The number of steps on the longest path from an input or a constant
  to an output. A product, a scaling, a quotient, a reciprocal, a fused
  multiply-add, and a line with a single scaled or negated term take one step
  each. A combination adds its terms from left to right, one step for each term
  after the first, with each weight and sign applied in the same step as its
  addition, and a copy `y = x` takes no step.

A model turns these counts into costs. The dyadic models allow gates `a u + b v`
whose weights are among 1, 2, and 1/2 up to sign, so a combination of k terms is
k - 1 such gates and every one of its weights must be dyadic. A single scaled
term `c*x` is the one gate `a x + b x` with `a + b = c`, a product with a
coefficient is a product followed by one gate, a fused multiply-add is a product
followed by the gate that adds its third argument, and changing the sign of an
output is free. A constant is a wire like any other, so `x - one/2` is one gate.
The linter evaluates circuit files under these models, with these requirements
and counts:

| Model | Form required of the circuit | Counts |
|---|---|---|
| Bilinear algorithms, `MOD000001` | Separated | Products |
| Separated dyadic circuits, `MOD000003` | Separated, dyadic weights | Products, gates, and their total |
| Dyadic straight-line programs, `MOD000004` | Dyadic weights | Products, gates, and their total |
| Affine-factor dyadic programs, `MOD000005` | Dyadic weights, affine factors | Products, gates, and their total |
| Unit-sphere affine-factor dyadic programs, `MOD000006` | Dyadic weights, affine factors | Products, gates, and their total |
| Unit-sphere quadratic dyadic programs, `MOD000007` | Dyadic weights, wires of degree at most two | Products, gates, and their total |
| Dyadic straight-line programs with divisions, `MOD000008` | Dyadic weights | Products, gates, and the total of products, gates, and divisions |
| Straight-line programs, `MOD000009` | Permitted operations | The total of products, additions and subtractions, and scalar multiplications |
| Straight-line programs with counted sign changes, `MOD000011` | Permitted operations | The same total together with negations |
| Quadratic algorithms, `MOD000012` | Linear factors | Products |
| Nonscalar programs with divisions, `MOD000013` | Permitted operations | Products, fused multiply-adds, quotients, and reciprocals |

A separated circuit has two inputs, multiplies a linear form in the first input
by a linear form in the second in every product, and after the products combines
only products, while affine and linear factors are those of degree one in the
inputs, read from the program as written. A wire of the unit-sphere quadratic
model has the degree of its polynomial after cancellation, and the product
inside a fused multiply-add counts as a wire.

Each measure takes some of these counts. Tensor rank (`MEAS000001`) and products
(`MEAS000003`) take the products, and additions (`MEAS000004`) takes the gates.
Total operations (`MEAS000006`) takes the total of products and gates under the
dyadic models without divisions and the total of the counted operations under
straight-line programs. Its version 2 differs from version 1 only in being
defined under the dyadic programs with divisions as well, where it takes the
same total as total operations with divisions (`MEAS000007`): products, gates,
and divisions, with each quotient and each reciprocal one division. Nonscalar
operations (`MEAS000008`) takes the multiplications and divisions of two
input-dependent values, which in a circuit are its products, fused
multiply-adds, and quotients. A reciprocal `1 / x` divides a constant by an
input-dependent value, so it is neither such a division nor a division by a
constant. Version 2 of the measure counts it as one division, while version 1
leaves it without a count, so a cost of a circuit with a reciprocal under
version 1 fails the check.

These models and measures state their rules in words, so the rules for each
pinned version are fixed in [tools/circuits.py](../tools/circuits.py). A circuit
cost under any other combination, such as the frontier measure of products and
additions (`MEAS000005`), fails the check until a rule is added for it.

A model also fixes what a circuit may use besides its steps. Only the dyadic
programs with divisions (`MOD000008`) and the nonscalar programs (`MOD000013`)
allow quotients and reciprocals. The unit-sphere models (`MOD000006` and
`MOD000007`) supply the constant 1 alone and require correctness only on the
inputs whose squared norm is 1, so a circuit under them may declare one constant
of value 1 and the unit sphere as its input domain. Straight-line programs
(`MOD000009`) and nonscalar programs allow any constants, rational, algebraic,
or elements of a finite field, each of which is a wire available from the start,
and every other model, including straight-line programs with counted sign
changes (`MOD000011`), supplies none and requires correctness on every input.

A measure can also state how its costs combine in a form that the linter
evaluates directly. With `aggregation_rule: weighted-sum`, the cost of a circuit
is the sum, over all its lines, including lines whose results are never used, of
the weights that `costs` assigns to their operations. Under a model that lists
its operations, a product line uses `multiply`, and a combination uses `add` and
`subtract` as counted above. A coefficient other than 1 and -1 uses
`scalar-multiply` when the model lists it and `multiply` otherwise, and a
negation uses `negate`. A quotient uses `divide`, a reciprocal uses `inverse`
when the model lists it and `divide` otherwise, and a fused multiply-add uses
`fma` when the model lists it and `multiply` and `add` otherwise. Each operation
that a circuit uses then needs an exact nonnegative weight, each claimed cost
must become a concrete number once the parameters are substituted, and the model
must permit every operation that `costs` names. This measure counts only
products of two input-dependent quantities:

```yaml
costs: {multiply: 1, scalar-multiply: 0, add: 0, subtract: 0}
aggregation: Sum the weights of all operations in the circuit.
aggregation_rule: weighted-sum
```

A measure with asymptotic formulas or with another rule, such as circuit depth,
omits `aggregation_rule` and states its rule in `aggregation` alone. The linter
recomputes every exact cost and finite bound that a circuit record states under
a measure it can evaluate: an exact cost must equal the count, a lower bound
must not exceed it, and an upper bound must not fall below it.

## Problems and results

A problem asks one question about the cost of computing a map under one model
and measure, and it can be recorded before anything is known about the answer.
Its `objective` says what kind of answer it asks for: an exact value, an
asymptotic order, an asymptotic equivalence, a complete frontier of attainable
costs, or the feasibility of meeting stated conditions. Each problem has a
`name`, a `statement`, or both, and a feasibility problem gives its conditions
either as explicit cost constraints or in words, such as requiring every gate to
be an addition, which is meaningful without a numerical budget.

A result states one claim, such as a lower bound or an exact value, and names
the problems that it contributes to. These names are the only link between
results and problems, so the list of results on the page of a problem is built
from them. Each link gives the result's role, with a justification that explains
any substitution or restriction behind it:

```yaml
problems:
  - {problem: Q000001, role: resolves}
  - problem: Q000002
    role: special-case
    justification: The proof covers real scalars only.
```

The role `resolves` is for a complete answer to the question as posed, the roles
`lower-bound` and `upper-bound` are for a bound on that answer, `special-case`
is for an answer under a restriction, such as a single scalar domain or a fixed
size, and `partial-progress` is for any other contribution. A link records an
editorial reading of the result, so before adding one the editor checks the
result's domain, parameters, assumptions, constraints, and limit against the
problem. The linter requires every link to concern the problem's map and every
role other than `partial-progress` to share its model and measure. A bound or a
resolution must also hold in the full generality of the problem, with no further
restriction of the domain, parameters, or assumptions and with the same
constraints and limit, and a result that resolves a problem must give the kind
of answer that its objective asks for. A problem counts as solved only through
accepted, established results, either one result that resolves it or matching
bounds.

A feasibility question is answered by a result with relation `feasible` or
`infeasible`, which states whether a computation satisfying all the constraints
exists and has no `value`, and only a feasible result can name a witnessing
algorithm in `algorithms`.

Every established result supports its claim in `evidence`, a list whose entries
each give a role and a single source of support: a located citation, a
derivation written in the record, or the identifier of a verification. Sources
consulted only for background go in `references` instead. A result also records
its `status`, which is `established` when a proof or derivation is supplied or
cited and `conjectured` otherwise, together with the `review` of the claim, and
only accepted, established results contribute to the best known bounds.
Algorithms and circuits carry a review status as well, which is `unreviewed`
when it is omitted.

## Questions and theorems

Some questions concern a measure as a whole rather than the cost of one map,
such as Strassen's question whether tensor rank is additive under direct sums,
or the value of the exponent of matrix multiplication. A question record states
such a question once, and theorem records answer it piece by piece. The question
names the measure, the kind of scalars over which it is posed, and a statement
that ends with the question itself. Its `kind` is `property` when it asks
whether every case has a property, which is the default, and `value` when it
asks for the value of a real constant. The maps and objects that it concerns may
be listed in `maps` and `objects` so that their pages link to its page.

A question about a property lists in `variables` the integer quantities attached
to each case, each with LaTeX notation and the least value it takes. Its
`coordinates` are the variables that index the cases, in the order of the axes
of a table, so the additivity question takes the ranks of the two summands as
coordinates and the rank of their direct sum as a further variable:

```yaml
id: QM000001
measure: {id: MEAS000001, version: 1}
scalars: field
variables:
  r: {symbol: '\operatorname{R}(T)', description: Rank of the first summand $T$., minimum: 1}
  s: {symbol: "\\operatorname{R}(T')", description: Rank of the second summand $T'$., minimum: 1}
  t: {symbol: "\\operatorname{R}(T \\oplus T')", description: Rank of the direct sum., minimum: 1}
coordinates: [r, s]
```

A theorem answers its question on a region of the coordinates, over every scalar
domain of the kind that the question names unless it lists its domains in
`domains`. With the verdict `holds`, every case whose coordinates lie in the
region has the property. With the verdict `fails`, every point of the region has
some case with those coordinates that fails it, while a theorem that fails
without a region states only that some case fails. A region is a list of
comparisons that hold together, each between a formula in the coordinates and an
integer, under the relation `at-most`, `at-least`, or `exactly`:

```yaml
id: T000009
question: QM000001
verdict: holds
region:
  - {expression: 'min(r, s)', relation: at-most, value: 8}
```

Each formula is built from coordinates and nonnegative numbers with `+`, `*`,
`min`, and `max` alone, so it is nondecreasing in every coordinate, and either
all comparisons of a region use `at-least`, or all use `at-most`, or each
compares a single coordinate. Over a range of points, such as the ranks from 9
to 99 in one coordinate and every rank from 100 in the other, each formula then
takes its least and greatest values at the two corners of the range. The corners
therefore decide whether the region contains the whole range or meets it, as the
functions `contains` and `meets` of [tools/regions.py](../tools/regions.py)
compute. The conditions `min(r, s) <= 8` and `r + s <= 17`, the single point
with `r = 7` and `s = 7`, and the quadrant `min(r, s) >= 2069` are all regions
of this form.

A question may record in `upward_closure`, with its evidence, the theorem that
failures are closed under increasing the coordinates. For tensor rank this is
padding: adding a unit tensor of size a to a summand raises its rank by exactly
a and keeps a failure of additivity, so a counterexample with ranks (r, s) gives
one at every pair of ranks (r', s') with r' >= r and s' >= s. A failing case
whose variables are known only within bounds is described in `witness`, whose
`bounds` give an inclusive range for every coordinate and any further variable.
When the question records an upward closure, the region of such a theorem starts
at the upper bounds of the coordinates, which the linter checks. A point that
reaches the lower bounds in every coordinate but lies outside the region may
then hold a padded copy of the witness without being decided.

A question about a value names its constant in `constant`, with LaTeX notation
and a short description, and its statement defines the constant before asking
for its value. The exponent of matrix multiplication, for example, is defined
from the tensor rank of square matrix multiplication over a field, and the
question concerns the map of matrix multiplication and the matrix algebras:

```yaml
id: QM000002
kind: value
measure: {id: MEAS000001, version: 1}
scalars: field
constant: {symbol: '\omega(K)', description: Exponent of matrix multiplication over $K$.}
maps: [M000100]
objects: [O000100]
```

A theorem on such a question states a `bound` in place of a verdict and a
region. Its relation is `at-most` for an upper bound, `at-least` for a lower
bound, and `exactly` for the value itself, and its value is an integer or a
formula without variables. A value such as `log2(7)` lies outside the range of
exact evaluation, so the tools compare bounds through a floating-point
approximation, and with it the linter rejects a lower bound that exceeds an
upper bound when both theorems hold over every domain or name a common one:

```yaml
question: QM000002
bound:
  relation: at-most
  value: {expression: 'log2(7)', latex: '\log_2 7'}
```

A theorem supports its claim in `evidence`, as a result does. It counts as
proved in Lean only when a formalization entry cites the declaration that proves
it together with the revision that contains the proof, whether the formalization
is lean-proofs or another project with a reference record of its own. A
formalization in progress is cited by its path alone, with notes saying what
remains to be proved, and the linter rejects a declaration without a revision or
a revision without a declaration. Remarks that other sources make about a
theorem without changing its claim, such as a paper that disputes a lemma
used in its proof, go in `annotations`, each a located citation with notes.

A Lean proof from another project counts as fully as one in lean-proofs, but its
provenance is marked. A citation of a declaration in a formalization other than
lean-proofs adds `external: true` when no verification run by Open TANUKI has
rebuilt that proof. The mark tells a reader that the proof rests on the checks
of the cited project, and it applies equally to the evidence of a result or a
circuit, to an annotation, and to the external proof of a property:

```yaml
evidence:
  - role: formalization
    citation:
      reference: P000123
      revision: 0123456789abcdef0123456789abcdef01234567
      path: src/Main.lean
      declaration: Example.exponent_lt
      external: true
```

The linter rejects the mark on a citation without a declaration, on a reference
that is not a formalization, and on lean-proofs itself. It also rejects the mark
on a record for which a run by Open TANUKI has passed a verification whose
source is the same formalization, since that run rebuilt the proof.

## Algorithms and circuits

An algorithm describes a procedure for computing one map, in words and formulas,
while a circuit fixes every arithmetic operation of one way to carry it out, so
that its costs can be counted and its correctness checked by machine. The
algorithm names the map and any coordinate conventions, and several circuits can
realize the same algorithm, differing for example in the order of their
additions and therefore in depth. A circuit record names its algorithm and holds
the metadata, such as the costs, the authors, and the evidence, while its
straight-line program is exactly one text file in the record's directory, named
in `file`:

```text
circuits/pentarnion-multiplication-44/circuit.yml
circuits/pentarnion-multiplication-44/pentarnion-multiplication-44.txt
```

### Circuit files

A circuit file, in the format `circuit-text`, is a straight-line program in
which header lines name the inputs, any constants, and the outputs, and every
other line assigns a new name. This file multiplies two complex numbers `a0 + a1
i` and `b0 + b1 i` with three products:

```text
# (a0 + a1 i)(b0 + b1 i) with three products
input a0 a1
input b0 b1
output c0 c1
p = a0 * b0
q = a1 * b1
sa = a0 + a1
sb = b0 + b1
r = sa * sb
c0 = p - q
c1 = r - p - q
```

There is one `input` line for each argument of the map, in the map's order of
arguments, and each lists the coordinates of its argument in basis order, so the
file above reads the first factor from `a0` and `a1`. The single `output` line
lists, in basis order, the names that hold the output coordinates, which may
repeat and may include inputs and constants. Every other line multiplies two
earlier names, combines earlier names linearly, divides, or computes a fused
multiply-add, and a combination is evaluated from left to right. In this
grammar, braces mean repetition, brackets an optional part, and quoted text is
literal:

```text
file        = input { input } [ field ] { constant } output { assignment }
field       = "field" ( "GF(" integer ")[x]/(" polynomial ")" | "Q(zeta_" integer ")" )
input       = "input" name { name }
constant    = "constant" name "=" ( integer | fraction | root | residue | element )
root        = "root" "(" polynomial "," decimal ")"
residue     = "gf" "(" polynomial ")"
element     = "element" "(" polynomial ")"
output      = "output" name { name }
assignment  = name "=" ( product | combination | quotient | reciprocal | fused )
product     = [ "-" ] [ ( integer | fraction ) "*" ] name "*" name
combination = [ "-" ] term { ( "+" | "-" ) term }
term        = name | integer "*" name | name "/" integer | fraction "*" name
quotient    = name "/" name
reciprocal  = "1" "/" name
fused       = "fma" "(" name "," name "," name ")"
fraction    = integer "/" integer
```

A polynomial is written as in the input domain of a circuit record, described
below, and a decimal is a positive number in decimal notation, such as `0.7071`.

Each header line and each assignment occupies one line of the file, and comment
lines and blank lines may appear anywhere between them. A name starts with an
ASCII letter and continues with letters, digits, and underscores, and the words
`input`, `output`, `constant`, and `fma` are reserved. A comment line starts
with `#`, every other line starts in the first column, spaces between symbols
are optional, and lines end with a newline alone.

Each coefficient has exactly one spelling, so the same program is always written
the same way. An integer is written in decimal without leading zeros, and a
coefficient is never 0 or written as 1. In a combination a coefficient n is
written `n*x`, 1/q is written `x/q`, and p/q with p greater than 1 is written
`p/q*x`, always in lowest terms, while a product writes its coefficient before
the factors, as in `3/2*x*y` or `1/2*x*y`. A name appears at most once in a
combination, so `x + x` is written `2*x`.

A constant line, such as `constant one = 1` or `constant half = 1/2`, names a
positive integer or a positive fraction in lowest terms. A constant is a wire
whose value does not depend on the inputs, distinct from every input, and no two
constants share a value. It may appear as a term of a combination, as the third
argument of a fused multiply-add, and on the output line, with its sign written
where it is used, as in `x - one/2`. Every other use of a constant has another
spelling, so the format rejects it. A product with a constant factor is a scaled
term such as `2*x`, a quotient by a constant is a term such as `x/2`, a constant
divided by a wire is the reciprocal `1 / x` followed by a scaling, and a line
whose arguments are all constants computes a value that a constant line
declares.

An algebraic constant is a real root of a polynomial with rational coefficients,
such as cos(pi/8) or sqrt(2)/2, which no fraction names. Its line gives the
polynomial and a decimal approximation, as in `constant r = root(2*r^2 - 1,
0.70710678118654752)`, and the constant is the real root within one unit of the
last digit of the approximation. The polynomial uses the constant's own name and
the names of algebraic constants declared above it. A polynomial in the constant
alone has degree at least 2, and the linter counts its roots in that interval
with a Sturm sequence, so the approximation must isolate exactly one root, which
must be irrational and positive. A polynomial that involves earlier constants
must be linear in the new one, as in `constant c3 = root(c3 - 4*c1^3 + 3*c1,
0.38268343236508977)`, so that it defines the new constant as a polynomial in
them, and that value must also lie within one unit of the last digit and must
not be rational. Two lines with the same polynomial and the same root, or with
the same defining polynomial, declare the same constant under any names.

An algebraic constant is used like a rational one, and it may also stand first
in a product with a sign alone, as in `y = r * x` or `y = -r * x`. Such a line
is a scaling, which multiplies a value by the constant, and a scaled constant
such as 2r is declared on a constant line of its own. An algebraic constant is
never a divisor, a dividend, or a factor of a fused multiply-add.

A circuit over a fixed finite field with p^n elements, for n at least 2,
declares the field on a field line after its input lines, as in `field
GF(2)[x]/(x^3 + x + 1)`. The line names a prime p and a monic polynomial g of
degree n in x, whose coefficients lie between 0 and p - 1, and g must be
irreducible modulo p, so the field is the polynomials over the integers modulo
p, taken modulo g. A constant line such as `constant a = gf(x^2 + 1)` names an
element of this field by a reduced polynomial in x, of degree below n and with
coefficients between 1 and p - 1. An element of the prime field is an integer
coefficient instead, so a field constant has degree at least 1. Such a constant
scales a value as an algebraic constant does, as in `y = a * u`, and a circuit
over a finite field has no divisions. The linter requires the field to be the
one that the circuit's instance fixes for the base ring: a domain record of a
finite field with the same characteristic and order whose `modulus` is g. The
circuit names that domain as the value of the base ring or in an `equals-domain`
assumption, by its identifier or as `GF8` for the field with 8 elements, and
likewise for other orders.

A circuit whose constants are complex numbers in a cyclotomic field, such as the
roots of unity of a discrete Fourier transform, declares the field on the line
`field Q(zeta_N)` for an order N from 3 to 1000. The field is generated by
zeta_N := exp(2 pi i/N), and its elements are the polynomials in z with rational
coefficients, taken modulo the cyclotomic polynomial Phi_N, with z standing for
zeta_N. A constant line such as `constant w = element(-1 - z)` names an element
by a reduced polynomial in z of degree below that of Phi_N that is not rational.
It scales a value as an element of a finite field does, and the circuit has no
divisions. The evaluation reduces powers of z modulo Phi_N, and circuits over
Q(zeta_M) and Q(zeta_N) are compared in Q(zeta_L) for the least common multiple
L, where zeta_M is zeta_L^(L/M). A base ring that the instance fixes must be the
complex numbers (`D000013`).

A quotient `z = x / y` divides one earlier name by another, and a reciprocal `z
= 1 / x` inverts one, where neither `x` nor `y` is a constant. A fused
multiply-add `z = fma(x, y, w)` computes x y + w as one operation with a single
rounding, where the factors `x` and `y` are not constants and the addend `w` may
be one. Each of these lines stands alone, without a coefficient or a sign, so
the negative of a quotient is a quotient followed by a negation.

A fused multiply-add differs from a dyadic weighted gate such as `z = w + 2*v`,
which is a combination. The dyadic models count such a gate as one gate, and
since a weight among 1, 2, and 1/2 up to sign scales a binary floating-point
number exactly, apart from overflow and underflow, the gate rounds once whether
an implementation evaluates it as a scaling followed by an addition or with a
fused instruction. A fused multiply-add instead adds w to the product x y before
rounding, which separate instructions cannot reproduce. A circuit record
therefore states in `fused_multiply_add` whether its program has an `fma` line,
and the linter requires the field to be true exactly when it does.

Two fields of the circuit record restrict where the circuit must be correct,
since they concern the inputs rather than the program. The field `input_domain`
lists polynomial equations in the input names of the file, and the circuit must
compute the map only at the inputs that satisfy all of them, such as the unit
quaternions. The field `nonvanishing` lists polynomials in the input names whose
values the circuit assumes invertible, and it is required exactly when the
program divides:

```yaml
input_domain:
  equations: ['a0^2 + a1^2 + a2^2 + a3^2 = 1']
  description: The unit quaternions.
nonvanishing:
  polynomials: ['a0^2 + a1^2 + a2^2 + a3^2']
  description: The squared norm is invertible.
```

An equation reads `p = q`, and each polynomial is written with integers, input
names, the operators `+`, `-`, and `*`, `^` with a nonnegative integer exponent
of at most 64, `/` by a positive integer, and parentheses. A record lists at
most 16 equations and 16 polynomials, and each of them must depend on the
inputs.

The linter rejects a file that breaks any of these rules, or whose names are
defined twice, used before their definition, or listed as outputs without a
definition, and it gives the line of each error. It also checks the file against
the records:

- **Shape.** The input lines and the output line have the numbers of coordinates
  that the map's spaces declare.
- **Coefficients.** Each prime that divides the denominator of a coefficient, a
  constant, or a number in the record's equations and polynomials must be
  invertible in the base ring, through an `invertible` assumption of the circuit
  or its algorithm, or through a field of another characteristic.
- **Fused multiply-adds.** The field `fused_multiply_add` is true exactly when
  the file has an `fma` line.
- **Models.** Every model that the record names allows the circuit's divisions,
  constants, and input domain, as [Counting operations on
  circuits](#counting-operations-on-circuits) describes.
- **Costs.** Each cost is recomputed from the file as that section describes.
- **Divisions.** Every divisor is a nonzero rational function whose numerator is
  a nonzero constant times a product of powers of the nonvanishing polynomials,
  each of which divides some divisor, and with an input domain no divisor
  vanishes on all of it. Each prime that divides the numerator of that constant
  must be invertible in the base ring, as for the coefficients, so a divisor
  such as 3(a0^2 + a1^2) needs 3 to be invertible. Every denominator that the
  evaluation meets is then a product of earlier divisors, so the divisions are
  defined wherever the listed polynomials are invertible.
- **Correctness.** The program is evaluated exactly over the rational numbers,
  each output becoming a rational function n/d, and two outputs n/d and n'/d'
  agree when the polynomial n d' - n' d is zero. When either circuit has an
  input domain, the linter reduces this polynomial modulo a Groebner basis of
  the ideal that the equations of both domains generate, and a remainder of zero
  proves that the outputs agree wherever the equations hold and the denominators
  are nonzero. The outputs must equal the polynomials of the map when a
  straight-line program defines the map, and the outputs of any two circuits for
  the same map and parameters must agree, compared modulo p when either circuit
  is restricted to characteristic p.
- **Algebraic constants.** The evaluation treats each algebraic constant as a
  variable and reduces every value modulo a Groebner basis of the polynomials of
  the constants, so a remainder of zero proves that two outputs agree at the
  real values of the constants. When the polynomial of each constant declared by
  itself is its minimal polynomial and these constants are independent, the
  polynomials generate every relation among the constants and every correct
  circuit passes, so circuits for the same map declare the same primitive
  constants and define every other constant from them. A divisor that involves
  algebraic constants must also be nonzero at their values, as bounds on the
  constants show.
- **Finite fields.** Over a field GF(p)[x]/(g), the evaluation treats x as a
  variable and reduces its powers modulo g and every coefficient modulo p, so it
  computes in the field itself, where two outputs agree exactly when their
  reduced forms are equal.

A map defined in any other way, such as an operation of an object, has no
definition that the linter can evaluate, so its circuits are checked only
against one another, and their agreement with the map is left to the Lean proofs
below. Programs with more than 20,000 lines, or whose expansion needs more than
two million operations on terms, are not evaluated, and their divisions and
outputs then go unchecked.

### Lean proofs of circuits

Every circuit also receives a Lean proof that it computes its map, which covers
the maps that the linter cannot evaluate. The script `code/circuit_to_lean.py`
of the Lean repository [lean-proofs](https://github.com/opentanuki/lean-proofs),
cited as P000500, reads each circuit file with
[tools/circuits.py](../tools/circuits.py) and writes the module
`circuits/Circuits/<ID>.lean`. There the program becomes a Lean definition over
every commutative ring, or over every field when it divides, and each prime that
divides a denominator becomes the hypothesis that it is invertible.

A circuit with algebraic constants computes a map over the real numbers, and its
program gives each constant its real value, such as `Real.cos (Real.pi / 8)` or
`(Real.sqrt 2)⁻¹`, in the form that the map's Lean definition uses. Its proof
derives the polynomial relations among these values from trigonometric
identities and closes each output with `linear_combination`. A circuit over a
finite field computes its map over Mathlib's `AdjoinRoot g` for the modulus g
over `ZMod p`, writes each constant as a polynomial in the class of `X`, and
uses the relations g = 0 and p = 0. The theorem `Circuits.<ID>.correct` states
that the outputs are the coordinates of the map's Lean definition, in the basis
of its object's Lean definition, at every input that satisfies the equations of
the input domain. For a map given by rational functions, it compares the outputs
at the generic point, the variables of the field of rational functions, and the
theorem `Circuits.<ID>.nonvanishing` shows that the nonvanishing polynomials are
nonzero there.

The script proves multilinear, polynomial, and rational maps on the objects
whose elements its support lemmas write in coordinates, and it reports every
other circuit as having no proof rule, so that the circuit has no Lean proof
until a rule is added. With the option `--check`, the script fails when a
circuit has no module or a module no longer matches its circuit file. Two
further scripts check that each module transcribes its circuit file:
`code/check_circuits.py` prints the Lean program back as circuit text and
compares it with the file line by line, and `code/check_circuit_values.py`
evaluates it in Lean at random rational points and compares the values with
those of [tools/circuits.py](../tools/circuits.py).

The circuit record cites the theorem in an evidence entry with the role
`formalization`, adding the commit that contains the module as `revision` when
there is one, and the linter warns about every circuit without such an entry:

```yaml
evidence:
  - role: formalization
    citation:
      reference: P000500
      path: circuits/Circuits/C000001.lean
      declaration: Circuits.C000001.correct
```

With a checkout of lean-proofs beside this repository, or one named by the
variable `OT_LEAN_PROOFS`, the test `tests/test_formalizations.py` reads the
statement of each cited theorem and compares it with the records. The statement
must name the first Lean declaration that the map's record lists, and over a
generic ring it must assume exactly the primes that the records of the circuit
and its algorithm assume invertible. It must also assume the unit sphere exactly
when the circuit has an input domain, and a statement over the integers modulo 1
fails, since every equation holds in the zero ring.

## Software, implementations, and kernels

Code is recorded at three levels, from the project that supports a map, through
the code that realizes one algorithm, down to one native routine, so that each
claim about code is attached to exactly what it describes.

A software record describes a project and what it supports, which it can state
even when the algorithm that the project uses is unknown. This project, for
example, documents support for real quaternions and their product in its release
2.0:

```yaml
# software/example/software.yml
id: S000001
name: Example
slug: example
type: library
summary: Arithmetic on quaternion arrays.
supports:
  objects:
    - {object: O000004, domain: D000001, version: '2.0'}
  maps:
    - {map: M000001, domain: D000001, version: '2.0'}
```

Support for a map also links the project to the objects that the map uses, while
support for an object alone says nothing about which of its maps the project
computes. A support entry describes a narrower case through `parameters` and
`assumptions`, which the object or map declares.

An implementation records code that evaluates one algorithm, whether or not it
belongs to a project. When the project is known, its identifier goes in
`software`, which also links the project to the algorithm's map, so an explicit
support entry is added only when it says more:

```yaml
# implementations/I000001.yml
id: I000001
name: Example quaternion product
slug: example-product
summary: Multiplies two arrays of real quaternions in the Hamilton basis.
algorithm: A000001
circuit: C000001
software: S000001
language: C
source: {reference: P000001, path: kernels/quaternion-multiplication}
architectures: [x86_64]
optional_instruction_sets: [avx2, avx512f]
data_types: [float64]
```

A kernel identifies one native routine in the kernels repository, so the AVX2
and AVX-512 routines of one implementation have separate records even when they
share a circuit and a build manifest, because each runs on different processors
and is measured on its own. A new build of the same routine keeps its
identifier, and its source path starts at the root of that repository:

```yaml
# kernels/K000001.yml
id: K000001
name: example-product-avx2
implementation: I000001
circuit: C000001
architecture: x86_64
instruction_sets: [avx2]
data_types: [float64]
source:
  revision: abcdef0123456789abcdef0123456789abcdef01
  path: kernels/quaternion-multiplication/example-product-avx2.c
```

The revision is a commit of the kernels repository that contains the routine,
and a record omits it only until such a commit exists, with a warning from the
linter until then. Each manifest of that repository, at
`kernels/<map>/<implementation>/implementation.yml`, gives the identifiers of
one implementation and its kernels, and with a checkout of the kernels
repository beside this one, `python -m tools.kernels` checks that the manifests
and the records agree in both directions. With `--stamp`, it also adds the
checked-out commit to every kernel record without a revision, provided that the
commit holds the routine's source and manifest unchanged.

A kernel always names its primary circuit, while an implementation may leave
`circuit` out when it provides several circuits for the same algorithm. A
guarded evaluation records its alternative circuit in `fallback.circuit` and
describes the decision in `fallback.when`, both circuits must compute the same
map, and the cost of the decision and of any extra computation is accounted for
separately.

A benchmark participant always names an implementation and adds `kernel` when
the routine that ran is known, so these two participants compare two routines of
the same implementation:

```yaml
implementations:
  narrow: {id: I000001, kernel: K000001, instruction_sets: [avx2]}
  wide: {id: I000001, kernel: K000002, instruction_sets: [avx512f]}
```

The command `python -m tools.lint --links M000001` prints the links of a map as
JSON, and for a validated record index,
`tools.relationships.realization_links(records)` returns the links of every
record involved in these computations, with distinct identifiers in sorted order
and empty lists where nothing exists. A circuit's `kernels` are its primary
routines, its `fallback_for` lists the routines that may invoke it as an
alternative, and `featured_software` on an object or map and `featured_kernels`
on a map highlight links that already exist.

## Verifications

A verification records a check that anyone can repeat, such as a Lean proof or a
SAT certificate, by naming its source, the program that decides whether the
evidence passes, and the commands that run it. What a successful check
establishes is stated for each checked record as its scope, while whether the
check passed is recorded only in the runs of the verification, each of which
gives an outcome.

A check of one record names it in `target`, with its scope in `scope` and the
outcome of each run in `runs[].outcome`. A check of several records shares the
source, the checker, and the replay instructions, lists each record with its own
scope in `targets`, and gives every run an outcome for each target, as in this
fragment, where one decomposition is checked for two results:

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

A passed run supports only the part of each target that its scope describes,
such as the upper bound alone for the second target above. Two methods need
further details: a proof-assistant check gives, for each target, the declaration
that was checked and its formal statement, and a SAT-certificate check must
establish `unsat`, meaning that no assignment of truth values satisfies its
Boolean formula, which `sat.expected_result` records and assumes when it is
omitted.

An outside formalization can also count as verified without a run by Open
TANUKI. Its reference record then carries `acceptance`, which states that the
maintainers accept the machine check that its registry or its authors performed
at the pinned `repository.revision`, gives the basis of that check, and dates
the decision:

```yaml
acceptance:
  status: accepted
  basis: >-
    Machine-checked by the Palomar registry at the pinned commit as entry
    PALOMAR-2026-11-26-000064, version 1: the theorem
    MatMulRank.rank_four_two_four_eq_26, using only the axioms propext,
    Classical.choice, and Quot.sound.
  date: '2026-12-30'
```

A result, a theorem, or a property assertion then counts as verified when the
citation of its proof names a declaration of that reference at the accepted
revision. The citation keeps `external: true`, since no run by Open TANUKI has
rebuilt the proof, and [`tools/publication.py`](../tools/publication.py) applies
the same rule for the website and the API.

## Complexity assessments

Objects and maps carry a dated editorial judgment of how well their most
important complexity questions are understood, which the overview page shows as
a color. The judgment for the whole page is `complexity_assessment`, while
`specialized_assessments` adds judgments limited to a scalar domain, to a choice
of parameters, or to both. Editors record three statuses, and two more are
derived from the results and literature searches in Open TANUKI:

| Display | Status | Source | Meaning |
|---|---|---|---|
| White | `nothing-known` | Derived | A recorded search found no result, and no applicable accepted, established result is recorded. |
| Red | `little-known` | Recorded | Only preliminary results, elementary bounds, or direct constructions are known. |
| Yellow | `significant-progress` | Recorded | Substantial improvements are known, with important problems still open. |
| Green | `well-understood` | Recorded | The principal questions are mostly or fully settled within the stated scope. |
| Unrated | `unassessed` | Derived | No judgment is recorded, and either accepted, established results exist or no search has found that nothing is known. |

A page without results therefore stays unrated until someone records a search,
so a map can be listed before anyone has looked for its complexity without a
claim that nothing is known about it.

An assessment lists the core problems that determine how well its subject is
understood, chosen for their mathematical significance and including important
open problems, together with the results it rests on, each of which must be
active, established, and accepted and linked to at least one core problem. Since
the assessment is a dated judgment rather than a computed one, a newly recorded
open problem never lowers it, and a green page can still contain open problems:

```yaml
complexity_assessment:
  status: significant-progress
  domain: D000001
  date: '2026-12-21'
  core_problems: [Q000001, Q000002]
  based_on: [R000001]
  justification: >-
    The construction substantially improves the direct multiplication count,
    while the minimum total number of gates remains open.
  remaining_questions: Whether the bound is optimal.
```

The results that an assessment cites must concern its subject. A map's
assessment cites results about that map, and an object's cites results about the
maps that use the object in their spaces, their definition, or their list of
associated objects. An object whose complexity questions are carried by another
object may also cite results about that object's maps: an algebra recorded as
the `algebra-of` the subject, as a group algebra is of its group, or an object
that the subject is a `specialization-of` or `isomorphic-to`. The linter checks
these links and reports explicit conflicts of scope, while applicability under
custom assumptions, membership in classes of domains, and implications between
different conditions are left to reviewers.

The function `status_for(subject, records)` in
[tools/assessments.py](../tools/assessments.py) returns the overview status of a
validated record index, or, given `domain=` and `parameters=`, the status of the
specialization with exactly that scope, and `COLORS` in the same module maps
each status to its display color.

### Literature searches

A map or an object records each search for results about its complexity in
`literature_searches`, oldest first. A search gives its date, the sources it
covered as references or as labeled links, and its outcome: `no-results` when
nothing about the subject was found within the stated scope, and `results-found`
when the sources contain results, whether or not they are recorded yet. A search
can be limited to particular measures with `measures` and to one scalar domain
with `domain`, which requires a base ring:

```yaml
literature_searches:
  - date: '2026-12-21'
    outcome: no-results
    references: [P000001]
    links:
      zbMATH Open: https://zbmath.org/
      arXiv: https://arxiv.org/
    notes: Searched for the map's name and its aliases with tensor rank, border rank, and arithmetic complexity.
    searchers:
      - name: Open TANUKI
```

Without a recorded judgment and without applicable accepted results, a page is
white when some search with outcome `no-results` covered every measure and
either every domain or the requested one. A search limited to some measures is
listed on the page but leaves it unrated, since results under other measures may
exist, and accepted results always take precedence over an earlier search, so a
page with results is never white.
