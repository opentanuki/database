# Open TANUKI Database

[Open TANUKI](https://opentanuki.com/) is a catalogue of what is known about
the theoretical complexity and practical efficiency of 
computing multilinear and polynomial maps, such as quaternion multiplication. It
records the maps and the objects they act on, the rules for counting the cost
of a computation, the proved and conjectured bounds on that cost, and the
algorithms, circuits, software, implementations, kernels, checks, and benchmarks behind those bounds. This
repository holds the records that the website displays, together with the JSON
schemas that define their format and the tools that check them.

## Repository layout

Each record type has its own directory, such as `maps/`, `software/`, or
`kernels/`. See [Software, implementations and kernels](docs/catalogue.md#software-implementations-and-kernels)
for an example of how to link a project to the routines it provides.
The remaining directories define and check the records.

- `schemas/` holds a JSON schema for each record type, together with
  `common.schema.json` for the definitions that they share.
- `vocabulary/terms.yml` lists the accepted terms for parameter types, scalar
  types, and assumptions, and suggests terms for tags, properties, and
  relationships.
- `docs/` holds the guides for writing and checking records.
- `tools/` holds the offline linter and its helpers, and `tests/` holds the
  test suite.

## Writing and checking records

New contributors should start with [Writing catalogue
records](docs/catalogue.md), which explains how the record types fit together
and how to write each one, with the quaternion records in `objects/` and `maps/`
as worked examples. [Checking the catalogue](docs/validation.md) then explains
how to run the linter and the tests, which also run on every push and pull
request, and what their checks leave to review.

## Licensing

Open TANUKI uses two licenses.

- **[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CONTENT)** covers original prose, artwork, and mathematical content, including articles, illustrations, diagrams, proofs, tables, and curated mathematical records, to the extent protected by copyright or database rights.
- **[MIT](LICENSE)** covers the technical implementation, including source code, code examples, scripts, stylesheets, schemas, templates, build tools, and configuration.

In files that combine both, the prose, artwork, and mathematical content remain under CC BY 4.0 and the code remains under MIT. For example, a chart's artwork and explanatory text use CC BY 4.0, while the code that renders it uses MIT.

When reusing CC BY 4.0 material, credit Open TANUKI and the identified creators, retain supplied notices, link to the [source](https://opentanuki.com/) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. Third-party materials retain their own licenses and attribution requirements.
