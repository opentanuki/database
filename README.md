# Open TANUKI Database

This repository contains the schemas, articles, and mathematical records for [Open TANUKI](https://opentanuki.com/).

## Preparing records

The [catalogue guide](docs/catalogue.md) explains how to bind parameters, write numerical formulas, preserve older definitions, and link claims to problems and verifications. It includes migration examples and the commands for running the offline tests.

See [polynomial maps, progress indicators and validation](docs/validation.md) for the map classification, assessment rules and linter. After installing the validation dependencies, run `python -m tools.lint --status` to check the catalogue and display its overview ratings.

## Licensing

Open TANUKI uses two licenses.

- **[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CONTENT)** covers original prose, artwork, and mathematical content, including articles, illustrations, diagrams, proofs, tables, and curated mathematical records, to the extent protected by copyright or database rights.
- **[MIT](LICENSE)** covers the technical implementation, including source code, code examples, scripts, stylesheets, schemas, templates, build tools, and configuration.

In files that combine both, the prose, artwork, and mathematical content remain under CC BY 4.0 and the code remains under MIT. For example, a chart's artwork and explanatory text use CC BY 4.0, while the code that renders it uses MIT.

When reusing CC BY 4.0 material, credit Open TANUKI and the identified creators, retain supplied notices, link to the [source](https://opentanuki.com/) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. Third-party materials retain their own licenses and attribution requirements.
