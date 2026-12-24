# Formalization worklist

The file [formalization-queue.csv](formalization-queue.csv) lists every bound from the survey of algebras that the
catalogue records, and the bounds that could not yet be stated precisely, with what a Lean proof of each would need.
Each result is shown on the page of its map at the address in the `page` column, and the release build of the site
leaves out every result that has no Lean proof.

## Columns

| Column | Meaning |
| --- | --- |
| `result` | The catalogue result, or empty when the bound is not yet a precise statement. |
| `status` | `to prove`, `unclear`, `needs new theory`, `needs a precise statement`, `already recorded`, or `no catalogue measure yet`. |
| `difficulty`, `difficulty_note` | Whether the methods of the lean-proofs framework suffice, and why or why not. |
| `map`, `map_name`, `page` | The map, and the result's anchor on the map's page. |
| `parameters`, `field`, `domain`, `assumptions` | The case of the map and the fields over which the bound holds. |
| `measure`, `model`, `relation`, `value` | The bound, in the catalogue's model and measure. |
| `sources` | Reference IDs with their locators. An empty entry means the bound has no published source and is proved directly in lean-proofs. |
| `technique`, `lean_method` | How the source proves the bound, and the framework tool a Lean proof would use. |
| `graph` | The proof graph that the proof belongs to. |
| `row`, `notes` | The survey row, and notes on attribution or on the mapping. |

The rows are ordered by status and then by graph, so the results that the framework can already prove come first.

## From a proof to a published result

1. Prove the result in the lean-proofs repository (`/hdd/math/opentanuki/machine-proofs`, remote
   `github.com/opentanuki/lean-proofs`) as `results/<Object>/<Result>/Main.lean` with a `result.yml` naming the
   result ID and its theorems, following the repository's `GOAL.md`, including its limits on Lean processes.
2. Run `python3 code/check_lean.py --jobs 1 --memory 14 --replay` and commit.
3. In the result's record, add `role: formalization` evidence citing P000500 with the commit, the path, and the
   declaration, and `role: verification` evidence naming a verification record for that commit, which lists each
   result as a target.
4. Add the theorem as a node of the graph in the `graph` column (`proof-graphs/graphs/<graph>/manifest.json`), with
   the result ID in the node's `catalogue` list and an `informal` line, one sentence of the form "Let … Then …"
   that says in words exactly what the Lean statement says. One theorem that proves several results is one node
   listing all of them. A graph is created when its first result is proved.
5. Rebuild the graph and the site. The result's row then links to its node, and the release build publishes it.

If a proof shows that a record is wrong, correct the record and say why in its notes.

## Proof graphs

The results are grouped into 84 graphs by family of algebras, with matrix multiplication split by measure,
by square or rectangular format, and by the smallest side of the format. A graph may hold many results under few
nodes, since one parametric theorem often covers a whole table of values.

| Graph | Results |
| --- | --- |
| `algebras-of-matrices-operations` | 57 |
| `algebras-of-matrices-ranks` | 79 |
| `algebras-with-structure-constants` | 41 |
| `association-scheme-algebras` | 12 |
| `axial-algebras` | 12 |
| `classical-lie-algebras` | 41 |
| `clifford-and-exterior-algebras` | 21 |
| `diagonal-plus-skew-times-dense-matrix-multiplication` | 36 |
| `diagram-algebras` | 25 |
| `finite-semifields` | 75 |
| `genetic-algebras` | 66 |
| `gram-product-of-a-dense-matrix` | 12 |
| `gram-product-of-a-diagonal-plus-skew-matrix` | 6 |
| `gram-product-of-a-symmetric-matrix` | 12 |
| `gram-product-of-a-zero-diagonal-skew-symmetric-matrix` | 12 |
| `gram-product-of-an-upper-triangular-matrix` | 12 |
| `group-and-representation-algebras` | 72 |
| `hankel-matrix-vector-product` | 4 |
| `hecke-type-algebras` | 12 |
| `hopf-and-nichols-algebras` | 50 |
| `incidence-algebras-preorders` | 8 |
| `jordan-algebras` | 51 |
| `jordan-superalgebras` | 33 |
| `leibniz-zinbiel-pre-lie-algebras` | 58 |
| `lie-algebras` | 32 |
| `lie-superalgebras` | 20 |
| `little-coppersmith-winograd-tensors` | 7 |
| `local-algebras` | 38 |
| `matrix-multiplication-nonnegative` | 159 |
| `matrix-multiplication-one-layer-boundary-operations` | 120 |
| `matrix-multiplication-one-layer-boundary-ranks` | 185 |
| `matrix-multiplication-rectangular-border-rank-side-2` | 330 |
| `matrix-multiplication-rectangular-border-rank-side-3` | 90 |
| `matrix-multiplication-rectangular-border-rank-side-4-plus` | 64 |
| `matrix-multiplication-rectangular-families` | 31 |
| `matrix-multiplication-rectangular-operations-side-2` | 332 |
| `matrix-multiplication-rectangular-operations-side-3` | 90 |
| `matrix-multiplication-rectangular-operations-side-4-plus` | 64 |
| `matrix-multiplication-rectangular-quadratic-side-2` | 266 |
| `matrix-multiplication-rectangular-quadratic-side-3` | 90 |
| `matrix-multiplication-rectangular-quadratic-side-4-plus` | 36 |
| `matrix-multiplication-rectangular-rank-side-2` | 274 |
| `matrix-multiplication-rectangular-rank-side-3` | 90 |
| `matrix-multiplication-rectangular-rank-side-4-plus` | 64 |
| `matrix-multiplication-square-border-rank` | 60 |
| `matrix-multiplication-square-nonscalar` | 42 |
| `matrix-multiplication-square-operations` | 43 |
| `matrix-multiplication-square-quadratic` | 48 |
| `matrix-multiplication-square-rank` | 47 |
| `matrix-products-with-a-row-swapped-factor` | 4 |
| `matrix-weighted-one-layer-boundary` | 1 |
| `modular-lie-algebras` | 20 |
| `multilevel-structured-matrix-vector-product` | 4 |
| `nilpotent-lie-algebras` | 66 |
| `norton-algebras` | 32 |
| `outer-product-and-independent-inner-product` | 4 |
| `permanent-3-polarization` | 4 |
| `polynomial-quotient-algebras-operations` | 80 |
| `polynomial-quotient-algebras-ranks` | 175 |
| `product-of-two-diagonal-plus-skew-matrices` | 36 |
| `product-of-two-symmetric-matrices` | 62 |
| `product-of-two-zero-diagonal-skew-symmetric-matrices` | 60 |
| `quandle-algebras` | 3 |
| `quasiassociative-matrix-mutations` | 3 |
| `quiver-algebras` | 52 |
| `semigroup-algebras` | 16 |
| `simultaneous-matrix-products` | 139 |
| `skew-little-coppersmith-winograd-tensors` | 9 |
| `sparse-matrix-vector-product` | 3 |
| `symmetric-matrix-vector-product` | 4 |
| `symmetric-times-dense-matrix-multiplication` | 68 |
| `symmetric-times-diagonal-plus-skew-matrix-multiplication` | 36 |
| `symmetric-times-zero-diagonal-skew-symmetric-matrix-multiplication` | 66 |
| `toeplitz-matrix-vector-product` | 4 |
| `toeplitz-plus-hankel-matrix-vector-product` | 4 |
| `toeplitz-times-dense-matrix-multiplication` | 6 |
| `two-cross-products-with-a-common-vector` | 18 |
| `upper-triangular-times-dense-matrix-multiplication` | 72 |
| `upper-triangular-times-diagonal-plus-skew-matrix-multiplication` | 36 |
| `upper-triangular-times-lower-triangular-matrix-multiplication` | 66 |
| `upper-triangular-times-symmetric-matrix-multiplication` | 66 |
| `upper-triangular-times-zero-diagonal-skew-symmetric-matrix-multiplication` | 66 |
| `verlinde-fusion-algebras-a1` | 5 |
| `zero-diagonal-skew-symmetric-times-dense-matrix-multiplication` | 58 |

## Known problems in the survey

- The local copy `landsberg-michałek-2017.pdf` is arXiv 1504.03732, not the cited 1608.07486.
- The upper triangular d-input product value binom(n+d, n−1) disagrees with Bläser, Mayer, and Shringi, Theorem 14,
  which gives binom(n+d, n).
- The survey README credits a PDF of Benslimane, Mesmoudi, and Rodríguez Palacios to "Alaminos et al.".
- The DOI 10.1145/990308.990314 is not registered; the cited work is Bürgisser and Lotz, J. ACM 2004,
  DOI 10.1145/990308.990311.
- About 120 matrix multiplication bounds name no locatable source and are marked `unclear`.
