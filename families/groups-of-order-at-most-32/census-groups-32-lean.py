"""Write the Lean data modules of the census of groups of order at most 32 in chunks small enough for the
build cap: each chunk checks its rows and states the isomorphism invariants of its rows, and the module
SmallGroups proves that all 144 invariants are pairwise different from those statements."""
import gzip
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load(path):
    """The groups of the census, in its order, as their order n, library number i, and table T as nested lists,
    from the lines `n i t_00 t_01 ...` of the gzipped tables file."""
    groups = []
    with gzip.open(path, "rt") as handle:
        for line in handle:
            n, i, *table = map(int, line.split())
            groups.append({"n": n, "i": i, "T": [table[a * n:(a + 1) * n] for a in range(n)]})
    return groups


def packed(T, n):
    """The table as one number whose byte at the position n a + b is the product of a and b."""
    w = 0
    for a in range(n):
        for b in range(n):
            w |= int(T[a][b]) << (8 * (n * a + b))
    return w

BASE = str(HERE.parents[2] / "machine-proofs/definitions/Catalogue/Census") + "/"
BUDGET = 100_000  # sum of n³ per chunk, the cost of the associativity check in the kernel

def value(n, W, a, b):
    return (W >> (8 * (b + n * a))) % 256 % n

def invariant(n, W):
    def order(a):
        x, k, fuel = a, 1, n
        while fuel > 0 and x != 0:
            x, k, fuel = value(n, W, x, a), k + 1, fuel - 1
        return k
    codes = []
    for a in range(n):
        c = sum(1 for b in range(n) if value(n, W, a, b) == value(n, W, b, a))
        s = sum(1 for b in range(n) if value(n, W, b, b) == a)
        codes.append(65536 * order(a) + 256 * c + s)
    return sorted(codes)

def chunks(groups):
    out, cur, cost = [], [], 0
    for G in groups:
        c = G["n"] ** 3
        if cur and cost + c > BUDGET:
            out.append(cur); cur, cost = [], 0
        cur.append(G); cost += c
    if cur:
        out.append(cur)
    return out

def span(gs):
    a, b = gs[0], gs[-1]
    return f"SmallGroup({a['n']}, {a['i']}) to SmallGroup({b['n']}, {b['i']})" if len(gs) > 1 else f"SmallGroup({a['n']}, {a['i']})"

def module(gs, k, total):
    rows = ",\n".join("  ⟨%d, 0x%x⟩" % (G["n"], packed(G["T"], G["n"])) for G in gs)
    invs = ",\n".join("  [%s]" % ", ".join(map(str, invariant(G["n"], packed(G["T"], G["n"])))) for G in gs)
    return f"""import Catalogue.Support.CensusGroups

/-! Groups of order at most 32, part {k} of {total}: F000440.

The {len(gs)} rows are the groups {span(gs)} from the SmallGroups library, in the order of the census
table: by order `n` and within an order by the library number `i` of `SmallGroup(n, i)`. Each table lists
the elements in the order of GAP's sorted list of the group, so that the identity is `0`; the entry in
row `a` and column `b` is the byte of the number at the position `n a + b`. Every row passes the group
check, and `invariants` lists the isomorphism invariant `GroupRow.groupInvariant` of each row, from which
the module `SmallGroups` proves that the 144 rows are pairwise nonisomorphic. -/

namespace Catalogue.Census.SmallGroups{k}

open Catalogue.CensusGroups

/-- The tables of the groups {span(gs)}, as census rows. -/
def rows : List GroupRow := [
{rows}]

/-- The number of rows. -/
theorem rows_length : rows.length = {len(gs)} := by decide

set_option maxHeartbeats 400000000 in
/-- Every byte of every row is below the order of the row. -/
theorem rows_checkBytes : ∀ r ∈ rows, r.checkBytes = true := by
  have h : rows.all GroupRow.checkBytes = true := by decide +kernel
  exact List.all_eq_true.mp h

set_option maxHeartbeats 400000000 in
/-- Every row is the table of a group with identity `0`. -/
theorem rows_checkGroup : ∀ r ∈ rows, r.checkGroupFast = true := by
  have h : rows.all GroupRow.checkGroupFast = true := by decide +kernel
  exact List.all_eq_true.mp h

/-- The isomorphism invariants of the rows, in order. -/
def invariants : List (List ℕ) := [
{invs}]

set_option maxHeartbeats 400000000 in
/-- The rows have the listed invariants. -/
theorem rows_invariants : rows.map GroupRow.groupInvariant = invariants := by decide +kernel

end Catalogue.Census.SmallGroups{k}
"""

groups = load(HERE / "census-groups-32-tables.txt.gz")
parts = chunks(groups)
total = len(parts)
for k, gs in enumerate(parts, 1):
    open(BASE + f"SmallGroups{k}.lean", "w").write(module(gs, k, total))
names = [f"SmallGroups{k}" for k in range(1, total + 1)]
imports = "\n".join(f"import Catalogue.Census.{n}" for n in names)
concat_rows = " ++\n    ".join(f"{n}.rows" for n in names)
simps = ", ".join(f"{n}.rows_invariants" for n in names)
concat_invs = " ++ ".join(f"{n}.invariants" for n in names)
open(BASE + "SmallGroups.lean", "w").write(f"""{imports}

/-! Groups of order at most 32: F000440.

The 144 rows of the census of groups of order at most 32, the rows of its {total} parts in order, each of
which proves that its rows are tables of groups and lists their isomorphism invariants
`GroupRow.groupInvariant`. The invariants are pairwise different, so the rows hold pairwise
nonisomorphic groups. -/

namespace Catalogue.Census.SmallGroups

open Catalogue.CensusGroups

/-- The rows of the census, the rows of its parts in order. -/
def rows : List GroupRow :=
  {concat_rows}

/-- The census has 144 rows. -/
theorem rows_length : rows.length = 144 := by
  simp only [rows, List.length_append, {", ".join(f"{n}.rows_length" for n in names)}]

set_option maxHeartbeats 400000000 in
/-- The rows have pairwise different isomorphism invariants. -/
theorem rows_invariants_nodup : (rows.map GroupRow.groupInvariant).Nodup := by
  simp only [rows, List.map_append, {simps}]
  decide +kernel

end Catalogue.Census.SmallGroups
""")
# the index part lists every module with its declarations
lines = ["# Lean data modules of the censuses of the area groups (index entries in the form of definitions/catalogue.yml, one per module, keyed by the census family).",
         "- {record: F000440, module: Catalogue.Census.SmallGroups, declarations: [Catalogue.Census.SmallGroups.rows, Catalogue.Census.SmallGroups.rows_length, Catalogue.Census.SmallGroups.rows_invariants_nodup]}"]
for n in names:
    d = ", ".join(f"Catalogue.Census.{n}.{x}" for x in ("rows", "rows_length", "rows_checkBytes", "rows_checkGroup", "invariants", "rows_invariants"))
    lines.append(f"- {{record: F000440, module: Catalogue.Census.{n}, declarations: [{d}]}}")
lines.append("- {record: F000441, module: Catalogue.Census.ExceptionalReflectionGroups, declarations: [Catalogue.Census.ExceptionalReflectionGroups.rows, Catalogue.Census.ExceptionalReflectionGroups.rows_length, Catalogue.Census.ExceptionalReflectionGroups.rows_degrees, Catalogue.Census.ExceptionalReflectionGroups.rows_invariants_nodup]}")
open(HERE.parents[2] / "machine-proofs/definitions/catalogue/census-groups.yml", "w").write("\n".join(lines) + "\n")
print(total, "parts:", [len(p) for p in parts])
