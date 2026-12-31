"""The canonical Lean statement of a recorded claim, generated from the record's fields alone.

claim(record, mapping) turns a result record and its map record into a claim: the map, the instance, the model,
the measure, the relation, the value, and the field conditions that the record's domain and assumptions give.
expected(claim, catalog) writes the Lean statement of that claim about the map's Lean declaration, whose signature
the map record carries in formalization.declarations[0].source; catalog needs only map_record(map_id). The
statement quantifies over the arguments of the declaration in their order: a ℕ argument fixed by the instance
becomes a numeral, every other argument stays a binder, and the scalar ring's class becomes the claim's ring (Field
or CommRing), or the ring itself for a claim about one ring such as ℂ, followed by the claim's instance hypotheses.
Explicit hypotheses come last: the cardinality of a finite field, characteristics excluded, and the conditions on
free parameters, in that order. The conclusion compares the measure's Lean quantity with the value.

A theorem whose statement is one of these texts, elaborated with the declaration's module imported, proves exactly
the record's claim, so tools/verify_release.py records full coverage for it without any review. A record whose
scope the fields cannot state, such as one with free-text constraints, raises ClaimError and needs a reviewer.
"""
import re
from dataclasses import dataclass, field


SUPPORTED = {
    ("MOD000001", "MEAS000001"): {"lower-bound", "upper-bound", "exact"},
    ("MOD000002", "MEAS000002"): {"lower-bound", "upper-bound", "exact"},
    ("MOD000009", "MEAS000006"): {"lower-bound", "upper-bound", "exact"},
    ("MOD000009", "MEAS000003"): {"lower-bound", "upper-bound", "exact"},
    ("MOD000011", "MEAS000006"): {"lower-bound"},
    ("MOD000012", "MEAS000003"): {"lower-bound", "upper-bound", "exact"},
}
# a claim about one ring rather than a class of rings: the ring argument of the map becomes this type
CONCRETE = {"complex": ("ℂ", "field", "D000013"), "real": ("ℝ", "field", "D000001"),
            "rational": ("ℚ", "field", "D000015"), "integers": ("ℤ", "commutative-ring", "D000002")}
ALIASES = {"lambda": "lam"}
FINITE_FIELDS = {2: "D000003", 3: "D000004", 4: "D000005", 5: "D000006", 7: "D000007", 8: "D000008", 9: "D000009"}
CLAIM_KEYS = {"map", "instance", "literals", "booleans", "result", "model", "measure", "relation", "value", "latex", "fields", "conditions",
              "statement", "family", "object", "proof", "dependencies", "tags", "notes"}
TYPE = re.compile(r"^(Type|Sort)(\*|\s+_|\s+u\w*|\s+\d+)?$")


class ClaimError(Exception):
    pass


@dataclass
class Binder:
    bracket: str            # "(", "[", "{", "⦃"
    names: list             # empty for an anonymous instance binder
    type: str

    def text(self):
        close = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}[self.bracket]
        inner = f"{' '.join(self.names)} : {self.type}" if self.names else self.type
        return f"{self.bracket}{inner}{close}"


@dataclass
class Expected:
    statements: list = field(default_factory=list)   # alternative closed propositions
    header: str = ""                                 # a theorem header to copy
    headers: list = field(default_factory=list)      # the header of every alternative statement
    declaration: str = ""
    module: str = ""
    parameters: dict = field(default_factory=dict)
    assumptions: list = field(default_factory=list)
    domain: str = None
    value: object = None
    description: str = ""
    imports: list = field(default_factory=list)      # modules the substituted literal terms need


def strip_comments(text):
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", " ", text)


def parse_signature(source, short_name):
    """The binders and result type of a definition, from its source text."""
    text = strip_comments(source)
    m = re.search(rf"\b(?:def|abbrev)\s+{re.escape(short_name)}(?![\w'.])", text)
    if not m:
        raise ClaimError(f"cannot find the definition {short_name} in its source")
    i = m.end()
    binders = []
    pairs = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}
    while i < len(text):
        c = text[i]
        if c.isspace():
            i += 1
            continue
        if c in pairs:
            depth, j = 0, i
            while j < len(text):
                if text[j] in "([{⦃":
                    depth += 1
                elif text[j] in ")]}⦄":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            inner = " ".join(text[i + 1:j].split())
            names, typ = [], inner
            colon = _top_colon(inner)
            if colon is not None and (c != "[" or re.fullmatch(r"[\w']+", inner[:colon].strip())):
                names = inner[:colon].split()
                typ = inner[colon + 1:].strip()
            binders.append(Binder(c, names, typ))
            i = j + 1
            continue
        if c == ":":
            end = _top_assign(text, i + 1)
            return binders, " ".join(text[i + 1:end].split())
        raise ClaimError(f"cannot read the signature of {short_name} at {text[i:i + 30]!r}")
    raise ClaimError(f"the definition {short_name} has no type")


def _top_colon(text):
    depth = 0
    for k, ch in enumerate(text):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and depth == 0 and text[k + 1:k + 2] != "=":
            return k
    return None


def _top_assign(text, start):
    depth = 0
    for k in range(start, len(text) - 1):
        ch = text[k]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and text[k + 1] == "=" and depth == 0:
            return k
    return len(text)


def map_kind(result_type):
    if result_type.count("→ₗ[") >= 2:
        return "bilinear"
    if "MvPolynomial" in result_type and "RatFun" not in result_type:
        return "polynomial"
    if "→ₗ[" in result_type:
        return "linear"
    return "other"


def lean_value(value, free):
    """A value of the claim as a Lean natural number expression."""
    if isinstance(value, bool):
        raise ClaimError("value must be a number or an expression")
    if isinstance(value, int):
        if value < 0:
            raise ClaimError("value must be nonnegative")
        return str(value)
    if isinstance(value, dict) and "expression" in value:
        value = value["expression"]
    if not isinstance(value, str) or not re.fullmatch(r"[0-9A-Za-z_+\-*^(), ]+", value):
        raise ClaimError("value must be an integer or an expression with integers, free parameters, + - * ^, "
                         "max, min, and parentheses")
    # natural-number subtraction truncates, so a minus sign is allowed only between two terms; a negative term
    # such as (-1)^a has no meaning in ℕ
    if re.search(r"(^|[(,*^+\-])\s*-", value):
        raise ClaimError("the value has a negative term, which a natural number cannot express")
    if "max(" in value.replace(" ", "") or "min(" in value.replace(" ", ""):
        return _functions(value, free)
    names = set(re.findall(r"[A-Za-z_]\w*", value))
    unknown = names - set(free)
    if unknown:
        raise ClaimError(f"the value names {sorted(unknown)}, which are not free ℕ arguments of the map "
                         f"(free: {sorted(free)})")
    text = re.sub(r"\s+", "", value)
    text = re.sub(r"([+\-*^])", r" \1 ", text)
    return "(" + " ".join(text.split()) + ")"


def _functions(value, free):
    """A value with max and min, as a Lean ℕ expression: max(a, b) becomes (max a b), each argument in
    parentheses, and the arithmetic between them is written as lean_value writes it."""
    text = re.sub(r"\s+", "", value)

    def expression(i):
        out, start = [], i
        while i < len(text) and text[i] not in ",)":
            m = re.match(r"(max|min)\(", text[i:])
            if m:
                i += len(m.group(0))
                first, i = expression(i)
                if i >= len(text) or text[i] != ",":
                    raise ClaimError(f"{m.group(1)} needs two arguments in {value!r}")
                second, i = expression(i + 1)
                if i >= len(text) or text[i] != ")":
                    raise ClaimError(f"unbalanced parentheses in {value!r}")
                out.append(f"(max {first} {second})" if m.group(1) == "max" else f"(min {first} {second})")
                i += 1
                continue
            if text[i] == "(":
                inner, i = expression(i + 1)
                if i >= len(text) or text[i] != ")":
                    raise ClaimError(f"unbalanced parentheses in {value!r}")
                out.append(inner)
                i += 1
                continue
            m = re.match(r"[A-Za-z_]\w*|\d+|[+\-*^]", text[i:])
            if not m:
                raise ClaimError(f"cannot read {value!r}")
            token = m.group(0)
            if re.fullmatch(r"[A-Za-z_]\w*", token) and token not in free:
                raise ClaimError(f"the value names {token}, which is not a free ℕ argument of the map")
            out.append(f" {token} " if token in "+-*^" else token)
            i += len(token)
        return "(" + " ".join("".join(out).split()) + ")", i

    result, end = expression(0)
    if end != len(text):
        raise ClaimError(f"cannot read {value!r}")
    return result


def rational_value(value, free):
    """A value that the ℕ form cannot write (exact division, floor, ceil, factorial, gcd, sums, products, negative
    terms), as a Lean expression in ℚ that means what tools/expressions.py evaluates: exact rational arithmetic,
    with natural-number arguments for powers, factorial, gcd, and the bounds of sums and products, where subtraction
    truncates at 0 as in ℕ. Returns None for a value that
    the ℕ form writes, and raises ClaimError for one that neither form can write."""
    from .expressions import parse
    if isinstance(value, dict) and "expression" in value:
        value = value["expression"]
    if not isinstance(value, str):
        return None
    try:
        tree = parse(value)
    except Exception as error:
        raise ClaimError(f"cannot read the value {value!r}: {error}") from None

    def nat(node, bound):
        """An argument that must be a natural number: integers, ℕ variables, + - * and powers."""
        kind = node[0]
        if kind == "number":
            if node[1].denominator != 1 or node[1] < 0:
                raise ClaimError(f"{value!r} needs a natural number where it has {node[1]}")
            return str(node[1].numerator)
        if kind == "variable":
            if node[1] not in free and node[1] not in bound:
                raise ClaimError(f"the value names {node[1]}, which is not a free ℕ argument of the map")
            return node[1]
        if kind in ("+", "-", "*", "^"):
            return f"({nat(node[1], bound)} {kind} {nat(node[2], bound)})"
        raise ClaimError(f"{value!r} needs a natural number where it has {kind}")

    def rat(node, bound):
        kind = node[0]
        if kind == "number":
            q = node[1]
            return f"({q.numerator} : ℚ)" if q.denominator == 1 else f"(({q.numerator} : ℚ) / {q.denominator})"
        if kind == "variable":
            nat(node, bound)
            return f"({node[1]} : ℚ)"
        if kind == "unary":
            return f"(-{rat(node[2], bound)})" if node[1] == "-" else rat(node[2], bound)
        if kind in ("+", "-", "*", "/"):
            return f"({rat(node[1], bound)} {kind} {rat(node[2], bound)})"
        if kind == "^":
            return f"({rat(node[1], bound)} ^ {nat(node[2], bound)})"
        if kind in ("floor", "ceil"):
            return f"(({'⌊' if kind == 'floor' else '⌈'}{rat(node[1], bound)}{'⌋' if kind == 'floor' else '⌉'} : ℤ) : ℚ)"
        if kind in ("min", "max"):
            return f"({kind} {rat(node[1], bound)} {rat(node[2], bound)})"
        if kind == "factorial":
            return f"((Nat.factorial {nat(node[1], bound)} : ℕ) : ℚ)"
        if kind == "gcd":
            return f"((Nat.gcd {nat(node[1], bound)} {nat(node[2], bound)} : ℕ) : ℚ)"
        if kind in ("sum", "prod"):
            name = node[1][1]
            if name in free:
                raise ClaimError(f"the {kind} in {value!r} binds {name}, which is also an argument of the map")
            inner = rat(node[4], bound | {name})
            symbol = "∑" if kind == "sum" else "∏"
            return f"({symbol} {name} ∈ Finset.Icc {nat(node[2], bound)} {nat(node[3], bound)}, {inner})"
        raise ClaimError(f"{value!r} uses {kind}, which has no canonical Lean form yet")

    return rat(tree, frozenset())


def parse_fields(fields):
    if fields is None:
        raise ClaimError("the claim needs fields: field, commutative-ring, or a mapping with ring: ...")
    if isinstance(fields, str):
        fields = {"ring": fields}
    if not isinstance(fields, dict):
        raise ClaimError("fields must be a word or a mapping")
    allowed = {"ring", "characteristic", "characteristic_not", "invertible", "cardinality", "domain", "infinite",
               "odd_finite", "alg_closed"}
    unknown = set(fields) - allowed
    if unknown:
        raise ClaimError(f"fields has unknown keys {sorted(unknown)}; allowed: {sorted(allowed)}")
    ring = fields.get("ring", "field")
    if ring not in ("field", "commutative-ring"):
        raise ClaimError("fields.ring is field or commutative-ring")
    out = {"ring": ring, "characteristic": fields.get("characteristic"),
           "characteristic_not": list(fields.get("characteristic_not") or []),
           "invertible": list(fields.get("invertible") or []), "cardinality": fields.get("cardinality"),
           "domain": fields.get("domain"), "infinite": bool(fields.get("infinite")),
           "odd_finite": bool(fields.get("odd_finite")), "alg_closed": bool(fields.get("alg_closed"))}
    if out["domain"] is not None:
        if out["domain"] not in CONCRETE:
            raise ClaimError(f"fields.domain is one of {sorted(CONCRETE)}")
        if ring != CONCRETE[out["domain"]][1]:
            raise ClaimError(f"fields.domain {out['domain']} needs ring: {CONCRETE[out['domain']][1]}")
        if any(out[k] for k in ("characteristic", "characteristic_not", "invertible", "cardinality", "infinite",
                                "odd_finite", "alg_closed")):
            raise ClaimError("a concrete domain takes no other field condition")
    if out["cardinality"] is not None and ring != "field":
        raise ClaimError("a cardinality needs ring: field")
    if out["characteristic"] is not None and ring != "field":
        raise ClaimError("a characteristic needs ring: field")
    return out


def literal_terms():
    """The Lean terms of the named literals of map parameters (tools/literal_terms.py), indexed by map, parameter
    and literal. An entry is used only when the statement with its term substituted was checked to elaborate."""
    global _TERMS
    if _TERMS is None:
        try:
            from .literal_terms import TERMS
        except ImportError:
            from literal_terms import TERMS
        _TERMS = {}
        for entry in TERMS:
            _TERMS.setdefault((entry["map"], entry["parameter"], entry["literal"]), []).append(entry)
    return _TERMS


_TERMS = None


def expected(claim, catalog):
    """The canonical statement of a claim. A parameter fixed to a named literal, such as the group S_3 or an
    ideal, is replaced by the Lean term of tools/literal_terms.py; instance binders on a substituted argument are
    dropped and found by inference, except the classes that the entry keeps."""
    subst, keep, ignore, imports = {}, [], [], []
    for parameter, literal in sorted((claim.get("literals") or {}).items()):
        entries = [e for e in literal_terms().get((claim["map"], parameter, literal), [])
                   if not e.get("results") or claim.get("result") in e["results"]]
        if not entries:
            raise ClaimError(f"no Lean term for the literal {literal!r} of the parameter {parameter}")
        entry = entries[0]
        if entry.get("missing"):
            raise ClaimError(f"the literal {literal!r} of {parameter} has no Lean object: {entry['missing']}")
        if not entry.get("checked"):
            raise ClaimError(f"the literal {literal!r} of {parameter} needs a fact the catalogue does not provide: "
                             f"{entry.get('notes', 'the substituted statement does not elaborate')}")
        subst[entry["binder"]] = entry["term"]
        subst.update(entry.get("extra") or {})
        keep += entry.get("keep") or []
        ignore += entry.get("ignore") or []
        imports += entry.get("imports") or []
    for parameter, value in sorted((claim.get("booleans") or {}).items()):
        subst[parameter] = "true" if value else "false"
    exp = _expected(claim, catalog, subst, tuple(keep), tuple(ignore))
    exp.imports = sorted(set(imports))
    return exp


def _expected(claim, catalog, subst=None, keep_inst=(), ignore=(), skip_kind=False):
    """The expected statement with literal substitutions: subst maps binder names of the
    declaration to Lean terms; a substituted explicit binder becomes the term among the arguments, a substituted
    implicit binder is dropped, every later binder type mentions the term in its place, and an instance binder
    that mentions a substituted name is dropped unless its class is in keep_inst (then it stays, rewritten)."""
    subst = dict(subst or {})
    dropped_instances, kept_instances = [], []
    unknown = set(claim) - CLAIM_KEYS
    if unknown:
        raise ClaimError(f"the claim has unknown keys {sorted(unknown)}; allowed: {sorted(CLAIM_KEYS)}")
    for k in ("map", "model", "measure", "relation", "value", "fields", "statement"):
        if k not in claim:
            raise ClaimError(f"the claim needs {k}")
    mapping = catalog.map_record(claim["map"])
    model = claim["model"]["id"] if isinstance(claim["model"], dict) else claim["model"]
    measure = claim["measure"]["id"] if isinstance(claim["measure"], dict) else claim["measure"]
    relation = claim["relation"]
    if relation not in ("lower-bound", "upper-bound", "exact"):
        raise ClaimError("relation is lower-bound, upper-bound or exact")
    if (model, measure) not in SUPPORTED:
        raise ClaimError(f"no canonical Lean statement for {model} {measure} yet; supported: "
                         + ", ".join(f"{a} {b} ({', '.join(sorted(r))})" for (a, b), r in SUPPORTED.items()))
    if relation not in SUPPORTED[(model, measure)]:
        raise ClaimError(f"{model} {measure} supports {sorted(SUPPORTED[(model, measure)])}, not {relation}")
    formal = mapping.get("formalization")
    if not formal or not formal.get("declarations"):
        raise ClaimError(f"{mapping['id']} has no Lean declaration in its record")
    declaration = formal["declarations"][0]["name"]
    short = declaration.split(".")[-1]
    binders, result_type = parse_signature(formal["declarations"][0]["source"], short)
    kind = map_kind(result_type)
    if (model, measure) == ("MOD000001", "MEAS000001") and kind != "bilinear" and not skip_kind:
        raise ClaimError(f"tensor rank needs a bilinear map, and {declaration} has type {result_type}")
    if (model, measure) == ("MOD000002", "MEAS000002") and kind != "bilinear":
        raise ClaimError(f"border rank needs a bilinear map, and {declaration} has type {result_type}")
    # the products of a program or a quadratic algorithm for a bilinear map count those for its coordinate
    # polynomials, OpenTanuki.bilinearPolynomials, whose product counts do not depend on the bases
    bilinear_products = model in ("MOD000009", "MOD000012") and measure == "MEAS000003" and kind == "bilinear"
    # total operations depend on the coordinates: a map between coordinate spaces `Fin a → R` counts them for its
    # coordinate polynomials in the standard bases, OpenTanuki.coordinatePolynomials (bilinear) or
    # OpenTanuki.linearCoordinatePolynomials (linear)
    coordinate_space = r"\(Fin [^→]+ → \w+\)"
    flat_type = " ".join(result_type.split())
    total_ops = model in ("MOD000009", "MOD000011") and measure == "MEAS000006"
    bilinear_total = total_ops and kind == "bilinear" and re.fullmatch(
        rf"{coordinate_space} →ₗ\[\w+\] {coordinate_space} →ₗ\[\w+\] ({coordinate_space}|Fin [^→]+ → \w+)",
        flat_type) is not None
    linear_total = total_ops and kind == "linear" and re.fullmatch(
        rf"{coordinate_space} →ₗ\[\w+\] ({coordinate_space}|Fin [^→]+ → \w+)", flat_type) is not None
    # a bilinear map `A →ₗ[R] A →ₗ[R] A` on a catalogue object `A := X args` counts operations in the
    # object's basis `Catalogue.X.basis args`, which takes the arguments of the type
    algebra_total = None
    if total_ops and kind == "bilinear" and not bilinear_total:
        parts = [" ".join(t.split()) for t in re.split(r"→ₗ\[\w+\]", flat_type)]
        head = parts[0].split()
        if len(parts) == 3 and parts[0] == parts[1] == parts[2] and head and \
                re.fullmatch(r"[A-Z][\w']*", head[0]) and all(re.fullmatch(r"[\w']+", a) for a in head[1:]):
            algebra_total = (head[0], head[1:])
    if total_ops and kind in ("bilinear", "linear") and not (bilinear_total or linear_total or algebra_total):
        raise ClaimError(f"{model} {measure} counts operations in coordinates, and {declaration} has type "
                         f"{result_type}, which is not a map between coordinate spaces Fin n → R")
    if model in ("MOD000009", "MOD000011", "MOD000012") and kind != "polynomial" and not (
            bilinear_products or bilinear_total or linear_total or algebra_total):
        raise ClaimError(f"{model} {measure} needs a map given by polynomials, and {declaration} has type "
                         f"{result_type}")
    fields = parse_fields(claim["fields"])
    if (model, measure) == ("MOD000002", "MEAS000002") and fields["ring"] != "field":
        raise ClaimError("border rank is defined over fields, so fields.ring must be field")
    base = mapping["base_ring"]
    base_type = mapping["parameters"].get(base, {}).get("type")
    if base_type == "field" and fields["ring"] != "field":
        raise ClaimError(f"{mapping['id']} is defined over fields, so fields.ring must be field")
    instance = {k: v for k, v in dict(claim.get("instance") or {}).items() if k not in ignore}
    # the scalar ring: the last Type binder followed by a CommRing or Field instance
    ring_index, ring_name, ring_class = None, None, None
    for k, b in enumerate(binders):
        if b.bracket == "(" and TYPE.match(b.type) and len(b.names) == 1:
            for later in binders[k + 1:]:
                m = re.fullmatch(r"(CommRing|Field)\s+" + re.escape(b.names[0]), later.type)
                if later.bracket == "[" and m:
                    ring_index, ring_name, ring_class = k, b.names[0], m.group(1)
    if ring_index is None:
        raise ClaimError(f"cannot find the scalar ring among the arguments of {declaration}")
    if ring_class == "Field" and fields["ring"] != "field":
        raise ClaimError(f"{declaration} is defined over fields, so fields.ring must be field")
    nat_names = [n for b in binders if b.bracket == "(" and b.type == "ℕ" for n in b.names]
    scalar_names = [n for b in binders if b.bracket == "(" and b.type == ring_name for n in b.names]
    # a catalogue parameter whose Lean argument has another name, such as lambda, a Lean keyword
    instance = {(ALIASES.get(k, k) if k not in nat_names + scalar_names else k): v for k, v in instance.items()}
    scalars = {}
    for k, v in instance.items():
        if k in scalar_names and isinstance(v, int) and not isinstance(v, bool):
            scalars[k] = v
            continue
        if k not in nat_names:
            raise ClaimError(f"instance fixes {k}, which is not a ℕ argument of {declaration} "
                             f"(its ℕ arguments are {nat_names})")
        if not isinstance(v, int) or isinstance(v, bool) or v < 0:
            raise ClaimError(f"instance value {k}: {v!r} must be a natural number")
    instance = {k: v for k, v in instance.items() if k not in scalars}
    free = [n for n in nat_names if n not in instance]
    # assemble the binders and the arguments of the map
    out_binders, arguments, assumptions = [], [], []
    ring_word = "Field" if fields["ring"] == "field" else "CommRing"
    extra_instances = []
    concrete = CONCRETE[fields["domain"]][0] if fields["domain"] else None
    if fields["infinite"]:
        extra_instances.append(f"[Infinite {ring_name}]")
    if fields["alg_closed"]:
        extra_instances.append(f"[IsAlgClosed {ring_name}]")
    if fields["odd_finite"]:
        extra_instances.append(f"[Fintype {ring_name}]")
    if fields["characteristic"] is not None:
        p = int(fields["characteristic"])
        extra_instances.append(f"[CharZero {ring_name}]" if p == 0 else f"[CharP {ring_name} {p}]")
    if fields["cardinality"] is not None:
        extra_instances.append(f"[Fintype {ring_name}]")
    for n in fields["invertible"]:
        if isinstance(n, str):
            # an integer expression in the free parameters, cast from ℕ into the ring
            extra_instances.append(f"[Invertible (({lean_value(n, free)} : ℕ) : {ring_name})]")
        else:
            extra_instances.append(f"[Invertible ({int(n)} : {ring_name})]")
    explicit_hyps = []
    if fields["cardinality"] is not None:
        explicit_hyps.append(f"(hcard : Fintype.card {ring_name} = {int(fields['cardinality'])})")
    for p in fields["characteristic_not"]:
        explicit_hyps.append(f"(hchar{int(p)} : ({int(p)} : {ring_name}) ≠ 0)")
    if fields["odd_finite"]:
        explicit_hyps.append(f"(hodd : ringChar {ring_name} ≠ 2)")
    conditions = []
    for text in claim.get("conditions") or []:
        congruence = re.fullmatch(r"\s*([A-Za-z_][\w']*)\s*%\s*(\d+)\s*=\s*(\d+)\s*", str(text))
        if congruence:
            name, modulus, residue = congruence.group(1), int(congruence.group(2)), int(congruence.group(3))
            if name not in free:
                raise ClaimError(f"condition {text!r} names no free ℕ argument")
            conditions.append(f"(h_{name} : {name} % {modulus} = {residue})")
            assumptions.append({"parameter": name, "predicate": "congruent", "value": residue, "modulus": modulus})
            continue
        prime = re.fullmatch(r"\s*([A-Za-z_][\w']*)\s+prime\s*", str(text))
        if prime:
            name = prime.group(1)
            if name not in free:
                raise ClaimError(f"condition {text!r} names no free ℕ argument of the map")
            conditions.append(f"(h_{name} : Nat.Prime {name})")
            assumptions.append({"parameter": name, "predicate": "prime"})
            continue
        injective = re.fullmatch(r"\s*([A-Za-z_][\w']*)\s+injective\s*", str(text))
        if injective:
            # a tuple of distinct entries, such as the positions of a sparse support: a function argument of
            # the map that is one to one
            name = injective.group(1)
            if not any(name in b.names and b.bracket == "(" and "→" in b.type for b in binders):
                raise ClaimError(f"condition {text!r} names no function argument of the map")
            conditions.append(f"(h_{name} : Function.Injective {name})")
            assumptions.append({"parameter": name, "predicate": "injective"})
            continue
        m = re.fullmatch(r"\s*([A-Za-z_][\w']*)\s*(>=|>|!=|<=|=)\s*(-?\d+)\s*", str(text))
        if not m:
            raise ClaimError(f"condition {text!r}: write '<parameter> >= <n>', '<parameter> > <n>' or "
                             "'<parameter> != 0'")
        name, op, n = m.group(1), m.group(2), int(m.group(3))
        if name not in free and not any(name in b.names for b in binders if b.bracket == "(" and
                                        b.type == ring_name):
            raise ClaimError(f"condition {text!r} names no free argument of the map")
        if n < 0 and name in free:
            raise ClaimError(f"condition {text!r} compares a natural number with a negative one")
        lean = {">=": f"{n} ≤ {name}", ">": f"{n} < {name}", "!=": f"{name} ≠ {n}", "<=": f"{name} ≤ {n}",
                "=": f"{name} = {n}"}[op]
        conditions.append(f"(h_{name} : {lean})")
        db = {">=": {"parameter": name, "predicate": "at-least", "value": n},
              ">": {"parameter": name, "predicate": "greater-than", "value": n},
              "!=": ({"parameter": name, "predicate": "nonzero"} if n == 0 else
                     {"parameter": name, "predicate": "not-equal", "value": n}),
              "<=": {"parameter": name, "predicate": "at-most", "value": n},
              "=": {"parameter": name, "predicate": "equal", "value": n}}[op]
        assumptions.append(db)
    variants = [[]]
    if concrete:
        pass
    elif fields["ring"] == "commutative-ring" and ((model, measure) == ("MOD000001", "MEAS000001") or
                                                   bilinear_products):
        variants = [[f"[StrongRankCondition {ring_name}]"], [f"[Nontrivial {ring_name}]"]]
    elif fields["ring"] == "commutative-ring":
        variants = [[], [f"[Nontrivial {ring_name}]"]]
    names = {n: str(v) for n, v in instance.items()}
    # a scalar fixed by the instance is a numeral of the ring wherever a later binder or a basis names it
    for n, v in scalars.items():
        names[n] = f"({v} : {concrete or ring_name})"
    for n, t in subst.items():
        names[n] = t if re.fullmatch(r"[\w'.]+", t) or re.fullmatch(r"\([^()]*\)", t) else f"({t})"
    if concrete:
        names[ring_name] = concrete

    def substitute(text):
        if not names:
            return text
        pattern = r"(?<![\w'.])(" + "|".join(map(re.escape, sorted(names, key=len, reverse=True))) + r")(?![\w'])"
        return re.sub(pattern, lambda m: names[m.group(1)], text)

    for k, b in enumerate(binders):
        if k == ring_index:
            if concrete:
                arguments.append(concrete)
                continue
            out_binders.append(Binder("(", [ring_name], "Type"))
            arguments.append(ring_name)
            continue
        if b.bracket == "[" and re.fullmatch(r"(CommRing|Field)\s+" + re.escape(ring_name), b.type):
            if not concrete:
                out_binders.append("RING-CLASS")
            continue
        if b.names and any(n in subst for n in b.names):
            kept = [n for n in b.names if n not in subst]
            for n in b.names:
                if b.bracket == "(":
                    arguments.append(subst[n] if n in subst else n)
            if kept:
                out_binders.append(Binder(b.bracket, kept, substitute(b.type)))
            continue
        if b.bracket == "[" and subst and re.search(r"(?<![\w'.])(" + "|".join(map(re.escape, subst)) + r")(?![\w'])", b.type):
            text = substitute(b.type)
            if any(text.startswith(c) for c in keep_inst):
                kept_instances.append(text)
                out_binders.append(Binder("[", b.names, text))
            else:
                dropped_instances.append(text)
            continue
        if b.bracket == "(" and b.type == "ℕ":
            kept = [n for n in b.names if n not in instance]
            for n in b.names:
                arguments.append(str(instance[n]) if n in instance else n)
            if kept:
                out_binders.append(Binder("(", kept, "ℕ"))
            continue
        # later binders mention the ring and the ℕ arguments by name: a concrete ring and the instance's
        # numerals replace those names, as they replace the arguments of the map
        if b.bracket == "(" and b.type == ring_name and any(n in scalars for n in b.names):
            # a scalar fixed by the instance is a numeral of the ring
            ring_type = concrete or ring_name
            kept = [n for n in b.names if n not in scalars]
            arguments.extend(f"({scalars[n]} : {ring_type})" if n in scalars else n for n in b.names)
            if kept:
                out_binders.append(Binder("(", kept, substitute(b.type)))
            continue
        out_binders.append(Binder(b.bracket, b.names, substitute(b.type)))
        if b.bracket == "(":
            arguments.extend(b.names)
    term = f"{declaration} " + " ".join(a if re.fullmatch(r"[\w'.]+", a) or re.fullmatch(r"\([^()]*\)", a)
                                        else f"({a})" for a in arguments)
    term = term.strip()
    if bilinear_products:
        term = f"OpenTanuki.bilinearPolynomials ({term})"
    if bilinear_total:
        term = f"OpenTanuki.coordinatePolynomials ({term})"
    if linear_total:
        term = f"OpenTanuki.linearCoordinatePolynomials ({term})"
    if algebra_total:
        basis = " ".join([f"Catalogue.{algebra_total[0]}.basis"] + [substitute(a) for a in algebra_total[1]])
        term = f"OpenTanuki.coordinatePolynomialsIn ({basis}) ({basis}) ({basis}) ({term})"
    quantity = {("MOD000001", "MEAS000001"): "OpenTanuki.bilinearRank",
                ("MOD000002", "MEAS000002"): "OpenTanuki.bilinearBorderRank",
                ("MOD000009", "MEAS000006"): "OpenTanuki.StraightLine.totalComplexity",
                ("MOD000009", "MEAS000003"): "OpenTanuki.StraightLine.multiplicativeComplexity",
                ("MOD000011", "MEAS000006"): "OpenTanuki.StraightLine.totalComplexity"}.get((model, measure))
    if (model, measure) == ("MOD000012", "MEAS000003"):
        # a lower bound on the products of every straight-line program bounds quadratic algorithms too
        quantity = "OpenTanuki.StraightLine.multiplicativeComplexity" if relation == "lower-bound" else \
            "OpenTanuki.StraightLine.quadraticComplexity"
    lhs = f"{quantity} ({term})"
    try:
        value = lean_value(claim["value"], free)
        conclusion = {"lower-bound": f"{value} ≤ {lhs}", "upper-bound": f"{lhs} ≤ {value}",
                      "exact": f"{lhs} = {value}"}[relation]
    except ClaimError:
        # a value with exact division, rounding, or other functions is compared in ℚ, as the database evaluates it
        value = rational_value(claim["value"], free)
        if value is None:
            raise
        cast = f"(({lhs} : ℕ) : ℚ)"
        conclusion = {"lower-bound": f"{value} ≤ {cast}", "upper-bound": f"{cast} ≤ {value}",
                      "exact": f"{cast} = {value}"}[relation]
    statements = []
    headers = []
    all_parts = []
    for variant in variants:
        parts = []
        # an instance that the map's declaration already binds is not repeated
        bound = {b.text() for b in out_binders if b != "RING-CLASS"}
        for b in out_binders:
            if b == "RING-CLASS":
                parts.append(f"[{ring_word} {ring_name}]")
                parts += [x for x in variant + extra_instances if x not in bound]
            else:
                parts.append(b.text())
        parts += explicit_hyps + conditions
        all_parts.append(parts)
        statements.append(("∀ " + " ".join(parts) + ", " if parts else "") + conclusion)
        headers.append("theorem main " + " ".join(parts) + " :\n    " + conclusion + " := by")
    # database fields
    db_assumptions = []
    if concrete:
        pass
    elif fields["ring"] == "field":
        db_assumptions.append({"parameter": base, "predicate": "field"})
    else:
        db_assumptions.append({"parameter": base, "predicate": "nonzero-ring"})
    domain = CONCRETE[fields["domain"]][2] if concrete else None
    if fields["cardinality"] is not None:
        q = int(fields["cardinality"])
        if q not in FINITE_FIELDS:
            raise ClaimError(f"the catalogue has no domain record for the field with {q} elements")
        domain = FINITE_FIELDS[q]
    if fields["characteristic"] is not None:
        db_assumptions.append({"parameter": base, "predicate": "characteristic-equal",
                               "value": int(fields["characteristic"])})
    for p in fields["characteristic_not"]:
        db_assumptions.append({"parameter": base, "predicate": "characteristic-not-equal", "value": int(p)})
    for n in fields["invertible"]:
        # an integer, or an expression in the free parameters such as 2*N
        db_assumptions.append({"parameter": base, "predicate": "invertible",
                               "value": int(n) if not isinstance(n, str) else {"expression": n}})
    db_value = claim["value"]
    if isinstance(db_value, str):
        db_value = {"expression": db_value}
        if claim.get("latex"):
            db_value["latex"] = claim["latex"]
    exp = Expected(statements=statements, header=headers[0], headers=headers, declaration=declaration,
                    module=formal["module"],
                    parameters=instance, assumptions=db_assumptions + assumptions, domain=domain, value=db_value,
                    description=f"{relation} for {model} {measure} of {declaration}")
    exp.dropped_instances = dropped_instances
    exp.kept_instances = kept_instances
    exp.term = term
    exp.parts = all_parts[0]
    exp.conclusion = conclusion
    exp.ring = concrete or ring_name
    first = [" ".join(t.split()) for t in re.split(r"→ₗ\[\w+\]", flat_type)][0]
    exp.algebra_type = substitute(first)
    return exp


# the claim of a recorded result --------------------------------------------------------------------------

DOMAIN_FIELDS = {
    "D000013": {"ring": "field", "domain": "complex"},
    "D000001": {"ring": "field", "domain": "real"},
    "D000015": {"ring": "field", "domain": "rational"},
    "D000002": {"ring": "commutative-ring", "domain": "integers"},
    "D000012": {"ring": "field", "characteristic": 0},
    "D000010": {"ring": "field", "characteristic": 2},
    "D000014": {"ring": "field", "odd_finite": True},
    "D000016": {"ring": "field", "infinite": True},
    **{d: {"ring": "field", "cardinality": q} for q, d in FINITE_FIELDS.items()},
}
CONDITIONS = {"at-least": ">=", "greater-than": ">", "at-most": "<=", "not-equal": "!="}
NATURAL_TYPES = ("positive-integer", "nonnegative-integer", "prime", "odd-prime", "integer")


def _merge(fields, extra, rid):
    for key, value in extra.items():
        if key in fields and fields[key] != value and key != "ring":
            raise ClaimError(f"{rid}: conflicting field conditions {key}={fields[key]!r} and {value!r}")
        fields[key] = value


def claim(record, mapping):
    """The claim that states the record's claim, or ClaimError when its scope has no generated form."""
    rid = record["id"]
    if record.get("constraints"):
        raise ClaimError(f"{rid}: free-text constraints need a reviewer")
    base = mapping.get("base_ring")
    base_type = (mapping.get("parameters") or {}).get(base, {}).get("type")
    fields = {"ring": "field" if base_type == "field" else "commutative-ring"}
    if record.get("domain"):
        if record["domain"] not in DOMAIN_FIELDS:
            raise ClaimError(f"{rid}: no generated form for the domain {record['domain']}")
        _merge(fields, DOMAIN_FIELDS[record["domain"]], rid)
    conditions = []
    equal = {}
    for a in record.get("assumptions") or []:
        name, predicate = a.get("parameter"), a.get("predicate")
        if name == base:
            if predicate == "field":
                fields["ring"] = "field"
            elif predicate == "nonzero-ring":
                fields.setdefault("ring", "commutative-ring")
            elif predicate == "characteristic-equal":
                _merge(fields, {"ring": "field", "characteristic": int(a["value"])}, rid)
                fields["ring"] = "field"
            elif predicate == "characteristic-not-equal":
                fields.setdefault("characteristic_not", []).append(int(a["value"]))
            elif predicate == "invertible" and isinstance(a.get("value"), int):
                fields.setdefault("invertible", []).append(int(a["value"]))
            elif predicate == "equals-domain" and a.get("domain") in DOMAIN_FIELDS:
                _merge(fields, DOMAIN_FIELDS[a["domain"]], rid)
            elif predicate == "algebraically-closed":
                fields["ring"] = "field"
                fields["alg_closed"] = True
            elif predicate == "invertible" and isinstance(a.get("value"), dict) and "expression" in a["value"]:
                fields.setdefault("invertible", []).append(str(a["value"]["expression"]))
            else:
                raise ClaimError(f"{rid}: no generated form for the assumption {a}")
        elif predicate in CONDITIONS and isinstance(a.get("value"), int):
            conditions.append(f"{name} {CONDITIONS[predicate]} {a['value']}")
        elif predicate == "nonzero":
            conditions.append(f"{name} != 0")
        elif predicate == "injective":
            conditions.append(f"{name} injective")
        elif predicate == "prime" and name != base:
            conditions.append(f"{name} prime")
        elif predicate == "equal" and isinstance(a.get("value"), int) and not isinstance(a["value"], bool):
            # a ℕ parameter fixed by an assumption is part of the instance; a scalar one is a hypothesis
            if (mapping.get("parameters") or {}).get(name, {}).get("type") in NATURAL_TYPES:
                equal[name] = a["value"]
            else:
                conditions.append(f"{name} = {a['value']}")
        elif predicate == "congruent" and isinstance(a.get("value"), int) and isinstance(a.get("modulus"), int):
            conditions.append(f"{name} % {a['modulus']} = {a['value']}")
        else:
            raise ClaimError(f"{rid}: no generated form for the assumption {a}")
    value = record.get("value")
    claim = {"map": record["map"], "model": record["model"]["id"], "measure": record["measure"]["id"],
             "relation": record["relation"], "fields": fields,
             "statement": " ".join(str(record.get("statement", "")).split())}
    if isinstance(value, dict):
        claim["value"] = value.get("expression")
        if value.get("latex"):
            claim["latex"] = value["latex"]
    else:
        claim["value"] = value
    params = {**equal, **(record.get("parameters") or {})}
    # a parameter fixed to a named object, such as a group or an ideal, is substituted by its Lean term from
    # tools/literal_terms.py; a Boolean parameter becomes true or false
    literals = {k: v["literal"] for k, v in params.items() if isinstance(v, dict) and isinstance(v.get("literal"), str)}
    booleans = {k: v for k, v in params.items() if isinstance(v, bool)}
    params = {k: v for k, v in params.items() if k not in literals and k not in booleans}
    if literals:
        claim["literals"] = literals
        claim["result"] = rid
    if booleans:
        claim["booleans"] = booleans
    bad = {k: v for k, v in params.items() if not (isinstance(v, int) and not isinstance(v, bool))}
    if bad:
        raise ClaimError(f"{rid}: the instance fixes non-numeral parameters {bad}")
    if params:
        claim["instance"] = dict(params)
    if conditions:
        claim["conditions"] = conditions
    return claim
