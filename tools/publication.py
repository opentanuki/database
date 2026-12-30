"""Publication policy for catalogue results and theorem attestations."""

from collections import defaultdict
import json
import re

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def pinned(revision):
    return isinstance(revision, str) and bool(re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", revision))


def active(record):
    return record.get("lifecycle", {}).get("status", "active") == "active"


def accepted_formalizations(references):
    """The outside formalizations that the maintainers accept as verified, by reference ID, with the pinned
    revision at which their own registry or authors machine-checked them (the reference's acceptance field)."""
    accepted = {}
    for key, reference in references.items():
        revision = (reference.get("repository") or {}).get("revision")
        if (isinstance(reference, dict) and active(reference) and reference.get("type") == "formalization"
                and (reference.get("acceptance") or {}).get("status") == "accepted" and pinned(revision)):
            accepted[key] = revision
    return accepted


def accepted_citation(citation, accepted):
    """Whether a citation names a declaration of an accepted formalization at its accepted revision."""
    reference = citation.get("reference")
    revision = citation.get("revision", (accepted or {}).get(reference))
    return bool(accepted) and reference in accepted and revision == accepted[reference] \
        and bool(citation.get("declaration"))


def target_id(target):
    return next((target[name] for name in ("result", "algorithm", "circuit", "implementation") if name in target), None)


def passed_targets(verification):
    """Yield targets whose latest recorded outcome covers the complete claim."""
    source = verification.get("source", {})
    if (not active(verification) or verification.get("method") != "proof-assistant"
            or verification.get("checker", {}).get("name", "").lower() != "lean"
            or not source.get("reference") or not pinned(source.get("revision"))):
        return
    multiple = "targets" in verification
    for target in verification.get("targets", [verification.get("target", {})]):
        key = target_id(target)
        scope = target.get("scope", verification.get("scope", {}))
        path = target.get("path", source.get("path"))
        declaration = target.get("declaration", source.get("declaration"))
        statement = target.get("formal_statement", verification.get("formalization", {}).get("statement"))
        if (not (key and path and declaration and statement) or scope.get("coverage") != "full"
                or not scope.get("statement") or not scope.get("correspondence")):
            continue
        for run in reversed(verification.get("runs", [])):
            outcome = run.get("outcomes", {}).get(key) if multiple else run
            if outcome and "outcome" in outcome:
                if outcome["outcome"] == "passed" and not set(outcome.get("observed_axioms", [])) - ALLOWED_AXIOMS:
                    yield key, (source["reference"], source["revision"], path, declaration)
                break


def release_results(results, verifications, *, passed=None, known=(), accepted=None):
    """Return established results with an exact match between the citation and the audit, or whose formalization
    citation names a declaration of an accepted outside formalization (accepted_formalizations)."""
    if passed is None:
        passed = defaultdict(lambda: defaultdict(set))
    for verification in verifications:
        for target, proof in passed_targets(verification):
            passed[target][proof].add(verification["id"])
    visible = {}
    for result in results:
        if (not active(result) or result.get("status") != "established" or result.get("review") != "accepted"):
            continue
        identifiers = set()
        outside = False
        key = result["id"]
        for evidence in result.get("evidence", []):
            if evidence.get("role") == "formalization":
                citation = evidence.get("citation", {})
                proof = tuple(citation.get(name) for name in ("reference", "revision", "path", "declaration"))
                identifiers.update(passed[key].get(proof, ()))
                outside = outside or accepted_citation(citation, accepted)
        if identifiers or outside:
            evidence = [item for item in result["evidence"] if item.get("role") != "verification"
                        or item.get("verification") in identifiers]
            linked = {item.get("verification") for item in evidence}
            evidence += [{"role": "verification", "verification": v} for v in sorted(identifiers - linked)]
            visible[key] = dict(result, evidence=evidence)
    while True:
        removed = [key for key, result in visible.items()
                   if any(dependency not in visible and dependency not in known for dependency in result.get("dependencies", []))]
        if not removed:
            return visible
        for key in removed:
            del visible[key]


def proof_graph_nodes(root, require_built=False):
    nodes = {}
    for path in sorted((root / "graphs").glob("*/manifest.json")):
        slug = path.parent.name
        if require_built and not (root / "build" / slug / "index.html").is_file():
            continue
        graph = json.loads(path.read_bytes())
        if not pinned(graph.get("lean", {}).get("repository", {}).get("rev")):
            continue
        for node in graph.get("nodes", []):
            if node.get("statement") and not node.get("assumed") and node.get("status", "proved") == "proved":
                nodes[slug, node["id"]] = node
    return nodes


def property_verified(proof, key, references, nodes, attestations):
    if "graph" in proof:
        node = nodes.get((proof["graph"], proof["node"]))
        return bool(node and (not node.get("catalogue") or key in node["catalogue"]))
    reference = references.get(proof.get("reference"), {})
    revision = reference.get("repository", {}).get("revision")
    if accepted_citation(proof, accepted_formalizations({proof.get("reference"): reference})):
        return True
    return pinned(revision) and (proof.get("reference"), revision, proof.get("declaration"), key) in attestations


def checked_attestations(receipts):
    return {(item["reference"], item["revision"], item["declaration"], item["target"]) for item in receipts
            if item.get("outcome") == "passed" and pinned(item.get("revision")) and item.get("correspondence")
            and not set(item.get("observed_axioms", [])) - ALLOWED_AXIOMS}


def theorem_verified(theorem, attestations, accepted=None):
    return active(theorem) and any(
        (citation.get("reference"), citation.get("revision"), citation.get("declaration"), theorem["id"]) in attestations
        or accepted_citation(citation, accepted)
        for evidence in theorem.get("evidence", []) if evidence.get("role") == "formalization"
        for citation in (evidence.get("citation", {}),)
    )
