"""Build navigation links from a validated catalogue without changing its records."""

from collections import defaultdict

from .assessments import occurrences


def realization_links(records):
    """Return forward IDs and sorted reverse lists keyed by catalogue ID.

    Resolve each step in dependency order, independent of the order of the files.
    Only actual measurements link a kernel to a benchmark.
    """
    links = defaultdict(dict)
    reverse = defaultdict(lambda: defaultdict(set))

    def rows(prefix):
        for key, item in records.items():
            if isinstance(key, str) and key.startswith(prefix) and key[len(prefix):].isdigit():
                yield key, item

    def connect(key, collection, other):
        reverse[key][collection].add(other)

    def support(project, subject):
        collection = "maps" if subject.startswith("M") else "objects"
        connect(project, collection, subject)
        connect(subject, "software", project)
        if collection == "maps":
            for obj in reverse[subject]["objects"]:
                support(project, obj)

    for key, mapping in rows("M"):
        objects = set(mapping.get("objects", ()))
        objects.update(s["object"] for s in occurrences(mapping) if "object" in s)
        for obj in objects:
            connect(key, "objects", obj)
            connect(obj, "maps", key)

    for key, project in rows("S"):
        for kind in ("map", "object"):
            for entry in project.get("supports", {}).get(kind + "s", []):
                support(key, entry[kind])

    for key, algorithm in rows("A"):
        links[key]["map"] = algorithm["map"]
        connect(algorithm["map"], "algorithms", key)

    for prefix, collection in (("C", "circuits"), ("I", "implementations"), ("K", "kernels")):
        for key, item in rows(prefix):
            circuit = item.get("circuit")
            algorithm = records[circuit]["algorithm"] if prefix == "K" else item["algorithm"]
            mapping = records[algorithm]["map"]
            links[key].update(algorithm=algorithm, map=mapping)
            connect(mapping, collection, key)
            connect(algorithm, collection, key)
            if circuit:
                links[key]["circuit"] = circuit
                connect(circuit, collection, key)
            if prefix == "K":
                impl = item["implementation"]
                links[key]["implementation"] = impl
                connect(impl, "kernels", key)
                if "fallback" in item:
                    other = item["fallback"]["circuit"]
                    links[key]["fallback_circuit"] = other
                    connect(other, "fallback_for", key)
            if prefix != "C":
                impl = records[item["implementation"]] if prefix == "K" else item
                if "software" in impl:
                    project = impl["software"]
                    links[key]["software"] = project
                    connect(project, collection, key)
                    support(project, mapping)

    for key, study in rows("B"):
        links[key]["map"] = study["map"]
        connect(study["map"], "benchmarks", key)
        for participant in study["implementations"].values():
            impl = participant["id"]
            kernel = participant.get("kernel")
            connect(key, "implementations", impl)
            if kernel:
                connect(key, "kernels", kernel)
                connect(kernel, "benchmarks", key)
            connect(impl, "benchmarks", key)
            connect(links[impl]["algorithm"], "benchmarks", key)
            circuit = links[kernel or impl].get("circuit")
            if circuit:
                connect(circuit, "benchmarks", key)
            if "software" in links[impl]:
                connect(links[impl]["software"], "benchmarks", key)

    for key, fields in reverse.items():
        links[key].update({field: sorted(ids) for field, ids in fields.items()})
    return dict(links)
