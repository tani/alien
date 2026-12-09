"""Generate the native Nat reference from a trusted Lean Init NDJSON export."""

import argparse
import json
from pathlib import Path
from textwrap import fill


OPERATIONS = (
    "add", "sub", "mul", "div", "mod", "gcd", "beq", "ble", "land", "lor",
    "xor", "shiftLeft", "shiftRight", "pow",
)
GROUPS = ("types", "ctors", "recs")
DECLARATIONS = ("def", "thm", "axiom", "opaque", "quot", "inductive")
NAME_FIELDS = {"name", "pre", "param", "induct", "ctor", "typeName"}
NAME_LISTS = {"all", "ctors", "levelParams"}
EXPR_FIELDS = {"fn", "arg", "type", "body", "value", "rhs", "expr", "struct"}


def declaration_members(row):
    kind, declaration = next(iter(row.items()))
    if kind == "inductive":
        return [part for group in GROUPS for part in declaration[group]]
    return [declaration]


def remap_record(value, name, level, expr, key=None):
    """Rewrite references using the maps for the three export ID spaces."""
    if isinstance(value, dict):
        return {field: remap_record(item, name, level, expr, field) for field, item in value.items()}
    if isinstance(value, list):
        if key in ("max", "imax", "us"):
            return [level(item) for item in value]
        if key in NAME_LISTS and all(isinstance(item, int) for item in value):
            return [name(item) for item in value]
        return [remap_record(item, name, level, expr) for item in value]
    if key in NAME_FIELDS:
        return name(value)
    if key in ("sort", "succ"):
        return level(value)
    if key in EXPR_FIELDS:
        return expr(value)
    return value


class Export:
    def __init__(self, path):
        self.names = {0: None}
        self.levels = {0: None}
        self.exprs = {}
        self.declarations = {}
        self.labels = {0: ()}
        self.records = []
        self.pending = {("Nat", op) for op in OPERATIONS}
        with path.open(encoding="utf-8") as source:
            for line in source:
                self.read_record(json.loads(line))
                if not self.pending:
                    break

    def read_record(self, row):
        if "meta" in row:
            self.version = row["meta"]["lean"]["version"]
            return
        if "in" in row:
            index = row["in"]
            data = row.get("str", row.get("num"))
            self.labels[index] = (*self.labels[data["pre"]], data.get("str", data.get("i")))
            self.names[index] = len(self.records)
        elif "il" in row:
            self.levels[row["il"]] = len(self.records)
        elif "ie" in row:
            self.exprs[row["ie"]] = len(self.records)
        elif next(iter(row)) in DECLARATIONS:
            if "thm" in row or "opaque" in row:
                (declaration,) = declaration_members(row)
                declaration["value"] = declaration["type"]
            for declaration in declaration_members(row):
                self.declarations[declaration["name"]] = len(self.records)
                self.pending.discard(self.labels[declaration["name"]])
        self.records.append(row)

    def dependencies(self, root):
        """Find all declaration and table records needed to compare ROOT."""
        rows = set()
        declarations = set()

        def include(index):
            if index is not None and index not in rows:
                rows.add(index)
                row = self.records[index]
                if "ie" in row and "const" in row:
                    include_declaration(row["const"]["name"])
                if "ie" in row and "proj" in row:
                    include_declaration(row["proj"]["typeName"])
                remap_record(row, name, level, expr)

        def include_declaration(index):
            if index not in declarations:
                position = self.declarations[index]
                declarations.update(item["name"] for item in declaration_members(self.records[position]))
                include(position)

        def name(index):
            include(self.names[index])

        def level(index):
            include(self.levels[index])

        def expr(index):
            include(self.exprs[index])

        include_declaration(root)
        return rows, declarations

    def generate(self):
        labels = {label: index for index, label in self.labels.items()}
        dependencies = []
        keep = set()
        for operation in OPERATIONS:
            root = labels["Nat", operation]
            rows, declarations = self.dependencies(root)
            keep.update(rows)
            dependencies.append((root, sorted(declarations - {root})))

        rows = [self.records[index] for index in sorted(keep)]
        names = {0: 0}
        levels = {0: 0}
        exprs = {}
        for row in rows:
            for key, indices in (("in", names), ("il", levels), ("ie", exprs)):
                if key in row:
                    indices[row[key]] = len(indices)
        records = []
        for row in rows:
            mapped = remap_record(row, names.__getitem__, levels.__getitem__, exprs.__getitem__)
            for key, indices in (("in", names), ("il", levels), ("ie", exprs)):
                if key in row:
                    mapped[key] = indices[row[key]]
            records.append(json.dumps(mapped, ensure_ascii=False, separators=(",", ":")))
        return "\n".join(records), [(names[root], [names[n] for n in deps]) for root, deps in dependencies]


def lisp_string_parts(records):
    """Escape the NDJSON without exceeding the Lisp source line limit."""
    parts = []
    current = ""
    for char in records + "\n":
        escaped = "\\" + char if char in ('"', "\\") else char
        if len(current) + len(escaped) > 108:
            parts.append(current)
            current = ""
        current += escaped
        if char == "\n":
            parts.append(current)
            current = ""
    return "\n".join(f'       "{part}"' for part in parts)


def lisp_snapshot(export):
    records, dependencies = export.generate()
    bundles = "\n".join(
        fill("(" + " ".join(map(str, (root, *deps))) + ")", width=116,
             initial_indent="      ", subsequent_indent="       ")
        for root, deps in dependencies
    )
    return (f"    ;; Lean {export.version}\n"
            "    (#.(concatenate 'string\n"
            f"{lisp_string_parts(records)})\n{bundles})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("init", type=Path, nargs="+", help="trusted outputs of leanexport Init")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    snapshots = "\n".join(lisp_snapshot(Export(path)) for path in args.init)
    args.output.write_text(
        ";;; Generated by tools/nat-reference.py from trusted Lean Init exports.\n"
        ";;; Reference definitions come from Lean (Apache-2.0, https://github.com/leanprover/lean4).\n"
        ";;; See LEAN-LICENSE in this directory.\n"
        "(defpackage #:alien/src/io/nat-reference\n"
        "  (:use #:common-lisp)\n"
        "  (:export #:*nat-reference-snapshots*))\n\n"
        "(in-package #:alien/src/io/nat-reference)\n\n"
        f"(defparameter *nat-reference-snapshots*\n  '(\n{snapshots}))\n",
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()
