"""Test the six fuel-recursive operations on a leanexport Init -- Nat.div ... export."""

import argparse
import json
import math
import operator
import subprocess
import tempfile
from pathlib import Path

OPS = dict(div=lambda x, y: x // y if y else 0, mod=lambda x, y: x % y if y else x,
           gcd=math.gcd, land=operator.and_, lor=operator.or_, xor=operator.xor)
BIG = 2**256 + 2**137 + 37


class Export:
    def __init__(self, source):
        self.rows = [json.loads(line) for line in source.read_text().splitlines()]
        names = {0: ""}
        for row in self.rows:
            if "in" in row:
                part = row.get("str", row.get("num"))
                names[row["in"]] = (names[part["pre"]] + "." + str(part.get("str", part.get("i")))).lstrip(".")
        self.names = {v: k for k, v in names.items()}
        self.defs = {names[r["def"]["name"]]: r["def"] for r in self.rows if "def" in r}
        self.expr = {r["ie"]: r for r in self.rows if "ie" in r}
        self.next_name = max(names) + 1
        self.next_expr = max(self.expr) + 1

    def emit(self, **node):
        idx = self.next_expr
        self.next_expr += 1
        self.rows.append(dict(ie=idx, **node))
        return idx

    def const(self, name, *levels):
        return self.emit(const={"name": self.names[name], "us": levels})

    def apply(self, head, *args):
        for arg in args:
            head = self.emit(app={"fn": head, "arg": arg})
        return head

    def claims(self, bad=False):
        """Assert literal equalities via Eq.refl. Perturb one answer per operation in the negative control."""
        level = next(r["il"] for r in self.rows if r.get("succ") == 0)
        nat = self.const("Nat")
        eq = self.apply(self.const("Eq", level), nat)
        refl = self.apply(self.const("Eq.refl", level), nat)
        inputs = [(BIG, 13)] if bad else [(0, 0), (0, 29), (51, 0), (7, 13), (BIG, 13), (BIG, BIG - 10)]
        for op, fn in OPS.items():
            head = self.const("Nat." + op)
            for i, (x, y) in enumerate(inputs):
                lhs = self.apply(head, self.emit(natVal=str(x)), self.emit(natVal=str(y)))
                rhs = self.emit(natVal=str(fn(x, y) + int(bad)))
                n = self.next_name
                self.next_name += 1
                self.rows.append({"in": n, "str": {"pre": 0, "str": f"test_{op}_{i}"}})
                self.rows.append({"thm": {"name": n, "all": [n], "levelParams": [],
                                          "type": self.apply(eq, lhs, rhs), "value": self.apply(refl, lhs)}})

    def reachability(self):
        """Reduce the nested remainder in the first nontrivial Bench.random neighbour."""
        level = next(r["il"] for r in self.rows if r.get("succ") == 0)
        nat = self.const("Nat")
        mod = self.const("Nat.mod")
        x = self.emit(natVal=str(1103515245 + 12345))
        first = self.apply(mod, x, self.emit(natVal=str(2**31)))
        lhs = self.apply(mod, first, self.emit(natVal="100"))
        ty = self.apply(self.const("Eq", level), nat, lhs, self.emit(natVal="90"))
        proof = self.apply(self.const("Eq.refl", level), nat, lhs)
        name = self.next_name
        self.next_name += 1
        self.rows.append({"in": name, "str": {"pre": 0, "str": "test_reach_mod"}})
        self.rows.append({"thm": {"name": name, "all": [name], "levelParams": [], "type": ty, "value": proof}})

    def replace_body(self, name, transform):
        """Insert fresh expression nodes just before the affected definition."""
        definition = self.defs[name]
        pos = next(i for i, r in enumerate(self.rows) if r.get("def") is definition)
        tail = self.rows[pos:]
        del self.rows[pos:]
        definition["value"] = transform(definition)
        self.rows.extend(tail)

    def beta(self, definition):
        var = self.emit(bvar=0)
        ident = self.emit(lam={"name": 0, "type": definition["type"], "body": var, "binderInfo": "default"})
        return self.apply(ident, definition["value"])

    def first(self, definition):
        """Replace a function of any arity by its first argument, preserving its telescope."""
        binders = []
        expr = self.expr[definition["type"]]
        while "forallE" in expr:
            binders.append(expr["forallE"])
            expr = self.expr[binders[-1]["body"]]
        body = self.emit(bvar=len(binders) - 1)
        for binder in reversed(binders):
            body = self.emit(lam=dict(binder, body=body))
        return body

    def write(self, path):
        path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in self.rows))


def change_step(data, op):
    """Keep the original entry wrapper while corrupting the inner recursion."""
    if op == "mod":
        # Nat.div and Nat.modCore have the same step type in this export.
        data.defs["Nat.modCore.go._f"]["value"] = data.defs["Nat.div.go._f"]["value"]
    elif op == "gcd":
        # In WellFounded.Nat.fix, replace the step by fun state recur => 0.
        def always_zero(definition):
            call = data.expr[definition["value"]]["app"]
            outer = data.expr[call["arg"]]["lam"]
            inner = data.expr[outer["body"]]["lam"]
            step = data.emit(lam=dict(inner, body=data.emit(natVal="0")))
            return data.apply(call["fn"], data.emit(lam=dict(outer, body=step)))

        data.replace_body("Nat.gcd._unary", always_zero)


def generate(source, directory, mutations=True):
    expected = {}

    def save(case, data, disabled=(), bad=0):
        path = directory / (case + ".ndjson")
        data.write(path)
        expected[path.name] = (bad, set(OPS).difference(disabled))

    data = Export(source)
    data.claims()
    data.reachability()
    save("large", data)
    data = Export(source)
    data.claims(bad=True)
    save("wrong", data, bad=len(OPS))
    if mutations:
        data = Export(source)
        for op in OPS:
            data.replace_body("Nat." + op, data.beta)
        save("beta", data)
        data = Export(source)
        helpers = ["Nat.div.go", "Nat.modCore.go", "Nat.gcd._unary", "Nat.bitwise._unary"]
        for helper in helpers:
            next(r for r in data.rows if r.get("in") == data.names[helper])["str"]["str"] += "_renamed"
        save("rename", data)
        for op, name in dict(div="Nat.div.go", mod="Nat.modCore.go._f", gcd="Nat.gcd._unary",
                             land="Nat.land", lor="Bool.or", xor="Nat.xor").items():
            data = Export(source)
            if op in ("mod", "gcd"):
                change_step(data, op)
            elif op == "land":
                # Change only the function argument, keeping Bool.and and its proofs intact.
                def wrong_and(definition):
                    fn = data.expr[definition["value"]]["app"]["fn"]
                    return data.apply(fn, data.first(data.defs["Bool.and"]))

                data.replace_body(name, wrong_and)
            elif op == "xor":
                # Same zero boundaries as xor, different result only for the (1, 1) low bits.
                data.defs[name]["value"] = data.defs["Nat.lor"]["value"]
            else:
                data.replace_body(name, data.first)
            # Stop at the affected operation to avoid testing unrelated downstream proofs.
            target = data.defs["Nat." + op]
            index = next(i for i, row in enumerate(data.rows) if row.get("def") is target)
            data.rows = data.rows[:index + 1]
            present = {r["def"]["name"] for r in data.rows if "def" in r}
            missing = {s for s in OPS if data.names["Nat." + s] not in present}
            save("change-" + name, data, missing | {op})
    return expected


def run(source, directory, mutations):
    cases = generate(source, directory, mutations)
    command = ["sbcl", "--dynamic-space-size", "4GB", "--control-stack-size", "64MB", "--script",
               "tests/nat-rules.lisp", *(str(directory / name) for name in cases)]
    proc = subprocess.run(command, capture_output=True, text=True, timeout=90)
    for line in proc.stdout.splitlines():
        if line.startswith("RESULT "):
            _, case, _, bad, _, *names = line.split()
            got = (int(bad), set(names[0].split(",")) if names else set())
            expected = cases.pop(case)
            if got != expected:
                raise AssertionError((source, case, got, expected, proc.stderr[-1800:]))
            print(source.name, case, "PASS")
    errors = [line.split(":")[1].strip() for line in proc.stderr.splitlines() if line.startswith("error:")]
    if cases or proc.returncode != 1 or sorted(errors) != sorted(f"test_{op}_0" for op in OPS):
        raise AssertionError((cases, errors, proc.stderr[-1800:]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, nargs="+")
    parser.add_argument("--claims-only", action="store_true", help="avoid mutations of specific Lean 4.36 helpers")
    args = parser.parse_args()
    for source in args.export:
        with tempfile.TemporaryDirectory() as tmp:
            run(source, Path(tmp), not args.claims_only)
