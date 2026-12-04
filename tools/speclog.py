#!/usr/bin/env python3
"""Summarize the speculation logs written with CLEAN_SPECLOG=FILE build/clean -j 1 EXPORT.

usage: speclog.py NAME=LOG [NAME=LOG ...]

A trial is a cheap but incomplete test tried before the complete path (see
src/speculation.lisp).  Each log line counts the trials of one trial point,
head constant and nesting.  Nested trials run inside another trial, so only
outermost trials add up to time; nested ones are reported separately.

The upper bound assumes that skipping a failed trial saves its whole time and
that the fallback path costs the same afterwards.  Failed trials also fill
caches, so the real saving is smaller.
"""
import collections, json, re, sys


def load(path):
    rows = []
    summary = None
    with open(path) as f:
        for line in f:
            r = json.loads(line)
            if r.get("summary"):
                summary = r
            else:
                rows.append(r)
    return summary, rows


def hint_class(h):
    if h is None:
        return "none"
    if isinstance(h, str):
        return h
    for lo, hi in ((0, 0), (1, 2), (3, 5), (6, 10), (11, 20), (21, 50)):
        if lo <= h <= hi:
            return f"h{lo}-{hi}"
    return "h51+"


def shape(name):
    if name is None:
        return "none"
    last = name.rsplit(".", 1)[-1]
    if re.match(r"inst[A-Z]", last) or last.startswith("inst"):
        return "instance"
    for pat, tag in (("match_", "match"), ("proof_", "proof"), ("_private", "private"),
                     ("_aux", "aux"), ("_eq_", "eqn"), ("_sunfold", "unfold"), ("_unsafe_rec", "unsafe")):
        if pat in name:
            return tag
    if last in ("rec", "casesOn", "recOn", "brecOn", "below", "binductionOn", "noConfusion",
                "noConfusionType", "ibelow", "mk"):
        return last
    if last[:1].isupper():
        return "Upper"
    return "lower"


def root(name):
    return "none" if name is None else name.split(".", 1)[0]


def pct(a, b):
    return 100.0 * a / b if b else 0.0


def table(title, header, rows):
    print(f"\n## {title}\n")
    print("| " + " | ".join(header) + " |")
    print("| " + " | ".join("---" if i == 0 else "---:" for i in range(len(header))) + " |")
    for r in rows:
        print("| " + " | ".join(str(x) for x in r) + " |")


def group(rows, keyf):
    g = collections.defaultdict(lambda: collections.Counter())
    for r in rows:
        c = g[keyf(r)]
        for k in ("tries", "wins", "exhausted", "win_ns", "loss_ns", "win_calls", "loss_calls"):
            c[k] += r[k]
    return g


def report_package(name, summary, rows):
    check = summary["check_ns"]
    outer = [r for r in rows if not r["nested"]]
    nested = [r for r in rows if r["nested"]]
    tw = sum(r["win_ns"] for r in outer)
    tl = sum(r["loss_ns"] for r in outer)
    print(f"\n# {name}\n")
    print(f"check {check / 1e9:.2f} s, {summary['declarations']} declarations, "
          f"{summary['calls']} is-def-eq-core calls, dropped {summary.get('dropped', 0)}, "
          f"retries {summary.get('retries', 0)}")
    print(f"outermost trials: {tw / 1e9:.2f} s successful ({pct(tw, check):.1f}%), "
          f"{tl / 1e9:.2f} s failed ({pct(tl, check):.1f}% of check = upper bound)")

    def point_rows(rs):
        out = []
        for p, c in sorted(group(rs, lambda r: r["point"]).items(), key=lambda kv: -kv[1]["loss_ns"]):
            losses = c["tries"] - c["wins"]
            out.append((p, c["tries"], f"{pct(c['wins'], c['tries']):.1f}%", c["exhausted"],
                        f"{c['win_ns'] / max(c['wins'], 1) / 1e3:.1f}",
                        f"{c['loss_ns'] / max(losses, 1) / 1e3:.1f}",
                        f"{pct(c['loss_ns'], check):.2f}%"))
        return out

    hdr = ["point", "tries", "success", "out of fuel", "µs/success", "µs/failure", "failed time / check"]
    table(f"{name}: outermost trials by point", hdr, point_rows(outer))
    table(f"{name}: nested trials by point (time included above)", hdr, point_rows(nested))

    # Static per (point, head) policies.
    keys = group(outer, lambda r: (r["point"], r["head"]))
    rows_pol = []
    for label, pred in (("never succeeds", lambda c: c["wins"] == 0),
                        ("success < 1%", lambda c: c["wins"] < 0.01 * c["tries"]),
                        ("success < 5%", lambda c: c["wins"] < 0.05 * c["tries"]),
                        ("success < 20%", lambda c: c["wins"] < 0.20 * c["tries"])):
        sel = [c for c in keys.values() if pred(c)]
        rows_pol.append((label, len(sel), f"{pct(sum(c['loss_ns'] for c in sel), check):.2f}%",
                         sum(c["wins"] for c in sel),
                         f"{pct(sum(c['win_ns'] for c in sel), check):.2f}%"))
    table(f"{name}: skip every trial of a (point, head) pair",
          ["rule (known in hindsight)", "pairs", "failed time saved / check", "successes lost",
           "their time / check"], rows_pol)

    # Concentration of the failed time.
    losses = sorted((c["loss_ns"] for c in keys.values()), reverse=True)
    conc = []
    for k in (10, 100, 1000, 10000):
        conc.append((k, f"{pct(sum(losses[:k]), tl):.1f}%"))
    table(f"{name}: share of failed outermost time in the top pairs ({len(keys)} pairs)",
          ["top pairs", "share"], conc)

    top = sorted(keys.items(), key=lambda kv: -kv[1]["loss_ns"])[:15]
    table(f"{name}: pairs with the most failed time",
          ["point", "head", "tries", "success", "failed time / check"],
          [(p, h, c["tries"], f"{pct(c['wins'], c['tries']):.1f}%", f"{pct(c['loss_ns'], check):.2f}%")
           for (p, h), c in top])

    # Structural features.
    for fname, f in (("hints", lambda r: (r["point"], hint_class(r["hints"]))),
                     ("name shape", lambda r: (r["point"], shape(r["head"]))),
                     ("kind", lambda r: (r["point"], r["kind"] or "none"))):
        g = group(outer, f)
        items = sorted(g.items(), key=lambda kv: -kv[1]["loss_ns"])[:16]
        table(f"{name}: outermost trials by point and {fname}",
              ["point", fname, "tries", "success", "failed time / check"],
              [(k[0], k[1], c["tries"], f"{pct(c['wins'], c['tries']):.1f}%", f"{pct(c['loss_ns'], check):.2f}%")
               for k, c in items])
    return keys, check


def transfer(train_name, train_keys, test_name, test_keys, test_check):
    """Skip the pairs that never succeeded in TRAIN (at least 3 tries) when checking TEST."""
    policy = {k for k, c in train_keys.items() if c["wins"] == 0 and c["tries"] >= 3}
    saved = sum(c["loss_ns"] for k, c in test_keys.items() if k in policy)
    lost = sum(c["wins"] for k, c in test_keys.items() if k in policy)
    lost_ns = sum(c["win_ns"] for k, c in test_keys.items() if k in policy)
    seen = sum(c["loss_ns"] for k, c in test_keys.items() if k in train_keys)
    total = sum(c["loss_ns"] for c in test_keys.values())
    return (train_name, test_name, len(policy), f"{pct(saved, test_check):.2f}%", lost,
            f"{pct(lost_ns, test_check):.2f}%", f"{pct(seen, total):.1f}%")


def main():
    pkgs = []
    for arg in sys.argv[1:]:
        name, path = arg.split("=", 1)
        summary, rows = load(path)
        keys, check = report_package(name, summary, rows)
        pkgs.append((name, keys, check))
    if len(pkgs) > 1:
        out = []
        for a in pkgs:
            for b in pkgs:
                if a[0] != b[0]:
                    out.append(transfer(a[0], a[1], b[0], b[1], b[2]))
        table("Transfer: skip the pairs that never succeeded (≥ 3 tries) in another package",
              ["profile from", "applied to", "pairs", "failed time saved / check", "successes lost",
               "their time / check", "failed time on pairs seen in profile"], out)


if __name__ == "__main__":
    main()
