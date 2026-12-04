#!/usr/bin/env python3
"""Soundness smoke test: corrupt one declaration of a valid NDJSON prefix
and require the checker to reject exactly that declaration.

usage: mutate.py CHECKER INPUT.ndjson WORKDIR [N]
"""
import json, random, subprocess, sys, os

checker, src, work = sys.argv[1], sys.argv[2], sys.argv[3]
n = int(sys.argv[4]) if len(sys.argv) > 4 else 20
random.seed(1)
lines = open(src, encoding="utf-8").read().splitlines()
decl_idx = [i for i, l in enumerate(lines) if l.startswith(('{"thm"', '{"def"', '{"inductive"'))]
names = {}
for l in lines:
    if l.startswith('{"in"'):
        o = json.loads(l); names[o["in"]] = o

def name_str(i):
    parts = []
    while i:
        o = names[i]
        if "str" in o: parts.append(o["str"]["str"]); i = o["str"]["pre"]
        else: parts.append(str(o["num"]["i"])); i = o["num"]["pre"]
    return ".".join(reversed(parts))

def mutate(o, i):
    earlier = [j for j in decl_idx if j < i] or decl_idx[:1]
    k = next(iter(o)); v = o[k]
    if k in ("thm", "def"):
        # swap the value with the value of another declaration of a different type
        while True:
            j = random.choice(earlier)
            o2 = json.loads(lines[j]); k2 = next(iter(o2))
            if k2 in ("thm", "def") and o2[k2]["type"] != v["type"]:
                v["value"] = o2[k2]["value"]; return name_str(v["name"]), "swap value"
    else:
        recs = v["recs"]
        r = random.choice(recs)
        if r["rules"] and random.random() < 0.5:
            rule = random.choice(r["rules"])
            j = random.choice(earlier)
            o2 = json.loads(lines[j]); k2 = next(iter(o2))
            rule["rhs"] = o2[k2]["type"] if k2 != "inductive" else o2[k2]["recs"][0]["type"]
            return name_str(v["types"][0]["name"]), "rule rhs"
        if random.random() < 0.5: r["k"] = not r["k"]
        else: r["numMinors"] = r["numMinors"] + 1
        return name_str(v["types"][0]["name"]), "rec metadata"

fails = 0
for t in range(n):
    i = random.choice(decl_idx)
    o = json.loads(lines[i])
    if i == decl_idx[0]: continue
    who, how = mutate(o, i)
    out = list(lines); out[i] = json.dumps(o, ensure_ascii=False, separators=(",", ":"))
    path = os.path.join(work, "mut.ndjson")
    open(path, "w", encoding="utf-8").write("\n".join(out[: i + 1]) + "\n")
    p = subprocess.run([checker, path], capture_output=True, text=True)
    errs = [l for l in p.stderr.splitlines() if l.startswith("error:")]
    ok = p.returncode == 1 and len(errs) == 1 and errs[0].startswith("error: " + who + ":")
    if not ok:
        fails += 1
    print(("PASS" if ok else "FAIL"), how, who, "|", (errs[0][:120] if errs else p.stderr.strip()[-200:]))
print(f"{n - fails}/{n} mutations rejected as expected")
sys.exit(1 if fails else 0)
