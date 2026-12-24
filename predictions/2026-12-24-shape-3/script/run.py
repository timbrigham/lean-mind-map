"""Prediction run 3: run the selection and make the masked sheet and the key (RULE.md).

    python run.py OUTDIR MODULE [MODULE ...]

Run it with LEAN_PATH set so that `lean` finds the source modules. If a module `Run3Match` is on the
path, its iffs are used in step 3. Prints counts and hashes only.
"""
import hashlib, json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
LIMIT, MINIMUM = 24, 8
# Words that Lean's own syntax or the masking prints.
KEYWORDS = """fun let have match with if then else do return Type Prop Sort max imax text proof
    true false in at from show by forall exists""".split()


def sha(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


TOKENS = """open Lean in
run_meta do
  let ts := (Parser.getTokenTable (← getEnv)).values
  IO.FS.writeFile "tokens.json" (toJson ts).compress
"""


def lean(out, name):
    r = subprocess.run([os.environ.get("LEAN", "lean"), name], cwd=out, capture_output=True,
                       text=True, encoding="utf-8")
    if r.returncode:
        # The message may quote the source, so it goes to a file and is not printed.
        open(os.path.join(out, "error.txt"), "w", encoding="utf-8").write(r.stdout + r.stderr)
        sys.exit("lean failed; the message is in error.txt")


def unknown_words(code, names, tokens):
    """The words in `code` that come neither from a library name or token, nor from the masking. A
    library token without ASCII letters, such as the postfix `ᶜ`, may be attached to a masked label or
    variable."""
    word = r"[^\W\d][\w'!?]*"
    known = {p for n in names for p in re.split(r"[.«»]", n)} | set(KEYWORDS)
    known |= {w for t in tokens for w in re.findall(word, t)}

    def ours(w):
        m = re.fullmatch(r"[xCu]\d+(.*)", w)
        return m and (not m[1] or (m[1] in tokens and not re.search(r"[A-Za-z]", m[1])))
    return sorted(w for w in set(re.findall(word, code)) - known if not ours(w))


def six():
    text = open(os.path.join(HERE, "../../../LeanMindMap/Principles.lean"), encoding="utf-8").read()
    out = []
    for n in ["LEM", "WLEM", "LPO", "WLPO", "LLPO", "MP"]:
        m = re.search(rf"^def {n} : Prop :=.*?(?=\n\n)", text, re.M | re.S)
        out.append(m.group(0))
    return "\n".join(out)


def main(out, mods):
    os.makedirs(out, exist_ok=True)
    have_match = any(os.path.exists(os.path.join(p, "Run3Match.olean"))
                     for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p)
    t = open(os.path.join(HERE, "Select.lean.in"), encoding="utf-8").read()
    t = t.replace("@@IMPORTS@@", "\n".join("import " + m for m in mods + ["Run3Match"] * have_match))
    t = t.replace("@@SIX@@", six()).replace("@@MODS@@", ", ".join("`" + m for m in mods))
    with open(os.path.join(out, "Select.lean"), "w", encoding="utf-8", newline="\n") as f:
        f.write(t)
    lean(out, "Select.lean")
    load = lambda n: json.load(open(os.path.join(out, n), encoding="utf-8"))
    key, counts = load("raw-key.json"), load("raw-counts.json")
    # The notation of Lean core, Batteries and Mathlib, read without importing the source.
    with open(os.path.join(out, "Tokens.lean"), "w", encoding="utf-8", newline="\n") as f:
        f.write("".join(f"import {m}\n" for m in dict.fromkeys(["Lean"] + load("library-modules.json"))) + TOKENS)
    lean(out, "Tokens.lean")
    items = key["items"]
    same = {tuple(sorted(p)) for p in key["same"]}

    order = sorted(range(len(items)), key=lambda i: sha(items[i]["name"]))
    keep = []
    for i in order:                                                       # step 6
        if not any(tuple(sorted((i, k))) in same for k in keep):
            keep.append(i)
    counts["step 6: dropped as duplicates"] = len(items) - len(keep)
    counts["step 7: cut at the limit"] = max(0, len(keep) - LIMIT)        # step 7
    keep = keep[:LIMIT]
    counts["selected"] = len(keep)

    defs = {d["id"]: d for d in key["defs"]}
    label, sheet, full = {}, [], []

    def masked(s):
        def name(m):
            k = int(m.group(1))
            label.setdefault(k, f"C{len(label) + 1}")
            return label[k]
        s = re.sub(r"«?§(\d+)§»?(?:✝[⁰¹²³⁴⁵⁶⁷⁸⁹]*)?", name, s)
        return s.replace("PredictionRun3.proofLeftOut", "‹proof›")

    def hidden(direct, *texts):
        """Constants that are used but that Lean's printer leaves out, such as instances."""
        ks = [k for k in dict.fromkeys(direct) if not any(f"§{k}§" in t for t in texts)]
        return "Used but not printed: " + ", ".join(masked(f"§{k}§") for k in ks) + "\n" if ks else ""

    shown = []
    for num, i in enumerate(keep, 1):
        it = items[i]
        sheet.append(f"## Item {num}\n\n```\n{masked(it['statement'])}\n```\n" +
                     hidden(it["direct"], it["statement"]))
        full.append({"item": num, "name": it["name"], "module": it["module"], "P": it["P"],
                     "price": it["price"], "sha256": sha(it["name"])})
        shown += [k for k in it["uses"] if k not in shown]
    lines, done = [], set()
    while len(done) < len(shown):
        todo = [k for k in sorted((k for k in shown if k not in done),
                                  key=lambda k: int(label[k][1:]) if k in label else 10**9)]
        k = todo[0]
        done.add(k)
        d = defs[k]
        me = masked(f"§{k}§")
        lines.append(f"**{me}**, {d['kind']}\n\n```\n" +
                     "\n".join(f"{l}: {masked(e)}" for l, e in d["parts"]) + "\n```\n" +
                     hidden(d["direct"], *[e for _, e in d["parts"]]))
    text = ("# Masked sheet\n\nEach item is one closed statement. `C1`, `C2` and so on are constants "
            "whose definitions follow the items. `‹proof›` stands for a proof that is left out. "
            "\"Used but not printed\" lists constants, such as instances, that Lean's printer "
            "does not show.\n\n" + "\n".join(sheet) +
            "\n# Definitions\n\n" + "\n".join(lines))
    # Every word on the sheet must come from Lean core, Batteries, Mathlib or the masking itself.
    code = "\n".join(re.findall(r"```\n(.*?)```", text, re.S))
    code = re.sub(r"(?m)^(type|value|equation|constructor|of): ", "", code)
    odd = unknown_words(code, load("vocabulary.json"), set(load("tokens.json")))
    stop = {"words on the sheet of unknown origin": len(odd),
            "places where Lean's printer left something out": text.count("⋯") + text.count("…"),
            "constants printed without a label": len(re.findall(r"\bC0\b|§", text))}
    counts.update(stop)
    with open(os.path.join(out, "unknown-words.txt"), "w", encoding="utf-8") as f:
        f.write("\n".join(odd))

    def put(name, body):
        with open(os.path.join(out, name), "w", encoding="utf-8", newline="\n") as f:
            f.write(body)
        return hashlib.sha256(body.encode("utf-8")).hexdigest()

    key_text = json.dumps({"items": full, "labels": {v: defs[k]["name"] for k, v in label.items()}},
                          indent=1, ensure_ascii=False) + "\n"
    print(json.dumps(counts, indent=1, ensure_ascii=False))
    if len(keep) < MINIMUM:
        print(f"STOP: fewer than {MINIMUM} items")
    if counts["listed constants still unmatched"]:
        print("NOTE: some listed constants are unmatched (RULE.md, step 3). Their definitions are in "
              "unmatched.json. Until they are matched, an item may still contain one.")
    if any(stop.values()):
        print("STOP: the sheet must not be used until the counts above are 0")
    print("sheet.md", put("sheet.md", text), len(text), "characters")
    print("key.json", put("key.json", key_text))
    put("counts.json", json.dumps(counts, indent=1, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2:])
