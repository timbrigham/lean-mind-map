"""Runs the two arms of the control and scores them, by PLAN.md.

    python control.py run OUT       the 20 runs, in order; the raw logs go to OUT/batch1
    python control.py collect OUT   copies the answers of every batch to answers/ and writes runs.json
    python control.py transcribe OUT   only if `score` asks for it: TRANSCRIBE.md, once per answer concerned
    python control.py score         scores the last batch in answers/ against run 3's key

`run` can be started again after an interruption. It goes on with the first place that has no complete run.
If the model or the version of Claude Code changed, the next start begins a new batch of 20.
"""
import hashlib, itertools, json, os, re, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
RUN3 = os.path.join(HERE, "..", "2026-12-24-shape-3")
ANSWERS = os.path.join(HERE, "answers")
ARMS, PER_ARM, MODEL, SYSTEM = ("rules", "control"), 10, "claude-opus-5-6", "You answer the user message."
RUN3_INPUT = "3431779aa21ba7e0a5a114a5bdfc9b2fa8e435230e016ca372c80af366b34616"     # PREDICTIONS.md
KEY = "81a30e506d16b42aa2d99b4fcce1e97b244406376a680e806f5512d59b51301e"            # SELECTION.md
LLPO_ITEMS, RESTATED = {4, 9}, {1, 2, 7, 12, 24}
MAX_FAILURES, PAUSE = 5, 60      # failures in one place since the last start, and seconds between tries
NAMES = {
    "LEM": ["lem", "law of excluded middle", "law of the excluded middle", "excluded middle"],
    "WLEM": ["wlem", "weak lem", "weak excluded middle", "weak law of excluded middle",
             "weak law of the excluded middle"],
    "LPO": ["lpo", "limited principle of omniscience"],
    "WLPO": ["wlpo", "weak lpo", "weak limited principle of omniscience"],
    "LLPO": ["llpo", "lesser limited principle of omniscience"],
    "MP": ["mp", "markov's principle", "markov principle", "markovs principle"],
}
LABELS = r"(?:item|rule|trigger|reason|r4 answers|prediction|recogni[sz]ed)"
PLACES = [(i, arm) for i in range(1, PER_ARM + 1) for arm in ARMS]


def read(*p):
    return open(os.path.join(*p), encoding="utf-8").read()


def write(text, *p):
    with open(os.path.join(*p), "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def message(arm):
    prompt = read(RUN3 if arm == "rules" else HERE, "PROMPT.md")
    text = prompt.split("\n---\n", 1)[1].lstrip("\n") + "\n" + read(RUN3, "SHEET.md")
    if arm == "rules":
        assert hashlib.sha256(text.encode("utf-8")).hexdigest() == RUN3_INPUT
    return text


def summary(log):
    """What one raw log says. A run is complete if it ended normally and made no tool call."""
    r = dict(complete=False, tool_calls=0, model=None, version=None, answer="", models=[])
    for line in log.splitlines():
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if j.get("type") == "system" and j.get("subtype") == "init":
            r.update(model=j.get("model"), version=j.get("claude_code_version"))
        if j.get("type") == "assistant":
            r["tool_calls"] += sum(b.get("type") == "tool_use" for b in j["message"]["content"])
        if j.get("type") == "result":
            r.update(complete=not j.get("is_error") and j.get("subtype") == "success",
                     answer=j.get("result") or "", models=sorted(j.get("modelUsage") or {}))
    r["complete"] = r["complete"] and r["tool_calls"] == 0
    return r


def attempts(folder, place, arm):
    """The names of the runs started in one place, in order. Each start leaves a .time.json file."""
    pre, end = f"{place:02d}-{arm}-try", ".time.json"
    return sorted((n[:-len(end)] for n in os.listdir(folder) if n.startswith(pre) and n.endswith(end)),
                  key=lambda n: int(n[len(pre):]))


def log_of(folder, name):
    path = os.path.join(folder, name + ".jsonl")
    return open(path, "rb").read() if os.path.exists(path) else b""


def batches(folder):
    names = os.listdir(folder) if os.path.isdir(folder) else []
    return sorted((n for n in names if re.fullmatch(r"batch\d+", n)), key=lambda n: int(n[5:]))


def same_setup(rs):
    """All runs that started used the one model asked for, and one version of Claude Code."""
    rs = [r for r in rs if r["version"]]
    return (all(r["model"] == MODEL and (r["models"] or [MODEL]) == [MODEL] for r in rs)
            and len({r["version"] for r in rs}) <= 1)


def run(out):
    old = batches(out)
    n = len(old) + (not old or os.path.exists(os.path.join(out, old[-1], "setup-changed")))
    folder, seen = os.path.join(out, f"batch{n}"), []
    os.makedirs(folder, exist_ok=True)
    for place, arm in PLACES:
        until_complete(folder, attempts(folder, place, arm), f"{place:02d}-{arm}", message(arm), seen)
    print("all runs complete:", sum(r["complete"] for r in seen))


def until_complete(folder, names, place, text, seen, check=True):
    """Goes on with one place until it has a complete run, and returns the name of that run. With `check`, it
    stops if the setup changed."""
    seen += [summary(log_of(folder, x).decode("utf-8", "replace")) for x in names]
    last, failures, names = seen[-1] if names else None, 0, list(names)
    if check:
        stop_if_changed(folder, seen)
    while not (last and last["complete"]):
        if failures == MAX_FAILURES:
            sys.exit(f"{place}: {failures} failures since the last start; start again later")
        if failures:
            time.sleep(PAUSE)
        names.append(f"{place}-try{len(names) + 1}")
        last = one(folder, names[-1], text)
        seen.append(last)
        failures += 1
        if check:
            stop_if_changed(folder, seen)
    return names[-1]


def stop_if_changed(folder, seen):
    if not same_setup(seen):
        write("", folder, "setup-changed")
        sys.exit("STOP: the model or the version of Claude Code changed. The next start begins a new batch.")


def one(folder, name, text):
    """One run. Its start is recorded first, and its log is written as it comes."""
    now = lambda: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    info = {"start": now(), "end": None, "exit": None}
    write(json.dumps(info), folder, name + ".time.json")
    with tempfile.TemporaryDirectory() as empty, open(os.path.join(folder, name + ".jsonl"), "wb") as o, \
            open(os.path.join(folder, name + ".err.txt"), "wb") as e:
        try:
            info["exit"] = subprocess.run(
                [os.environ.get("CLAUDE", "claude"), "-p", "--safe-mode", "--tools", "", "--strict-mcp-config",
                 "--disable-slash-commands", "--no-session-persistence", "--model", MODEL,
                 "--system-prompt", SYSTEM, "--output-format", "stream-json", "--verbose"],
                input=text.encode("utf-8"), stdout=o, stderr=e, cwd=empty, timeout=900).returncode
        except subprocess.TimeoutExpired:
            info["exit"] = "stopped after 900 seconds"
    info["end"] = now()
    write(json.dumps(info), folder, name + ".time.json")
    r = summary(log_of(folder, name).decode("utf-8", "replace"))
    print(name, "complete" if r["complete"] else "NOT complete", r["version"], flush=True)
    return r


def collect(out):
    for batch in batches(out):
        folder, to, info, files = os.path.join(out, batch), os.path.join(ANSWERS, batch), [], {}
        for place, arm in PLACES:
            for name in attempts(folder, place, arm):
                log = log_of(folder, name)
                r = summary(log.decode("utf-8", "replace"))
                files[name + ".md"] = r.pop("answer").rstrip() + "\n"
                info.append({"run": name, "arm": arm, "place": place, **json.loads(
                    read(folder, name + ".time.json")), **r, "log_sha256": hashlib.sha256(log).hexdigest()})
        files["runs.json"] = json.dumps(info, indent=1) + "\n"
        os.makedirs(to, exist_ok=True)
        for name in os.listdir(to):              # an answer that was collected before must not change
            if name.endswith(".md") and files.get(name) != read(to, name):
                sys.exit(f"{batch}/{name} is already there and differs; nothing of {batch} was written")
        for name, text in files.items():
            write(text, to, name)
        print(batch, "answers:", len(info))


def prediction(text):
    """(strict, loose). `strict` is the principle if the text is its name and nothing more, apart from "the" or
    "the price is" before it, another name of the same principle, and a rule such as R3 or "by R3". `loose` is
    the principle if the text names exactly one of the six, whatever else it says. Each can be None."""
    of = {n: p for p, names in NAMES.items() for n in names}
    name = r"(?<!\w)(?:" + "|".join(sorted(map(re.escape, of), key=len, reverse=True)) + r")(?!\w)"
    t = " ".join(re.sub(r"[*`_\"“”]", " ", text.replace("’", "'").lower()).split())
    named = {of[m] for m in re.findall(name, t)}
    loose = named.pop() if len(named) == 1 else None
    t = re.sub(r"^((the )?price is )?(the )?", "", t)
    first = re.match(name, t)
    if not first:
        return None, loose
    p = of[first[0]]
    same = "(?:" + "|".join(sorted(map(re.escape, NAMES[p]), key=len, reverse=True)) + r"|(?:by )?r[1-4][a-c]?)(?!\w)"
    rest = re.sub(r"(?<!\w)" + same, " ", t[first.end():])
    return (p if re.fullmatch(r"[\s.,;:()\[\]—–-]*", rest) else None), loose


def field(body, label):
    """The text of a field: the rest of its line up to the next label. If that is empty, the next line that is
    not blank, unless it begins with a label. None if there is no such field, or more than one candidate."""
    found = (list(re.finditer(r"(?im)^[\W_]*" + label + r"[*_\s]*[:—–]", body))
             or list(re.finditer(r"(?i)\b" + label + r"[*_\s]*[:—–]", body)))
    if len(found) != 1:
        return None
    lines = body[found[0].end():].split("\n")
    cut = lambda x: re.split(r"(?i)[\W_]*\b" + LABELS + r"[*_\s]*[:—–]", x)[0]
    text = cut(lines[0])
    if not re.search(r"\w", text):
        text = cut(next((x for x in lines[1:] if x.strip()), ""))
    return text if re.search(r"\w", text) else None


def table(answer):
    """The items of the first table that has a column "Item", "#" or "No." and a column "Prediction"."""
    lines = [x.strip() for x in answer.splitlines()]
    cells = lambda x: [c.strip(" *_`") for c in x.strip("|").split("|")]
    for n, line in enumerate(lines):
        head = [c.lower().replace("recognized", "recognised") for c in cells(line)]
        col = next((head.index(c) for c in ("item", "#", "no.") if c in head), None)
        if line.startswith("|") and col is not None and "prediction" in head:
            rows = map(cells, itertools.takewhile(lambda x: x.startswith("|"), lines[n + 1:]))
            return [(int(re.search(r"\d+", r[col])[0]), dict(zip(head, r)))
                    for r in rows if len(r) == len(head) and re.search(r"\d", r[col])]
    return []


def parse(answer):
    """Item number -> (strict, loose, recognised, the text read). An item without a readable prediction field, or with two
    entries, is left out: it was not found."""
    found = [(i, r.get("prediction"), r.get("recognised")) for i, r in table(answer)]
    if not found:
        for head in (r"(?im)^[\W_]*item\b[\W_]*(\d+)\b", r"(?m)^[ #*]*(\d+)[ .):*]*(?=\s|$)"):
            parts = re.split(head, answer)[1:]
            found = [(int(n), field(b, "prediction"), field(b, "recogni[sz]ed"))
                     for n, b in zip(parts[::2], parts[1::2])]
            if found:
                break
    numbers = [i for i, _, _ in found]
    return {i: (*prediction(p), re.sub(r"\W", " ", q or "").lower().split()[:1] == ["yes"],
                " ".join(p.split()).strip("*_ "))
            for i, p, q in found if p and numbers.count(i) == 1}


def share(a, b):
    """Exact two-sided permutation test. Whole numbers, so no rounding."""
    both, n = a + b, len(a)
    gap = lambda s: abs(s * len(b) - (sum(both) - s) * n)
    seen = gap(sum(a))
    sums = [sum(c) for c in itertools.combinations(both, n)]
    return sum(gap(s) >= seen for s in sums) / len(sums)


def outcome(a, b):
    p, gap = share(a, b), sum(a) * len(b) - sum(b) * len(a)
    if p < 0.05 and abs(gap) >= len(a) * len(b):                     # at least 1 item, in whole numbers
        return p, gap / len(a) / len(b), "scored higher with the rules" if gap > 0 else "scored lower with the rules"
    return p, gap / len(a) / len(b), "no difference shown"


def last_batch():
    """The folder of the last batch, its scored runs, what the reader found, and the items it did not find."""
    folder = os.path.join(ANSWERS, batches(ANSWERS)[-1])
    started = json.loads(read(folder, "runs.json"))
    runs = sorted((r for r in started if r["complete"]), key=lambda r: r["place"])
    if sorted((r["place"], r["arm"]) for r in runs) != sorted(PLACES) or not same_setup(started):
        sys.exit("not 20 complete runs of one setup, so no outcome (PLAN.md)")
    got = {r["run"]: parse(read(folder, r["run"] + ".md")) for r in runs}
    lost = {n: [i for i in range(1, 25) if i not in a] for n, a in got.items() if set(range(1, 25)) - set(a)}
    return folder, runs, got, lost


def transcribe(out):
    folder, _, _, lost = last_batch()
    assert not os.path.exists(os.path.join(folder, "transcribed.json")), "already done"
    logs, copied, info = os.path.join(out, "transcribe-" + os.path.basename(folder)), {}, []
    os.makedirs(logs, exist_ok=True)
    for n, (name, items) in enumerate(lost.items(), 1):       # the names of the logs do not matter to the prompt
        text = (read(HERE, "TRANSCRIBE.md").split("\n---\n", 1)[1].lstrip("\n") + "The item numbers: "
                + ", ".join(map(str, items)) + "\n\nThe text:\n\n" + read(folder, name + ".md"))
        run = until_complete(logs, attempts(logs, n, "copy"), f"{n:02d}-copy", text, [], check=False)
        copied[name] = summary(log_of(logs, run).decode("utf-8", "replace"))["answer"]
        for x in attempts(logs, n, "copy"):
            log = log_of(logs, x)
            info.append({"run": x, "answer_of": name, **json.loads(read(logs, x + ".time.json")),
                         **summary(log.decode("utf-8", "replace")), "log_sha256": hashlib.sha256(log).hexdigest()})
    write(json.dumps(info, indent=1, ensure_ascii=False) + "\n", folder, "transcribe-runs.json")
    write(json.dumps(copied, indent=1, ensure_ascii=False) + "\n", folder, "transcribed.json")
    print("answers copied from:", len(copied))


def copies(folder, name, items):
    """The copied predictions of one answer. Stops if they are not what TRANSCRIBE.md asks for."""
    flat = lambda t: " ".join(t.split())
    reply = json.loads(read(folder, "transcribed.json"))[name]
    try:
        got = json.loads(re.sub(r"^\s*```(?:json)?|```\s*$", "", reply))
        good = set(got) == set(map(str, items)) and all(
            t is None or (flat(t) and re.search(r"(?<!\w)" + re.escape(flat(t)) + r"(?!\w)", flat(
                read(folder, name + ".md")))) for t in got.values())
    except (ValueError, TypeError, AttributeError):
        good = False
    if not good:
        sys.exit(f"no outcome: the copy for {name} does not match its answer (PLAN.md)")
    return {int(i): t for i, t in got.items()}


def score():
    key = open(os.path.join(RUN3, "key.json"), "rb").read()
    assert hashlib.sha256(key).hexdigest() == KEY
    price = {x["item"]: x["price"] for x in json.loads(key)["items"]}
    folder, runs, got, lost = last_batch()
    if lost:
        print("items not found by the reader:", json.dumps(lost))
        if not os.path.exists(os.path.join(folder, "transcribed.json")):
            sys.exit("no outcome until they are copied (PLAN.md)")
        new = {n: copies(folder, n, items) for n, items in lost.items()}
        print("\n=== with every item that was not found counted as not a hit, for comparison only ===")
        report(got, runs, price)
        for n, found in new.items():
            got[n].update({i: (*prediction(t), False, t) for i, t in found.items() if t is not None})
        print("\n=== with the copied items ===")
    if any(v[1] and not v[0] for a in got.values() for v in a.values()):
        print("\n=== with every unclear prediction read as the one principle it names, for comparison only ===")
        report({n: {i: (v[0] or v[1], *v[1:]) for i, v in a.items()} for n, a in got.items()}, runs, price)
    print("\n=== THE RESULT ===")
    report(got, runs, price)


def report(by_run, runs, price):
    got = {arm: [by_run[r["run"]] for r in runs if r["arm"] == arm] for arm in ARMS}
    hits = lambda arm, items: [sum(a.get(i, (None,))[0] == price[i] for i in items) for a in got[arm]]
    every, words = set(price), []
    for title, items in [("HEADLINE, the 22 items without 4 and 9", every - LLPO_ITEMS),
                         ("all 24 items", every)]:
        a, b = hits("rules", items), hits("control", items)
        p, diff, word = outcome(a, b)
        words.append(word)
        print(f"{title}: {word}\n  with the rules {a} mean {sum(a) / len(a)}\n  without        {b} mean "
              f"{sum(b) / len(b)}\n  difference {diff:+.1f}, share {p:.4f}")
    if words[1] == "scored lower with the rules" != words[0]:
        print("The lower score on all 24 items is not shown on the 22 that the rules can hit. No rule predicts "
              "the other two, and this was known before the control was run.")
    a, b = (hits(arm, every - LLPO_ITEMS - RESTATED) for arm in ARMS)
    print(f"the 17 items, no test: with the rules {sum(a) / len(a)}, without {sum(b) / len(b)}")
    print("item | price | hits with | hits without | recognised with | recognised without")
    for i in sorted(every):
        print(i, price[i], *(sum(hits(arm, [i])) for arm in ARMS),
              *(sum(a.get(i, (None, None, False))[2] for a in got[arm]) for arm in ARMS), sep=" | ")
    for arm in ARMS:
        print(f"{arm}: read, but not just one of the six principles (run, item, text):", [
            (n, i, a[i][3]) for n, a in enumerate(got[arm], 1) for i in sorted(a) if a[i][0] is None])


if __name__ == "__main__":
    cmd, args = (sys.argv[1:2] or [""])[0], sys.argv[2:]
    if cmd == "run" and len(args) == 1:
        run(os.path.abspath(args[0]))
    elif cmd == "collect" and len(args) == 1:
        collect(os.path.abspath(args[0]))
    elif cmd == "transcribe" and len(args) == 1:
        transcribe(os.path.abspath(args[0]))
    elif cmd == "score" and not args:
        score()
    else:
        sys.exit(__doc__)
