"""Tests control.py on made-up answers, run 3's published answer and a made-up `claude`. Usage: python test_control.py"""
import contextlib, io, json, os, sys, tempfile
import control as c

bad = 0


def check(name, got, want):
    global bad
    if got != want:
        bad += 1
        print("FAIL", name, "got", got, "wanted", want)


MP2 = "Markov's principle"
for text, want in {
    "MP": "MP", "** LPO": "LPO", "**LEM**.": "LEM", "_LPO_": "LPO", "**_MP_**": "MP", "`WLPO`": "WLPO", '"LPO"': "LPO",
    f"MP ({MP2})": "MP", "Markov’s principle (MP)": "MP", f"MP — {MP2}": "MP", f"MP, {MP2}": "MP", f"MP - {MP2}": "MP",
    f"MP ({MP2} (R3))": "MP", "the limited principle of omniscience": "LPO", "The price is LPO.": "LPO",
    "Lesser Limited Principle of Omniscience": "LLPO", "weak limited principle of omniscience (WLPO)": "WLPO",
    "WLEM": "WLEM", "weak excluded middle": "WLEM", "LPO, by R3": "LPO", "LPO (R3)": "LPO",
    "LEM (R4c)": "LEM", "LEM, R4a": "LEM", "LPO (by R3)": "LPO",
}.items():
    check("strict " + text, c.prediction(text)[0], want)
for text, loose in {
    "": None, "free": None, "not covered": None, "at most ACC": None, "AC!": None, "AC!_Bool": None, "LPO or MP": None,
    "LPO + MP": None, "LPO/MP": None, "LPO (or MP)": None, "LPO (MP)": None, "LPO, WLPO": None,
    "weak Markov's principle (WMP)": "MP", "weak MP": "MP", "disjunctive Markov's principle": "MP", "MP∨": "MP",
    "lesser LPO": "LPO", "a weak form of LPO": "LPO", "stronger LPO": "LPO", "LPO or weaker": "LPO", "half of LPO": "LPO",
    "LPO & fan theorem": "LPO", "LPO, WKL": "LPO", "ACω, LPO": "LPO", "at least LPO": "LPO", "up to LPO": "LPO",
    "LEM for negated propositions": "LEM", "LEM restricted to Σ₁": "LEM", "¬LEM": "LEM", "LEM + AC_Bool": "LEM",
    "LPO [plus countable choice]": "LPO", "LPO fails": "LPO", "MP (weak form)": "MP", "LPO?": "LPO",
    "free, not LPO": "LPO", "LPO; search": "LPO", "implied by LPO": "LPO",
    "LPO because MP is too weak": None, "LPO because it searches": "LPO", "LPO (by R3) + MP": None, "LPO by R3 or MP": None,
    "LPO, by R3, plus ACC": "LPO", "LPO, by R3 and countable choice": "LPO",
}.items():
    check("not strict " + text, c.prediction(text), (None, loose))

ANSWER = """**Item 1**
- **Rule:** R3
- **Prediction:** MP
- **Recognised:** yes

### Item 2:
Reason: the prediction is easy.
Prediction: LPO (R3)
Recognised: No

- **Item:** 3
- **Reason:** none
- **Prediction:** LPO or MP
- **Recognised:** "yes"

**Item 5**
- **Prediction:** LEM
**Item 5**
- **Prediction:** MP
"""
read = lambda answer: {i: (v[0], v[2]) for i, v in c.parse(answer).items()}
check("parse", read(ANSWER), {1: ("MP", True), 2: ("LPO", False), 3: (None, True)})
WANT = {1: ("MP", True), 2: ("LPO", False)}
for name, text in {
    "table": "| Item | Reason | Prediction | Recognised |\n|---|---|---|---|\n| 1 | a | **MP** | yes |\n| 2 | b | LPO | no |",
    "one line": "**Item 1** Reason: x. Prediction: MP. Recognised: yes\n**Item 2** - Reason: y; Prediction: LPO; Recognized: no",
    "numbers": "## 1\nPrediction: MP\nRecognised: yes\n\n## 2\nPrediction: LPO\nRecognised: no",
    "list": "1. **Reason:** x\n   **Prediction:** MP\n   **Recognized:** Yes\n2. **Reason:** y\n   **Prediction:** LPO\n   **Recognized:** No",
    "next line": "Item 1\nPrediction:\nMP\nRecognised:\nyes\n\nItem 2\nPrediction:\n\nLPO\nRecognised: no",
    "bold label": "**Item 1**\n**Prediction**: MP\n**Recognised**: yes\n**Item 2**\n**Prediction** — LPO\n**Recognised** — no",
}.items():
    check(name, read(text), WANT)
check("empty field is not found", c.parse("Item 1\nPrediction:\nRecognised: yes"), {})
check("a label after an empty field", c.parse("Item 1\nPrediction:\nRecognised: yes\nBecause LPO is known"), {})
check("two candidates on one line", c.parse("Item 7 Reason: no search, so the prediction: LPO fails. Prediction: MP."), {})
check("second table", read("| Item | Prediction |\n|---|---|\n| 1 | MP |\n\n| Item | Other |\n|---|---|\n| 2 | LPO |"),
      {1: ("MP", False)})
check("refusal", c.parse("I can't help with that."), {})
check("run 3's answer", sum(v[0] is not None for v in c.parse(c.read(c.RUN3, "ANSWER.md")).values()), 24)

check("share, equal", c.share([22] * 10, [22] * 10), 1.0)
check("share, apart", c.share([22] * 10, [20] * 10), 2 / 184756)
check("share, small", c.share([1, 2], [3, 4]), 2 / 6)
check("higher", c.outcome([22] * 10, [20] * 10)[2], "scored higher with the rules")
check("lower", c.outcome([20] * 10, [22] * 10)[2], "scored lower with the rules")
check("exactly 1", c.outcome([21] * 10, [22] * 10)[2], "scored lower with the rules")
check("under 1 item", c.outcome([22] * 10, [21] * 9 + [22])[2], "no difference shown")
check("exactly 1, thirds", c.outcome([22, 21, 21] * 4, [21, 20, 20] * 4)[1], 1.0)
check("noisy", c.outcome([22, 10] * 5, [20, 9] * 5)[2], "no difference shown")

check("messages differ", c.message("rules") == c.message("control"), False)
check("same sheet", all(c.message(a).endswith(c.read(c.RUN3, "SHEET.md")) for a in c.ARMS), True)
check("no rules in the control", any(w in c.message("control") for w in ["R1", "R2", "R3", "R4", "the rules"]), False)


def log(answer, error=False, tool=False, version="1", model=c.MODEL):
    content = [{"type": "text", "text": "x"}] + [{"type": "tool_use"}] * tool
    return "\n".join(map(json.dumps, [
        {"type": "system", "subtype": "init", "model": model, "claude_code_version": version},
        {"type": "assistant", "message": {"content": content}},
        {"type": "result", "subtype": "success", "is_error": error, "result": answer, "modelUsage": {model: {}}}]))


check("complete", c.summary(log("a"))["complete"], True)
check("error", c.summary(log("a", error=True))["complete"], False)
check("tool call", c.summary(log("a", tool=True))["complete"], False)
check("cut off", c.summary(log("a").rsplit("\n", 1)[0])["complete"], False)

# The whole path: a made-up `claude` gives made-up answers, and fails where a test says so.
price = {x["item"]: x["price"] for x in json.loads(c.read(c.RUN3, "key.json"))["items"]}
made = lambda wrong: "\n".join(f"**Item {i}**\n- **Prediction:** {'free' if i in wrong else p}\n- **Recognised:** no"
                               for i, p in price.items())


def whole(replies, change=None, fail=(3,), starts=2, stop=None, copy=None):
    """Runs `run`, `collect`, `transcribe` if `copy` is given, and `score`, with subprocess.run replaced.
    Returns the calls of the 20 runs, the printed text and the runs.json of each batch."""
    calls, say, keep = [], io.StringIO(), (c.subprocess.run, c.ANSWERS, c.time.sleep)

    def fake(cmd, input, stdout, stderr, cwd, timeout):
        text = input.decode("utf-8")
        if text not in map(c.message, c.ARMS):
            assert text.startswith("Below are some item numbers") and "The item numbers: 1\n" in text
            stdout.write(log(copy).encode("utf-8"))
            return type("P", (), {"returncode": 0})
        arm = "rules" if text == c.message("rules") else "control"
        calls.append(arm)
        assert not os.listdir(cwd)
        n = len(calls)
        if n == stop:
            raise KeyboardInterrupt
        stdout.write(log(replies[arm], error=n in fail, version="2" if change and n >= change else "1").encode("utf-8"))
        return type("P", (), {"returncode": int(n in fail)})

    with tempfile.TemporaryDirectory() as t:
        c.subprocess.run, c.ANSWERS, c.time.sleep = fake, os.path.join(t, "answers"), lambda s: None
        raw, files = os.path.join(t, "raw"), {}
        with contextlib.redirect_stdout(say):
            for step in [lambda: c.run(raw)] * starts + [lambda: c.collect(raw)]:
                try:
                    step()
                except (SystemExit, KeyboardInterrupt) as e:
                    say.write(f"[{type(e).__name__} {e}]\n")
            if copy:
                c.transcribe(raw)
            try:
                c.score()
            except SystemExit as e:
                say.write(str(e))
            for b in c.batches(c.ANSWERS):
                files[b] = json.loads(c.read(c.ANSWERS, b, "runs.json"))
            c.collect(raw)                       # again: the same files
            first = next(os.path.join(c.ANSWERS, "batch1", n) for n in os.listdir(os.path.join(c.ANSWERS, "batch1"))
                         if n.endswith(".md"))
            c.write("changed", first)
            try:
                c.collect(raw)
                say.write("OVERWRITTEN")
            except SystemExit:
                pass
    c.subprocess.run, c.ANSWERS, c.time.sleep = keep
    return calls, say.getvalue(), files


GOOD = {"rules": made({4, 9}), "control": made(set())}
calls, text, files = whole(GOOD)
check("order", calls, ["rules", "control", "rules", "rules", "control"] + ["rules", "control"] * 8)
check("headline", "without 4 and 9: no difference shown" in text, True)
check("all 24", "all 24 items: scored lower with the rules" in text, True)
check("fixed sentence", "The lower score on all 24 items is not shown on the 22" in text, True)
check("nothing overwritten", "OVERWRITTEN" in text, False)
check("the failure is published", [r["complete"] for r in files["batch1"]].count(False), 1)
check("logs are hashed", all(len(r["log_sha256"]) == 64 for r in files["batch1"]), True)
calls, text, files = whole({"rules": made({4, 9}), "control": made({1, 2, 4, 9})})
check("higher", text.count("scored higher with the rules"), 2)
check("no sentence", "is not shown on the 22" in text, False)
calls, text, files = whole({"rules": made({1, 2, 4, 9}), "control": made(set())})
check("lower on both, no sentence", (text.count("scored lower with the rules"), "is not shown on the 22" in text), (2, False))

calls, text, files = whole(GOOD, change=6, fail=())
check("version change", ("STOP: the model" in text, [len(files[b]) for b in sorted(files)]), (True, [6, 20]))
calls, text, files = whole(GOOD, change=6, fail=(6,))
check("version change in a failed run", ("STOP: the model" in text, len(files["batch1"])), (True, 6))
calls, text, files = whole(GOOD, fail=(1, 2, 3, 4, 5))
check("five failures, then resumed", ("5 failures since" in text, "HEADLINE" in text, len(files["batch1"])), (True, True, 25))
calls, text, files = whole(GOOD, fail=(), stop=4)
check("interrupted run is recorded", ([r["run"] for r in files["batch1"] if not r["complete"]], "HEADLINE" in text),
      (["02-control-try1"], True))
check("unfinished", "no outcome (PLAN.md)" in whole(GOOD, fail=(), stop=4, starts=1)[1], True)

LOST = dict(GOOD, control=made(set()).replace("**Item 1**\n- **Prediction:** MP", "**Item 1**\n- MP"))
calls, text, files = whole(LOST)
check("not found, no outcome", ("HEADLINE" in text, "no outcome until" in text), (False, True))
means = lambda text: [x.split("mean ")[1] for x in text.splitlines() if x.startswith("  without ")][::2]
calls, text, files = whole(LOST, fail=(), copy='```json\n{"1": "MP"}\n```')
check("copied", means(text), ["21.0", "22.0"])
check("nothing to copy", means(whole(LOST, fail=(), copy='{"1": null}')[1]), ["21.0", "21.0"])
check("part of a word", "no outcome: the copy for" in whole(dict(GOOD, control=made(set()).replace(
    "**Item 1**\n- **Prediction:** MP", "**Item 1**\n- xMP")), fail=(), copy='{"1": "xM"}')[1], True)
for wrong in ('{"1": "WLPO"}', '{"2": "MP"}', "MP", '{"1": ""}', "[1]"):
    check("wrong copy " + wrong, "no outcome: the copy for" in whole(LOST, fail=(), copy=wrong)[1], True)
UNCLEAR = dict(GOOD, control=made(set()).replace("**Item 1**\n- **Prediction:** MP", "**Item 1**\n- **Prediction:** weak MP"))
calls, text, files = whole(UNCLEAR, fail=())
check("unclear", (means(text), "(1, 1, 'weak MP')" in text), (["22.0", "21.0"], True))
print("failures:", bad)
sys.exit(bool(bad))
