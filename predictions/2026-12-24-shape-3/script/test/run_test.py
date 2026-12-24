"""Test the selection script on made-up examples: python run_test.py  (needs LEAN = Lean v4.36.0)."""
import json, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.environ.get("LEAN", "lean")
WANT = {  # (without Run3Match, with Run3Match)
    "step 2: iff with a source constant as a side": (10, 10),
    "step 4: dropped, neither side matched": (2, 1),
    "step 4: dropped, both sides matched": (1, 1),
    "step 4: dropped, S gives a price away": (2, 2),
    "step 5: dropped, other axioms": (1, 1),
    "listed constants still unmatched": (1, 0),
    "step 6: dropped as duplicates": (1, 1),
    "selected": (3, 4),
}
PRICES = ({"omni_pair": "LPO", "omni_swap": "LPO", "omni_struct": "LPO"},
          {"omni_pair": "LPO", "omni_swap": "LPO", "omni_struct": "LPO", "markov_flip": "MP"})
HARD = {
    "step 2: iff with a source constant as a side": 9,
    "listed constants still unmatched": 1,   # it occurs only inside a statement
    "printing rules of the source switched off": 3,
    "step 6: dropped as duplicates": 1,
    "selected": 8,
}
HARD_ITEMS = {"nested", "uses_instance", "uses_match", "uses_structure", "uses_wf", "uses_proof",
              "uses_fields", "uses_notation"}      # `uses_levels` is dropped as a duplicate
ZERO = ["words on the sheet of unknown origin", "places where Lean's printer left something out",
        "constants printed without a label", "definitional equality checks that failed to finish"]
PLANTED = ["omni", "markov", "secret", "bitpair", "bitlt", "allbefore", "firstbit", "hiddenname",
           "example", "planted", "hard"]
bad = 0


def fail(*a):
    global bad
    bad += 1
    print("FAIL", *a)


def run(t, tag, mod, extra=()):
    lib, out = os.path.join(t, "lib" + tag), os.path.join(t, "out" + tag)
    os.makedirs(lib)
    env = dict(os.environ, LEAN_PATH=lib, LEAN=LEAN)
    for m in [mod, *extra]:
        subprocess.run([LEAN, "-o", os.path.join(lib, m + ".olean"), m + ".lean"], cwd=HERE,
                       env=env, check=True, capture_output=True)
    subprocess.run([sys.executable, os.path.join(HERE, "..", "run.py"), out, mod],
                   env=env, check=True, capture_output=True)
    read = lambda n: open(os.path.join(out, n), encoding="utf-8").read()
    counts, sheet = json.loads(read("counts.json")), read("sheet.md")
    for k in ZERO:
        if counts[k]:
            fail(tag, k, counts[k])
    for w in PLANTED:
        if w in sheet.lower():
            fail(tag, "visible in the sheet:", w)
    return counts, {x["name"].split(".")[-1]: x["price"] for x in json.loads(read("key.json"))["items"]}, sheet


with tempfile.TemporaryDirectory() as t:
    for i in (0, 1):
        counts, got, _ = run(t, str(i), "Example", ["Run3Match"] * i)
        for k, w in WANT.items():
            if counts[k] != w[i]:
                fail(i, k, counts[k], "wanted", w[i])
        if got != PRICES[i]:
            fail(i, "items", got)
    counts, got, sheet = run(t, "hard", "Hard")
    for k, w in HARD.items():
        if counts[k] != w:
            fail("hard", k, counts[k], "wanted", w)
    if set(got) != HARD_ITEMS or set(got.values()) != {"LPO"}:
        fail("hard", "items", got)
    for w in ["fun (x5 : Unit) => 5", "‹proof›", "Used but not printed", "if x2 : x1 < 2 then 0", "toFunctor"]:
        if w not in sheet:
            fail("hard", "missing from the sheet:", w)
sys.path.insert(0, os.path.join(HERE, ".."))
from run import unknown_words
got = unknown_words("x1 ∈ C2ᶜ ∪ x3ᶜ ∪ C4ᵒ ∪ secretᶜ ∪ C5y ∪ C6from ∪ Set.univ", ["Set.univ"],
                    {"ᶜ", "∪", "from"})
if got != ["C4ᵒ", "C5y", "C6from", "secretᶜ"]:
    fail("unknown_words", got)
print("failures:", bad)
sys.exit(bool(bad))
