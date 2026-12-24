"""Scores ANSWER.md against key.json by RULE.md. Usage: python score.py"""
import collections, hashlib, json, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
NO_SOURCE_CONSTANT = {1, 2, 7, 12, 24}       # fixed in SELECTION.md before the predictions
HASHES = {                                   # published before the key was opened
    "SHEET.md": "435136831051cabd656c75f0e4ecb139388db77fe58f5182fa04e1639908f687",
    "key.json": "81a30e506d16b42aa2d99b4fcce1e97b244406376a680e806f5512d59b51301e",
    "Run3Match.lean": "1483a46256317889dade90e5f1f1457e5cebe85d4172b1a8f83d9bbbc9082786",
    "ANSWER.md": "aefcae15d05cadf0bfe0c16d52d205e454bd008149b3f290bbf723e0c020ac78",
}


def read(name):
    b = open(os.path.join(HERE, name), "rb").read()
    assert hashlib.sha256(b).hexdigest() == HASHES[name], name
    return b.decode("utf-8")


for n in HASHES:
    read(n)
price = {x["item"]: x["price"] for x in json.loads(read("key.json"))["items"]}
parts = re.split(r"\*\*Item (\d+)\*\*", read("ANSWER.md"))[1:]
field = lambda t, k: re.search(r"\*\*" + k + r":\*\* (.*)", t)[1].strip()
ans = {int(i): {k: field(t, k) for k in ("Rule", "Prediction", "Recognised")}
       for i, t in zip(parts[::2], parts[1::2])}
assert sorted(ans) == sorted(price)


def show(title, items):
    items = sorted(items)
    r, b1, b2 = (sum(f(i) == price[i] for i in items) for f in
                 (lambda i: ans[i]["Prediction"], lambda i: "LEM", lambda i: "LPO"))
    print(f"{title}: {len(items)} items, rules {r}, B1 (LEM) {b1}, B2 (LPO) {b2}")


every, rec = set(ans), {i for i in ans if ans[i]["Recognised"] == "yes"}
show("headline", every)
show("covered items", {i for i in every if ans[i]["Prediction"] != "not covered"})
show("without the recognised items", every - rec)
show("recognised items only", rec)
show("without the items that use no source constant", every - NO_SOURCE_CONSTANT)
show("without either kind", every - rec - NO_SOURCE_CONSTANT)
for r in ("R1", "R2", "R3", "R4"):
    show(r, {i for i in every if r in ans[i]["Rule"]})
r3 = {i for i in every if "R3" in ans[i]["Rule"]}
print("R3 items whose price is MP or LPO:", sum(price[i] in ("MP", "LPO") for i in r3), "of", len(r3))
for p in sorted(set(price.values())):
    show("price " + p, {i for i in every if price[i] == p})
print("misses:", [(i, ans[i]["Prediction"], price[i], "recognised " + ans[i]["Recognised"])
                  for i in sorted(every) if ans[i]["Prediction"] != price[i]])
print("items per file:", dict(collections.Counter(
    x["module"] for x in json.loads(read("key.json"))["items"])))
