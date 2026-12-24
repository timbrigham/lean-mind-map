# The prompt for copying predictions that the script does not find

Everything below the line is given to a fresh instance, followed by the numbers of the items and the text of
one answer. It is used only as `PLAN.md` says.

---

Below are some item numbers and a text. The text is an answer that gives a prediction for each of several
numbered items. For each of the item numbers, copy the item's prediction from the text, word for word. Copy
only the prediction itself, without its label and without the reason. Do not correct it, shorten it or explain
it. If the text gives no prediction for an item, or gives two different ones, use null.

Reply with one JSON object and nothing else. Its keys are the item numbers, as strings, and its values are the
copied texts or null. For example: {"31": "some text", "32": null}

