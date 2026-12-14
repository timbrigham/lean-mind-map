"""The Python half of the input filter. It runs BEFORE anything reaches Lean.

The decisive check is Lean's own (`#lmm_check_term` / `#lmm_elab` in TermCheck.lean: one term,
an allow-list of syntax kinds, macro expansion checked recursively). This half only bounds the
input so the Lean check never sees something pathological, and escapes text into a Lean string
literal so user text can never become anything but the contents of that literal.
"""

from __future__ import annotations

import re
import unicodedata

IDENT = re.compile(r"^[A-Za-z_À-῿℀-⅏\U0001d400-\U0001d7ff][A-Za-z0-9_'!?À-῿⁰-₟℀-⅏\U0001d400-\U0001d7ff]*"
                   r"(\.[A-Za-z_À-῿℀-⅏\U0001d400-\U0001d7ff][A-Za-z0-9_'!?À-῿⁰-₟℀-⅏\U0001d400-\U0001d7ff]*)*$")
MODULE = re.compile(r"^[A-Z][A-Za-z0-9_]*(\.[A-Za-z0-9_]+)*$")


class Refused(ValueError):
    """Input refused before reaching Lean. The message says what was refused and why."""


def bound(text: str, max_chars: int, max_nesting: int) -> str:
    if not isinstance(text, str) or not text.strip():
        raise Refused("empty input")
    if len(text) > max_chars:
        raise Refused(f"input is {len(text)} characters; the limit is {max_chars}")
    if any(ord(c) < 32 and c not in "\n\t" for c in text):
        raise Refused("input contains control characters")
    depth = peak = 0
    for c in text:
        if c in "([{⟨":
            depth += 1
            peak = max(peak, depth)
        elif c in ")]}⟩":
            depth -= 1
    if peak > max_nesting:
        raise Refused(f"input nests {peak} brackets deep; the limit is {max_nesting}")
    return text


def lean_string(text: str) -> str:
    """A Lean string literal whose contents are exactly `text`. Only `"` and `\\` can end or
    alter a Lean string literal, so those are escaped, as are newline, tab and every control or
    format character (Unicode category C*, which includes bidi overrides) as \\uXXXX. Lean has no
    escape above U+FFFF, so a control character there is refused rather than passed raw."""
    out = ['"']
    for c in text:
        o = ord(c)
        if c == "\\":
            out.append("\\\\")
        elif c == '"':
            out.append('\\"')
        elif c == "\n":
            out.append("\\n")
        elif c == "\t":
            out.append("\\t")
        elif unicodedata.category(c).startswith("C"):
            if o > 0xFFFF:
                raise Refused(f"input contains the control or format character U+{o:X}")
            out.append("\\u%04x" % o)
        else:
            out.append(c)
    out.append('"')
    return "".join(out)


def constant_name(name: str) -> str:
    if not isinstance(name, str) or not IDENT.match(name) or len(name) > 512:
        raise Refused(f"{name!r} is not a constant name")
    return name


def scope(prefixes: list[str] | None) -> list[str]:
    out = []
    for p in prefixes or []:
        if not isinstance(p, str) or not MODULE.match(p) or len(p) > 256:
            raise Refused(f"{p!r} is not a module prefix")
        out.append(p)
    if len(out) > 32:
        raise Refused("at most 32 scope prefixes")
    return out
