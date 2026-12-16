"""Static checks for the single-source manuscript and its BibTeX database.

Run with Python 3.9+ from any directory. This checks the syntax used in
the paper without expanding TeX macros or looking up publication metadata.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
KEY = r"[A-Za-z0-9_:.+/-]+"
DISPLAYS = {"equation", "align", "flalign", "alignat", "gather", "multline",
            "displaymath", "math", "eqnarray"}
ALLOWED = {"amsmath", "amssymb", "amsthm", "mathtools", "hyperref", "booktabs"}


def stop(name, src, pos, reason):
    line = src.count("\n", 0, pos) + 1
    raise ValueError(f"{name}:{line}: {reason}")


def bibliography(src):
    """Read article and arXiv entries with braced, quoted or numeric fields."""
    name = "references.bib"
    entries, seen, ident = {}, set(), set()
    pos = 0

    def skip():
        nonlocal pos
        pos = re.compile(r"(?:\s+|%[^\n]*)*").match(src, pos).end()

    def take(pattern, expected):
        nonlocal pos
        skip()
        match = re.compile(pattern, re.I).match(src, pos)
        if match is None:
            stop(name, src, pos, "expected " + expected)
        pos = match.end()
        skip()
        return match

    def read_value():
        nonlocal pos
        if src[pos:pos+1] not in ("{", '"'):
            return take(r"[0-9]+", "a braced, quoted or numeric value").group()
        start = pos
        quoted = src[pos] == '"'
        depth = 0 if quoted else 1
        pos += 1
        while pos < len(src):
            c = src[pos]
            pos += 1
            if c == "\\":
                pos += 1
                continue
            if c == "{":
                depth += 1
            if c == "}":
                depth -= 1
            if depth < 0:
                stop(name, src, pos-1, "extra closing brace in quoted value")
            if depth == 0 and (not quoted or c == '"'):
                return src[start+1:pos-1].strip()
        stop(name, src, start, "unclosed value")

    skip()
    while pos < len(src):
        start = pos
        kind, key = take(r"@(article|misc)\s*\{\s*("+KEY+r")\s*,",
                         "@article{key, or @misc{key,").groups()
        if key.lower() in seen:
            stop(name, src, start, "duplicate key " + key)
        seen.add(key.lower())
        fields = {}
        while pos < len(src) and src[pos] != "}":
            field = take(r"([a-z][\w-]*)\s*=", "field = value").group(1).lower()
            if field in fields:
                stop(name, src, pos, f"{key}: duplicate field {field}")
            value = read_value()
            if not value.strip(" \t\r\n{}"):
                stop(name, src, pos, f"{key}: empty field {field}")
            fields[field] = value
            skip()
            if src[pos:pos+1] != "}":
                take(",", "a comma between fields")
        take(r"\}", "closing entry brace")
        required = {"author", "title", "year"}
        if kind.lower() == "article":
            required.update(["journal", "volume", "pages"])
        else:
            required.update(["archiveprefix", "eprint", "howpublished"])
        if required - fields.keys():
            stop(name, src, start, f"{key}: missing {sorted(required-fields.keys())}")
        if not re.fullmatch(r"[12]\d{3}", fields["year"]):
            stop(name, src, start, f"{key}: invalid year")
        if kind.lower() == "article":
            pages = re.fullmatch(r"(\d+)--(\d+)", fields["pages"])
            if not pages or int(pages[1]) > int(pages[2]):
                stop(name, src, start, f"{key}: invalid page range")
        else:
            arxiv_id = fields["eprint"]
            if (fields["archiveprefix"].lower() != "arxiv" or
                    not re.fullmatch(r"\d{4}\.\d{4,5}(?:v\d+)?", arxiv_id) or
                    arxiv_id not in fields["howpublished"]):
                stop(name, src, start, f"{key}: inconsistent arXiv data")
        if "doi" in fields and not re.fullmatch(r"10\.\d{4,9}/\S+", fields["doi"]):
            stop(name, src, start, f"{key}: malformed DOI")
        for field in ("doi", "eprint", "title"):
            if field in fields:
                k = (field, re.sub(r"[\s{}]+", "", fields[field].lower()))
                if k in ident:
                    stop(name, src, start, f"{key}: duplicate {field}")
                ident.add(k)
        entries[key] = fields
    if not entries:
        stop(name, src, 0, "empty bibliography")
    return set(entries)


TOKEN = re.compile(
    r"%[^\n]*|\\(?:begin|end)\s*\{[^{}]*\}|"
    r"\\(?:left|right)(?![a-zA-Z])\s*(?:\\(?:[a-zA-Z]+|.)|[^\s])|"
    r"\\(?:[a-zA-Z@]+|.)|\$\$|[$(){}\[\]]")
ARG = re.compile(r"\s*\*?\s*(?:\[[^\]]*\]\s*)?\{([^{}]*)\}")


def manuscript(src, bib):
    name = "main.tex"
    stack, labels, references, citations = [], {}, [], []
    n_doc = n_bib = 0
    math = None
    end_document = None

    def push(token, pos):
        stack.append((token, pos))

    def pop(token, pos):
        if not stack:
            stop(name, src, pos, "unexpected close for " + token)
        opening, start = stack.pop()
        if opening != token:
            # Half-open intervals such as (s,qs] are legitimate in math.
            if (math and opening in ("(", "[") and token in ("(", "[")
                    and "," in src[start:pos]):
                return
            line = src.count("\n", 0, start) + 1
            stop(name, src, pos,
                 f"closing {token} conflicts with {opening} opened on line {line}")

    def start_math(token, pos):
        nonlocal math
        if math:
            stop(name, src, pos, f"math {token} nested inside {math}")
        math = token
        push(token, pos)

    def finish_math(token, pos):
        nonlocal math
        if token != math:
            stop(name, src, pos, f"mismatched math close for {token}")
        pop(token, pos)
        math = None

    for match in TOKEN.finditer(src):
        t, p = match.group(), match.start()
        if t.startswith("%"):
            continue
        if t.startswith(("\\begin", "\\end")) and "{" in t:
            env = t.split("{")[1][:-1]
            if not re.fullmatch(r"[a-zA-Z@]+\*?", env):
                stop(name, src, p, f"invalid environment name {env!r}")
            opening = t.startswith("\\begin")
            if env == "document":
                if opening:
                    n_doc += 1
                else:
                    end_document = match.end()
            if env.rstrip("*") in DISPLAYS:
                (start_math if opening else finish_math)(env, p)
            else:
                (push if opening else pop)(env, p)
        elif t in ("$", "$$"):
            (finish_math if math else start_math)(t, p)
        elif t in (r"\[", r"\("):
            start_math(t, p)
        elif t in (r"\]", r"\)"):
            finish_math({r"\]": r"\[", r"\)": r"\("}[t], p)
        elif t in ("(", "[", "{", r"\{"):
            push(t, p)
        elif t in (")", "]", "}", r"\}"):
            pop({")": "(", "]": "[", "}": "{", r"\}": r"\{"}[t], p)
        elif re.match(r"\\left(?![a-zA-Z])", t):
            push(r"\left", p)
        elif re.match(r"\\right(?![a-zA-Z])", t):
            pop(r"\left", p)
        elif t in (r"\begin", r"\end", r"\include", r"\input"):
            stop(name, src, p, "unexpected command in single-source paper: " + t)
        elif t in (r"\label", r"\ref", r"\eqref", r"\pageref", r"\autoref",
                   r"\cite", r"\nocite", r"\bibliography", r"\usepackage"):
            arg = ARG.match(src, match.end())
            if not arg:
                stop(name, src, p, f"missing literal argument to {t}")
            keys = [s.strip() for s in arg[1].split(",")]
            if any(not re.fullmatch(KEY, k) for k in keys):
                stop(name, src, p, "malformed key in " + t)
            if t == r"\usepackage":
                if set(keys) - ALLOWED:
                    stop(name, src, p, f"unexpected packages {sorted(set(keys)-ALLOWED)}")
            elif t == r"\bibliography":
                n_bib += 1
                if keys != ["references"]:
                    stop(name, src, p, "expected references.bib")
            elif t in (r"\cite", r"\nocite"):
                citations.extend((k, p) for k in keys)
            elif len(keys) != 1:
                stop(name, src, p, t + " expects exactly one label")
            elif t == r"\label":
                if keys[0] in labels:
                    stop(name, src, p, "duplicate label " + keys[0])
                labels[keys[0]] = p
            else:
                references.append((keys[0], p))
    if stack:
        opening, p = stack[-1]
        stop(name, src, p, "unclosed " + opening)
    if n_doc != 1 or end_document is None or n_bib != 1:
        stop(name, src, 0, "need exactly one document and one bibliography")
    if re.sub(r"%[^\n]*", "", src[end_document:]).strip():
        stop(name, src, end_document, "material after document")
    for key, p in references:
        if key not in labels:
            stop(name, src, p, "undefined label " + key)
    for key, p in citations:
        if key not in bib:
            stop(name, src, p, "undefined citation " + key)
    unused = bib - {key for key, p in citations}
    if unused:
        stop(name, src, 0, f"uncited entries {sorted(unused)}")
    return (f"{len(labels)} labels, {len(references)} cross-references, "
            f"{len(citations)} citation keys in text, {len(bib)} bibliography entries")


def main():
    try:
        keys = bibliography((ROOT / "references.bib").read_text(encoding="utf-8-sig"))
        summary = manuscript((ROOT / "main.tex").read_text(encoding="utf-8-sig"), keys)
    except (OSError, ValueError) as exc:
        print(exc, file=sys.stderr)
        return 1
    print("Static LaTeX and BibTeX checks passed:", summary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
