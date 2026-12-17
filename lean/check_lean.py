"""Check the printed index, Lean sources and recorded axiom reports."""
import argparse
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
ENTRY = 'Pilot/PhaseRecovery.lean'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def need(ok, message):
    if not ok:
        raise SystemExit(message)


def read(f):
    return f.read_text(encoding='utf-8-sig')


def parse(log):
    result = []
    for line in log.splitlines():
        if not line.strip():
            continue
        empty = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if empty:
            result.append((empty[1], frozenset()))
            continue
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        need(match, 'Unexpected Lean output: ' + line[:130])
        name, names = match.groups()
        axioms = frozenset(s.strip() for s in names.split(',') if s.strip())
        need(axioms <= ALLOWED, 'Unapproved dependencies of ' + name)
        result.append((name, axioms))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log', type=Path)
    args = parser.parse_args()
    entry = read(ROOT / ENTRY)
    manifest = dict(line.split('  ', 1)[::-1] for line in read(ROOT / 'SHA256SUMS').splitlines())
    imports = [n.replace('.', '/') + '.lean' for n in
               re.findall(r'^import (Pilot\.PhaseRecovery\.\w+)$', entry, re.M)]
    need(len(imports) == len(set(imports)) == 236, 'Entry import count mismatch')
    files = {p.relative_to(ROOT).as_posix() for p in (ROOT / 'Pilot').rglob('*.lean')}
    need(set(manifest) == set(imports + [ENTRY]) == files, 'Unexpected or missing source')
    sources = {}
    for name, sha in manifest.items():
        path = ROOT / name
        need(hashlib.sha256(path.read_bytes()).hexdigest() == sha, 'Hash mismatch for ' + name)
        src = read(path)
        need(not re.search(r'\b(sorry|admit|unsafe|sorryAx|native_decide|axiom)\b', src),
             'Inspect prohibited token in ' + name)
        sources[name] = src.splitlines()
    checks = re.findall(r'^#print axioms (\S+)$', entry, re.M)
    recorded = parse(read(ROOT / 'axioms.txt'))
    need(len(checks) == len(set(checks)) == 1619, 'Missing or duplicate entry checks')
    need(checks == [n for n, _ in recorded], 'Declaration mismatch in axiom report')
    index = read(ROOT / 'AUDIT_REPORT.md')
    labels = re.findall(r'^`((?:thm|lem|prop|cor):\w+)`$', index, re.M)
    need(len(labels) == len(set(labels)) == 25, 'Paper label count mismatch')
    anchors = re.findall(r'\[`([^`]+)`\]\((Pilot/PhaseRecovery/\w+\.lean)#L(\d+)\)', index)
    need(len(anchors) == 694, 'Missing source links')
    for name, path, line in anchors:
        need('PhaseRecovery.' + name in checks, 'Unaudited name ' + name)
        need(path in sources and 0 < int(line) <= len(sources[path]) and
             name.rsplit('.', 1)[-1] in sources[path][int(line) - 1], 'Bad link to ' + name)
    paper = ROOT.parent / 'main.tex'
    if paper.is_file():
        tex = read(paper)
        keys = re.findall(r'\\label\{((?:thm|lem|prop|cor):\w+)\}', tex)
        need(labels == keys, 'The paper and index have different labels or ordering')
        formal = tex.split(r'\label{sec:formal}')[1]
        for key in keys:
            need(r'\ref{' + key + '}' in formal, 'Paper index omits ' + key)
        for row in formal.splitlines():
            if not row.startswith(r'\ref{'):
                continue
            key = row.split('}', 1)[0][5:]
            section = index.split('`' + key + '`\n', 1)[1].split('\n### ', 1)[0]
            for name in re.findall(r'\\texttt\{([^}]*)\}', row):
                name = name.replace(r'\_', '_')
                need('[`' + name + '`]' in section, 'Paper index mismatch for ' + name)
    print('Verified 237 source hashes, 25 paper entries, 694 links and 1,619 recorded axiom lists.')
    if args.log:
        need(parse(read(args.log)) == recorded, 'Lean output differs from the recorded report')
        print('All 1,619 axiom reports match the supplied log.')
    else:
        print('Offline check. Use --log to check fresh output from the Lean entry point.')


if __name__ == '__main__':
    main()
