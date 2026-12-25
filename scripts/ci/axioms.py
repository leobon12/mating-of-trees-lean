#!/usr/bin/env python3
"""After the build: on which axioms do the items and the numbered statements rest?
  scripts/ci/axioms.py                  all theorems of the lists below
  scripts/ci/axioms.py MODULE ...       only those which stand in the modules named (e.g. MoT.ItemsA)
The names come from the tables of OPEN.md (Lean name, file, state), from the table of the 19 items in README.md (links to
MoT/Items*.lean, namespace MoT.Items), and from MoTWeld/README.md (76.2, 76.3).
Fails if a theorem is missing, or rests on more than the three standard axioms of Lean. A theorem which OPEN.md does not
call proved may rest on `sorryAx` too; the output says so."""
import os, re, subprocess, sys

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def read(path):
    with open(path, encoding='utf-8') as f:
        return f.read()


def module(path):
    if not os.path.exists(path):
        sys.exit(f'{path} is named in a list and does not exist')
    return path[:-len('.lean')].replace('/', '.')


def lists():
    """name -> (module, True if it has to be proved)"""
    names = {}
    for name, path, state in re.findall(r'^\| `([^`]+)` \| `([^`]+\.lean)` \| ([^|]*?) *\|', read('OPEN.md'), re.M):
        names[name] = (module(path), state == 'proved')
    if len(names) < 100:
        sys.exit(f'only {len(names)} names in the tables of OPEN.md: has their form changed?')
    items = re.findall(r'\[`(item_[^`]+)`\]\((MoT/Items\w*\.lean)\)', read('README.md'))
    if len({re.match(r'item_1_\d+', name)[0] for name, _ in items}) != 19:
        sys.exit('the table of README.md does not have the 19 items')
    for name, path in items:
        names['MoT.Items.' + name] = (module(path), True)
    weld = re.findall(r'^- \*\*76\.\d\*\* `([^`]+)`', read('MoTWeld/README.md'), re.M)
    if len(weld) != 2:
        sys.exit('MoTWeld/README.md does not name the two theorems 76.2 and 76.3')
    for name in weld:
        names[name] = (module('MoTWeld/Nodes76.lean'), True)
    return names


def ask(modules, names):
    """name -> its axioms, from one run of Lean with these modules"""
    text = ''.join(f'import {m}\n' for m in modules) + ''.join(f'#print axioms {n}\n' for n in names)
    run = subprocess.run(['lake', 'env', 'lean', '--stdin'], input=text, capture_output=True, text=True)
    out = run.stdout + run.stderr
    found = {}
    for m in re.finditer(r"'([^\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out):
        found[m[1]] = {a.strip() for a in (m[2] or '').split(',') if a.strip()}
    if len(modules) > 1 and not found:
        # nothing at all: the modules cannot be imported together (two of them use one name); ask for each half
        print(f'{len(modules)} modules cannot be imported together: {out[:300]}', flush=True)
        for half in (modules[:len(modules) // 2], modules[len(modules) // 2:]):
            found.update(ask(half, [n for n in names if where[n][0] in half]))
        return found
    for line in out.split('\n'):
        if 'error' in line:
            print(line[:300])
    return found


where = lists()
only = set(sys.argv[1:])
if only:
    where = {n: v for n, v in where.items() if v[0] in only}
    if only - {v[0] for v in where.values()}:
        sys.exit(f'no name of the lists stands in {", ".join(sorted(only - {v[0] for v in where.values()}))}')
axioms = ask(sorted({m for m, _ in where.values()}), list(where))
bad, unproved = [], []
for name, (mod, proved) in where.items():
    if name not in axioms:
        bad.append(f'{name} ({mod}): no answer')
        continue
    more = axioms[name] - STANDARD
    if not proved and more == {'sorryAx'}:
        unproved.append(name)
    elif more:
        bad.append(f'{name} ({mod}): {", ".join(sorted(more))}')
good = len(where) - len(bad) - len(unproved)
summary = [f'{good} of {len(where)} theorems rest on {", ".join(sorted(STANDARD))} at most.']
summary += [f'Not proved, as OPEN.md says: {n}' for n in unproved] + [f'ERROR {b}' for b in bad]
print('\n'.join(summary))
if os.environ.get('GITHUB_STEP_SUMMARY'):
    with open(os.environ['GITHUB_STEP_SUMMARY'], 'a', encoding='utf-8') as f:
        f.write('\n\n'.join(summary) + '\n')
sys.exit(1 if bad else 0)
