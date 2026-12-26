"""Reduction of a failing D program: lines and blocks first, then expressions"""

import re
import time


def balanced(lines):
    text = ''.join(lines)
    return text.count('{') == text.count('}')


def blocks(lines):
    """(line of the {, line after the }) of the blocks whose braces have lines of their own, largest first"""
    out, stack = [], []
    for i, line in enumerate(lines):
        s = line.strip()
        if s == '{':
            stack.append(i)
        elif s.startswith('}') and stack:
            out.append((stack.pop(), i + 1))
    return sorted(out, key=lambda b: b[0] - b[1])


def line_edits(lines):
    """(from, to, lines instead) worth trying"""
    n = len(lines)
    size = n // 2
    while size >= 1 and n / size <= 64:
        for i in range(0, n, size):
            yield i, min(n, i + size), []
        size //= 2
    for a, b in blocks(lines):
        if a:
            yield a - 1, b, []                      # with the line before (if, for, ...)
            yield a - 1, b, lines[a + 1:b - 1]      # only what is in it
        yield a, b, []
    for i in range(n - 1, -1, -1):
        yield i, i + 1, []


def parens(text):
    stack, out = [], []
    for i, ch in enumerate(text):
        if ch == '(':
            stack.append(i)
        elif ch == ')' and stack:
            out.append((stack.pop(), i + 1))
    return sorted(out, key=lambda p: p[0] - p[1])


PIECES = re.compile(r'''
    ,\s*[^,()]*(?=[,)]) | (?<=\()[^,()]+,\s*       # an argument or parameter
    | \w+\ [&|^=<>+*/%-]+\                         # a left operand
    | cast\(\w+\)\ ?
    | foreach[^{;]*;\ [^{;]*;                      # a loop of one statement
    | ^[^\n]*;\s*$
    | =\ [^;{}\n]*(?=;)                            # an initializer
    | pragma\(\w+,\ \w+\)
    ''', re.M | re.X)


def text_edits(text):
    """(from, to, text instead) worth trying"""
    for a, b in parens(text):
        group = text[a:b]
        if len(group) > 3:
            yield a, b, '(0)'
            yield a, b, '(1)'
        if text[:a].endswith(')'):
            continue
        # an operand in place of the whole
        depth, ops = 0, []
        for m in re.finditer(r'[()]| (?:[-+*/%&|^<>=!?:]+) ', group[1:-1]):
            if m[0] == '(':
                depth += 1
            elif m[0] == ')':
                depth -= 1
            elif depth == 0:
                ops.append((m.start() + 1, m.end() + 1))
        if ops:
            yield a, b, '(' + group[1:ops[0][0]] + ')'
            yield a, b, '(' + group[ops[-1][1]:-1] + ')'
        if group.startswith('((') and group.endswith('))'):
            yield a, b, group[1:-1]
    for m in PIECES.finditer(text):
        yield m.start(), m.end(), ''


def descend(state, edits, interesting, deadline):
    """Makes the edits that keep the failure until none does, or the time is up"""
    start = 0
    while time.time() < deadline:
        todo = [e for e in edits(state) if state[e[0]:e[1]] != e[2]]
        for k in range(start, len(todo)):
            if time.time() >= deadline:
                return state
            a, b, new = todo[k]
            candidate = state[:a] + new + state[b:]
            if interesting(candidate):
                state = candidate
                start = max(0, k - 2)       # carry on from there
                break
        else:
            if start == 0:
                break
            start = 0
    return state


def reduce_program(text, interesting, seconds):
    """The smallest program found in that time for which interesting(text) holds, as it does for text"""
    deadline = time.time() + seconds
    lines = [line for line in text.split('\n') if line.strip()]
    lines = descend(lines, line_edits, lambda ls: balanced(ls) and interesting('\n'.join(ls)), deadline)
    return descend('\n'.join(lines), text_edits, interesting, deadline)
