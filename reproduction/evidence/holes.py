"""Locate real Lean sorry tokens without touching comments or string literals."""
import re


def hole_spans(source):
    spans, i, depth = [], 0, 0
    while i < len(source):
        if source.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and source.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end < 0 else end + 1
        elif source[i] in ('"', '«'):
            close = '"' if source[i] == '"' else '»'
            i += 1
            while i < len(source):
                if source[i] == '\\' and close == '"':
                    i += 2
                elif source[i] == close:
                    i += 1
                    break
                else:
                    i += 1
        elif source[i].isalpha() or source[i] == '_':
            start = i
            while i < len(source) and (source[i].isalnum() or source[i] in "_'!?"):
                i += 1
            if source[start:i] == 'sorry':
                spans.append((start, i))
        elif source[i] == "'" and re.match(r"'(?:\\.|[^'\n])'", source[i:]):
            i += len(re.match(r"'(?:\\.|[^'\n])'", source[i:]).group())
        else:
            i += 1
    if depth:
        raise ValueError('unclosed Lean block comment')
    return spans


def instrument(source):
    spans = hole_spans(source)
    if not spans:
        raise ValueError('problem contains no proof holes')
    chunks, last = [], 0
    for index, (start, end) in enumerate(spans, 1):
        chunks.extend((source[last:start], 'ntbench_hole ' + str(index)))
        last = end
    chunks.append(source[last:])
    return 'import Harness\n' + ''.join(chunks), len(spans)
