#!/usr/bin/env python3
"""Mechanically format Plutuss SMT-LIB without changing its expressions."""

from __future__ import annotations

import argparse
import re
from collections.abc import Iterator
from pathlib import Path


Token = tuple[str, str]
ENCODED_IDENTIFIER = re.compile(r"\$u\$(\d+(?:_\d+)*)\Z")


def tokens(text: str) -> Iterator[Token]:
    index = 0
    size = len(text)
    while index < size:
        char = text[index]
        if char.isspace():
            index += 1
            continue
        if char in "()":
            yield (char, char)
            index += 1
            continue
        if char == ";":
            end = text.find("\n", index)
            if end < 0:
                end = size
            yield ("comment", text[index:end])
            index = end
            continue
        if char == '"':
            start = index
            index += 1
            while index < size:
                if text[index] == '"':
                    if index + 1 < size and text[index + 1] == '"':
                        index += 2
                    else:
                        index += 1
                        break
                else:
                    index += 1
            yield ("atom", text[start:index])
            continue
        if char == "|":
            start = index
            index += 1
            while index < size:
                if text[index] == "\\" and index + 1 < size:
                    index += 2
                elif text[index] == "|":
                    index += 1
                    break
                else:
                    index += 1
            yield ("atom", text[start:index])
            continue
        start = index
        while (index < size and not text[index].isspace()
               and text[index] not in "();"):
            index += 1
        yield ("atom", text[start:index])


def with_lookahead(stream: Iterator[Token]) -> Iterator[tuple[Token, Token | None]]:
    try:
        current = next(stream)
    except StopIteration:
        return
    for following in stream:
        yield current, following
        current = following
    yield current, None


def readable_identifier(atom: str) -> str:
    match = ENCODED_IDENTIFIER.fullmatch(atom)
    if not match:
        return atom
    try:
        decoded = "".join(chr(int(part)) for part in match.group(1).split("_"))
    except (ValueError, OverflowError):
        return atom
    if not decoded or not all(character.isprintable() for character in decoded):
        return atom
    if "|" in decoded or "\\" in decoded:
        return atom
    return f"|user::{decoded}|"


def format_smt(text: str, output, width: int, decode_identifiers: bool) -> None:
    depth = 0
    column = 0
    previous: str | None = None
    close_run = 0

    def newline(indent: int = 0) -> None:
        nonlocal column, previous, close_run
        if column:
            output.write("\n")
        if indent:
            output.write(" " * indent)
        column = indent
        previous = "newline"
        close_run = 0

    def write(value: str) -> None:
        nonlocal column
        output.write(value)
        column += len(value)

    output.write("; Mechanically formatted from the exact Plutuss/Z3 query.\n")
    if decode_identifiers:
        output.write(
            "; Sanitized user names are consistently alpha-renamed to "
            "|user::<original>|.\n"
        )
    else:
        output.write("; Whitespace and these comments are the only additions.\n")
    for (kind, value), following in with_lookahead(tokens(text)):
        next_head = following[1] if following and following[0] == "atom" else None
        indent = min(depth, 12) * 2

        if kind == "comment":
            newline(indent if depth else 0)
            write(value)
            newline()
        elif kind == "(":
            if depth == 0:
                newline()
            elif next_head == "let":
                # DAG rendering produces hundreds of thousands of sequential,
                # syntactically nested lets. Keep them vertically aligned.
                newline(2 if depth > 1 else indent)
            elif column >= width:
                newline(indent)
            elif previous not in (None, "(", "newline"):
                write(" ")
            write("(")
            depth += 1
            previous = "("
            close_run = 0
        elif kind == ")":
            if close_run >= 40:
                newline(min(max(depth - 1, 0), 12) * 2)
            write(")")
            depth = max(depth - 1, 0)
            previous = ")"
            close_run += 1
            if depth == 0:
                newline()
        else:
            if decode_identifiers:
                value = readable_identifier(value)
            needs_space = previous not in (None, "(", "newline")
            if needs_space and column + 1 + len(value) > width:
                newline(indent)
                needs_space = False
            if needs_space:
                write(" ")
            write(value)
            previous = "atom"
            close_run = 0
    newline()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--width", type=int, default=100)
    parser.add_argument(
        "--decode-identifiers", action="store_true",
        help="alpha-rename encoded external names to readable quoted symbols",
    )
    args = parser.parse_args()
    if args.width < 40:
        parser.error("--width must be at least 40")
    source = args.input.read_text(encoding="utf-8")
    with args.output.open("w", encoding="utf-8", newline="\n") as output:
        format_smt(source, output, args.width, args.decode_identifiers)


if __name__ == "__main__":
    main()
