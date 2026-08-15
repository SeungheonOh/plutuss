#!/usr/bin/env python3
"""Measure exact and parameterized repetition in a Plutuss DAG-rendered query."""

from __future__ import annotations

import argparse
import hashlib
import re
from dataclasses import dataclass
from pathlib import Path


# Accept current compact `$<base62>` names and legacy debug artifacts.  The
# symbol-boundary guards keep compiler names such as `$rec$...` and `$u$...`
# out of parameterized-expression matching.
DAG_NAME = re.compile(
    r"(?:\|moist\.dag\.\d+\|"
    r"|(?<![A-Za-z0-9_.$])\$[0-9A-Za-z]+(?![A-Za-z0-9_.$]))"
)


def skip_space(text: str, index: int) -> int:
    while index < len(text) and text[index].isspace():
        index += 1
    return index


def atom_end(text: str, index: int) -> int:
    if text[index] == "|":
        index += 1
        while index < len(text):
            if text[index] == "\\" and index + 1 < len(text):
                index += 2
            elif text[index] == "|":
                return index + 1
            else:
                index += 1
        raise ValueError("unterminated quoted identifier")
    if text[index] == '"':
        index += 1
        while index < len(text):
            if text[index] == '"':
                if index + 1 < len(text) and text[index + 1] == '"':
                    index += 2
                else:
                    return index + 1
            else:
                index += 1
        raise ValueError("unterminated string")
    while (index < len(text) and not text[index].isspace()
           and text[index] not in "()"):
        index += 1
    return index


def expression_end(text: str, index: int) -> int:
    index = skip_space(text, index)
    if text[index] != "(":
        return atom_end(text, index)
    depth = 0
    cursor = index
    while cursor < len(text):
        char = text[cursor]
        if char in ('"', "|"):
            cursor = atom_end(text, cursor)
            continue
        if char == ";":
            newline = text.find("\n", cursor)
            cursor = len(text) if newline < 0 else newline + 1
            continue
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                return cursor + 1
        cursor += 1
    raise ValueError("unterminated expression")


def parse_dag_let(text: str, index: int) -> tuple[str, str, int] | None:
    index = skip_space(text, index)
    if not text.startswith("(let", index):
        return None
    cursor = skip_space(text, index + 4)
    if not text.startswith("((", cursor):
        return None
    cursor = skip_space(text, cursor + 2)
    name_end = atom_end(text, cursor)
    name = text[cursor:name_end]
    if not DAG_NAME.fullmatch(name):
        return None
    rhs_start = skip_space(text, name_end)
    rhs_end = expression_end(text, rhs_start)
    cursor = skip_space(text, rhs_end)
    if not text.startswith("))", cursor):
        raise ValueError(f"malformed binding for {name}")
    return name, text[rhs_start:rhs_end], cursor + 2


def digest(value: str) -> bytes:
    return hashlib.blake2b(value.encode("utf-8"), digest_size=16).digest()


def canonicalize(rhs: str) -> tuple[str, int]:
    names: dict[str, int] = {}

    def replace(match: re.Match[str]) -> str:
        name = match.group(0)
        if name not in names:
            names[name] = len(names)
        return f"$p{names[name]}"

    return DAG_NAME.sub(replace, rhs), len(names)


def replace_aliases(rhs: str, aliases: dict[str, str]) -> str:
    return DAG_NAME.sub(
        lambda match: aliases.get(match.group(0), match.group(0)), rhs
    )


@dataclass
class Group:
    count: int
    bytes: int
    argument_count: int
    example: str


def add_group(groups: dict[bytes, Group], key: bytes, length: int,
              argument_count: int, example: str) -> None:
    group = groups.get(key)
    if group is None:
        groups[key] = Group(1, length, argument_count, example)
    else:
        group.count += 1
        group.bytes += length


def shorten(value: str, maximum: int = 260) -> str:
    flat = " ".join(value.split())
    return flat if len(flat) <= maximum else flat[:maximum - 3] + "..."


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("query", type=Path)
    parser.add_argument("--top", type=int, default=20)
    parser.add_argument(
        "--deduplicate-output", type=Path,
        help="write a query with duplicate sequential DAG bindings aliased",
    )
    args = parser.parse_args()

    text = args.query.read_text(encoding="utf-8")
    marker = "\n(assert (let (("
    assertion = text.rfind(marker)
    if assertion < 0:
        raise SystemExit("final DAG-rendered assertion not found")
    body_start = assertion + len("\n(assert ")
    cursor = body_start
    exact: dict[bytes, Group] = {}
    templates: dict[bytes, Group] = {}
    bindings = 0
    rhs_bytes = 0
    aliases: dict[str, str] = {}
    seen_rewritten_rhs: dict[str, str] = {}
    kept_bindings = 0
    deduplicated = None
    if args.deduplicate_output:
        deduplicated = args.deduplicate_output.open(
            "w", encoding="utf-8", newline="\n"
        )
        deduplicated.write(text[:body_start])

    while True:
        parsed = parse_dag_let(text, cursor)
        if parsed is None:
            break
        name, rhs, cursor = parsed
        bindings += 1
        rhs_bytes += len(rhs)
        add_group(exact, digest(rhs), len(rhs), 0, rhs)
        canonical, arguments = canonicalize(rhs)
        add_group(
            templates,
            digest(f"{arguments}\0{canonical}"),
            len(rhs), arguments, canonical,
        )
        if deduplicated:
            rewritten = replace_aliases(rhs, aliases)
            previous_name = seen_rewritten_rhs.get(rewritten)
            if previous_name is not None:
                aliases[name] = previous_name
            else:
                seen_rewritten_rhs[rewritten] = name
                deduplicated.write(f"(let (({name} {rewritten})) ")
                kept_bindings += 1

    if deduplicated:
        root_start = skip_space(text, cursor)
        root_end = expression_end(text, root_start)
        deduplicated.write(replace_aliases(text[root_start:root_end], aliases))
        deduplicated.write(")" * kept_bindings)
        deduplicated.write(")")
        suffix = skip_space(text, root_end)
        for _ in range(bindings + 1):
            if suffix >= len(text) or text[suffix] != ")":
                raise ValueError("malformed closing sequence after final assertion")
            suffix += 1
        deduplicated.write(text[suffix:])
        deduplicated.close()

    repeated_exact = [group for group in exact.values() if group.count > 1]
    repeated_templates = [group for group in templates.values()
                          if group.count > 1]
    print(f"DAG bindings: {bindings:,}")
    print(f"binding RHS bytes: {rhs_bytes:,}")
    print(f"distinct exact RHS: {len(exact):,}")
    print(f"repeated exact RHS groups: {len(repeated_exact):,}")
    print(f"repeated exact RHS instances: "
          f"{sum(group.count for group in repeated_exact):,}")
    print(f"bytes in repeated exact RHS instances: "
          f"{sum(group.bytes for group in repeated_exact):,}")
    print(f"maximum whole-RHS bytes removable by exact CSE: "
          f"{sum(group.bytes - len(group.example) for group in repeated_exact):,}")
    print(f"distinct parameterized templates: {len(templates):,}")
    print(f"repeated template groups: {len(repeated_templates):,}")
    print(f"repeated template instances: "
          f"{sum(group.count for group in repeated_templates):,}")
    print(f"bytes in repeated whole-RHS template instances: "
          f"{sum(group.bytes for group in repeated_templates):,}")
    if args.deduplicate_output:
        print(f"cascade-CSE bindings kept: {kept_bindings:,}")
        print(f"cascade-CSE bindings removed: {bindings - kept_bindings:,}")

    print("\nTop repeated exact whole-RHS expressions:")
    ranked_exact = sorted(
        repeated_exact,
        key=lambda group: (group.bytes, group.count), reverse=True,
    )
    for index, group in enumerate(ranked_exact[:args.top], 1):
        print(
            f"{index:2}. count={group.count:,} bytes={group.bytes:,}: "
            f"{shorten(group.example)}"
        )

    print("\nTop parameterized whole-RHS templates:")
    ranked = sorted(
        repeated_templates,
        key=lambda group: (group.bytes, group.count), reverse=True,
    )
    for index, group in enumerate(ranked[:args.top], 1):
        print(
            f"{index:2}. count={group.count:,} bytes={group.bytes:,} "
            f"parameters={group.argument_count}: {shorten(group.example)}"
        )


if __name__ == "__main__":
    main()
