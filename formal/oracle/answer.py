#!/usr/bin/env python3
"""Answers the queries the oracle could not, from proj.db, into its record.

    answer.py proj.db errors record      `errors`: what the oracle wrote on its error output
"""
import sqlite3
import struct
import sys

ESCAPES = {"\\": "\\\\", "\n": "\\n", "\t": "\\t"}


def escape(text):
    return "".join(ESCAPES.get(c, c) for c in text)


def unescape(text):
    out, i = [], 0
    while i < len(text):
        if text[i] == "\\":
            out.append({"n": "\n", "t": "\t"}.get(text[i + 1], text[i + 1]))
            i += 1
        else:
            out.append(text[i])
        i += 1
    return "".join(out)


def parameter(text):
    kind, value = text[:1], text[1:]
    if kind == "i":
        return int(value)
    if kind == "r":
        return struct.unpack("<d", struct.pack("<Q", int(value)))[0]
    return value if kind == "t" else None


def cell(value):
    if value is None:
        return "n"
    if isinstance(value, int):
        return f"i{value}"
    if isinstance(value, float):
        return "r" + str(struct.unpack("<Q", struct.pack("<d", value))[0])
    return "t" + value


def main():
    database, errors, record = sys.argv[1:4]
    connection = sqlite3.connect(f"file:{database}?mode=ro", uri=True)
    added = 0
    with open(record, "a", encoding="utf-8") as out:
        for line in dict.fromkeys(open(errors, encoding="utf-8").read().split("\n")):
            if not line.startswith("missed\t"):
                continue
            line = line[len("missed\t") :]
            sql, *parameters = unescape(line).split("\x1f")
            try:
                rows = connection.execute(sql, [parameter(p) for p in parameters]).fetchall()
            except sqlite3.Error as error:
                print(f"{error}: {sql[:120]!r} {parameters}", file=sys.stderr)
                continue
            out.write("Q\t" + line + "\n")
            for row in rows:
                out.write("\t".join(["R", *(escape(cell(value)) for value in row)]) + "\n")
            added += 1
    print(added)


if __name__ == "__main__":
    main()
