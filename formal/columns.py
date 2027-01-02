#!/usr/bin/env python3
"""Checks that the Rust reads no column that its SQL query does not give, and writes formal/columns.tsv.

columns.py [--check]

A line of an answer is a `Vec` of cells, read by constant indices: `row[38]`. SQLite says how many columns a whole query gives; for a
query built in pieces, the columns of its first SELECT are counted. An index is compared with the narrowest query of the
function. READ holds the functions this does not settle, read by hand: the number of columns and where they come from.
"""

import collections
import pathlib
import re
import sqlite3
import sys

import sites

ROWS = r"\b(?:row|step)\[(\d+)\]"
TEXT = re.compile(r'"((?:[^"\\]|\\.)*)"', re.S)
READ = {
    "alias_from_official_name": (2, "both queries give `auth_name, code`"),
    "collect_geodetic_crs": (2, "both callers ask `auth_name, code`"),
    "concatenated": (9, "`row` is of the operation; `step`, of the second query, is read up to its third and last column"),
    "create_projected_crs_from_existing": (3, "`row[2]` is of the first query"),
    "crs_codes_intermediate_operations": (20, "16 columns, then 4 in both branches"),
    "datum_based_intermediate_operations": (11, "the situation, then 10 columns"),
    "ensemble_members": (2, "both callers ask `member_auth_name, member_code`"),
    "geodetic_datum": (12, "`row` is of the first query; the second is read by `ensemble_members`"),
    "get_aliases": (2, "`row[1]` is of the first query"),
    "get_authority_codes": (1, "every text of `ObjectType::sql` asks the code"),
    "get_crs_info_list": (12, "`SELECT *` of a union of 12 columns, which SQLite wants of one width"),
    "has_single_esri_name": (1, "`COUNT(*)`"),
    "is_stripped_embedded_image": (1, "`count(*)`"),
    "name_rows": (6, "the outer SELECT names 6 columns"),
    "official_name_from_alias": (4, "`row[3]` is of the query of four columns, `OBJECTS_OF_ALIAS` is read up to its third and last"),
    "official_from_alias": (4, "three columns of `OBJECTS_OF_ALIAS`, then four of the union"),
    "proj_method_operation": (72, "the line of `other_transformation`"),
    "single_epsg_geodetic_datum": (2, "`row[1]` is of the second query"),
    "vertical_datum": (8, "`row` is of the first query; the second is read by `ensemble_members`"),
}


def width(database, sql):
    try:
        return len(database.execute(re.sub(r"\{[^}]*\}", "1", sql), [None] * sql.count("?")).description)
    except sqlite3.Error:
        pass
    columns = re.sub(r"^\s*SELECT\s+(DISTINCT\s+)?", "", sql)
    depth, count = 0, 1
    for i, char in enumerate(columns):
        depth += (char == "(") - (char == ")")
        if depth == 0 and char == ",":
            count += 1
        if depth == 0 and re.match(r"\s(FROM|UNION)\b", columns[i:]):
            return count if not re.search(r"[{*]", columns[:i]) else 0
    return 0


def main():
    database = sqlite3.connect(f"file:{sites.ROOT / 'data/proj.db'}?mode=ro", uri=True)
    settled, wrong = [], []
    text = collections.defaultdict(list)
    for path, start, end, item in sites.named():
        if path not in text:
            text[path] = (sites.ROOT / path).read_text(encoding="utf-8").split("\n")
        body = "\n".join(text[path][start - 1 : end])
        read = [int(column) for column in re.findall(ROWS, body)]
        if not read:
            continue
        name = item.split("::")[-1]
        asked = [
            width(database, re.sub(r"\\\n\s*", "", m[1]).replace('\\"', '"'))
            for m in TEXT.finditer(body)
            if re.match(r"\s*(?:SELECT|WITH)\b", m[1])
        ]
        most = max(read)
        if name in READ:
            columns, how = READ[name]
            if most >= columns:
                wrong.append(f"{path} {item}: column {most} of {columns}")
        elif asked and most < min(asked) and not re.search(r"\bprojdb::[A-Z_]+\b", body):
            columns, how = min(asked), "the query"
        else:
            wrong.append(f"{path} {item}: columns up to {most}, queries of {asked}")
            continue
        settled.append(f"{path}\t{item}\t{len(read)}\t{most + 1}\t{columns}\t{how}\n")
    if wrong:
        sys.exit("\n".join(wrong))
    result = "file\titem\tindex\tread\tgiven\tfrom\n" + "".join(sorted(settled))
    target = pathlib.Path(sites.FORMAL / "columns.tsv")
    if "--check" in sys.argv:
        if not target.exists() or target.read_text(encoding="utf-8") != result:
            sys.exit("columns.tsv is not up to date")
        return
    target.write_text(result, encoding="utf-8")


main()
