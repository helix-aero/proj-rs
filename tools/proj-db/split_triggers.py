#!/usr/bin/env python3
"""Make the read-only image embedded in proj-rs out of a proj.db: no triggers, one more index.

The triggers of PROJ's proj.db (38 of them, 193 KB of SQL) check the rows of an insert or an update;
reads never run them. SQLite parses every trigger when it loads the schema, which costs about 2.7 MiB
of heap in a process (docs/PORTING-memory.md). So the read-only image has no triggers, and
`data/proj-triggers.sql` holds them, in their original order, for the writable copies to replay.

PROJ looks objects up by alias without an index on the names: every lookup reads the whole
`alias_name` table, and a CRS pair makes up to twelve of them (docs/PORTING-memory.md). The image has
that index, `proj_rs_alias_name`; it does not change a row nor the order of a result.

Usage: split_triggers.py <full proj.db> <data dir>
       split_triggers.py --restore <data dir> <out.db>
The first writes <data dir>/proj.db (no triggers) and <data dir>/proj-triggers.sql. The second
writes the full database again, by dropping the index and replaying the triggers. Standard library
only.
"""
import os
import shutil
import sqlite3
import sys
import tempfile

INDEX = "proj_rs_alias_name"


def restore(data_dir, out):
    shutil.copyfile(os.path.join(data_dir, "proj.db"), out)
    with open(os.path.join(data_dir, "proj-triggers.sql"), encoding="utf-8") as sql:
        conn = sqlite3.connect(out)
        conn.execute(f"DROP INDEX IF EXISTS {INDEX}")
        conn.executescript(sql.read())
        conn.commit()
        conn.close()


def main(source, data_dir):
    with tempfile.TemporaryDirectory() as tmp:
        stripped = os.path.join(tmp, "proj.db")
        shutil.copyfile(source, stripped)
        conn = sqlite3.connect(stripped)
        triggers = conn.execute(
            "SELECT name, sql FROM sqlite_master WHERE type = 'trigger' ORDER BY rowid"
        ).fetchall()
        with open(os.path.join(data_dir, "proj-triggers.sql"), "w", encoding="utf-8", newline="\n") as out:
            for _, sql in triggers:
                out.write(sql + ";\n")
        for name, _ in triggers:
            conn.execute(f'DROP TRIGGER "{name}"')
        conn.execute(f"CREATE INDEX {INDEX} ON alias_name(alt_name COLLATE NOCASE)")
        conn.commit()
        conn.execute("VACUUM")
        conn.close()
        shutil.copyfile(stripped, os.path.join(data_dir, "proj.db"))
    print(f"{len(triggers)} triggers -> proj-triggers.sql; proj.db without them, with {INDEX}")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--restore":
        restore(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 3:
        main(sys.argv[1], sys.argv[2])
    else:
        sys.exit(__doc__)
