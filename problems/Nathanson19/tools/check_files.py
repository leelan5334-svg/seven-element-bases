"""Check all files listed in SHA256SUMS. No file changes or network access."""
from hashlib import file_digest
from pathlib import Path, PurePosixPath
import re

root=Path(__file__).resolve().parents[1]
manifest=(root/"SHA256SUMS").read_text(encoding="utf-8").splitlines()
seen=set()
for line in manifest:
    match=re.fullmatch(r'([a-f0-9]{64})  ([\w./-]+)',line)
    if not match: raise SystemExit("Malformed checksum entry")
    digest,key=match.groups()
    rel=PurePosixPath(key)
    if rel.is_absolute() or '..' in rel.parts or key in seen or key=='SHA256SUMS':
        raise SystemExit("Unexpected checksum entry")
    seen.add(key)
    path=root/rel
    if not path.resolve().is_relative_to(root) or not path.is_file():raise SystemExit("Missing file "+key)
    with path.open("rb") as f:
        if file_digest(f,'sha256').hexdigest()!=digest:raise SystemExit("Digest mismatch for "+key)
if not seen:raise SystemExit("Empty manifest")
print(f"PASS SHA256SUMS for {len(seen)} listed files.")
