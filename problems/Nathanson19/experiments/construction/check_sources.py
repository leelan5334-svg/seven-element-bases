"""Optional source concordance check. Requires pypdf for the local JIS PDF.

The independent numerical verification (verify_wide.py) needs no pypdf.
"""
from csv import DictReader
from hashlib import sha256
import json
import logging
from pathlib import Path
from zipfile import ZipFile

from pypdf import PdfReader

HERE = Path(__file__).resolve().parent
REF = HERE.parents[1] / "references"


def must(b, context):
    if not b:
        raise ValueError(context)


def ref(name):
    item = next(x for x in json.loads((REF / "sources.json").read_text(encoding="utf-8"))
                if x["file"] == name)
    path = REF / "raw" / name
    digest = sha256(path.read_bytes()).hexdigest()
    must(digest == item["sha256"], name)
    print(digest, name)
    return path


def main():
    # The bundled extraction backend logs irrelevant optional font metadata.
    logging.getLogger("pypdf").setLevel(logging.ERROR)
    pages = PdfReader(ref("Challis-Robinson-2010.pdf")).pages
    text = {n: {" ".join(line.split()) for line in pages[n-1].extract_text().splitlines()}
            for n in (10, 11, 13, 14)}
    with ZipFile(ref("Schubr-ed1-package.zip")) as archive:
        sets = archive.read("verification/sets.txt").decode("utf-8").splitlines()
    with (HERE / "seed_rows.csv").open(encoding="utf-8", newline="") as f:
        rows = list(DictReader(f))
    counts = [0, 0, 0]
    for row in rows:
        t, L = int(row["t"]), int(row["L"])
        A = list(map(int, row["A"].split()))
        source = row["source_A"]
        if source.startswith("Schubr"):
            source_line = " ".join(map(str, [len(A), t, L, *A]))
            must(source_line in sets, source_line)
            counts[0] += 1
        elif len(A) > 4:
            n = int(source.rsplit(".", 1)[1])
            source_line = " ".join(map(str, [t, L-1, *A[1:]]))
            must(source_line in text[n], (n, source_line))
            counts[1] += 1
        else:
            must(source.endswith(".10") and row["source_B"] == source, source)
            must("0 3 1 1 0 0 0" in text[10], "CR three-denomination coefficients")
            # CR (2010), p. 10, displayed formula and r=0 coefficients.
            x, r = divmod(t, 9)
            a = 6*x + 3
            b = 2*x + 1 + (2*x + 1)*a
            must(r == 0 and t >= 23 and A == [0,1,a,b] and
                 L == 1 + 4*x + 2*x*a + 3*x*b, (t, L, A))
            must(row["A"] == row["B"] and t == int(row["u"]) and L == int(row["K"]), row)
            counts[2] += 1
        if row["source_B"] == "elementary":
            B = list(map(int, row["B"].split()))
            u, K = int(row["u"]), int(row["K"])
            must((u, K, B) in [(0, 1, [0]), (1, 2, [0, 1]),
                                 (12, 25, [0, 1, 13]), (15, 31, [0, 1, 16])], B)
    must(counts == [6, 13, 3], counts)
    print("PASS Schubr data rows, CR printed rows, CR formula evaluations:", *counts)
    print("Frozen seed_rows.csv sha256:", sha256((HERE / "seed_rows.csv").read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
