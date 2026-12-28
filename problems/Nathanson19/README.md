# Diameters of extremal seven-element additive bases

Reproducibility materials for the research note dated 27 December 2026. The [PDF](output/pdf/seven-bases.pdf) and [LaTeX source](paper/seven-bases.tex) are included. All commands below start from the extracted directory containing this README. The proof project has no dependency on a separate private development.

For every fixed integer h at least 2, only finitely many seven-element integer sets maximize the initial interval in their h-fold sumset. Each extremal diameter has order h to the fifth, uniformly in the set. Repetitions are allowed, exactly h summands are used, negative integers are allowed and the set need not contain zero. The exact optimum and the list of possible diameters are not determined.

## Check the numerical certificate

Using Python 3.11 or later, the following require only the standard library.

~~~text
python -B -X utf8 paper/check_table.py --compare experiments/construction/seed_rows.csv
python -B -X utf8 tools/seed_table.py
python -B -X utf8 experiments/construction/verify_wide.py
python -B -X utf8 tools/stress.py
~~~

The first command checks every printed minimum and reads its inputs directly from TeX. The second matches the CSV data to [Seeds.lean](lean/Seeds.lean). The third computes the interval certificates using bitsets and minimum-term counts and compares every field of the supplied [202-row file](experiments/construction/witnesses.csv). The fourth tests finite instances of the exchange, packing and determinant arguments. Finite tests alone do not establish a general theorem.

An additional, independent calculation reads the actual PDF table and uses enumeration of multiplicities and interval merging. It requires the Python package pypdfium2. Run the following from the same directory.

~~~text
python -B -X utf8 tools/review_pdf.py
~~~

[Interval details](verification/intervals.csv) record the two factor lengths and the actual first missing numbers in each factor. In the product column only the guaranteed coverage is asserted. At order 26 the three distinct sets in the paper have first gaps 149097, 134871 and 67826. The factor proof for the last one needs only 67600 consecutive integers. For large products the scripts check both factors without materializing the product sumset. The product implication itself is proved in Lean.

## Build the formal proof

Install Elan and Git. The Lean toolchain is pinned to 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). The exact Mathlib commit is fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Keep the supplied manifest with all nine pinned dependency revisions. With network access for the packages and their caches, or equivalent locally provisioned checkouts, run the following.

~~~text
cd lean
lake exe cache get
lake build
lake env lean -j2 -DwarningAsError=true Audit.lean
lake env lean -j2 -DwarningAsError=true MainAudit.lean
cd ..
python -B -X utf8 tools/verify.py
~~~

The project has 24 mathematical modules and two additional audit drivers. The last command independently rebuilds all 26 files into an empty directory below .build, checks the compiler and package revisions, rejects proof placeholders and requires all 84 reports to use only subsets of propext, Classical.choice and Quot.sound. It does not edit the bundled reports. Use --lean-only to skip numerical cross-checks. Set N19_PROJECT to the directory containing .lake/packages for an existing compatible Mathlib installation. Use N19_LEAN to select a specific Lean executable if needed. The recorded build used Windows, Python 3.12, locally provisioned pinned Git checkouts and cached dependency modules. No fresh network installation on another operating system is claimed.

Start with [Specification.lean](lean/Specification.lean). Its independent definitions use words indexed by Fin h, closed integer intervals, a maximal endpoint, and an attained maximum of absolute pairwise distances. Theorems word_iff, through_iff, available_lt, endpoint_max, endpoint_exists, best_iff, exact_iff, mem_spectrum and finite_iff connect those definitions to the proof. In particular the upper cutoff used to define endpoint cannot discard an attainable endpoint. The theorem seven_original asserts nonemptiness and finiteness of both the family and its spectrum, together with the two bounds. See page 9 for the correspondence of the other results.

- [PaperLemmas.lean](lean/PaperLemmas.lean) includes the block lemma without a flatness assumption, both counting formulas, the strict threshold inequality, the full balanced-relation estimate with the minimum listed last, and an explicit uniform lower constant.
- [Examples.lean](lean/Examples.lean) checks first gaps, the 22 row minima and selected numerical identities. [Seven.lean](lean/Seven.lean) independently proves the all-orders certificate.
- [Thresholds.lean](lean/Thresholds.lean) compares the two bounds with the recurrence from Schubr. No result about seven-element finiteness uses a statement from that paper as a hypothesis.
- The conditional interface bounded_of_certificate in Nathanson19.lean is historical. It is not a hypothesis of seven_classification or seven_original. The formal determinant estimate is the integer version needed for all the applications, while the paper also proves the classical real inequality.

## Optional proof export and controls

An additional check replays the dependency closure of all 84 named declarations using the six supplied checker programs in the tested official Lean toolchain. Some distributions may lack one or more optional programs. Use N19_BIN for a nonstandard toolchain binary directory. Use the actual clean object directory reported by tools/verify.py in place of .build/clean-XXXX below. Do not use the object directory from someone else's verification log.

~~~text
python -B -X utf8 tools/check_export.py --objects .build/clean-XXXX --log .build/export-local.txt
python -B -X utf8 tools/negative_control.py --positive-log .build/export-local.txt --log .build/control-local.txt
~~~

The first command exports the named declarations and their dependencies. The second confirms that each requested theorem is present exactly once, checks the axiom names, and changes only the proof of seven_classification to its type in a separate disposable file. Every checker must reject the altered file. NanoDa reports a failed definitional-equality assertion on this negative test. The other checkers report a declaration type mismatch. All six accepted the unchanged export. No deliberately damaged proof or compiled library is distributed. Different implementations count auxiliary declarations differently.

The [clean build log](verification/rebuild.txt), [positive export](verification/export.txt), [negative control](verification/control.txt), [PDF check](verification/pdf-numbers.txt) and [finite stress tests](verification/stress.txt) document the runs. SHA256SUMS covers every other file in this archive. On systems with sha256sum, run the following before making any local changes.

~~~text
sha256sum -c SHA256SUMS
~~~

The equivalent cross-platform command is `python -B -X utf8 tools/check_files.py` (Python 3.11 or later). The hashes detect changes after packaging. They do not authenticate the uploader.

## Sources, attribution and disclosure

See [SOURCES.md](SOURCES.md) for the provenance of the numerical data. The optional source concordance check uses pypdf and two separately obtained upstream files from [the source list](references/sources.json). Place Challis-Robinson-2010.pdf and Schubr-ed1-package.zip with their original hashes in references/raw/ and run the following. The script reads the upstream text and does not execute code from that archive.

~~~text
python -B -X utf8 experiments/construction/check_sources.py
~~~

The LaTeX file is self-contained. Compile twice using a compatible XeLaTeX installation, or run Tectonic with a populated offline bundle.

~~~text
tectonic -C --untrusted -o output/pdf paper/seven-bases.tex
~~~

OpenAI Codex contributed to the mathematical research, proof development, literature review, formalization, verification software and English manuscript. These checks concern the stated definitions and arguments. They cannot establish priority or substitute for independent human review.
