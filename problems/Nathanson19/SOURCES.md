# Provenance of the numerical certificates

The statement concerns the integer version on page 16 of Melvyn B. Nathanson, [Problems in additive number theory, VII](https://arxiv.org/abs/2605.26425v3), Problem 19 in version 3. Its optimal endpoint is one less than the number of integers covered here. The seven references in the paper give the mathematical context.

## Table 1

- Rows 1 through 6 adapt the seven-element entries of verification/sets.txt from Scott Schubr, [Diameters of extremal additive h-bases](https://research.luminaryoddities.org/LO-2026-0703/v/1), Luminary Research Archive, edition 1, 22 December 2026, [version DOI](https://doi.org/10.5281/zenodo.25541725). The original manuscript and accompanying data are supplied under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The PDF omits the common entries 0 and 1, gives the order allocation and reports the margin under the present criterion. The CSV and Lean literals retain the full sets. Schubr's original licensing terms continue to apply to this material. No endorsement is implied.
- Rows 7 through 19 use the numerical denominations on pages 11, 13 and 14 of M. F. Challis and J. P. Robinson, [Some extremal postage stamp bases](https://cs.uwaterloo.ca/journals/JIS/VOL13/Challis/challis6.html), Journal of Integer Sequences 13 (2010), Article 10.2.3. The constructions adjoin 0 and convert the displayed endpoint to a cardinality by adding 1. The first seeds for each range and the two auxiliary factors are specified in the CSV.
- Rows 20 through 22 use the residue-zero formula on page 10 of the same article. For x equal to 4, 5 and 7, take t = 9x, a = 6x+3 and b = (2x+1)(1+a). The set is {0,1,a,b} and the claimed length is 1+4x+2xa+3xb. These values are verified from the sets.
- The 18 historical examples in data/challis_robinson.csv correspond to page 14, orders 8 through 25. The n_paper column uses endpoints, including 45754 at order 20. The script tools/review_pdf.py independently computes the first gap of each set with 0 adjoined. Claims of optimality for those denominations are not needed.

All interval lengths used in the main proof are verified from the explicitly given integers. The original third-party papers and upstream software are not redistributed. The table of 202 individual orders and the listed margins are derived computations. A lower bound from a product of intervals may be strictly smaller than the full first-gap value of the resulting set.

## Dependencies and related bounds

The formal development uses Lean and Mathlib at the revisions specified in lean/lean-toolchain and lean/lake-manifest.json. No copy of these dependencies or of their compiled caches is included. The auxiliary programs for replaying a proof export invoke tools provided separately with the specified Lean distribution.

The determinant estimate is classical. See [Schinzel](https://doi.org/10.4064/cm-38-2-319-321) and [Akhtari and Vaaler](https://doi.org/10.4064/aa8253-1-2016), Theorem 4.1. The paper distinguishes its bound on the original extremal set from the model estimates in [Shin, Section 7](https://arxiv.org/abs/2609.01690v1) and [Zhang, Lemma 2.4 and subsequent results](https://arxiv.org/abs/2609.08915v2).
