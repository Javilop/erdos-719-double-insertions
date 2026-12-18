# Two simultaneous insertions around a packing row

**Javi Lopez · 18 December 2026** · [Article](paper.pdf) · [TeX source](paper.tex) · [Verification workflow](https://github.com/Javilop/erdos-719-double-insertions/actions/workflows/verify.yml)

Given a finite family of four-sets, let τ be the fewest triples covering all of them by inclusion. Fix a maximum packing M of m four-sets, no two of which share a triple. A private replacement touches exactly one row of M and lies outside M. It marks the triple it shares with the row.

**Theorem 1.** Choose any W ⊆ M. Join two rows of W when some member touches both. Suppose each connected component has at most one cycle. Outside W require at least three marks per row, with at most one exception having at least two private replacements. Then **τ ≤ 3m**. The rows in W may have no private replacements, and their number is unrestricted.

**Theorem 2** permits a local condition on collisions, a choice of two prescribed faces per active row and discounts. For example, four arbitrary rows are allowed if all other rows have at least three marks and some other row has exactly three.

This gives a partial result on [Erdős Problem 719](https://www.erdosproblems.com/719). Section 13 gives the deduction for tetrahedron decompositions. The article uses the [one-insertion selection lemma](https://github.com/Javilop/erdos-719-two-replacements/tree/01b4d012cbb1bac2886cdc617f5d31caaa56d991). The new step handles two targets together. There are at most six other rows to replace.

## Reproduction

```sh
python3 -B checks/verify.py
```

[Verification guide](checks/README.md) · [Expected output](checks/counts.txt) · [File hashes](SHA256SUMS)

Use Python 3.10+ and a C++20 compiler. The proof of Lemma 3 is computer-assisted. One program [enumerates 28,171,657 equality patterns](checks/enumerate.cpp). Another [checks minimal obstructions](checks/cores.py) by generating rows before options. The remaining arguments are written in the article. The [cover constructor](checks/construct.py) takes the maximum packing as an input hypothesis and checks the resulting cover directly.

## Credits and licensing

Javi Lopez directed the investigation with extensive assistance from OpenAI Codex for mathematics, searches, programming, tests and preparation and revision of the text. See [sources](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff), [MIT for code](LICENSE) and [CC BY 4.0 for text and data](LICENSE-DATA).
