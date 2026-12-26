# Two simultaneous insertions around a packing row

**Javi Lopez · 18 December 2026** · [Article](paper.pdf) · [TeX source](paper.tex) · [Verification workflow](https://github.com/Javilop/erdos-719-double-insertions/actions/workflows/verify.yml)

Given a finite family of four-sets, let τ be the fewest triples covering all of them by inclusion. Fix a maximum packing M of m four-sets, no two of which share a triple. A private replacement touches exactly one row of M and lies outside M. It marks the triple it shares with the row.

**Theorem 1.** Choose any W ⊆ M. Join two rows of W when some member touches both. Suppose each connected component has at most one cycle. Outside W require at least three marks per row, with at most one exception having at least two private replacements. Then **τ ≤ 3m**. The rows in W may have no private replacements, and their number is unrestricted.

**Theorem 2** permits a local condition on collisions, a choice of two prescribed faces per active row and discounts. For example, four arbitrary rows are allowed if all other rows have at least three marks and some other row has exactly three.

This gives a partial result on [Erdős Problem 719](https://www.erdosproblems.com/719). Section 13 gives the deduction for tetrahedron decompositions. The article uses the [one-insertion selection lemma](https://github.com/Javilop/erdos-719-two-replacements/tree/01b4d012cbb1bac2886cdc617f5d31caaa56d991). The new step handles two targets together. There are at most six other rows to replace.

## Correction to Section 9, 22 December 2026

The original single-target bound of one requires contact with the book row. Take U = 0123, T = 1234, S = 0235 and V = 0245, with base 245 and tips 1, 3 and 6. Here T misses V and hits pages 1245 and 2345. The other target S hits 2345. This is a local example before the packing contradiction.

The [corrected argument on page 9](paper.pdf#page=9) bounds the **union** of the lost tips by two. When one target eliminates two, both are in U outside V, and the other target eliminates one of these same two. The forbidden-pair purchase in Section 4 handles books with just two tips. Both theorem statements and the finite selection lemma are unchanged.

The Lean proofs [atMostTwo, livePage and menuExists](formal/Books.lean) cover this step on actual finite sets. [Glue.lean](formal/Glue.lean) proves the component argument of Section 10, taking the finite selection lemma and availability of private lists as hypotheses. The [verification guide](checks/README.md) specifies how the written, computational and formal parts fit together.

## Response tables for Lemma 3

[The short certificate and replay instructions](RESPONSE-TABLES.md) explain how [one_question.py](checks/one_question.py) covers 6,132 cases with 18,300 positive response tables. The [minimal-menu enumeration](checks/lemma3_min.py), [transcription tests](checks/thm.py) and [fixed examples](checks/ex12.py) cited in the [verification guide](VERIFICATION-GUIDE-vjnkh3.md) are now included. The article and formal files are unchanged.

```sh
python3 -E -B checks/one_question.py
python3 -E -B checks/ex12.py
```

## Reproduction

```sh
python3 -B checks/verify.py
python3 -B checks/book.py
python3 -B checks/menus.py
cd formal
lake exe cache get Mathlib.Data.Finset.Card
lake build
bash ci/check.sh
```

[Verification guide](checks/README.md) · [Expected output](checks/counts.txt) · [File hashes](SHA256SUMS)

Use Python 3.10+, a C++20 compiler and, for the formal part only, Lean 4.36.0 with the pinned Mathlib. The proof of Lemma 3 is computer-assisted. One program [enumerates 28,171,657 equality patterns](checks/enumerate.cpp). Another [checks minimal obstructions](checks/cores.py) by generating rows before options. Written arguments connect these calculations to the general statement. The [cover constructor](checks/construct.py) takes the maximum packing as an input hypothesis and checks the resulting cover directly.

A [separate verification guide](VERIFICATION-GUIDE-vjnkh3.md) checks these written arguments in Sections 7–11 step by step, together with Section 13.

## Credits and licensing

Javi Lopez directed the investigation with extensive assistance from OpenAI Codex for mathematics, searches, programming, tests and preparation and revision of the text. See [sources](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff), [MIT for the Python and C++ code](LICENSE), [Apache 2.0 for the formal directory](formal/LICENSE-APACHE) and [CC BY 4.0 for text and data](LICENSE-DATA).
