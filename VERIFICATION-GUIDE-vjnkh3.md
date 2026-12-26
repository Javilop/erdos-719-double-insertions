# Double insertions: checking the reduction to the two enumerations, Sections 9–11 and Section 13

Repository `Javilop/erdos-719-double-insertions`. Reviewed commit `046ea035ee5aa1128362828fa60ff4b5984aa75f` (18 Dec). Paper and formal revision `4990f0eb15e77079e43042ef1163618c5156a6a3` (22 Dec). Between the two:

- `89e4542` (19 Dec) adds a range guard to `select_options`, which silences the compiler warning the reviewer noted, and adds three range controls.
- `4990f0e` (22 Dec) does two things:
  - it rewrites the book paragraph of §9 (L376–406, about 20 lines);
  - it adds `formal/Books.lean`, `formal/Glue.lean`, `checks/book.py` and `checks/menus.py`.

The theorem statements, Lemma 3, §§1–8 and §§10–13 are unchanged. EPAD row [vjnkh3](https://erdosproblemaday.com/submission/vjnkh3).

**The 19 December review (UNVERIFIED).** It reran both programs. It lists as not checked:

> "Whether the two programs enumerate exactly the configurations Lemma 3 needs (Sections 7–8). The written deduction in Sections 9–11 and the rank-three consequence in Section 13."

**Updates.**
- 20 December: a separate *book-lifts* supplement, also UNVERIFIED; not part of this guide.
- 23 December: records the §9 correction and the new Lean, "audited, not rerun here". The verdict was unchanged.
- 26 December: the reviewer rebuilt the local Lean results and noted that the additional programs cited in this guide were unavailable. The [replay note](RESPONSE-TABLES.md) now links those sources and a new positive-table check.

This guide discusses the three open items at the paper revision. Paper line numbers refer to `paper.tex` at `4990f0e`.

- **§§7–8: the programs enumerate exactly what Lemma 3 needs.**
  - We read the text and both programs line by line against the statement of Lemma 3 (§3 below).
  - We also wrote a third exhaustive check with its own row generator and a different reduction: inclusion-minimal live sets instead of the paper's blockability filter. It passes on 16.1 M products with two fresh names and on 67.1 M products with three.
  - It reproduces the paper's row-pattern counts 11, 49, 130, 207, 189 and 77.
- **§§9–11: no false step at 4990f0e.**
  - The corrected book argument is right. Disabling the forbidden-pair purchase of §4 causes the construction to fail on explicit examples.
  - Eight steps are terse. We fill each one in one to three sentences below. None needs a new idea.
  - Across 600,000 random draws, the executable transcription checked 431,363 outcomes and skipped 168,637. It reported no gaps. The checked outcomes included 43,426 larger packings from two insertions.
- **§13: correct.** It is a two-line deduction. The §12 examples were also checked exactly.
- **Dependency.** §5 uses Lemma 2 of [two] (42y3pg), applied to a subset of the owners. That step is literally the Lean theorem `simultaneous` (`formal/OrExchange.lean`). It sits at commit `01b4d01`, which is the commit the article cites and the one EPAD VERIFIED for 42y3pg on 19 December.
- **Lean at 4990f0e: rebuilt locally**, with 7 standard axiom reports, 7 altered conclusions rejected and a fresh kernel replay.

**What is still outside Lean:**
- Lemma 3, checked computationally by the two original enumerations, the minimal-live-set method and the new [response tables](RESPONSE-TABLES.md), with no Lean proof claimed here.
- The purchases and options of §§3–5.
- The first paragraph of §9 (rows with at least two marks).
- §11 and the final budget.

## 1. The claims

**Setting (L59–69).**
- Family and packing: a finite family F of four-sets, and a maximum packing M of m rows. Two members *touch* if they share a triple (a face).
- Private members and marks: a member outside M touching exactly one row is *private* to it. It *marks* the face it shares with that row.

**Theorem 1 (L71–80).** Take W ⊆ M. Assume:
- outside W, every row has at least three marks, with at most one exception, which has at least two private members;
- join two rows of W when some member touches both; every component of this graph has at most one cycle.

Then τ ≤ 3m. The rows of W carry no condition.

**Theorem 2 (L82–114).** It takes B ⊆ W, with the *active* rows W∖B, and optional discounts at three-mark rows. It has two conditions:
- **Condition A:** for each active U, consider the graph on rows outside W meeting U in two points, joined when their private members touch. Each component must contain at most one auxiliary row.
- **Condition B:** two prescribed faces per active row, together with the purchases, cover every member with two or more owners in W.

The conclusion is τ ≤ 3m + |B| − s.

**Lemma 3 (L238–276).**
- *Setting:* U = 0123, T = 1234, S = 0235. 𝒱 is a set of pairwise avoiding four-sets that avoid U and touch T or S. Each row V of 𝒱 has a list of options.
  - Each option replaces one point of V, and avoids U and the other rows.
  - An option is *live* if it avoids T and S.
- *List types:*
  - **ordinary:** V − p + y for p ∈ V ∩ A, where A is the primary target and y ∉ V ∪ A;
  - **short:** two of these three, with a live one if V touches both targets;
  - **book:** H + e, H + f, where H is a face of V not contained in T or S, the two tips are outside V, and one option is live.
- *Statement:* if all lists are ordinary except at most one, then one can pick one live option per row, pairwise avoiding.

## 2. What Lean covers (4990f0e), and our rebuild

`formal/Glue.lean` (329 lines) and `formal/Books.lean` (270 lines) import only `Mathlib.Data.Finset.Card`. They work with actual finite sets.

| Declaration | Paper step | Content |
|---|---|---|
| `glue` | §10, L408–420 | From condition A (as component labels), uniqueness of the W-owner, private menus of the §6 types and `SelectionLemma` (Lemma 3, as a hypothesis), it builds a packing of size m + 1 |
| `lastFace` | §10, L422–433 | Pairwise touching members using two deletions share one triple |
| `oneMore` | §10 | For a maximum packing, the remaining members at an active row are covered by one more triple |
| `BookData.atMostTwo` | §9, L376–387 | The two targets together exclude at most two tips |
| `BookData.livePage` | §9, L388–393 | A two-tip book keeps a live page. Uses `PaidPairs`, the forbidden-pair purchase of §4 with U as witness |
| `BookData.largeBook` | §9, L387–388 | Three or more tips: a live page exists |
| `BookData.menuExists` | §9 → §10 | Delivers the book list in the exact format `Menu` that `glue` consumes |

The Lean `Menu` and `SelectionLemma` match the §6 list types and the statement of Lemma 3 clause by clause: `SameTip` with J = V ∩ A, or J ⊂ V ∩ A with |J| = 2; `Book`; at most one exception in the collection. `glue` applies it to each component label.

**Not in Lean:**
- Lemma 3 itself;
- the purchases and options of §§3–4;
- §5;
- the first paragraph of §9 (rows with at least two marks);
- §11 and the budget.

**Local rebuild, 25 December.**
- *Toolchain:* Lean 4.36.0 and Mathlib `fc4f59e` from a local cache. These are exactly the pins in `lake-manifest.json`. Nothing was downloaded.
- *Compile:* Glue in 8.6 s and Books in 1.5 s, with `-DwarningAsError=true`. `SHA256SUMS` all OK.
- *Repository script:* `formal/verify.py` printed 7 axiom reports, each exactly `[propext, Classical.choice, Quot.sound]`, and rejected all 7 altered conclusions.
- *Kernel:* `leanchecker -v --fresh Books` passed. Books imports Glue, so the replay covers both files.
- *Trust search:* no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque`.

## 3. Sections 7–8: do the programs enumerate what Lemma 3 needs?

| # | Lines | Step | Verdict |
|---|---|---|---|
| 1 | 279–284 | A row of 𝒱 touching T contains a triple of T other than 123 (else it touches U), so it is D + 4 + x with D ⊂ 123 and x ∉ U + 4. The S side is the same. | Right. *Fill (terse):* x ∉ U because D + x would be three points of U. |
| 2 | 286–287 | Each displayed triple occurs in at most one row, and 2345 is the only shared row | Right. *Fill:* a row cannot contain two triples of the same target, since it would equal that target, which touches U. A row containing D + 4 and D′ + 5 has D = D′ ⊂ {2, 3}. So each row has exactly one position, and 2345 blocks 235. |
| 3 | 289–293 | Order of reading; in a book the common deletion lies in the displayed triple | Right: deleting x would leave the displayed triple, which lies in the primary target. The code also excludes bases inside the other target. |
| 4 | 295–301 | Equality patterns: each new point is either an existing name or the next fresh one; at most 13 new names; avoidance tested in both directions | Right. Six fourth points, six tips and one second book tip make 13. Tested both ways: new options against earlier rows (`legal_option`), and new rows against earlier options (`legal_row`). |
| 5 | 303–307 | Backtracking selection over live options | Right (`select_options`) |
| 6 | code | `enumerate.cpp` against §6 | Matches clause by clause:<br>• ordinary = all three deletions of the displayed triple (which equals V ∩ A) with tip y ∉ V ∪ A;<br>• short = two of them, live at the shared row;<br>• book = base V − d with d in the triple, base not inside T or S, two legal pages, one live.<br>Short and book only while no exception has been used. 2345 is entered at 234 with primary T, and position 235 is skipped after it. |
| 7 | 335–343 | Two extra names suffice | Right. *Fill (terse):* the map may merge tips of different rows. It fixes U, T, S and all row points, and it is injective on each option. So it keeps every avoidance against rows and targets, and can only add contacts between options. A selection in the image lifts back. The image is a valid instance of the same lemma, with the same rows, so it is still a minimal counterexample. |
| 8 | 345–353 | The blockability filter keeps every minimal counterexample | Right. Removing a row leaves a valid instance with fewer rows, which has a selection. That selection must block every live option of the removed row. Iterating keeps the true lists. |
| 9 | 355–360 | Numbers | Reproduced:<br>• row patterns 11, 49, 130, 207, 189, 77;<br>• profiles 680, 3768, 14,596, 31,088;<br>• the §7 table, 28,171,657 in total. |

**Our own exhaustive check** ([lemma3_min.py](checks/lemma3_min.py)). It was written from the text of §6, not from the programs.
- *Rows:* generated by positions (six triples plus a fourth point). `cores.py` instead uses 4-subsets of twelve points.
- *Tips:* fixed points, row points and two (or three) fresh names.
- *Reduction:* a different one. If a list is replaced by an inclusion-minimal live set from the same domain, a bad instance stays bad. So only products of minimal live sets need testing.
- *Results:*
  - row sets 1, 11, 49, 130, 207, 189 and 77;
  - every (row set, exception position) pair is realisable: 1, 22, 147, 520, 1035, 1134 and 539 cases, the "positions" column of `cores.py`;
  - **all 16,098,221 products** admit a selection (17.6 s on 6 cores);
  - with three fresh names, **all 67,055,957 products** admit a selection (63 s).

## 4. Sections 3–5 and 9–11, step by step

| # | Lines | Step | Verdict |
|---|---|---|---|
| 1 | 124–132 | Private members of a row touch pairwise; with two or more marks they share one tip y | Right (two avoiding ones would replace V) |
| 2 | 138–145 | Three marks: the fifth member of the top is absent; buy the marked faces, or take the discount (two pairs) | Right. Each face of the fifth member lies in V or in a private member, so a second owner is impossible, and with one owner it would be a fourth mark. |
| 3 | 147–151 | Two marks: buy the marked faces, plus the common face of the other two top members if one is present | Right |
| 4 | 153–159 | Options: an uncovered member touching V lies outside the top; it kills only the option with its own deletion | Right |
| 5 | 162–185 | Books: buy H; at most one forbidden pair; with it buy V − b and V − c | Right. Two candidate rows would share d, e, f. |
| 6 | 187–197 | Isolated choice: every other owner of T is {d, g, e, h} with h ∉ V + e and h ≠ f, so its private members avoid H + f | Right. h = b would touch V; h = f would make {b, c} forbidden, and then T ⊇ V − b would be covered. |
| 7 | 209–220 | No owner in W: two touching options avoiding T, or an isolated one. The isolated ones are fixed; [two] selects at the rest; T plus the choices replace the owners. | Right, given [two] (see §6 below). *Fill (terse):* "They avoid one another": an isolated page of V′ is a private member of another owner of T, so step 6 applies to it. |
| 8 | 222–236 | One owner in W: the owner is active. Two avoiding uncovered members have the shape 0123, 1234, 0235. | Right |
| 9 | 363–365 | 𝒱 = all owners of T, S other than U; they are outside W | Right (exactly one W-owner) |
| 10 | 367–374 | At least two marks give the ordinary list (ordinary rows) or a short list (auxiliary rows). Two-mark shared rows: both options live. Discount shared rows: a live one is included. | Right. *Fill 1 (terse):* at a three-mark row without discount, V ∩ A is exactly the set of marked deletions, since the marked faces were bought and A is uncovered. *Fill 2:* y ∉ A because A lies outside the top (L154). At a non-shared two-mark row one option can touch the other target; §6 allows this, and our runs met it 358 times. |
| 11 | 376–386 | Books: a target touching V excludes at most one tip. A target excluding two tips is {e, f} + two points of H, avoids V, and both tips lie in U ∖ V. The other target then excludes one of the same two. | Right. Every inference checked, including \|S ∩ U\| = 3 forcing the added point into {e, f}. Also in Lean (`atMostTwo`). |
| 12 | 387–393 | Three or more tips keep a live one. Two tips: if both were lost, some target touching V excludes a tip, and §4 applied to U gives \|U ∩ (H + f)\| ≤ 1. | Right. *Fill (terse):* "some target touching V excludes a tip" covers two cases: one target excluding both, then the other touches V and excludes one; or one tip each, and at least one of them touches V. *Fill:* step 6 uses h ≠ f, which holds because otherwise U is the forbidden-pair witness and T is covered. Also in Lean (`livePage`). |
| 13 | 395–397 | Book options are private, so the avoidances required by Lemma 3 hold | Right |
| 14 | 399–406 | Correction note and example V = 0245, tips 1, 3, 6 | Example right: T loses 1 and 3, S loses 3, union {1, 3}. *Wording:* the "packing contradiction" for two tips is a covering contradiction (T would contain a bought face). |
| 15 | 409–414 | Each part (𝒱 ∩ a component of the condition-A graph) has at most one auxiliary row. Lemma 3 per part. Options in different parts avoid each other. | Right. *Fill (terse):* Lemma 3 is applied to sub-collections. Its hypotheses are inherited, since avoiding the other rows of the part is weaker than avoiding all of 𝒱. In Lean (`glue`). |
| 16 | 416–420 | Remove U and 𝒱, insert T, S and the choices: m + 1 | Right. In Lean (`glue`). |
| 17 | 422–438 | Last face and the budget 4\|B\| + 3\|W∖B\| + 3\|M∖W\| − s | Right. Per-row costs:<br>• four marks: 3;<br>• three marks: 3, or 2 with the discount;<br>• two marks: 2 or 3;<br>• books: 1, or 3 with a forbidden pair.<br>The last face is in Lean (`lastFace`). |
| 18 | 448–453 | A member touching two rows of W contains D = U ∩ U′ (\|D\| = 2), so the two faces of U containing D cover it | Right |
| 19 | 455–466 | Theorem 1: B = ∅, no discounts, at most one auxiliary row overall; pseudoforest orientation | Right |
| 20 | 468–480 | Further prescriptions: Hall with two copies | Right (sufficient tests) |
| 21 | 116–121 | Four unrestricted rows | Right. One row of W in B leaves three active rows, whose graph has at most one cycle; s ≥ 1 pays for B. |

## 5. Section 13 and the Section 12 examples

**§13 (L524–536).**
- Tetrahedra: F is the set of K₄^(3) copies of a triple system G. Packings of F are edge-disjoint tetrahedra.
- Removing a minimum face cover leaves a tetrahedron-free system, so h − τ ≤ ex₃(n, K₄^(3)).
- With τ ≤ 3m: the m tetrahedra plus the h − 4m remaining edges give h − 3m ≤ ex₃ pieces.

Right. This is the Erdős–Sauer bound for families satisfying the hypotheses.

**§12** ([ex12.py](checks/ex12.py), exact ν and τ):
- *Empty row with support:* ν = 2 and τ = 3. Row 0123 has no private member; 1246 has three marks. The construction gives a cover of 6.
- *Cycle examples:* for a = 3, 4, 5, ν = a and τ = a, and the graph is an a-cycle. Theorem 1 applies with W = M.
- *Two short lists:* ν = 3 and τ = 4. All four options are live and contain 267, so no selection exists. Theorem 1 with W = M gives a cover of 8 ≤ 9. Lemma 3 therefore cannot allow two short lists.

**§13 reproduction claims** (L550–554):
- 35, 850 and 4096 six-point families with 69 + 1462 + 4096 = 5627 covers;
- 2546 larger tests.

Reproduced by `checks/verify.py`.

## 6. The dependency on [two] (42y3pg)

§5 cites "[two, Lemma 2 and Sections 2–4]" at commit `01b4d012`. It uses Lemma 2 applied to any subset of the owners of T.

At that commit, `formal/OrExchange.lean` has `simultaneous`: "Selection on any subcollection of owners". Its hypotheses are S ⊆ contacts M T and, at each owner in S, two distinct private members avoiding T; a maximum packing is assumed. Touching of the two options follows from maximality.

EPAD marked 42y3pg VERIFIED on 19 December from an audit of CI run 50326269692 at exactly `01b4d01`.
- We could not rebuild it locally: it pins Lean 4.33.1 with Mathlib v4.33.1, which were not in our local cache, and we did not download them.
- `paper.tex` is identical between `c03c6f1` and `01b4d01`.

So the dependency is closed at the cited version.

## 7. Additional checks and reproduction

The scripts [lemma3_min.py](checks/lemma3_min.py), [thm.py](checks/thm.py) and [ex12.py](checks/ex12.py) are included. See [Response tables](RESPONSE-TABLES.md) for the commands, seed-by-seed counts and the additional [one_question.py](checks/one_question.py) check of Lemma 3.

### 7.1 The repository's own checks (4990f0e)

The original checks use the Python standard library and C++20.
- **`checks/verify.py`:** PASS in 7.5 s. It compiled `enumerate.cpp` with no warning, ran it, then ran `cores.py` and `controls.py`. The output matched `counts.txt`: the 28,171,657 patterns, the minimal-obstruction counts, 10 rejected inputs and the six-point and sample covers.
- **`checks/book.py`:** 6 two-loss configurations, 4 double hits.
- **`checks/menus.py`:** 1,242 owner menus, of which 92 are shared. Dropping each rule once gives 120 + 6 + 132 + 132 + 81 + 12 violations, all as recorded.

### 7.2 Lemma 3 by inclusion-minimal live sets (`lemma3_min.py`)

See §3 above. It uses an independent method and passes with two and with three fresh names.

### 7.3 Executable transcription of Theorems 1 and 2 (`thm.py`)

**What it does.** It tests the construction of §§3–11 on generated inputs (F, M, W, B, discounts), including the following steps.
- the purchases of §§3–4;
- condition A per active row;
- prescriptions by the pseudoforest orientation of §11;
- §5 with isolated options;
- §9 lists, chosen randomly where the paper allows a choice;
- a check of each list against the §6 types;
- Lemma 3 and [two] by brute force on the actual lists;
- the last face and the budget.

**Possible outcomes.** The script checks whether an attempted replacement actually gives a larger packing. It allows a nonmaximum M. Some trials terminate with such a packing before checking every later hypothesis. It records four outcomes.
- A verified cover with at most 3m + |B| − s faces.
- A verified packing of size m + 1.
- A skip, including unsupported prescriptions.
- A gap in the attempted construction.

**Instances.** The generator plants U, T, S, owners with planted marks and books, members around U, and cross members.

**Results from three batches of 100,000 draws per mode.** The checked count is the sum of cover and larger-packing outcomes.

| | Theorem 1 | Theorem 2 |
|---|---|---|
| Draws | 300,000 | 300,000 |
| Checked | 216,468 | 214,895 |
| Skipped | 83,532 | 85,105 |
| Larger packings from a private pair (§3) | 120,881 | 120,525 |
| Covers (with M maximum, by exact ν) | 58,748 (8,068) | 49,988 (8,278) |
| Covers with a positive saving | 31,830 | 32,450 |
| Two-insertion cases (§§5–10), each giving a verified m + 1 packing | 18,978 | 24,448 |
| — of which split into several condition-A parts | 6,951 | 13,057 |
| One-insertion cases (§5) | 17,861 | 19,934 |
| — isolated book options | 80 | 415 |
| Lists checked: ordinary / short / book (shared) | 18,584 / 4,296 / 6,074 (332 / 119 / 345) | 15,830 / 17,288 / 12,799 (309 / 358 / 499) |
| Gaps | **0** | **0** |

**Negative control.** The separate `noforbid` batches disabled the forbidden-pair purchase of §4. Of 200,000 additional draws, 143,101 produced certificates, 56,878 were skipped and 21 exposed failures of the altered construction.
- 19 books with all tips lost in §9;
- 2 isolated options touching another owner's private member in §4.

A deterministic example in [ex12.py](checks/ex12.py) uses M = {0123, 1245} with the pages 0245 and 2345. There {4, 5} is the forbidden pair witnessed by U, and without its purchase T = 1234 and S = 0235 kill both pages. With the purchase there are 0 gaps.

An early run also flagged a dead option at a non-shared two-mark row. That came from a check of ours that was stricter than the paper; §6 does not require liveness there (row 10 above).

### 7.4 Section 12 (`ex12.py`)

See §5 above.

## 8. Conclusion for the reviewer

**The three items left open on 19 December:**
- §§7–8 enumerate exactly the configurations Lemma 3 needs.
- The written deduction of §§9–11 has no false step at 4990f0e. The corrected book case is right and is also in Lean.
- §13 is correct.

**What we found that needs attention:**
- **No real error found.**
- Eight terse places, each filled in one to three sentences (§§3–4 above). The most useful additions to the paper would be:
  - (i) the two implicit facts at three-mark rows (V ∩ A equals the marked deletions, and y ∉ A);
  - (ii) the two sub-cases behind "some target touching V excludes a tip";
  - (iii) why merging tips of different rows in §8 is harmless.

**What remains outside Lean.** Lemma 3, §§3–5, the first paragraph of §9, §11 and the budget still need written or computational arguments. The [response tables](RESPONSE-TABLES.md) give a short additional verification of Lemma 3. Their 18,300 tables have a different counting unit from the 16,098,221 products in §7.2.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude. Source links, replay details and draw accounting updated on 26 December with assistance from OpenAI Codex.
