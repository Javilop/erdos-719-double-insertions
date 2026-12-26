# Lemma 3 by positive response tables

Javi Lopez · 26 December 2026 · supplement to [Two simultaneous insertions around a packing row](paper.pdf)

This note supplies the scripts referred to in the [verification guide](VERIFICATION-GUIDE-vjnkh3.md) and a shorter way to check Lemma 3. The [26 December review](https://erdosproblemaday.com/submission/vjnkh3) noted that the additional programs were unavailable. The [article](paper.tex#L238-L277), theorem statements and formal files are unchanged.

## Short replay

From the repository root, use Python 3.10 or later, standard library only. Assertions must be enabled.

```sh
python3 --version
python3 -E -B checks/one_question.py
python3 -E -B checks/ex12.py
```

The first command after the version check regenerates and checks **18,300 positive response tables for 6,132 cases**. The second runs the examples and a deterministic negative control. Both should finish with `PASS`. The latter imports [thm.py](checks/thm.py) from the script directory. Neither command starts the large product enumerations or the random batches.

## What one table proves

As in [§6](paper.tex#L238-L277), a row has a menu of live options, meaning options that meet each target in at most two points. For a fixed row pattern, exception position and mode defined below, let $G_i$ be the family of possible live menus at row $i$. The input chooses one $M_i\in G_i$ for each row.

A response table gives a pool $P_i$ of options per row with two properties.

1. For each $M\in G_i$, the intersection $P_i\cap M$ is nonempty.
2. Any two options in pools of **different** rows meet in at most two points.

Choose one element of $P_i\cap M_i$ independently in every row. This is the selection required by Lemma 3. Options in the same pool can conflict because just one is used. Even an extra option in a pool would be harmless under these two tests.

If one table is insufficient, choose a row $j$ in advance. For **every** $M\in G_j$, build and check a table after replacing $G_j$ by $\{M\}$, leaving the other families unchanged. For an actual input consult the table indexed by $M_j$. Thus the choice of a table uses at most one row's menu *after* fixing the row pattern, location of the possible exception and mode. This is a covering argument for all products of menus. The question count describes the accepted strategies, without claiming their optimality.

In [the program](checks/one_question.py#L72-L117), `responses` searches, `witness` checks both properties again by intersection and pairwise comparison, and `certify` accepts a pivot only after every answer passes. A failure to find tables only leads to another search or a nonzero exit. The tables are generated in memory. The counts below include only the tables in the accepted strategy for each case.

## Why these cases suffice

**Rows.** Fix $U=0123$, $T=1234$, $S=0235$. [The six positions](paper.tex#L279-L295) are 124, 134, 234, 025, 035 and 235. Each row uses at least one, since a target triple inside $U$ is forbidden. No two rows can use the same one. Each row introduces at most one point outside the fixed six. Thus twelve points suffice. The rows have distinct intersections with the fixed six, since equality would give them a common triple. Sort by these intersections, then name new points in order of first use. [row_patterns](checks/one_question.py#L23-L40) tries all avoiding four-sets in this order, allowing an existing point or the next new name. The shared row 2345 is a single four-set.

**Tips.** Fix all row points and the six named points. Write $n$ for the next new name. There is at most one exceptional row. The [menu construction](checks/one_question.py#L43-L69) uses the following partition.

* In single mode the exception is absent, a short list, or a book with at most one tip outside the fixed and row points. Send every remaining tip to $n$.
* In double mode the exception is a book with two such external tips. Map these two points to $n,n+1$ wherever they occur, and every other external point to $n$. Both names are allowed in the ordinary menus.

This map is injective within each option and keeps the two pages of a book distinct. It fixes rows and targets, preserving legality and liveness. A contact between original options persists because their three common points remain distinct. Thus avoiding choices in the image lift to avoiding choices in the original lists. Each row of the lifted selection uses the preimage in its actual list.

**Domains.** Use $T$ as primary target whenever touched. Ordinary lists take all three deletions in the intersection with the primary target. A short list takes two, requiring a live option at a shared row. A book uses a common face contained in neither target and two distinct tips outside the row, with at least one live page. Every option is tested against $U$ and all other rows before removing dead options. Identifying lists with the same live set is harmless. An empty family $G_i$ makes an assignment impossible and may be skipped. An empty *menu* inside $G_i$ would fail the table test. [The driver](checks/one_question.py#L120-L150) distinguishes these cases.

| Mode | No query | One query | All cases | Tables |
|---|---:|---:|---:|---:|
| Single | 3,024 | 374 | 3,398 | 15,482 |
| Double | 2,650 | 84 | 2,734 | 2,818 |
| Total | 5,674 | 458 | 6,132 | 18,300 |

The row-pattern counts for zero through six rows are 1, 11, 49, 130, 207, 189, 77. As a negative control the two short lists of §12 admit no selection because all four options contain 267.

## Larger replays

[lemma3_min.py](checks/lemma3_min.py) implements the independent reduction from the guide, §3. Every live menu contains an inclusion-minimal menu in its finite family. A selection for these smaller menus works for the original ones. The first argument is the number of workers, between 1 and 32. The second is the number of fresh names.

```sh
python3 -E -B checks/lemma3_min.py 2 2
python3 -E -B checks/lemma3_min.py 2 3
```

The runs must report 16,098,221 and 67,055,957 products, respectively. Their counts, the article's 28,171,657 equality patterns, and the 18,300 tables above refer to different objects.

[thm.py](checks/thm.py) independently exercises the construction of §§3–11. The following optional runs use six ordinary batches and two negative controls. Record the Python version. Set iteration and pseudorandom sampling can affect counts across versions.

```sh
for seed in 101 102 103
do
  python3 -E -B checks/thm.py t1 100000 "$seed"
done
for seed in 201 202 203
do
  python3 -E -B checks/thm.py t2 100000 "$seed"
done
for seed in 301 302
do
  python3 -E -B checks/thm.py t2 100000 "$seed" noforbid
done
```

| Mode | Seed | Draws | Checked | Skipped | Gaps |
|---|---:|---:|---:|---:|---:|
| t1 | 101 | 100,000 | 72,084 | 27,916 | 0 |
| t1 | 102 | 100,000 | 72,173 | 27,827 | 0 |
| t1 | 103 | 100,000 | 72,211 | 27,789 | 0 |
| t2 | 201 | 100,000 | 71,592 | 28,408 | 0 |
| t2 | 202 | 100,000 | 71,825 | 28,175 | 0 |
| t2 | 203 | 100,000 | 71,478 | 28,522 | 0 |
| t2 without §4 purchase | 301 | 100,000 | 71,559 | 28,430 | 11 |
| t2 without §4 purchase | 302 | 100,000 | 71,542 | 28,448 | 10 |

The six ordinary logs give **600,000 draws, 431,363 checked, 168,637 skipped, zero gaps**. Checked outcomes comprise 108,736 covers and 322,627 larger packings, including 43,426 from two insertions. The starting packing may be nonmaximum and an early replacement can finish a trial before later hypotheses are tested. Of the covers, 16,346 started with a maximum packing by exact computation. Both modes use the pseudoforest assignment when generating prescriptions, so this sample does not explore every prescription of Theorem 2. A skip records an unsupported branch. The logs show 135,508 skips at the pseudoforest test and 33,129 at condition A. The two control batches deliberately omit the forbidden-pair purchase, causing 19 all-tips-lost failures and two isolated-option failures. [ex12.py](checks/ex12.py) also triggers an all-tips-lost failure on a fixed input with the purchase disabled and passes with it restored.

The positive-table check concerns Lemma 3. The reduction from arbitrary finite inputs to its menus and the application to §§9–11 remain written arguments with the [existing partial Lean coverage](checks/README.md). Random testing supplies additional implementation checks. The consequence in §13 is discussed separately in [the guide](VERIFICATION-GUIDE-vjnkh3.md).

The original guide credits Anthropic's Claude. OpenAI Codex assisted Javi Lopez with this supplement and the accompanying checks.
