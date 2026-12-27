# From live options to a tetrahedron decomposition

This is a premise map for §§9–11 and 13 of [Two simultaneous insertions around a packing row](paper.tex#L48-L80). The main argument takes [Lemma 3](paper.tex#L238-L276) as input. The [response tables](RESPONSE-TABLES.md) address that finite lemma separately. An appendix below gives a short four-set proof of the one-target selection step used before §9.

## 1. Statement and dependencies

Let $F$ be any finite family of distinct four-sets. A face is a triple. Two members *touch* when they share a face, including when equal, and *avoid* otherwise. Fix a **maximum** packing $M$ of pairwise avoiding members, the *rows*. Let $m=|M|$. Write $\tau$ for the least number of faces covering $F$ by inclusion.

A member's owners are the rows it touches. A member outside $M$ with just one owner is private to it and marks their common face. Several private members can mark the same face.

**[Theorem 2](paper.tex#L82-L114).** Fix $B\subseteq W\subseteq M$. Buy all four faces of each row of $B$. The active rows are $W\setminus B$. Every row outside $W$ must have at least two private members. Use the purchases in §2 below at those rows, with savings totalling $s$ relative to three faces per row.

* **A.** For each active $U$ take all rows outside $W$ meeting $U$ in exactly two points. Join two if some private member of one touches a private member of the other. Each component must contain at most one auxiliary row.
* **B.** Prescribe two distinct faces per active row. Together with the purchases already made these must cover every member with at least two owners in $W$.

Then $\tau\le3m+|B|-s$.

| Deduction | Premises consumed | Output |
|---|---|---|
| [§5](paper.tex#L199-L236) | Purchases, one-target selection, maximality and maximum size of $M$, condition B | Each uncovered member has exactly one owner in $W$, which is active |
| [§9](paper.tex#L362-L406) | Two avoiding uncovered members at the same active row, purchases and privacy | Lists of precisely the permitted types in Lemma 3 |
| [§10](paper.tex#L408-L438) | Those lists, condition A, Lemma 3, maximum size of $M$, two prescribed faces | At most one more face per active row, hence Theorem 2 |
| [§11](paper.tex#L447-L480) | A different graph, on $W$ itself, with at most one cycle per component, and the mark hypothesis of Theorem 1 | Prescriptions and $\tau\le3m$ |
| [§13](paper.tex#L524-L536) | The threefold bound for the family of **all** tetrahedra | At most $\operatorname{ex}_3(n,K_4^{(3)})$ complete pieces |

## 2. Purchases and the input to §9

Write $V-a$ for deleting a point, $V+x$ for adjoining one and $V-a+x$ for a replacement. Two private members of $V$ must touch, since otherwise they could replace $V$ and increase the packing. If they delete different points they must therefore add the same point. With at least two marks, comparing each private member with one deleting a different point gives a common tip $y$. Call the five four-subsets of $V+y$ the top. Two distinct members of a top can be covered together by one face.

| [Marks](paper.tex#L123-L159) | Purchase | Type | Saving |
|---|---|---|---:|
| Four | Cover the top by two pairs and one singleton | Ordinary | 0 |
| Three | Buy the three marked faces | Ordinary | 0 |
| Three, optional discount | Pair off the four present members of the top | Auxiliary | 1 |
| Two | Buy both marked faces and, if either of the other two top members occurs, their common face | Auxiliary | 0 if a third face is bought, else 1 |
| One | Buy the marked face, plus the two faces below if required | Auxiliary | 0 if two extra faces are bought, else 2 |

With three marks the fifth member of the top is absent. Each of its faces lies in $V$ or a private member. Another owner would touch one of those, impossible. With just $V$ as owner it would give a fourth mark. Thus in every multi-mark case all present top members are covered.

**[One mark](paper.tex#L161-L197).** Write $V=H+d$ and the private pages as $H+z$ for distinct tips outside $V$. Buy the base $H$. For exactly two tips $e,f$ call $\{b,c\}\subset H$ forbidden if
$$
 (V\setminus\{b,c\})\cup\{e,f\}\in M.
$$
All candidate witnesses contain $d,e,f$, so at most one such pair exists. If it exists, additionally buy $V-b,V-c$.

A still uncovered member $A$ touching this row has form $V-b+x$ with $b\in H$ and $x\notin V$. It touches the page with tip $z$ exactly when $z=x$. If just one page remains available, say $A=V-b+e$ with other tip $f$, that page $H+f$ is isolated from all other owners' private options. To see this, write $H=\{b,c,g\}$. Another owner $R$ must avoid $V$ and $H+e$. Its common face with $A=\{c,g,d,e\}$ must therefore contain both $d,e$. Up to swapping $c,g$, we have $R=\{d,e,g,h\}$ with $h\notin V+e$. If $h=f$ the forbidden pair $\{b,c\}$ would already have caused $V-b$ to be bought. Thus $R$ meets $H+f$ in at most one point. Changing one point of $R$ cannot give contact.

**[One insertion](paper.tex#L199-L226).** Every member has an owner by maximality. Suppose an uncovered member $A$ has none in $W$. Every outside row and all its private members were covered. At a multi-mark owner $V$, we have $A=V-a+x$ outside the top, so the private option $V-p+y$ touches $A$ exactly for $p=a$. With two marks both marked faces were paid, so neither deletion is $a$. With at least three marks at least two options remain. A book supplies two options or an isolated page as above.

Fix all isolated pages. At each remaining owner take two distinct private options avoiding $A$. They touch each other. The [selection lemma used in §5](paper.tex#L199-L207) applies to this subset of owners, as also shown in the appendix. Insert $A$ and one selected option per removed owner in place of its owners. All retained rows avoid the insertions by ownership and privacy. The packing grows by one, impossible.

After the prescriptions, condition B eliminates members with two or more owners in $W$. Every remaining member therefore has just one owner there, an active $U$ since every face at $B$ was bought. The prescriptions also cover $U$ itself.

## 3. Section 9 — supplying the lists

Suppose two remaining members $T,S$ at the same $U$ avoid each other. Each changes one point of $U$. Their deletions must differ and their additions must differ, since either coincidence would give a common face. Hence we can name them
$$
 U=0123,\qquad T=1234,\qquad S=0235.
$$
Let $\mathcal V$ consist of all their other owners, counting a shared owner once. These rows are outside $W$. For $V\in\mathcal V$ the primary target $A$ is $T$ if touched and $S$ otherwise. A live option avoids both targets.

**Common geometry.** Two different owners of one member contain different faces of it. Those faces meet in two points, and the owners cannot share three. Thus $|U\cap V|=2$. A target touching both contains $U\cap V$, one point of $V\setminus U$ and one of $U\setminus V$.

**[At least two marks](paper.tex#L367-L374).** Write $A=V-a+x$. Since the top is covered, the common tip $y$ is outside $V\cup A$. The usable deletions against $A$ are exactly the marked ones among the three points in $V\cap A$.

* At an ordinary row all three deletions are marked. In the three-mark case the missing mark has to be $a$, since all marked faces were bought.
* At a two-mark row both available deletions work against each target touching the row. At a discounted row at least two deletions work against the primary target. If shared, each target rules out at most one of three private members. Include a joint survivor among the two chosen against the primary target.

These give ordinary and short lists. For a short list the preliminary joint-survivor requirement applies only at a shared row. At a nonshared row a secondary target may still meet an option. Lemma 3 selects live options.

**[Books](paper.tex#L376-L406).** Neither target contains the paid base $H$. A target killing a page must contain its tip and exactly two points of $H$. The following split proves the joint bound even if one target misses the row.

* If $|H\cap U|=2$, privacy implies no tip lies in $U$. The primary target is contained in $U\cup V$ by the common geometry, so it kills no page. The other target has just one point outside $U$ and kills at most one page.
* If $|H\cap U|=1$, the two points of $H$ used to kill a page include a point outside $U$. The target has no room for a second point outside $U$, so the lost tip lies in $U\setminus V$. There are at most two such tips. Also $V\setminus U\subseteq H$.

These exhaust the cases since $H$ is a face of $V$. For three or more tips a live page remains. For exactly two tips, losing both forces the second case with $\{e,f\}=U\setminus V$. Now $U$ itself witnesses the forbidden pair $V\setminus U$. The primary target omits one point of that pair from $V$, so its face was bought. This contradicts noncoverage.

Choose two pages including a live one. The other may even touch the primary target. This is just the [book list of §6](paper.tex#L262-L272). Throughout, privacy supplies avoidance of $U$ and all the other rows. The [two-tip purchase](formal/Books.lean#L33-L40) and [live-page implication](formal/Books.lean#L197-L244) also isolate the exceptional case in Lean.

## 4. Section 10 — applying the finite lemma

Partition $\mathcal V$ by the components of the **full** graph of condition A at $U$. The common geometry puts each row in that graph. In each nonempty part the rows form a packing, avoid $U$, touch a target and have legal private lists. At most one list is auxiliary. Hence [Lemma 3](paper.tex#L238-L276) supplies one live option per row with no contacts within the part. Options from different parts cannot touch either, since a private contact is a graph edge.

Remove $U$ and all of $\mathcal V$. Insert $T,S$ and the selected options. The targets avoid each other by assumption and avoid retained rows by the definition of $\mathcal V$. The options avoid both targets by liveness, one another by selection and separation, and retained rows by privacy. We removed $1+|\mathcal V|$ and inserted $2+|\mathcal V|$. This works even for $\mathcal V=\varnothing$ and contradicts maximum size. In [the formal implication](formal/Glue.lean#L85-L115) list availability and the selection lemma are hypotheses.

The remaining members at $U$ therefore touch pairwise. The two prescribed faces leave at most two deletions $a,b$. With just one deletion buy the corresponding face. If both occur, members using opposite deletions must add the same point $y$ to touch. Comparing across the two nonempty classes gives one common $y$ throughout. Buy $(U\setminus\{a,b\})+y$. If nothing remains at $U$, no further face is needed. By [the last-face argument](paper.tex#L422-L438) the total is at most
$$
 4|B|+3|W\setminus B|+3|M\setminus W|-s=3m+|B|-s.
$$
This proves Theorem 2.

## 5. Section 11 — finding prescriptions

**[Theorem 1](paper.tex#L71-L80).** Take $B=\varnothing$ and no optional discounts. Assume at least three marks at every row outside $W$, except possibly one with at least two private members. This gives condition A since at most one auxiliary row exists anywhere.

Now join rows of $W$ when some member touches both. Assume each component of this simple graph has at most one cycle. Orient each tree away from a root. In a unicyclic component orient the cycle consistently and the attached trees away from it. Every vertex receives at most one edge.

For an edge directed to $U$ from $U'$, put $D=U\cap U'$. The common geometry shows that $|D|=2$ and **every** member witnessing this edge contains $D$ and one of the two points of $U\setminus D$. Prescribe the two faces of $U$ containing $D$. At a row with no incoming edge use any two distinct faces. Every member with two or more owners in $W$ witnesses an edge, so condition B holds. Theorem 2 gives $\tau\le3m-s\le3m$.

The [optional tests](paper.tex#L468-L480) are sufficient alternatives. One chosen pair of active owners per remaining multiple-owner member suffices, and several edges with the same $D$ at a row can share its prescriptions. Alternatively assign members individually, at most two per active owner, and fill unused face slots arbitrarily. Hall's theorem with two copies of each active owner makes this assignment possible exactly when each subfamily has at least half its size in distinct active owners. This equivalence concerns the assignment test alone.

## 6. Section 13 — two uses of the same family

Let $G$ have $h$ triples on $n$ points. Form $F$ from all four-sets spanning four triples of $G$. Then avoiding means edge-disjoint as tetrahedra. Under Theorem 1 or Theorem 2 with $|B|\le s$, we have $\tau\le3m$.

1. Delete a minimum face cover. Every paid face is an edge of $G$ since a redundant face could be dropped. No tetrahedron survives. Thus $h-\tau\le\operatorname{ex}_3(n,K_4^{(3)})$.
2. In the original $G$, take the $m$ tetrahedra of $M$ and leave the other $h-4m$ edges as single triples. This partitions the edges into complete pieces numbering
$$
 m+(h-4m)=h-3m\le h-\tau\le\operatorname{ex}_3(n,K_4^{(3)}).
$$
This is [the claimed rank-three consequence](paper.tex#L524-L536) for the stated class.

## Appendix. One target and at most four owners

Here is a direct check of the four-set instance of [Lopez's earlier selection result](paper.tex#L581-L583). It also explains why fixing isolated pages and ignoring their owners is legitimate. Keep any subset of the owners of an outside member $A$. They have the form $V_i=A-i+u_i$ with distinct $i\in A$ and distinct $u_i\notin A$. At each take two mutually touching private options avoiding $A$. Each has form
$$
 (A\setminus\{i,a\})\cup\{u_i,x\},\qquad a\in A\setminus\{i\},\quad x\notin A\cup\{u_i\}.
$$
Label $x$ by $j$ if $x=u_j$ at a retained owner, and by a separate symbol for that point otherwise. Write the ordered triple $(i,a,\ell(x))$. Its entries are distinct. In particular $x=u_a$ would give contact with $V_a$. The two options at a row have different **unordered** triples. Swapping the last two entries would change both deletion and tip and the two options would avoid each other.

A contact between options at $i,j$ forces the same unordered triple and opposite permutation parities. Indeed, if their parts inside $A$ coincide, each deletes the other's index. Privacy excludes using the other owner's tip, so contact requires the same added $x$, a swap of the first two entries. If they share just one point of $A$, both outside points must coincide as a set. They use each other's tips and hence cannot delete each other's indices. Their second deletions must then coincide, a swap of the first and third entries. With no common point inside $A$ contact is impossible.

For each unordered triple independently retain one of its two parities with equal probability, measuring parity relative to any fixed ordering. All surviving options at different rows avoid each other. Each row has probability $1/4$ of losing both options. With fewer than four rows the union bound suffices.

With four rows there are eight options. Each unordered triple occurs at most three times, once per possible first entry. A group of size $r\le3$ produces at most $\lfloor r^2/4\rfloor\le 2r/3$ opposite-parity pairs. There are thus at most five such pairs among the eight options. Of the six row pairs, some pair has no opposite-parity requirement in any common group. Their two loss events can occur together with positive probability. The union bound is therefore strict, and some choice leaves an option at every row. Select one per row.

The [article credits](paper.tex#L556-L562) identify the private-replacement work of Davis and contributors and the earlier selection lemma of Javi Lopez. OpenAI Codex assisted Javi Lopez with this note.
