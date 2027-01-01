# Associative graph products: all open cases of Nowakowski and Rall except Vizing's conjecture

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

The paper is on Hexagon: [hexagon:2612.10723](https://hexagonmath.org/2612.10723).

In 1996 R. J. Nowakowski and D. F. Rall asked how numbers like the chromatic number behave when two graphs
are multiplied [1]. They looked at nine kinds of products and collected the answers in two tables, with 22
question marks. Others have answered three of the 22 questions since. The paper in this repository,
[paper.tex](paper.tex), answers 18 more. Only one stays open, and this is Vizing's conjecture.

## The question

A graph is a set of points, and some pairs of points are joined. A product of two graphs G and H has a point
(a, x) for every point a of G and every point x of H. The products differ in the rule that says which of these
points are joined. In the Cartesian product, for example, (a, x) is joined to (a, y) if x and y are joined in H,
and to (b, x) if a and b are joined in G. The Cartesian product of two paths is a grid.

Now take a number p that belongs to every graph, for example the least number of colors such that joined points
never have the same color. Is p of the product always at least p(G) times p(H)? Or is it always at most that?
For each number p and each of the nine products there is either a proof or a counterexample.

## The answers

The first column is the number in the list of conjectures of 1996. For the entries without a number
the authors expected counterexamples.

| No. | Question | Products | Answer | Where |
| --- | --- | --- | --- | --- |
| 1 | ir at least ir(G) ir(H)? | Cartesian | no | Theorem 9.3 |
| 2 | i at least i(G) i(H)? | direct | no | Kuenzel and Rall [2] |
| 3 | gamma at least gamma(G) gamma(H)? | Cartesian | open | Vizing's conjecture |
| 4 | Gamma at least Gamma(G) Gamma(H)? | direct, Cartesian | yes | Brešar, Klavžar and Rall [3], Brešar [4] |
| 5 | IR at most IR(G) IR(H)? | disjunction, co-direct | yes | Theorems 8.1 and 7.1 |
| 6 | chi at least chi(G) chi(H)? | co-Cartesian, co-direct | yes | Theorems 3.1 and 4.2 |
| 7 | psi at least psi(G) psi(H)? | equivalence | no | Corollary 6.3 |
| 7 | psi at least psi(G) psi(H)? | co-direct | yes | Theorem 5.2 |
| | Gamma at least Gamma(G) Gamma(H)? | co-Cartesian, co-direct | no | Proposition 10.1(a), also from [1] |
| | psi at most psi(G) psi(H)? | symmetric difference, disjunction | no | Proposition 10.1(b) |
| | ad at least ad(G) ad(H)? | co-direct | no | Proposition 10.1(c) |
| | ad at most ad(G) ad(H)? | lexicographic, symmetric difference, disjunction | no | Proposition 10.1(d) |
| | ad at most ad(G) ad(H)? | direct, Cartesian, strong | yes | Theorem 2.5 |

The products and the numbers are defined in Section 1 of the paper. Here is what the letters stand for: chi is the
chromatic and psi the achromatic number, i the independent domination number, gamma and Gamma are the domination
number and the upper domination number, ir and IR the lower and the upper irredundance number, and ad is the
adomatic number.

## Three ideas

1. A set of points is dominating if every point is in the set or joined to a point in it. The adomatic number asks
   for a division of all points into dominating sets that cannot be split any further, with as few sets as possible.
   If a graph has k points such that at most k points are close to all of them (equal or joined), then its adomatic
   number is at most k. The proof starts with sets that miss almost everything around one point and improves them step
   by step.
2. The clique cover number is the least number of groups into which the points can be divided if all points in a
   group have to be joined to each other. For the Cartesian product it is at least the product of the two
   numbers. This is a statement on covers of a grid by parts of rows and parts of columns, and it is proved by the
   count that Clark and Suen used for a weaker form of Vizing's conjecture [5].
3. The square of the chromatic number is at most the number of points times the fractional chromatic number.

## Two counterexamples

Take seven points, join all pairs except two pairs without a common point, and join one new point to each of the
seven. That is the first graph, with 14 points. Take four points in a circle and join one new point to each of
them. That is the second graph, with 8 points. A set is irredundant if every point in it is the only one in the set
that is close to some point of the graph. In the first graph every irredundant set that cannot be made larger
has 7 points, in the second graph it has 4. If the first conjecture in the table were true, such a set in the Cartesian
product would have at least 28 points. There is one with 26 points. Figure 2 in the paper shows it.

The conjecture on the achromatic number of the equivalence product holds for all pairs of graphs with at most 5 points
(second_check.py tests them), but not in general. The achromatic number asks for a division of the points into as
many groups as possible such that no two points in a group are joined, but between every two groups there is a joined
pair. Section 6 of the paper describes a graph with 47 points that has such a division into 44 groups. Its
equivalence product with itself cannot be divided into more than 1935 groups, but 44 times 44 is 1936. There is also
a pair of graphs with 31 and 33 points.

## Check it

    python3 verify.py

This needs Python 3.8 or later and no other packages, and it takes about half a minute. The last line has to be
CONFIRMED. The program works from the definitions. It goes through all 153 pairs of graphs with 2, 3 or 4 points,
tests the 22 questions for them, and checks every counterexample.

    python3 second_check.py

This takes about 20 seconds. It shares no code with the first program. It tests the questions with other algorithms
and carries out the constructions in the proofs step by step for many graphs. It also compares the tables in Section 9
of the paper with the definitions.

The programs only cover small graphs and the counterexamples. The statements for all graphs rest on the proofs, which do not use them.

## Earlier work

- Nowakowski and Rall [1] asked the questions and answered 176 of the 198 entries in their tables themselves.
- Kuenzel and Rall [2] found that the second conjecture is false. The two parts of the fourth one were proved by Brešar,
  Klavžar and Rall [3] and by Brešar [4].
- A theorem of Klavžar and Yeh [8] on the lexicographic product gives the sixth conjecture if one of the two graphs has
  equal chromatic and fractional chromatic numbers. The paper proves it for all graphs.
- For graphs with two points at distance 3 or more the bound for the adomatic number is due to Zelinka [6].
- For Vizing's conjecture see the survey [7].

How the work was made is stated in the Acknowledgments of the paper.

1. R. J. Nowakowski and D. F. Rall, [Associative graph products and their independence, domination and coloring
   numbers](https://doi.org/10.7151/dmgt.1023), *Discussiones Mathematicae Graph Theory* 16 (1996), 53-79.
2. K. Kuenzel and D. F. Rall, [On independent domination in direct products](https://arxiv.org/abs/2203.12397),
   *Graphs and Combinatorics* 39 (2023), Paper No. 7.
3. B. Brešar, S. Klavžar and D. F. Rall, [Dominating direct products of
   graphs](https://doi.org/10.1016/j.disc.2006.09.013), *Discrete Mathematics* 307 (2007), 1636-1642.
4. B. Brešar, [Vizing-like conjecture for the upper domination of Cartesian products of graphs - the
   proof](https://doi.org/10.37236/1979), *Electronic Journal of Combinatorics* 12 (2005), Note 12.
5. W. E. Clark and S. Suen, [An inequality related to Vizing's conjecture](https://doi.org/10.37236/1542),
   *Electronic Journal of Combinatorics* 7 (2000), Note 4.
6. B. Zelinka, [Adomatic and idomatic numbers of graphs](http://dml.cz/dmlcz/130402), *Mathematica Slovaca* 33
   (1983), 99-103.
7. B. Brešar, P. Dorbec, W. Goddard, B. L. Hartnell, M. A. Henning, S. Klavžar and D. F. Rall, [Vizing's conjecture:
   a survey and recent results](https://doi.org/10.1002/jgt.20565), *Journal of Graph Theory* 69 (2012), 46-76.
8. S. Klavžar and H.-G. Yeh, [On the fractional chromatic number, the chromatic number, and graph
   products](https://doi.org/10.1016/S0012-365X(01)00312-0), *Discrete Mathematics* 247 (2002), 235-242.

The paper has the full list of references.

## License and citation

Programs: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this
repository" button on GitHub.
