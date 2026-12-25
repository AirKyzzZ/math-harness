# No 3-way 4-homogeneous Latin trade of order 11

Proved in Lean in `order_11/`, which also covers orders 1, 2, 3, 6 and 7. There is a second, independent argument by hand and SAT solver below.

## The Lean proof

Take a trade with k = 4 and start from one filled cell. Every row, column and symbol has degree 4, so the rest of the piece connected to that cell can be filled in step by step, trying every possible value each time. The search always ends in one of two ways: a contradiction, or a closed piece with 4, 5 or 8 rows and as many columns and symbols. Removing a closed piece leaves a smaller trade, so the order of a trade is a sum of 4s, 5s and 8s, and 11 is not.

The search has 6,036 states once states that differ by a relabelling are merged. Lean checks each step, and each relabelling, in its kernel.

## The hand argument and SAT check

This one is not in Lean. It was written first and agrees.

Take a trade with k = 4, that is three partial Latin squares on the same cells. Fix a row. Its 4 cells use 4 symbols, and the three squares fill them with three rows of a 4 × 4 Latin square, so up to renaming the row is one of two types (the cyclic group or the Klein group). Call the four columns 0 to 3 and the four symbols 0 to 3.

**If all four columns use exactly the symbols 0 to 3.** Each of these symbols already occurs in 4 columns, so it occurs nowhere else. A cell in columns 0 to 3 holds three different symbols, all from 0 to 3, so a row that meets these columns has at least 3 of the symbols 0 to 3 and they all sit in these columns. If it had only 3, its fourth cell would hold the same fifth symbol in all three squares, which is not allowed. So every row meeting these columns has all its cells there, there are 4 such rows, and they form a closed 4 × 4 block. Removing it leaves a trade with k = 4 and order 7.

**Otherwise** some column has a new symbol. Shifting columns and symbols together, it is column 0, and we call the symbol 4. The columns with a new symbol form one of 8 sets containing 0. Column 0 meets 4 rows, and after sorting them its three squares are one of the 4 reduced Latin squares of order 4 with a row removed. That gives 2 × 8 × 4 = 64 cases.

`order_11.py` writes each case as a SAT problem, solves it with glucose and checks the refutation with [drat-trim](https://github.com/marijnheule/drat-trim). All 64 cases at order 11 are refuted. So are all 72 at order 7, which include the first situation above, so no trade of order 7 exists either (this was already known, [arXiv 1207.1969](https://arxiv.org/abs/1207.1969)). At order 5, where trades exist, it finds them and checks them from the definition.

Run it with `python order_11.py path/to/drat-trim 4`. It needs `python-sat`.
