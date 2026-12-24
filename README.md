# Rendezvous on a line: a Lean proof that the value is above 4.25

Joost de Winter, 2026

Two robots are placed 2 apart on a line. They move at speed at most 1, do not know which way the other one is facing, and must run the same (random) program. The rendezvous value is the smallest possible expected meeting time. In 2008 it was conjectured to be 17/4 = 4.25.

**Result.** The value is strictly above 17/4, so the conjecture is false. The last file, `RendezvousFinal.lean`, contains

    theorem OMA.rendezvous_gt : 17 / 4 < rendezvousValue
    theorem OMA.rendezvous_refuted : ¬ rendezvousValue = 17 / 4

The definition of the value is the one of [Left to Solve](https://lefttosolve.com) (`opg-rendezvous-on-a-line`), over all probability laws on continuous paths. The proved bound is about 17/4 + 0.0000002.

## Credit

**Steve Alpern, Donglei Du, Qiaoming Han and Pierre Leone** were the first to refute 4.25 ([arXiv:2612.11977](https://arxiv.org/abs/2612.11977)). Their bounds are much sharper: release v4.0.0 of [their verification data](https://github.com/Duke1968/rendezvous-line-verification) gives 4.250666578 ≤ value ≤ 4.250668911.

This proof uses their general method and depends on their data:

* **Groups of walks.** All possible walks of a robot are divided into 14,859 groups, according to their first steps. This division is theirs.
* **Charges.** For 65,571 pairs of groups the estimate of the meeting time is improved by a small amount, called a charge below. These charges are theirs.
* **The main table.** This is a large table of numbers, and it is the core of the proof. It shows that the average meeting time stays above 4.25, whichever mixture of groups the robots use. It is their table with small changes, typically about 0.001% of a number. The changes were needed because a simpler result is used here for robots that face the same way. After the same first steps such robots need at least 4.23 extra time units on average, while the authors use the stronger value 4.2488.

The result for robots that face the same way (4.23) is proved here with a separate table, which was calculated without their data.

**Their data is not in this repository.** `get_data.py` reads it from their own release v2.0.0 and writes the 36 Lean files that need it. `changes.npz` holds only the changes to the main table.

## AI credit

The proof was made by AI models. Joost de Winter chose the problem and directed the work.

* **Claude Opus 5.6** (Anthropic) wrote most of the Lean code, calculated the table for robots that face the same way, made the changes to the main table, and wrote the scripts and this README.
* **GPT-6.3 Astra** (OpenAI) wrote the shorter version of the first part (`RdvBase.lean`), based on an earlier version by Claude.

## Check the proof

1. Install Lean with [elan](https://github.com/leanprover/elan), and Python 3.9 or later with NumPy.
2. Run `python3 get_data.py`. It reads about 34 MB, takes about a minute, and compares every file that it writes with the SHA-256 of the file that was checked in Lean.
3. Run `lake update` and `lake exe cache get` to install Mathlib.
4. Run `python3 check.py`. It compiles the files in the right order, two at a time. This takes about one and a half hours on two processor cores, and a file needs up to about 6 GB of memory.

The last file lists the axioms: `propext`, `Classical.choice` and `Quot.sound`. The statement file also contains the original open problem from Left to Solve, the claim that the value equals 17/4, marked with `sorry`. The proof uses only the definitions in that file, and the list of axioms confirms this. Lean is version 4.33.1, with Mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474.

## Idea of the proof

1. Every path is replaced by a walk of unit steps. This can only make the first meeting earlier.
2. The walks are divided into 14,859 groups by their first letters (up to 20 letters). For two different groups there is a simple lower bound on the meeting times.
3. Two walks of the same group start afresh. If the robots face the same way, this costs at least 4.23 more on average. That number is proved with its own table of 1,400 groups.
4. The bounds of steps 2 and 3 give a quadratic form in the masses of the groups. Two walks with almost the same start can also be charged for letters that do not help them. A table with a common part of 2,706 rows and a part for each of 145 classes of groups shows that the form is large enough.
5. The tables are stored as whole numbers. Lean checks every inequality with whole numbers.

## Files

| File | Contents |
|---|---|
| `OMAStatements/S_opg_rendezvous_on_a_line.lean` | Problem statement from Left to Solve |
| `RdvBase.lean` | Paths and unit walks |
| `Rdv1.lean` to `Rdv3.lean` | Lower bound for two groups, tree of groups, walks that face the same way |
| `W1.lean` to `W25.lean` | The general theorems: the table bound with charges, and the checks of rows |
| `DP*`, `DA`, `DR*`, `DZ` | The table for robots that face the same way |
| `RA`, `RP0` to `RP7`, `RC*` | Groups, main table and charges, **written by `get_data.py`** |
| `RP`, `RD`, `RS`, `RQ*`, `RR*` | The checks of the main table |
| `RK*`, `RZ`, `RendezvousFinal` | Everything put together |
| `templates/`, `changes.npz` | Input of `get_data.py` |

## Related work

* Q. Han, D. Du, J. Vera and L. F. Zuluaga, Improved bounds for the symmetric rendezvous value on the line, Operations Research 56 (2008). The conjecture 4.25.
* T. Tanaka, Improved Lower and Upper Bounds for Alpern's Symmetric Rendezvous Value on the Line, Lean formalization, Palomar Registry PALOMAR-2026-12-05-000052 (2026). It proves 4.199 ≤ value ≤ 4.25452.

## Licence

The code in this repository is available under the Apache License 2.0 (see `LICENSE`). The problem statement comes from Left to Solve under the same licence. The licence does not cover the data of Alpern, Du, Han and Leone.
