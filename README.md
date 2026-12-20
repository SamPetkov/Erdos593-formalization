# Erdős Problem 593: complete Lean formalisation

[Hexagon 2611.00563v1](https://hexagonmath.org/2611.00563v1) · [Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

This clean Lean 4/mathlib repository machine-checks the complete finite classification
of obligatory triple systems in the alternative proof implementation contained
in this repository.

For every finite triple system `F`, the final public endpoints are

```lean
Erdos593.TripleSystem.isObligatory_iff_isolatedReduction_intrinsic
Erdos593.TripleSystem.isObligatory_iff_constructible_isolatedReduction
```

They state, respectively,

```lean
F.IsObligatory ↔ F.isolatedReduction.Intrinsic
F.IsObligatory ↔ Constructible F.isolatedReduction
```

<!-- mathematical-illustration -->
## Which patterns of triples are impossible to avoid?

Imagine coloring points so that no triple in a given list gets a single color. If even countably many colors cannot do the job, which finite patterns must appear in the list? Erdős Problem 593 asks for a description of these *obligatory* patterns.

Start with a square. Give each side a fresh point to make a triple, then attach two more triples at one corner. The square is bipartite, so its corners admit alternating colors. The classification says that **every** obligatory pattern can be built by expanding bipartite graphs this way, joining systems at single points, taking disjoint unions and adding isolated points. Every pattern so built is obligatory. Eric Li gave the first public proof. This repository verifies an alternative proof in Lean.

![Four shaded triples around a square and two more at corner p form three atoms whose five possible groupings are linked by single mergers.](docs/intuition/motion.gif)

Each triangle represents a triple, and the colors show the five ways to group the three building blocks at $p$ in this example. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Relationship to Eric Li's proof

Eric Li's preprint arXiv:2606.24882, posted on 23 June 2026, contains the first
publicly posted complete proof of the classification and introduces the
complete-rank one-apex lift and exact bridge-trace framework. The Lean project
makes no priority or independent-discovery claim for those ingredients.

The code formalises the implementation developed in this repository: the
selected-incidence and bridge-block structure, explicit base-fibre and
support-incidence trace decomposition, positive closure theory, and three
avoidance cases. It is not a line-by-line encoding of Li's manuscript. See
`PROVENANCE.md` for the detailed attribution boundary.

The written manuscript invokes the classical Erdős--Hajnal high-odd-girth
theorem directly. The Lean development retains an explicit shift-graph
realisation of the required high-odd-girth host so that this input is checked
inside the project rather than introduced as a project axiom.

## Verified scope

The imported closure includes:

- exact isolated-vertex reduction;
- obligatory complete-bipartite private-vertex-expansion atoms;
- closure under finite disjoint unions and one-point amalgamation;
- bridge-block decomposition, quotient forest, and running intersection;
- the Erdős--Rado linear host excluding nonlinear systems;
- the one-apex sequence lift and its uncountable chromatic obstruction;
- the global finite-linear trace decomposition into expansion fibres joined at
  cut points;
- the missing-bridge obstruction;
- the high-odd-girth odd-Berge-cycle obstruction; and
- assembly of the final intrinsic and constructive classification theorems.

There are no remaining theorem-level gaps in the finite classification.

The original manuscript repository and its exact provenance are preserved at
[`SamPetkov/Erdos593`](https://github.com/SamPetkov/Erdos593/tree/d834f1f42e7e0d5d2a6c23e9487563bedb1b277b).
This repository contains the substantive Lean source and a Palomar statement
adapter. `Challenge.lean` is the Mathlib-only statement surface;
`Solution.lean` imports the complete proof; `comparator.json` selects the
central intrinsic classification theorem for Comparator and NanoDa. Because
the isolated reduction contains proof-valued structure fields, Comparator
treats its implementation as a named definition boundary and separately
checks `isolatedReduction_inc`, which fixes its incidence relation exactly.

## Build

```bash
lake build
lake env lean Erdos593.lean
```

All Lean sources use Lean's module system. The generated one-file closure
`Erdos593SelfContained.lean` is not committed in this repository; it is
preserved in
[`SamPetkov/Erdos593`](https://github.com/SamPetkov/Erdos593/tree/d834f1f42e7e0d5d2a6c23e9487563bedb1b277b/formalization).

The project is pinned to Lean/mathlib `v4.35.0`. GitHub Actions treats warnings
as errors, checks deterministic regeneration, runs focused modules, and audits
for proof placeholders and project-specific axioms.

## Trust boundary

The local source closure contains no `sorry`, `admit`,
project-defined `axiom`, `unsafe`, or `sorryAx`. Representative endpoint audits
report only the standard Mathlib foundations `propext`, `Classical.choice`, and
`Quot.sound`. The machine check verifies the formal statements and proofs in
this repository; it does not establish historical priority or informational
independence.
