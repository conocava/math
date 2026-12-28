# math

Lean 4 proofs and check programs for the papers at [research.conorcavanaugh.com](https://research.conorcavanaugh.com).

| Folder | Paper | Main theorems |
|---|---|---|
| `hilbert-volumes` | [Ball volumes do not determine a Hilbert geometry](https://research.conorcavanaugh.com/hilbert-volumes.pdf) | `vernicos_yang_all_centres` in `HilbertAllCentres.lean` |
| `john-ellipsoids` | [Equality in the polar volume inequality for L_p John ellipsoids](https://research.conorcavanaugh.com/john-ellipsoids.pdf) | `john_main` in `JohnTheorem.lean`; `isExtremal_of_irreducible` in `JohnSymmetry.lean`; `isExtremal_prodBody` and `isExtremal_sumBody` in `JohnSums.lean`; `EuclideanBody.IsHanner.isExtremal` in `JohnHanner.lean`; the five-dimensional example in `JohnMahlerActual.lean` |
| `projective-covers` | [Coordinate-deletion covers and a projective Loomis–Whitney envelope](https://research.conorcavanaugh.com/projective-covers.pdf) | `envelope` and `envelope_large` in `Envelope.lean`; `cover_card_ge_pow` in `Theorem1Arbitrary.lean` |
| `chomp-density` | [Losing positions of two-dimensional Chomp have density zero](https://research.conorcavanaugh.com/chomp-density.pdf) | `density_bound_explicit` and `density_bound_nine` in `Density.lean` |
| `chomp` | [The eleven Chomp conjectures of Bradford et al.](https://research.conorcavanaugh.com/chomp.pdf) | `conjNN_proved` and `conjNN_false` in `ChompCertificates.lean`; `equality_classification` in `ChompEquality.lean` |
| `random-chomp` | [On random Chomp](https://research.conorcavanaugh.com/random-chomp.pdf) | `theoremB_equivalence` and `theoremC_hook_closed_form` in `RandomChomp.lean` |
| `kuramoto` | [The 2^n − 2 lower bound for rank-one Kuramoto equilibria](https://research.conorcavanaugh.com/kuramoto.pdf) | `all_n_attainment` in `Kuramoto.lean` |
| `oooooob` | [A family of P-positions in Version B of multi-pile oooooob](https://research.conorcavanaugh.com/oooooob.pdf) | `versionB_Gq_isP` in `Oooooob.lean` |

## What is and is not proved here

There is no `sorry`, and the proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Each paper has a section that says which of its statements are checked in Lean and which are proved only in the text. In particular:

- `hilbert-volumes` works with an explicit integral for the volume of a ball. That this integral is the Hausdorff measure of the Hilbert metric is a classical theorem of Busemann and is not formalized.
- `john-ellipsoids` defines the cone-volume measure by the distribution of the outer normal at a random point of the body. Its agreement with the definition by surface area measure is not formalized.
- `random-chomp` proves that two conjectures are equivalent and proves the first for hook-shaped boards. It does not prove either conjecture in general.
- `kuramoto` and `oooooob` formalize results that other authors found earlier. The papers give the references.

## Building

The project uses Lean 4.37.0 and a fixed version of Mathlib.

```
lake exe cache get
lake build
```

To build one paper, name its library from `lakefile.toml`, for example `lake build JohnEllipsoids`.

## Check programs

These programs reproduce the finite computations reported in the papers. They need only Python 3 (standard library), or a C compiler for the last one. The Lean proofs do not depend on them. Run each one from its own folder.

| Folder | Command | What it checks |
|---|---|---|
| `hilbert-volumes` | `python3 verify_hilbert.py` | the matrix identities at random rational points |
| `john-ellipsoids` | `python3 lyz_equality_enumeration.py` | the list of centrally symmetric 2-level polytopes up to dimension 5 and their equality cases |
| `john-ellipsoids` | `python3 lyz_examples.py` | the volumes of the explicit examples |
| `projective-covers` | `python3 certify_envelope_calculus.py` | the rational inequalities used in the written proof of the envelope theorem |
| `projective-covers` | `python3 check_arbitrary_covers.py` | the smallest covers over fields with 2 and 3 elements |
| `chomp` | `python3 chomp_checks.py 40 20` | the eleven conjectures on all boards with at most 40 cells |
| `chomp` | `python3 chomp_general_checks.py 34` | the equality theorem on all boards with at most 34 cells |
| `chomp` | `python3 check_families.py` | the two-row lemma, the hook-section recurrence and the closed forms |
| `random-chomp` | `python3 verify_hooks.py 25 40` | the hook formula and the inequality P(B) < 1/2 on all boards with at most 40 cells |
| `kuramoto` | `python3 verify_example.py` | the examples, with exact root isolation |
| `oooooob` | `python3 verify_gq.py 8` | the family of P-positions for q up to 8 |
| `chomp-density` | `cc -O2 -o chomp_density_counts chomp_density_counts.c && ./chomp_density_counts 13` | the table of P-position counts |

## Use of AI

The AI system Ingenuity was used throughout this work, including to find the proofs and to write the Lean code and the programs. The papers have not been peer reviewed. Conor Cavanaugh is responsible for the content.

## License

Copyright 2026 Conor Cavanaugh. The Lean files and the programs are released under the [Apache License 2.0](LICENSE). The papers themselves are not covered by this license.
