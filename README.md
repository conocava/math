# math

Lean 4 proofs for the papers at [research.conorcavanaugh.com](https://research.conorcavanaugh.com).

| Folder | Paper | Main theorems |
|---|---|---|
| `hilbert-volumes` | [Ball volumes do not determine a Hilbert geometry](https://research.conorcavanaugh.com/hilbert-volumes.pdf) | `vernicos_yang_all_centres` in `HilbertAllCentres.lean` |
| `john-ellipsoids` | [Equality in the polar volume inequality for L_p John ellipsoids](https://research.conorcavanaugh.com/john-ellipsoids.pdf) | `john_main` in `JohnTheorem.lean`; `isExtremal_of_irreducible` in `JohnSymmetry.lean`; `isExtremal_prodBody` and `isExtremal_sumBody` in `JohnSums.lean`; the five-dimensional example in `JohnMahlerActual.lean` |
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

## Use of AI

The AI system Ingenuity was used throughout this work, including to find the proofs and to write the Lean code. The papers have not been peer reviewed. Conor Cavanaugh is responsible for the content.
