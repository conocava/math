import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Common coordinate model for the two 22-dimensional homogeneous-cone slices.
All construction matrices use the Hamilton basis 1, i, j, k. The right
action is right multiplication by u, not conjugate right multiplication.
-/
open Matrix
open scoped BigOperators Matrix

namespace HilbertQ2

abbrev U (R : Type*) := Fin 4 → R
abbrev Spin (R : Type*) := Fin 8 → R
abbrev Axis := Fin 3 ⊕ (Fin 4 ⊕ (Fin 8 ⊕ Fin 8))
abbrev Point (R : Type*) := Axis → R
abbrev PIdx := (Fin 8 ⊕ Fin 8) ⊕ Unit
abbrev SliceBase := Fin 2 ⊕ (Fin 4 ⊕ Fin 8)
abbrev Slice (R : Type*) := (SliceBase → R) × Spin R

def left {R : Type*} [Neg R] (u : U R) : Matrix (Fin 4) (Fin 4) R :=
  !![u 0,-u 1,-u 2,-u 3;
     u 1, u 0,-u 3, u 2;
     u 2, u 3, u 0,-u 1;
     u 3,-u 2, u 1, u 0]

def right {R : Type*} [Neg R] (u : U R) : Matrix (Fin 4) (Fin 4) R :=
  !![u 0,-u 1,-u 2,-u 3;
     u 1, u 0, u 3,-u 2;
     u 2,-u 3, u 0, u 1;
     u 3, u 2,-u 1, u 0]

def actionRaw {R : Type*} [CommRing R] (mixed : Bool) (u : U R) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R :=
  Matrix.fromBlocks (left u) 0 0 (if mixed then right u else left u)

def action {R : Type*} [CommRing R] (mixed : Bool) (u : U R) :
    Matrix (Fin 8) (Fin 8) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (actionRaw mixed u)

def a {R : Type*} (x : Point R) : R := x (Sum.inl 0)
def b {R : Type*} (x : Point R) : R := x (Sum.inl 1)
def c {R : Type*} (x : Point R) : R := x (Sum.inl 2)
def q {R : Type*} (x : Point R) : U R := fun i => x (Sum.inr (Sum.inl i))
def v {R : Type*} (x : Point R) : Spin R := fun i => x (Sum.inr (Sum.inr (Sum.inl i)))
def w {R : Type*} (x : Point R) : Spin R := fun i => x (Sum.inr (Sum.inr (Sum.inr i)))

def mkPoint {R : Type*} (a b c : R) (u : U R) (v w : Spin R) : Point R :=
  Sum.elim ![a,b,c] (Sum.elim u (Sum.elim v w))

def o {R : Type*} [Zero R] [One R] : Point R := mkPoint 1 1 1 0 0 0

def traceSlice {R : Type*} [Add R] (x : Point R) : R := a x + b x + c x

def dot {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] (u v : ι → R) : R :=
  ∑ i, u i * v i

def sq {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] (u : ι → R) : R :=
  dot u u

def upperBlock {R : Type*} [CommRing R] (mixed : Bool) (x : Point R) :
    Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) R :=
  Matrix.fromBlocks (a x • (1 : Matrix (Fin 8) (Fin 8) R)) (action mixed (q x))ᵀ
    (action mixed (q x)) (b x • (1 : Matrix (Fin 8) (Fin 8) R))

def colBlock {R : Type*} (x : Point R) : Matrix (Fin 8 ⊕ Fin 8) Unit R :=
  fun i _ => Sum.elim (v x) (w x) i

def pencil {R : Type*} [CommRing R] (mixed : Bool) (x : Point R) : Matrix PIdx PIdx R :=
  Matrix.fromBlocks (upperBlock mixed x) (colBlock x) (colBlock x)ᵀ (fun _ _ => c x)

def makeTangential {R : Type*} [AddGroup R] (x : Slice R) : Point R :=
  mkPoint (x.1 (Sum.inl 0)) (x.1 (Sum.inl 1)) (-(x.1 (Sum.inl 0) + x.1 (Sum.inl 1)))
    (fun i => x.1 (Sum.inr (Sum.inl i))) (fun i => x.1 (Sum.inr (Sum.inr i))) x.2

def readTangential {R : Type*} (x : Point R) : Slice R :=
  (Sum.elim (fun i => x (Sum.inl (Fin.castSucc i))) (Sum.elim (q x) (v x)), w x)

end HilbertQ2
