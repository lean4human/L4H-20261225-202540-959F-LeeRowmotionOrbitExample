import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Multiset.Lattice
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Finite

open scoped Classical

noncomputable def leeAntichains (D : YoungDiagram) : Finset (Finset (ℕ × ℕ)) :=
  D.cells.powerset.filter fun A => ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y

noncomputable def leeNext (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  let outside := D.cells.filter fun x => ¬ ∃ y ∈ A, x ≤ y
  outside.filter fun x => ∀ y ∈ outside, y ≤ x → y = x

noncomputable def leeOrbit (D : YoungDiagram) (A : Finset (ℕ × ℕ)) :=
  (leeAntichains D).filter fun B => ∃ k : ℕ, (leeNext D)^[k] A = B

noncomputable def leeBag (D : YoungDiagram) : Multiset (Multiset ℕ) :=
  ((leeAntichains D).image (leeOrbit D)).val.map fun O => O.val.map Finset.card

def leeHasRows (D : YoungDiagram) (r : List ℕ) : Prop :=
  ∀ i : ℕ, D.rowLen i = r[i]?.getD 0

def leePair (p : Multiset ℕ) : ℕ × ℕ := (p.card, p.sum)

def wishpool_target_prop : Prop :=
  ∃ D E : YoungDiagram, leeHasRows D [10,9,5,5] ∧ leeHasRows E [10,10,5,4] ∧
    (leeBag D).card = 21 ∧ (leeBag E).card = 21 ∧
    (leeBag D ∩ leeBag E).card = 18 ∧
    (leeBag D).map leePair = (leeBag E).map leePair
