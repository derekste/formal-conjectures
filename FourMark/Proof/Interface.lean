module

public import Std

/-! Four-mark rulers selected by index in an increasing list of points. -/

@[expose] public section

namespace FourMarks

abbrev Quad (n : Nat) := Fin n × Fin n × Fin n × Fin n

def quadIndices {n : Nat} (q : Quad n) : List (Fin n) :=
  [q.1, q.2.1, q.2.2.1, q.2.2.2]

def Good4 {n : Nat} (x : Fin n → Nat) (q : Quad n) : Prop :=
  let i := q.1
  let j := q.2.1
  let k := q.2.2.1
  let l := q.2.2.2
  i < j ∧ j < k ∧ k < l ∧
  x i + x k ≠ x j + x j ∧ x i + x l ≠ x j + x j ∧
  x i + x l ≠ x k + x k ∧ x j + x l ≠ x k + x k ∧
  x i + x l ≠ x j + x k

def Witness {n : Nat} (x : Fin n → Nat) (count : Nat) : Prop :=
  ∃ P : List (Quad n), P.length = count ∧ (P.flatMap quadIndices).Nodup ∧
    ∀ q ∈ P, Good4 x q

end FourMarks
