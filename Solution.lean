module

public import FourMark.Proof.EndpointPacking

/-!
# Proof of the sharp four-mark thresholds

The endpoint packing theorem proves the thresholds by finding a ruler on seven points,
two disjoint rulers on nine points, and a partition into three rulers on twelve points.
The twelve-point partition supplies the base for induction on larger family sizes.
-/

public section

theorem four_mark_golomb_rulers_sharp (I : ℕ) (hI : 0 < I) :
    let N := if I = 1 then 7 else if I = 2 then 9 else 4 * I
    let sidon := fun r : Finset ℕ =>
      ∀ a ∈ r, ∀ b ∈ r, ∀ c ∈ r, ∀ d ∈ r,
        a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b)
    let packs := fun A : Finset ℕ =>
      ∃ R : Finset (Finset ℕ), R.card = I ∧
        (∀ r ∈ R, r ⊆ A ∧ r.card = 4 ∧ sidon r) ∧
        ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint r s
    (0 < N ∧ packs (Finset.Icc 1 N) ∧
      ∀ M : ℕ, 0 < M → M < N → ¬ packs (Finset.Icc 1 M)) ∧
    (∀ A : Finset ℕ, A.card = N → packs A) := by
  exact FourMarkProof.EndpointPacking.four_marks_sharp I hI
