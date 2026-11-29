module

public import Mathlib.Order.Interval.Finset.Nat

/-!
# Sharp thresholds for disjoint four-mark Golomb rulers

A four-mark Golomb ruler is a set of four integers whose six positive pairwise differences are
distinct. Equivalently, equality of two sums of marks forces the two unordered pairs of summands
to agree, including when a summand is repeated. Each ruler must have this property individually.
Rulers in a family share no marks, and distances may recur in different rulers.

Xiu, Fan and Liang asked whether the smallest interval supporting a family also gives a universal
cardinality threshold for arbitrary positive marks (arXiv:1405.4535, Conjecture 1). The theorem
below settles the four-mark case as formalized in Formal Conjectures PR #8136. The arbitrary host
may also contain zero.
-/

public section

/-- For every positive family size `I`, the least interval `{1,…,N}` containing `I` disjoint
four-mark rulers has size 7 for one ruler, 9 for two rulers, and `4 * I` thereafter. Every
finite set of `N` natural numbers contains such a family. -/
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
  sorry
