import IndexBridge
import FourMarksInduction

/-! Sharp four-mark thresholds from the original finite base-case proofs. -/

open Arxiv.«1405.4535»

namespace FourMarkProof

/-- The universal four-mark family has sharp thresholds 7, 9, and then 4I. -/
theorem four_marks_sharp (I : ℕ) (hI : 0 < I) :
    let N := if I = 1 then 7 else if I = 2 then 9 else 4 * I
    IsLeastDGRScope I 4 N ∧ (∀ A : Finset ℕ, A.card = N → HasDGRIn I 4 A) :=
  four_marks_of_base_cases pack_seven pack_nine pack_twelve I hI

/-- The exact four-mark specialization of the statement of PR #8136. -/
theorem disjoint_golomb_rulers_four :
    ∀ I : ℕ, 0 < I →
      ∃ N : ℕ, IsLeastDGRScope I 4 N ∧
        ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → A.card = N → HasDGRIn I 4 A := by
  intro I hI
  obtain ⟨least, packs⟩ := four_marks_sharp I hI
  exact ⟨_, least, fun A _ hA => packs A hA⟩

end FourMarkProof
