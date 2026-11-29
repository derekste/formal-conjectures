module

public import FourMark.Proof.EightPatternsData
public import FourMark.Proof.CertDefs

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 6000
namespace EightPatterns
open FourMarks
theorem failure (x : Fin 8 → Nat) (bad : ¬Witness x 2) : EightCert.Failure ((x 1 : Int) - (x 0 : Int)) ((x 2 : Int) - (x 1 : Int)) ((x 3 : Int) - (x 2 : Int)) ((x 4 : Int) - (x 3 : Int)) ((x 5 : Int) - (x 4 : Int)) ((x 6 : Int) - (x 5 : Int)) ((x 7 : Int) - (x 6 : Int)) := by
  constructor
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 2, 3), (4, 5, 6, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 2 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 3 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 3 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 3 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 3 ≠ x 1 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 4 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 4 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 4 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 5 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 4 + x 7 ≠ x 5 + x 6
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 2, 4), (3, 5, 6, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 2 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 4 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 4 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 4 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 4 ≠ x 1 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 3 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 3 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 3 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 5 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 3 + x 7 ≠ x 5 + x 6
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 2, 5), (3, 4, 6, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 2 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 5 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 5 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 5 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 5 ≠ x 1 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 3 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 3 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 3 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 4 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 3 + x 7 ≠ x 4 + x 6
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 2, 6), (3, 4, 5, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 2 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 6 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 6 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 6 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 6 ≠ x 1 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 3 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 3 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 3 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 4 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 3 + x 7 ≠ x 4 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 2, 7), (3, 4, 5, 6)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 2 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 7 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 7 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 7 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 7 ≠ x 1 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 3 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 3 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 3 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 4 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 3 + x 6 ≠ x 4 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 3, 4), (2, 5, 6, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 3 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 4 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 4 ≠ x 1 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 2 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 2 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 5 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 2 + x 7 ≠ x 5 + x 6
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 3, 5), (2, 4, 6, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 3 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 5 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 5 ≠ x 1 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 2 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 2 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 4 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 2 + x 7 ≠ x 4 + x 6
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 3, 6), (2, 4, 5, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 3 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 6 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 6 ≠ x 1 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 2 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 2 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 4 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 2 + x 7 ≠ x 4 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 3, 7), (2, 4, 5, 6)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 3 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 7 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 7 ≠ x 1 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 2 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 2 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 4 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 2 + x 6 ≠ x 4 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 4, 5), (2, 3, 6, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 4 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 5 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 5 ≠ x 1 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 2 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 2 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 3 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 2 + x 7 ≠ x 3 + x 6
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 4, 6), (2, 3, 5, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 4 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 6 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 6 ≠ x 1 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 2 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 2 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 3 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 2 + x 7 ≠ x 3 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 4, 7), (2, 3, 5, 6)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 4 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 7 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 7 ≠ x 1 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 2 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 2 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 3 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 2 + x 6 ≠ x 3 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 5, 6), (2, 3, 4, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 5 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 6 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 6 ≠ x 1 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 2 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 2 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 3 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 2 + x 7 ≠ x 3 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 5, 7), (2, 3, 4, 6)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 5 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 7 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 7 ≠ x 1 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 2 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 2 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 3 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 2 + x 6 ≠ x 3 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 1, 6, 7), (2, 3, 4, 5)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 6 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 7 ≠ x 1 + x 1
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 7 ≠ x 1 + x 6
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 2 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 2 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 3 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 2 + x 5 ≠ x 3 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 2, 3, 4), (1, 5, 6, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 3 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 4 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 2 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 0 + x 4 ≠ x 2 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 1 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 1 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 5 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 1 + x 7 ≠ x 5 + x 6
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 2, 3, 5), (1, 4, 6, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 3 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 5 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 2 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 0 + x 5 ≠ x 2 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 1 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 1 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 4 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 1 + x 7 ≠ x 4 + x 6
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 2, 3, 6), (1, 4, 5, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 3 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 6 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 2 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 0 + x 6 ≠ x 2 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 1 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 1 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 4 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 1 + x 7 ≠ x 4 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 2, 3, 7), (1, 4, 5, 6)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 3 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 7 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 2 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 0 + x 7 ≠ x 2 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 1 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 1 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 4 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 1 + x 6 ≠ x 4 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 2, 4, 5), (1, 3, 6, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 4 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 5 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 2 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 0 + x 5 ≠ x 2 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 1 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 3 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 1 + x 7 ≠ x 3 + x 6
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 2, 4, 6), (1, 3, 5, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 4 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 6 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 2 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 0 + x 6 ≠ x 2 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 1 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 3 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 1 + x 7 ≠ x 3 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 2, 4, 7), (1, 3, 5, 6)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 4 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 7 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 2 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 0 + x 7 ≠ x 2 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 1 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 3 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 1 + x 6 ≠ x 3 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 2, 5, 6), (1, 3, 4, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 5 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 6 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 0 + x 6 ≠ x 2 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 1 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 3 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 1 + x 7 ≠ x 3 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 2, 5, 7), (1, 3, 4, 6)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 5 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 7 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 0 + x 7 ≠ x 2 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 1 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 3 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 1 + x 6 ≠ x 3 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 2, 6, 7), (1, 3, 4, 5)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 6 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 0 + x 7 ≠ x 2 + x 2
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 0 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 0 + x 7 ≠ x 2 + x 6
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 1 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 1 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 3 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
      · change x 1 + x 5 ≠ x 3 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 3, 4, 5), (1, 2, 6, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 0 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 3 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 0 + x 5 ≠ x 3 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 6 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 1 + x 7 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 1 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 1 + x 7 ≠ x 2 + x 6
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 3, 4, 6), (1, 2, 5, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 0 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 3 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 0 + x 6 ≠ x 3 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 5 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 1 + x 7 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 1 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 1 + x 7 ≠ x 2 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 3, 4, 7), (1, 2, 5, 6)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 0 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 3 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 0 + x 7 ≠ x 3 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 5 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 1 + x 6 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 1 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 2 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 1 + x 6 ≠ x 2 + x 5
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 3, 5, 6), (1, 2, 4, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 0 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 3 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 0 + x 6 ≠ x 3 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 4 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 1 + x 7 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 1 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 2 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 1 + x 7 ≠ x 2 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 3, 5, 7), (1, 2, 4, 6)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 0 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 3 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 0 + x 7 ≠ x 3 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 4 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 1 + x 6 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 1 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 2 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 1 + x 6 ≠ x 2 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 3, 6, 7), (1, 2, 4, 5)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 0 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 3 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 0 + x 7 ≠ x 3 + x 6
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 4 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 1 + x 5 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 1 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 2 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 1 + x 5 ≠ x 2 + x 4
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 4, 5, 6), (1, 2, 3, 7)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 0 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 4 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 0 + x 6 ≠ x 4 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 3 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 1 + x 7 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 1 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 2 + x 7 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 1 + x 7 ≠ x 2 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 4, 5, 7), (1, 2, 3, 6)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 5 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 0 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 4 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 0 + x 7 ≠ x 4 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 3 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 1 + x 6 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 1 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 2 + x 6 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 1 + x 6 ≠ x 2 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 4, 6, 7), (1, 2, 3, 5)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 6 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 7 ≠ x 4 + x 4
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 0 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 4 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 0 + x 7 ≠ x 4 + x 6
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 3 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 1 + x 5 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 1 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 2 + x 5 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 1 + x 5 ≠ x 2 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
  · apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨[(0, 5, 6, 7), (1, 2, 3, 4)], rfl, by decide, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 + x 6 ≠ x 5 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))
      · change x 0 + x 7 ≠ x 5 + x 5
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 6 : Int) - (x 5 : Int)) + ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))
      · change x 0 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) + ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))
      · change x 5 + x 7 ≠ x 6 + x 6
        intro he
        have hh : ((x 6 : Int) - (x 5 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh)))))))))
      · change x 0 + x 7 ≠ x 5 + x 6
        intro he
        have hh : ((x 1 : Int) - (x 0 : Int)) + ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) + ((x 5 : Int) - (x 4 : Int)) = ((x 7 : Int) - (x 6 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))))
    · unfold Good4
      refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change x 1 + x 3 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) := by omega
        exact h (Or.inl (hh))
      · change x 1 + x 4 ≠ x 2 + x 2
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 3 : Int) - (x 2 : Int)) + ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inl (hh)))
      · change x 1 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) + ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inl (hh))))
      · change x 2 + x 4 ≠ x 3 + x 3
        intro he
        have hh : ((x 3 : Int) - (x 2 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh))))))))
      · change x 1 + x 4 ≠ x 2 + x 3
        intro he
        have hh : ((x 2 : Int) - (x 1 : Int)) = ((x 4 : Int) - (x 3 : Int)) := by omega
        exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hh))))))))))
end EightPatterns
