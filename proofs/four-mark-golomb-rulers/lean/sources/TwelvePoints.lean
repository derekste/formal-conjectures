import IndexAPI
import FourMarksInduction
import SevenPoints
import EightPatterns
import AffineOverlap

/-!
# Twelve arbitrary marks contain three disjoint four-mark rulers

A hypothetical failure leaves an exceptional eight-point complement every time a
four-mark ruler is removed. Remove two disjoint rulers to obtain two such
complements. Their four common marks fix the affine overlap checked by the table.
-/

namespace FourMarkProof

open FourMarks Arxiv.«1405.4535»

/-- An exceptional eight-set has an increasing parametrization by a table row. -/
private theorem exceptional_coordinates {B : Finset ℕ} (hB : B.card = 8)
    (hno : ¬ HasDGRIn 2 4 B) :
    ∃ (x : Fin 8 → ℕ) (s : Fin 13), StrictMono x ∧ Finset.univ.image x = B ∧
      ∀ i, (x i - x 0) * OverlapTable.pat s 1 = (x 1 - x 0) * OverlapTable.pat s i := by
  let x := B.orderEmbOfFin hB
  have hx : ¬ Witness (fun i => x i) 2 := by
    rintro ⟨P, hP, hn, hg⟩
    apply hno
    refine ⟨(P.map (marks x)).toFinset, ?_⟩
    rw [← hP]
    exact family_valid x.strictMono (B.orderEmbOfFin_mem hB) P hn hg
  obtain ⟨w, hw, hpx⟩ := EightPatterns.classify (fun i => x i) (fun _ _ h => x.strictMono h) hx
  obtain ⟨s, rfl⟩ := OverlapTable.pat_of_mem hw
  exact ⟨x, s, x.strictMono, B.image_orderEmbOfFin_univ hB, hpx⟩

/-- Positive scaling and translation preserve the Sidon property on a subset. -/
private theorem sidon_from_coordinates {x w : Fin 8 → ℕ} (hx : StrictMono x)
    (hw : StrictMono w) (hf : ∀ i, (x i - x 0) * w 1 = (x 1 - x 0) * w i)
    {K : Finset (Fin 8)} (hS : IsSidon (↑(K.image w) : Set ℕ)) :
    IsSidon (↑(K.image x) : Set ℕ) := by
  have formula (i : Fin 8) : x i * w 1 = (x 1 - x 0) * w i + x 0 * w 1 := by
    rw [← hf i, ← Nat.add_mul, Nat.sub_add_cancel (hx.monotone (Fin.zero_le i))]
  intro a ha b hb c hc d hd he
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
  have hs := congrArg (fun v : ℕ => v * w 1) he
  simp only [Nat.add_mul] at hs
  have hi' := formula i
  have hj' := formula j
  have hk' := formula k
  have hl' := formula l
  have hscaled : (x 1 - x 0) * (w i + w k) = (x 1 - x 0) * (w j + w l) := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have hew := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt (hx (show (0 : Fin 8) < 1 by decide))) hscaled
  rcases hS _ (Finset.mem_image_of_mem w hi) _ (Finset.mem_image_of_mem w hj)
      _ (Finset.mem_image_of_mem w hk) _ (Finset.mem_image_of_mem w hl) hew with h | h
  · exact Or.inl ⟨congrArg x (hw.injective h.1), congrArg x (hw.injective h.2)⟩
  · exact Or.inr ⟨congrArg x (hw.injective h.1), congrArg x (hw.injective h.2)⟩

theorem pack_twelve (A : Finset ℕ) (hA : A.card = 12) : HasDGRIn 3 4 A := by
  by_contra bad
  obtain ⟨U, hUA, hU⟩ := Finset.exists_subset_card_eq (show 7 ≤ A.card by omega)
  obtain ⟨F, hF, hmarks, -⟩ := pack_from FourMarks.witness7 U hU
  obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp hF
  obtain ⟨hQU, hQ4, hQS⟩ := hmarks Q (show Q ∈ F by simp [hQ])
  have hQA := hQU.trans hUA
  let B := A \ Q
  have hB : B.card = 8 := by rw [Finset.card_sdiff_of_subset hQA, hA, hQ4]
  obtain ⟨x, s, hx, hxB, hpx⟩ := exceptional_coordinates hB (fun h => bad (add_ruler hQA hQ4 hQS h))
  let R := (OverlapTable.ruler s).image x
  have hRB : R ⊆ B := by
    rw [← hxB]
    exact Finset.image_mono x (Finset.subset_univ _)
  have hRA := hRB.trans (show B ⊆ A from Finset.sdiff_subset)
  have hR4 : R.card = 4 := by
    rw [Finset.card_image_of_injective _ hx.injective, OverlapTable.ruler_card]
  have hRS : IsSidon (R : Set ℕ) :=
    sidon_from_coordinates hx (OverlapTable.pat_strictMono s) hpx (OverlapTable.ruler_isSidon s)
  let D := A \ R
  have hD : D.card = 8 := by rw [Finset.card_sdiff_of_subset hRA, hA, hR4]
  obtain ⟨y, t, hy, hyD, hpy⟩ := exceptional_coordinates hD (fun h => bad (add_ruler hRA hR4 hRS h))
  have hunion : (Finset.univ.image x) ∪ (Finset.univ.image y) = A := by
    rw [hxB, hyD]
    refine Finset.Subset.antisymm (Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset) ?_
    intro z hz
    by_cases hq : z ∈ Q
    · apply Finset.mem_union_right
      exact Finset.mem_sdiff.mpr ⟨hz, fun h => (Finset.mem_sdiff.mp (hRB h)).2 hq⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hq⟩)
  have common (c : Fin 4) : ∃ j, x (OverlapTable.common s c) = y j := by
    have hab : x (OverlapTable.common s c) ∈ B := by
      rw [← hxB]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hn : x (OverlapTable.common s c) ∉ R := by
      intro h
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
      have hij := hx.injective he
      subst i
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have had : x (OverlapTable.common s c) ∈ D := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hab).1, hn⟩
    rw [← hyD] at had
    obtain ⟨j, -, he⟩ := Finset.mem_image.mp had
    exact ⟨j, he.symm⟩
  obtain ⟨b0, hb0⟩ := common 0
  obtain ⟨b1, hb1⟩ := common 3
  have hb : b0 < b1 := by
    apply hy.lt_iff_lt.mp
    rw [← hb0, ← hb1]
    exact hx (OverlapTable.common_strictMono s (show (0 : Fin 4) < 3 by decide))
  apply bad
  exact hunion ▸ AffineOverlap.packs s t x y hx hy hpx hpy b0 b1 hb hb0 hb1 common (by rw [hunion, hA])

end FourMarkProof
