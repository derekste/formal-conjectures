module

public import FourMark.Proof.EightPatternsData
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin

/-!
# Exceptional eight-sets with common endpoints

Scale the interval to the integer grid from 0 to 5544, the common denominator of the
thirteen templates. Their spans have multiplicities 1, 2, 2, 2, 4, 2 at 7, 8, 9, 11,
12, 14. The finite lemmas below check the inventory and two-grid intersections. The
host bound then follows by inclusion-exclusion, without enumerating twelve-point hosts.
-/

@[expose] public section

namespace FourMarkEndpoint

def pat (s : Fin 13) : Fin 8 → ℕ := EightPatterns.templates[s.val]!

theorem pat_of_mem {w : Fin 8 → ℕ} (hw : w ∈ EightPatterns.templates) :
    ∃ s, w = pat s := by
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hw
  refine ⟨⟨k, hk⟩, ?_⟩
  simpa [pat, getElem!_pos, hk] using heq.symm

theorem pat_zero : ∀ s : Fin 13, pat s 0 = 0 := by decide +kernel

theorem pat_strictMono : ∀ s : Fin 13, StrictMono (pat s) := by
  change ∀ (s : Fin 13) (i j : Fin 8), i < j → pat s i < pat s j
  decide +kernel

def unit : ℕ := 5544

private def span (s : Fin 13) : ℕ := pat s 7

def coord (s : Fin 13) (i : Fin 8) : ℕ := pat s i * (unit / pat s 7)

def marks (s : Fin 13) : Finset ℕ := Finset.univ.image (coord s)

theorem coord_mul_span : ∀ (s : Fin 13) (i : Fin 8),
    coord s i * pat s 7 = unit * pat s i := by decide +kernel

private def grid (d : ℕ) : Finset ℕ :=
  (Finset.range (d + 1)).image (fun k => k * (unit / d))

private def spans : Finset ℕ := {7, 8, 9, 11, 12, 14}

private theorem span_mem : ∀ s : Fin 13, span s ∈ spans := by decide +kernel

private theorem eight_marks : ∀ s : Fin 13, (marks s).card = 8 := by decide +kernel

private theorem in_grid : ∀ s : Fin 13, marks s ⊆ grid (span s) := by decide +kernel

private theorem grid_inter : ∀ d ∈ spans, ∀ e ∈ spans,
    (grid d ∩ grid e).card = Nat.gcd d e + 1 := by decide +kernel

/-- Two exceptional subsets of a host with at most twelve marks have four common
marks. Their endpoint-normalized grid denominators therefore have gcd at least three. -/
private theorem compatible {H : Finset ℕ} (hH : H.card ≤ 12) {s t : Fin 13}
    (hs : marks s ⊆ H) (ht : marks t ⊆ H) : 3 ≤ Nat.gcd (span s) (span t) := by
  have hu := (Finset.card_le_card (Finset.union_subset hs ht)).trans hH
  have hi := Finset.card_le_card (Finset.inter_subset_inter (in_grid s) (in_grid t))
  rw [grid_inter _ (span_mem s) _ (span_mem t)] at hi
  have he := Finset.card_union_add_card_inter (marks s) (marks t)
  rw [eight_marks, eight_marks] at he
  omega

private def group (d : ℕ) : Finset (Fin 13) :=
  Finset.univ.filter (fun s => span s = d)

private def pointsOfSpan (d : ℕ) : Finset ℕ := (group d).biUnion marks

private theorem points_in_grid (d : ℕ) : pointsOfSpan d ⊆ grid d := by
  apply Finset.biUnion_subset_iff_forall_subset.mpr
  intro s hs
  have hd : span s = d := (Finset.mem_filter.mp hs).2
  exact hd ▸ in_grid s

private theorem group_compatible : ∀ s t : Fin 13,
    (span s = 8 ∨ span s = 9) → 3 ≤ Nat.gcd (span s) (span t) →
    t ∈ group (span s) ∪ group 12 := by decide +kernel

private theorem small_neighborhood : ∀ s : Fin 13,
    (Finset.univ.filter (fun t : Fin 13 =>
      span t ≠ 8 ∧ span t ≠ 9 ∧ 3 ≤ Nat.gcd (span s) (span t))).card ≤ 4 := by
  decide +kernel

private theorem mixed_count : ∀ d ∈ ({8, 9} : Finset ℕ), (group d ∪ group 12).card = 6 := by
  decide +kernel

private theorem nine_points : ∀ d ∈ ({8, 9, 12} : Finset ℕ), 9 ≤ (pointsOfSpan d).card := by
  decide +kernel

/-- The shared-endpoint lemma, expressed on the common integer grid. -/
theorem at_most_five (S : Finset (Fin 13)) (host : Finset ℕ) (hh : host.card ≤ 12)
    (h : ∀ s ∈ S, marks s ⊆ host) : S.card ≤ 5 := by
  by_cases hm : ∃ s ∈ S, span s = 8 ∨ span s = 9
  · obtain ⟨s, hs, hd⟩ := hm
    have hsub : S ⊆ group (span s) ∪ group 12 := by
      intro t ht
      exact group_compatible s t hd (compatible hh (h s hs) (h t ht))
    have h6 := mixed_count (span s) (by rcases hd with e | e <;> simp [e])
    by_contra hlarge
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega : (group (span s) ∪ group 12).card ≤ S.card)
    have all_in : ∀ d, group d ⊆ S → pointsOfSpan d ⊆ host := by
      intro d hd'
      exact Finset.biUnion_subset_iff_forall_subset.mpr (fun t ht => h t (hd' ht))
    have hleft : group (span s) ⊆ S := by rw [heq]; exact Finset.subset_union_left
    have hright : group 12 ⊆ S := by rw [heq]; exact Finset.subset_union_right
    have hU := (Finset.card_le_card (Finset.union_subset (all_in _ hleft) (all_in _ hright))).trans hh
    have hI := Finset.card_le_card (Finset.inter_subset_inter (points_in_grid (span s)) (points_in_grid 12))
    rw [grid_inter _ (span_mem s) 12 (by decide)] at hI
    have hg : Nat.gcd (span s) 12 ≤ 4 := by rcases hd with e | e <;> rw [e] <;> decide
    have h9 := nine_points (span s) (by rcases hd with e | e <;> simp [e])
    have h12 := nine_points 12 (by decide)
    have he := Finset.card_union_add_card_inter (pointsOfSpan (span s)) (pointsOfSpan 12)
    omega
  · rcases S.eq_empty_or_nonempty with he | ⟨s, hs⟩
    · simp [he]
    · have hsub : S ⊆ Finset.univ.filter (fun t : Fin 13 =>
          span t ≠ 8 ∧ span t ≠ 9 ∧ 3 ≤ Nat.gcd (span s) (span t)) := by
        intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun e => hm ⟨t, ht, Or.inl e⟩, fun e => hm ⟨t, ht, Or.inr e⟩,
          compatible hh (h s hs) (h t ht)⟩
      exact ((Finset.card_le_card hsub).trans (small_neighborhood s)).trans (by decide)

end FourMarkEndpoint
