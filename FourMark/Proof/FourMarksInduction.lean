module

public import FourMark.Definitions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.SplitIfs

/-!
# The four-mark case of the disjoint Golomb ruler conjecture

A seven-point host provides a ruler that can be removed to continue a packing.
Three finite base cases then give the sharp thresholds for all positive family sizes.
-/

@[expose] public section

open Arxiv.«1405.4535»

namespace FourMarkProof

/-- Join one ruler to a packing in its complement. -/
theorem add_ruler {I : ℕ} {A r : Finset ℕ} (hrA : r ⊆ A)
    (hr4 : r.card = 4) (hrS : IsSidon (r : Set ℕ))
    (h : HasDGRIn I 4 (A \ r)) : HasDGRIn (I + 1) 4 A := by
  obtain ⟨R, hR, hmarks, hdisj⟩ := h
  have hsep (s : Finset ℕ) (hs : s ∈ R) : Disjoint r s :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp ((hmarks s hs).1 hy)).2 hx
  have hrR : r ∉ R := by
    intro hr
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < r.card by omega)
    exact Finset.disjoint_left.mp (hsep r hr) hx hx
  refine ⟨insert r R, by simp [hrR, hR], ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨hrA, hr4, hrS⟩
    · exact ⟨(hmarks s hs).1.trans Finset.sdiff_subset, (hmarks s hs).2⟩
  · intro s hs t ht hne
    rcases Finset.mem_insert.mp hs with hsr | hsR
    · subst s
      rcases Finset.mem_insert.mp ht with htr | htR
      · exact (hne htr.symm).elim
      · exact hsep t htR
    · rcases Finset.mem_insert.mp ht with htr | htR
      · subst t
        exact (hsep s hsR).symm
      · exact hdisj s hsR t htR hne

/-- Enlarging the host set preserves any packing. -/
private theorem enlarge {I J : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B)
    (h : HasDGRIn I J A) : HasDGRIn I J B := by
  obtain ⟨R, hR, hmarks, hdisj⟩ := h
  exact ⟨R, hR, fun r hr => ⟨(hmarks r hr).1.trans hAB, (hmarks r hr).2⟩, hdisj⟩

/-- Counting the marks in the disjoint union gives the universal capacity bound. -/
private theorem capacity {I J : ℕ} {A : Finset ℕ}
    (h : HasDGRIn I J A) : I * J ≤ A.card := by
  obtain ⟨R, hR, hmarks, hdisj⟩ := h
  have hd : (R : Set (Finset ℕ)).PairwiseDisjoint id :=
    by intro r hr s hs hne; exact hdisj r hr s hs hne
  have hc : (R.biUnion id).card = I * J := by
    rw [Finset.card_biUnion hd]
    calc
      ∑ r ∈ R, (id r).card = ∑ _r ∈ R, J :=
        Finset.sum_congr rfl (fun r hr => (hmarks r hr).2.1)
      _ = I * J := by simp [hR]
  rw [← hc]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
  exact (hmarks r hr).1 hxr

/-- Once twelve points can be partitioned, adding four points adds a ruler. -/
private theorem pack_large
    (seven : ∀ A : Finset ℕ, A.card = 7 → HasDGRIn 1 4 A)
    (twelve : ∀ A : Finset ℕ, A.card = 12 → HasDGRIn 3 4 A)
    (m : ℕ) (A : Finset ℕ) (hA : A.card = 4 * (m + 3)) : HasDGRIn (m + 3) 4 A := by
  induction m generalizing A with
  | zero => exact twelve A hA
  | succ m ih =>
    obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show 7 ≤ A.card by omega)
    obtain ⟨S, hS, hmarks, -⟩ := seven B hB
    obtain ⟨r, hSr⟩ := Finset.card_eq_one.mp hS
    have hr := hmarks r (show r ∈ S by simp [hSr])
    have hrA := hr.1.trans hBA
    apply add_ruler hrA hr.2.1 hr.2.2
    apply ih
    rw [Finset.card_sdiff_of_subset hrA, hr.2.1]
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem six_has_no_ruler : ¬ HasDGRIn 1 4 (Finset.Icc 1 6) := by
  have check : ∀ r ∈ (Finset.Icc (1 : ℕ) 6).powersetCard 4, ¬ IsSidon (r : Set ℕ) := by
    decide +kernel
  rintro ⟨R, hR, hmarks, -⟩
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hR
  have h := hmarks r (show r ∈ R by simp [hr])
  exact check r (Finset.mem_powersetCard.mpr ⟨h.1, h.2.1⟩) h.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem eight_has_no_packing : ¬ HasDGRIn 2 4 (Finset.Icc 1 8) := by
  let rulers := ((Finset.Icc (1 : ℕ) 8).powersetCard 4).filter (fun r : Finset ℕ => IsSidon (r : Set ℕ))
  have check : ∀ r ∈ rulers, ∀ s ∈ rulers, ¬ Disjoint r s := by
    dsimp only [rulers]
    decide +kernel
  rintro ⟨R, hR, hmarks, hdisj⟩
  obtain ⟨r, s, hrs, heq⟩ := Finset.card_eq_two.mp hR
  have hr : r ∈ R := by simp [heq]
  have hs : s ∈ R := by simp [heq]
  have mem (t : Finset ℕ) (ht : t ∈ R) : t ∈ rulers := by
    have h := hmarks t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨h.1, h.2.1⟩, h.2.2⟩
  exact check r (mem r hr) s (mem s hs) (hdisj r hr s hs hrs)

/-- Sharp four-mark thresholds, given the three finite packing statements. -/
theorem four_marks_of_base_cases
    (seven : ∀ A : Finset ℕ, A.card = 7 → HasDGRIn 1 4 A)
    (nine : ∀ A : Finset ℕ, A.card = 9 → HasDGRIn 2 4 A)
    (twelve : ∀ A : Finset ℕ, A.card = 12 → HasDGRIn 3 4 A)
    (I : ℕ) (hI : 0 < I) :
    let N := if I = 1 then 7 else if I = 2 then 9 else 4 * I
    IsLeastDGRScope I 4 N ∧ (∀ A : Finset ℕ, A.card = N → HasDGRIn I 4 A) := by
  let N := if I = 1 then 7 else if I = 2 then 9 else 4 * I
  change IsLeastDGRScope I 4 N ∧ _
  have threshold : ∀ A : Finset ℕ, A.card = N → HasDGRIn I 4 A := by
    rcases I with _ | _ | _ | m
    · omega
    · exact seven
    · exact nine
    · exact pack_large seven twelve m
  refine ⟨⟨?_, threshold _ (by simp), ?_⟩, threshold⟩
  · dsimp [N]
    split_ifs <;> omega
  · intro M _ hM hpack
    by_cases h1 : I = 1
    · subst I
      have bound : M ≤ 6 := by simp [N] at hM; omega
      exact six_has_no_ruler (enlarge (Finset.Icc_subset_Icc_right bound) hpack)
    by_cases h2 : I = 2
    · subst I
      have bound : M ≤ 8 := by simp [N] at hM; omega
      exact eight_has_no_packing (enlarge (Finset.Icc_subset_Icc_right bound) hpack)
    have hcap := capacity hpack
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcap
    simp [N, h1, h2] at hM
    omega

end FourMarkProof
