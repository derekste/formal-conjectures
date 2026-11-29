module

public import FourMark.Proof.EightPatterns
public import FourMark.Proof.IndexAPI

/-! A faraway eighth natural mark cannot complete an exceptional template.
One of the resulting disjoint rulers therefore uses only the original seven. -/

@[expose] public section

namespace FourMarkProof

open FourMarks Arxiv.«1405.4535»

private theorem template_span_bounds :
    ∀ w ∈ EightPatterns.templates, 0 < w 1 ∧ w 7 ≤ 14 := by
  decide +kernel

/-- Seven arbitrary marks contain a ruler, by adjoining an eighth outside every template. -/
theorem endpoint_seven (A : Finset ℕ) (hA : A.card = 7) : HasDGRIn 1 4 A := by
  classical
  let x := A.orderEmbOfFin hA
  let far := x 6 + 1 + (x 1 - x 0) * 14
  let y (i : Fin 8) := if hi : i.val < 7 then x ⟨i.val, hi⟩ else far
  have hy : StrictMono y := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hi : i.val < 7 := by omega
    by_cases hj : j.val < 7
    · simp only [y, dif_pos hi, dif_pos hj]
      exact x.strictMono hij'
    · simp only [y, dif_pos hi, dif_neg hj]
      have h := x.monotone (show (⟨i.val, hi⟩ : Fin 7) ≤ 6 by omega)
      dsimp [far]
      omega
  have witness : Witness y 2 := by
    by_contra no
    obtain ⟨w, hw, hc⟩ := EightPatterns.classify y (fun _ _ h => hy h) no
    have he := hc 7
    change (far - x 0) * w 1 = (x 1 - x 0) * w 7 at he
    have hb := template_span_bounds w hw
    have le : far - x 0 ≤ (x 1 - x 0) * 14 := calc
      _ ≤ (far - x 0) * w 1 := Nat.le_mul_of_pos_right _ hb.1
      _ = (x 1 - x 0) * w 7 := he
      _ ≤ _ := Nat.mul_le_mul_left _ hb.2
    have h := x.monotone (show (0 : Fin 7) ≤ 6 by decide)
    dsimp [far] at le
    omega
  obtain ⟨P, hlen, hN, hG⟩ := witness
  have hmem (i : Fin 8) : y i ∈ insert far A := by
    by_cases hi : i.val < 7
    · simp only [y, dif_pos hi]
      exact Finset.mem_insert_of_mem (A.orderEmbOfFin_mem hA ⟨i.val, hi⟩)
    · simp [y, hi]
  have family := family_valid hy hmem P hN hG
  rw [hlen] at family
  obtain ⟨size, members, disj⟩ := family
  obtain ⟨r, hr, s, hs, hrs⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.map (marks y)).toFinset.card)
  have take_ruler (q : Finset ℕ) (hq : q ∈ (P.map (marks y)).toFinset) (hf : far ∉ q) :
      HasDGRIn 1 4 A := by
    obtain ⟨hsub, hcard, sidon⟩ := members q hq
    refine ⟨{q}, by simp, ?_, ?_⟩
    · intro t ht
      obtain rfl := Finset.mem_singleton.mp ht
      refine ⟨?_, hcard, sidon⟩
      intro z hz
      exact (Finset.mem_insert.mp (hsub hz)).resolve_left (fun he => hf (he ▸ hz))
    · simp
  by_cases hf : far ∈ r
  · exact take_ruler s hs (Finset.disjoint_left.mp (disj r hr s hs hrs) hf)
  · exact take_ruler r hr hf

end FourMarkProof
