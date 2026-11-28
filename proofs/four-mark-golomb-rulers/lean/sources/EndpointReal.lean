import EndpointBound
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Transport the fixed-endpoint count to positive affine template realizations in ℝ. -/

namespace FourMarkEndpoint

/-- A positive affine copy of one of the thirteen templates with endpoints
`lo` and `hi`. Each primitive template starts at zero and is strictly increasing. -/
def RealizesBetween (B : Finset ℝ) (lo hi : ℝ) : Prop := by
  classical
  exact ∃ (s : Fin 13) (a : ℝ), 0 < a ∧ lo + a * pat s 7 = hi ∧
    B = Finset.univ.image (fun i : Fin 8 => lo + a * pat s i)

private noncomputable def realizeGrid (lo hi : ℝ) (k : ℕ) : ℝ :=
  lo + (hi - lo) / (unit : ℝ) * k

private theorem realize_coord {lo hi a : ℝ} {s : Fin 13}
    (hend : lo + a * pat s 7 = hi) (i : Fin 8) :
    realizeGrid lo hi (coord s i) = lo + a * pat s i := by
  have hv : hi - lo = a * pat s 7 := by rw [← hend]; ring
  have hu : (unit : ℝ) ≠ 0 := by norm_num [unit]
  have hc : (coord s i : ℝ) * (pat s 7 : ℝ) = (unit : ℝ) * (pat s i : ℝ) := by
    exact_mod_cast coord_mul_span s i
  unfold realizeGrid
  rw [hv]
  apply congrArg (lo + ·)
  rw [div_mul_eq_mul_div, div_eq_iff hu]
  calc
    _ = a * ((coord s i : ℝ) * (pat s 7 : ℝ)) := by ring
    _ = _ := by rw [hc]; ring

/-- At most five distinct positive affine realizations of the exceptional
templates with the specified endpoints lie in any real host of at most twelve marks. -/
theorem real_endpoint_bound {A : Finset ℝ} {lo hi : ℝ}
    (hcard : A.card ≤ 12) (hlt : lo < hi) (F : Finset (Finset ℝ))
    (hF : ∀ B ∈ F, B ⊆ A ∧ RealizesBetween B lo hi) : F.card ≤ 5 := by
  classical
  let f := realizeGrid lo hi
  have hf : Function.Injective f := by
    intro k l h
    have hn : (hi - lo) / (unit : ℝ) ≠ 0 :=
      (div_pos (sub_pos.mpr hlt) (by norm_num [unit])).ne'
    change lo + (hi - lo) / (unit : ℝ) * (k : ℝ) =
      lo + (hi - lo) / (unit : ℝ) * (l : ℝ) at h
    exact_mod_cast mul_left_cancel₀ hn (add_left_cancel h)
  -- The integer grid points that occur in this host inject back into A.
  let lattice := (Finset.univ : Finset (Fin 13)).biUnion marks
  let host := lattice.filter (fun k => f k ∈ A)
  have hhost : host.card ≤ 12 := by
    calc
      host.card = (host.image f).card := (Finset.card_image_of_injective _ hf).symm
      _ ≤ A.card := Finset.card_le_card (by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hk).2)
      _ ≤ 12 := hcard
  let S := Finset.univ.filter (fun s : Fin 13 => marks s ⊆ host)
  let decode := fun s : Fin 13 => (marks s).image f
  have hsub : F ⊆ S.image decode := by
    intro B hB
    obtain ⟨hBA, s, a, _, hend, himage⟩ := hF B hB
    have hdecode : decode s = B := by
      rw [himage]
      change (Finset.univ.image (coord s)).image f = _
      simp only [Finset.image_image, Function.comp_def, f, realize_coord hend]
    apply Finset.mem_image.mpr
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hdecode⟩
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hk⟩, hBA ?_⟩
    rw [← hdecode]
    exact Finset.mem_image_of_mem _ hk
  calc
    F.card ≤ (S.image decode).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ 5 := at_most_five S host hhost (fun _ hs => (Finset.mem_filter.mp hs).2)

end FourMarkEndpoint
