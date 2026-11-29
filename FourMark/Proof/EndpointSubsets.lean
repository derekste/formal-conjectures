module

public import FourMark.Proof.EndpointBound
public import FourMark.Proof.IndexAPI
public import FourMark.Proof.EightPatterns

/-! The endpoint bound for arbitrary finite sets of natural marks. -/

@[expose] public section

namespace FourMarkProof

open FourMarks Arxiv.«1405.4535»

/-- The coordinate of a host mark in the common endpoint grid, when it belongs
to an exceptional subset. On other host marks the quotient may round down. -/
private def normalizedMark (u v a : ℕ) : ℕ :=
  ((a - u) * FourMarkEndpoint.unit) / (v - u)

/-- Recover the original coordinate from a grid mark and the fixed endpoints. -/
private def originalMark (u v k : ℕ) : ℕ :=
  u + (k * (v - u)) / FourMarkEndpoint.unit

private theorem scaled_coordinate {x : Fin 8 → ℕ} {s : Fin 13} {u v : ℕ}
    (hx : ∀ i, (x i - u) * FourMarkEndpoint.pat s 1 =
      (x 1 - u) * FourMarkEndpoint.pat s i) (hlast : x 7 = v) (i : Fin 8) :
    (x i - u) * FourMarkEndpoint.unit = FourMarkEndpoint.coord s i * (v - u) := by
  let p := FourMarkEndpoint.pat s
  have hpos (j : Fin 8) (hj : 0 < j) : 0 < p j := by
    have h := FourMarkEndpoint.pat_strictMono s hj
    rwa [FourMarkEndpoint.pat_zero] at h
  have h7 : (v - u) * p 1 = (x 1 - u) * p 7 := by simpa [p, hlast] using hx 7
  have hspan : (x i - u) * p 7 = (v - u) * p i := by
    apply Nat.mul_right_cancel (hpos 1 (by decide))
    calc
      (x i - u) * p 7 * p 1 = ((x i - u) * p 1) * p 7 := by ac_rfl
      _ = ((x 1 - u) * p i) * p 7 := by rw [show (x i - u) * p 1 = _ from hx i]
      _ = ((x 1 - u) * p 7) * p i := by ac_rfl
      _ = (v - u) * p i * p 1 := by rw [← h7]; ac_rfl
  apply Nat.mul_right_cancel (hpos 7 (by decide))
  calc
    (x i - u) * FourMarkEndpoint.unit * p 7 = ((x i - u) * p 7) * FourMarkEndpoint.unit := by ac_rfl
    _ = (v - u) * (FourMarkEndpoint.unit * p i) := by rw [hspan]; ac_rfl
    _ = FourMarkEndpoint.coord s i * (v - u) * p 7 := by
      rw [← FourMarkEndpoint.coord_mul_span s i]
      dsimp only [p]
      ac_rfl

/-- With endpoints fixed, an exceptional subset normalizes to one of the grid
rows, and that row recovers the exceptional subset exactly. -/
private theorem normalized_exception {A B : Finset ℕ} {u v : ℕ}
    (huv : u < v) (hbounds : ∀ a ∈ A, u ≤ a ∧ a ≤ v)
    (hBA : B ⊆ A) (hcard : B.card = 8) (hu : u ∈ B) (hv : v ∈ B)
    (hbad : ¬ HasDGRIn 2 4 B) :
    ∃ s, FourMarkEndpoint.marks s ⊆ A.image (normalizedMark u v) ∧
      (FourMarkEndpoint.marks s).image (originalMark u v) = B := by
  let x := B.orderEmbOfFin hcard
  have hmem (i : Fin 8) : x i ∈ B := B.orderEmbOfFin_mem hcard i
  have himg : Finset.univ.image x = B := B.image_orderEmbOfFin_univ hcard
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (show u ∈ Finset.univ.image x by rwa [himg])
  obtain ⟨i₇, _, hi₇⟩ := Finset.mem_image.mp (show v ∈ Finset.univ.image x by rwa [himg])
  have hfirst : x 0 = u := le_antisymm
    (hi₀ ▸ x.monotone (Fin.zero_le i₀)) (hbounds _ (hBA (hmem 0))).1
  have hlast : x 7 = v := le_antisymm (hbounds _ (hBA (hmem 7))).2
    (hi₇ ▸ x.monotone (show i₇ ≤ (7 : Fin 8) by omega))
  have hno : ¬ Witness (fun i => x i) 2 := by
    rintro ⟨Q, hlen, hnd, hgood⟩
    apply hbad
    refine ⟨(Q.map (marks x)).toFinset, ?_⟩
    rw [← hlen]
    exact family_valid x.strictMono hmem Q hnd hgood
  obtain ⟨w, hw, hscale⟩ := EightPatterns.classify (fun i => x i) (fun _ _ h => x.strictMono h) hno
  obtain ⟨s, rfl⟩ := FourMarkEndpoint.pat_of_mem hw
  change ∀ i, (x i - x 0) * FourMarkEndpoint.pat s 1 = (x 1 - x 0) * FourMarkEndpoint.pat s i at hscale
  rw [hfirst] at hscale
  have hcoeff := scaled_coordinate hscale hlast
  have hn (i : Fin 8) : normalizedMark u v (x i) = FourMarkEndpoint.coord s i := by
    exact (congrArg (· / (v-u)) (hcoeff i)).trans (Nat.mul_div_cancel _ (Nat.sub_pos_of_lt huv))
  have ho (i : Fin 8) : originalMark u v (FourMarkEndpoint.coord s i) = x i := by
    have hu' := (hbounds _ (hBA (hmem i))).1
    have hunit : 0 < FourMarkEndpoint.unit := by decide
    simp only [originalMark, ← hcoeff i, Nat.mul_div_cancel _ hunit]
    omega
  refine ⟨s, ?_, ?_⟩
  · intro k hk
    change k ∈ Finset.univ.image (FourMarkEndpoint.coord s) at hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    rw [← hn i]
    exact Finset.mem_image_of_mem _ (hBA (hmem i))
  · change (Finset.univ.image (FourMarkEndpoint.coord s)).image (originalMark u v) = B
    simpa only [Finset.image_image, Function.comp_def, ho] using himg

/-- In a host with at most twelve marks, at most five distinct exceptional
eight-subsets can share the two endpoints. -/
theorem endpoint_bound {A : Finset ℕ} {u v : ℕ} (hcard : A.card ≤ 12)
    (huv : u < v) (hbounds : ∀ a ∈ A, u ≤ a ∧ a ≤ v) (F : Finset (Finset ℕ))
    (hF : ∀ B ∈ F, B ⊆ A ∧ B.card = 8 ∧ u ∈ B ∧ v ∈ B ∧ ¬ HasDGRIn 2 4 B) :
    F.card ≤ 5 := by
  classical
  let host := A.image (normalizedMark u v)
  let S := Finset.univ.filter (fun s : Fin 13 => FourMarkEndpoint.marks s ⊆ host)
  let decode := fun s : Fin 13 => (FourMarkEndpoint.marks s).image (originalMark u v)
  have hsub : F ⊆ S.image decode := by
    intro B hB
    obtain ⟨hBA, hc, hu, hv, hb⟩ := hF B hB
    obtain ⟨s, hs, heq⟩ := normalized_exception huv hbounds hBA hc hu hv hb
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, heq⟩
  calc
    F.card ≤ (S.image decode).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ 5 := FourMarkEndpoint.at_most_five S host (Finset.card_image_le.trans hcard)
      (fun _ h => (Finset.mem_filter.mp h).2)

end FourMarkProof
