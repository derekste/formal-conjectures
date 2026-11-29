module

public import FourMark.Proof.EndpointSubsets
public import FourMark.Proof.EndpointSeven
public import FourMark.Proof.FourMarksInduction
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.ByContra

/-!
# Packing via the fixed-endpoint bound

Seven interior deletions of a nine-set, or six interior rulers of a twelve-set,
give more than five distinct eight-point complements with the same endpoints.
-/

@[expose] public section

namespace FourMarkProof.EndpointPacking

open Arxiv.«1405.4535»

private theorem endpoints (A : Finset ℕ) (hA : 1 < A.card) :
    ∃ u v : ℕ, u < v ∧ u ∈ A ∧ v ∈ A ∧
      (∀ a ∈ A, u ≤ a ∧ a ≤ v) ∧ (A \ {u, v}).card = A.card - 2 := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let u := A.min' hne
  let v := A.max' hne
  have huv : u < v := A.min'_lt_max'_of_card hA
  have hu : u ∈ A := A.min'_mem hne
  have hv : v ∈ A := A.max'_mem hne
  have hpair : ({u, v} : Finset ℕ) ⊆ A := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  refine ⟨u, v, huv, hu, hv, fun a ha => ⟨A.min'_le a ha, A.le_max' a ha⟩, ?_⟩
  rw [Finset.card_sdiff_of_subset hpair, Finset.card_pair_eq_two_iff.mpr huv.ne]

/-- Removing each of six distinct interior sets gives six distinct anchored complements. -/
private theorem packable_complement {A : Finset ℕ} {u v k : ℕ}
    (hsmall : A.card ≤ 12) (hsize : A.card = 8 + k)
    (huv : u < v) (hu : u ∈ A) (hv : v ∈ A)
    (hbounds : ∀ a ∈ A, u ≤ a ∧ a ≤ v)
    (F : Finset (Finset ℕ)) (hmany : 5 < F.card)
    (hF : ∀ q ∈ F, q ⊆ A \ {u, v} ∧ q.card = k) :
    ∃ q ∈ F, HasDGRIn 2 4 (A \ q) := by
  classical
  by_contra! bad
  let complement := fun q : Finset ℕ => A \ q
  have sub {q} (hq : q ∈ F) : q ⊆ A := (hF q hq).1.trans Finset.sdiff_subset
  have inj : Set.InjOn complement (↑F) := by
    intro q hq r hr heq
    simpa only [complement, Finset.sdiff_sdiff_eq_self (sub hq),
      Finset.sdiff_sdiff_eq_self (sub hr)] using congrArg complement heq
  have count := FourMarkProof.endpoint_bound hsmall huv hbounds (F.image complement) (by
    intro B hB
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hB
    have hr := hF q hq
    have huq : u ∉ q := fun hc => (Finset.mem_sdiff.mp (hr.1 hc)).2 (by simp)
    have hvq : v ∉ q := fun hc => (Finset.mem_sdiff.mp (hr.1 hc)).2 (by simp)
    refine ⟨Finset.sdiff_subset, ?_, Finset.mem_sdiff.mpr ⟨hu, huq⟩,
      Finset.mem_sdiff.mpr ⟨hv, hvq⟩, bad q hq⟩
    change (A \ q).card = 8
    rw [Finset.card_sdiff_of_subset (sub hq), hsize, hr.2]
    omega)
  rw [Finset.card_image_of_injOn inj] at count
  omega

/-- The seven one-point interior deletions of a nine-set give a packable complement. -/
theorem pack_nine (A : Finset ℕ) (hA : A.card = 9) : HasDGRIn 2 4 A := by
  classical
  obtain ⟨u, v, huv, hu, hv, hbounds, hI⟩ := endpoints A (by omega)
  let I := A \ {u, v}
  have hI' : I.card = 7 := by simpa [I, hA] using hI
  obtain ⟨q, _, R, hR, hmarks, hdisj⟩ :=
    packable_complement (k := 1) (by omega : A.card ≤ 12) hA huv hu hv hbounds
      (I.powersetCard 1) (by rw [Finset.card_powersetCard, hI']; decide)
      (fun q hq => Finset.mem_powersetCard.mp hq)
  exact ⟨R, hR, fun r hr => ⟨(hmarks r hr).1.trans Finset.sdiff_subset, (hmarks r hr).2⟩,
    hdisj⟩

/-- Each seven-subset contains a ruler, and each ruler occurs in twenty seven-subsets. -/
theorem six_rulers {I : Finset ℕ} (hI : I.card = 10) :
    6 ≤ ((I.powersetCard 4).filter (fun q : Finset ℕ => IsSidon (q : Set ℕ))).card := by
  classical
  let R := (I.powersetCard 4).filter (fun q : Finset ℕ => IsSidon (q : Set ℕ))
  let inc := fun (s q : Finset ℕ) => q ⊆ s
  have hcount : (I.powersetCard 7).card * 1 ≤ R.card * 20 := by
    apply Finset.card_mul_le_card_mul inc
    · intro s hs
      obtain ⟨hsI, hsize⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨family, hn, hmarks, _⟩ := FourMarkProof.endpoint_seven s hsize
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hn
      obtain ⟨hqs, hq4, hgood⟩ := hmarks q (by simp [hq])
      apply Finset.card_pos.mpr
      exact ⟨q, (Finset.mem_bipartiteAbove inc).mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hqs.trans hsI, hq4⟩, hgood⟩, hqs⟩⟩
    · intro q hq
      obtain ⟨hqI, hq4⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1
      change ((I.powersetCard 7).filter (q ⊆ ·)).card ≤ 20
      rw [Finset.card_filter_powersetCard_subset q I 7 hqI (by omega), hI, hq4]
      decide
  rw [Finset.card_powersetCard, hI] at hcount
  change 120 * 1 ≤ R.card * 20 at hcount
  change 6 ≤ R.card
  omega

/-- At least one of six interior rulers leaves an eight-set with a two-ruler packing. -/
theorem pack_twelve (A : Finset ℕ) (hA : A.card = 12) : HasDGRIn 3 4 A := by
  classical
  obtain ⟨u, v, huv, hu, hv, hbounds, hI⟩ := endpoints A (by omega)
  let I := A \ {u, v}
  have hI' : I.card = 10 := by simpa [I, hA] using hI
  let R := (I.powersetCard 4).filter (fun q : Finset ℕ => IsSidon (q : Set ℕ))
  obtain ⟨q, hq, hpack⟩ :=
    packable_complement (k := 4) hA.le hA huv hu hv hbounds R (six_rulers hI')
      (fun q hq => Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1)
  obtain ⟨hqI, hq4⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1
  exact FourMarkProof.add_ruler (hqI.trans Finset.sdiff_subset) hq4
    (Finset.mem_filter.mp hq).2 hpack

/-- The sharp four-mark result with the endpoint proofs as its nine- and twelve-point inputs. -/
theorem four_marks_sharp (I : ℕ) (hI : 0 < I) :
    let N := if I = 1 then 7 else if I = 2 then 9 else 4 * I
    IsLeastDGRScope I 4 N ∧ (∀ A : Finset ℕ, A.card = N → HasDGRIn I 4 A) :=
  FourMarkProof.four_marks_of_base_cases FourMarkProof.endpoint_seven pack_nine pack_twelve I hI

/-- The four-mark instance of the conjecture in the form stated in PR #8136. -/
theorem disjoint_golomb_rulers_four :
    ∀ I : ℕ, 0 < I →
      ∃ N : ℕ, IsLeastDGRScope I 4 N ∧
        ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → A.card = N → HasDGRIn I 4 A := by
  intro I hI
  obtain ⟨hN, hpacks⟩ := four_marks_sharp I hI
  exact ⟨_, hN, fun A _ hA => hpacks A hA⟩

end FourMarkProof.EndpointPacking
