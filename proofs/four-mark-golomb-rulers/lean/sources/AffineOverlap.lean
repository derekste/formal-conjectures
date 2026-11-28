import OverlapTable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Recover a packing on the original points from two aligned exceptional templates. -/
namespace AffineOverlap

open Arxiv.«1405.4535» OverlapTable

/-- Carry a packing along an affine correspondence between finite point sets. -/
private theorem transport {A B : Finset ℕ} {a b : ℚ} (ha : a ≠ 0)
    (h : ∀ v ∈ B, ∃ u ∈ A, (u : ℚ) = a * v + b)
    {I J : ℕ} (hB : HasDGRIn I J B) : HasDGRIn I J A := by
  classical
  let f (v : ℕ) := if hv : v ∈ B then (h v hv).choose else 0
  have spec (v : ℕ) (hv : v ∈ B) : f v ∈ A ∧ (f v : ℚ) = a * v + b := by
    simpa only [f, dif_pos hv] using (h v hv).choose_spec
  have inj : Set.InjOn f (↑B : Set ℕ) := by
    intro u hu v hv he
    have eq := congrArg (fun n : ℕ => (n : ℚ)) he
    change (f u : ℚ) = f v at eq
    rw [(spec u hu).2, (spec v hv).2] at eq
    exact_mod_cast mul_left_cancel₀ ha (add_right_cancel eq)
  obtain ⟨R, nR, mem, disj⟩ := hB
  have imageInj : Set.InjOn (Finset.image f) (↑R : Set (Finset ℕ)) := by
    intro U hU V hV he
    ext v
    constructor
    · intro hv
      have hi : f v ∈ V.image f := he ▸ Finset.mem_image_of_mem f hv
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hi
      exact inj ((mem V hV).1 hw) ((mem U hU).1 hv) hwv ▸ hw
    · intro hv
      have hi : f v ∈ U.image f := he.symm ▸ Finset.mem_image_of_mem f hv
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hi
      exact inj ((mem U hU).1 hw) ((mem V hV).1 hv) hwv ▸ hw
  refine ⟨R.image (Finset.image f), (Finset.card_image_of_injOn imageInj).trans nR, ?_, ?_⟩
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨sub, card, sid⟩ := mem T hT
    refine ⟨?_, (Finset.card_image_of_injOn (inj.mono sub)).trans card, ?_⟩
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact (spec v (sub hv)).1
    · intro i hi j hj l hl m hm e
      obtain ⟨i,hi0,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j,hj0,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨l,hl0,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨m,hm0,rfl⟩ := Finset.mem_image.mp hm
      have eq : (f i : ℚ) + f l = f j + f m := by exact_mod_cast e
      rw [(spec i (sub hi0)).2, (spec l (sub hl0)).2,
          (spec j (sub hj0)).2, (spec m (sub hm0)).2] at eq
      have e' : a * ((i : ℚ) + l) = a * ((j : ℚ) + m) := by linarith [eq]
      have ee : i + l = j + m := by exact_mod_cast mul_left_cancel₀ ha e'
      rcases sid i hi0 j hj0 l hl0 m hm0 ee with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · intro U hU V hV hUV
    obtain ⟨U, mU, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨V, mV, rfl⟩ := Finset.mem_image.mp hV
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hx'
    have e := inj ((mem V mV).1 hv) ((mem U mU).1 hu) hvu
    exact Finset.disjoint_left.mp (disj U mU V mV (fun hh => hUV (congrArg _ hh))) hu (e ▸ hv)

/-- The gap-ratio description of a pattern gives rational affine coordinates. -/
private theorem coordinates {s : Fin 13} {x : Fin 8 → ℕ} (hx : StrictMono x)
    (h : ∀ i, (x i - x 0) * pat s 1 = (x 1 - x 0) * pat s i) :
    ∃ a : ℚ, 0 < a ∧ ∀ i, (x i : ℚ) = (x 0 : ℚ) + a * pat s i := by
  have p : 0 < pat s 1 := lt_of_le_of_lt (Nat.zero_le _) (pat_strictMono s (by decide : (0 : Fin 8) < 1))
  have hp : (0 : ℚ) < pat s 1 := by exact_mod_cast p
  refine ⟨((x 1 : ℚ) - x 0) / pat s 1, div_pos (sub_pos.mpr ?_) hp, ?_⟩
  · exact_mod_cast hx (by decide : (0 : Fin 8) < 1)
  intro i
  have he := congrArg (fun n : ℕ => (n : ℚ)) (h i)
  push_cast [Nat.cast_sub (hx.monotone (show (0 : Fin 8) ≤ i from Fin.zero_le _)),
    Nat.cast_sub (hx.monotone (by decide : (0 : Fin 8) ≤ 1))] at he
  field_simp
  linarith

/-- An overlap of the two classified eight-point sets with twelve distinct marks
    contains a packing of three four-mark rulers. -/
theorem packs (s t : Fin 13) (x y : Fin 8 → ℕ) (hx : StrictMono x) (hy : StrictMono y)
    (hpx : ∀ i, (x i - x 0) * pat s 1 = (x 1 - x 0) * pat s i)
    (hpy : ∀ j, (y j - y 0) * pat t 1 = (y 1 - y 0) * pat t j)
    (b0 b1 : Fin 8) (hb : b0 < b1)
    (h0 : x (common s 0) = y b0) (h1 : x (common s 3) = y b1)
    (hc : ∀ c : Fin 4, ∃ j, x (common s c) = y j)
    (hcard : ((Finset.univ.image x) ∪ (Finset.univ.image y)).card = 12) :
    HasDGRIn 3 4 ((Finset.univ.image x) ∪ (Finset.univ.image y)) := by
  classical
  obtain ⟨a, ha, ax⟩ := coordinates hx hpx
  obtain ⟨b, _, bycoord⟩ := coordinates hy hpy
  let dp := (pat s (common s 3) : ℚ) - pat s (common s 0)
  let dq := (pat t b1 : ℚ) - pat t b0
  have qle := (pat_strictMono t hb).le
  have ple := ((pat_strictMono s) ((common_strictMono s) (by decide : (0 : Fin 4) < 3))).le
  have hpq : 0 < dq := by apply sub_pos.mpr; exact_mod_cast (pat_strictMono t hb)
  have e0 : (x 0 : ℚ) + a * pat s (common s 0) = y 0 + b * pat t b0 :=
    (ax _).symm.trans ((congrArg (fun n : ℕ => (n : ℚ)) h0).trans (bycoord _))
  have e1 : (x 0 : ℚ) + a * pat s (common s 3) = y 0 + b * pat t b1 :=
    (ax _).symm.trans ((congrArg (fun n : ℕ => (n : ℚ)) h1).trans (bycoord _))
  -- The distance between the two common anchors fixes the relative scale.
  have scale : a * dp = b * dq := by dsimp [dp,dq]; linear_combination e1 - e0
  let slope := a / dq
  let origin := (x 0 : ℚ) - slope * (dp * pat t 7)
  let f (n : ℕ) := slope * n + origin
  have spos : 0 < slope := div_pos ha hpq
  have finj : Function.Injective f := by
    intro i j he
    change slope * (i : ℚ) + origin = slope * j + origin at he
    exact_mod_cast mul_left_cancel₀ spos.ne' (add_right_cancel he)
  have hL (i : Fin 8) : f (left s t b0 b1 i) = (x i : ℚ) := by
    change slope * (↑(left s t b0 b1 i) : ℚ) + origin = _
    rw [ax i]
    simp only [left, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ple, Nat.cast_sub qle]
    change (a / dq) * (↑(pat s i) * dq + dp * ↑(pat t 7)) +
      (↑(x 0) - a / dq * (dp * ↑(pat t 7))) = _
    field_simp [hpq.ne']
    ring
  have hR (j : Fin 8) : f (right s t b0 b1 j) = (y j : ℚ) := by
    have qle' : pat t b0 ≤ pat t j + pat t 7 :=
      le_trans ((pat_strictMono t).monotone (by omega : b0 ≤ (7 : Fin 8))) (by omega)
    change slope * (↑(right s t b0 b1 j) : ℚ) + origin = _
    rw [bycoord j]
    simp only [right, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ple, Nat.cast_sub qle,
      Nat.cast_sub qle']
    change (a / dq) * (↑(pat s (common s 0)) * dq +
      dp * (↑(pat t j) + ↑(pat t 7) - ↑(pat t b0))) +
      (↑(x 0) - a / dq * (dp * ↑(pat t 7))) = _
    field_simp [hpq.ne']
    linear_combination dq * e0 + (↑(pat t j) - ↑(pat t b0)) * scale
  -- The same affine map therefore agrees on the entire union of both sets.
  let actual := Finset.univ.image x ∪ Finset.univ.image y
  have images : (joint s t b0 b1).image f = actual.image (fun n : ℕ => (n : ℚ)) := by
    simp only [actual, joint, Finset.image_union, Finset.image_image, Function.comp_def, hL, hR]
  have ck : (joint s t b0 b1).card = 12 := by
    rw [← Finset.card_image_of_injective _ finj, images,
      Finset.card_image_of_injective _ (Nat.cast_injective (R := ℚ))]
    exact hcard
  have common' (c : Fin 4) : ∃ j, left s t b0 b1 (common s c) = right s t b0 b1 j := by
    obtain ⟨j, hj⟩ := hc c
    exact ⟨j, finj ((hL _).trans ((congrArg (fun n : ℕ => (n : ℚ)) hj).trans (hR _).symm))⟩
  apply transport (a := slope) (b := origin) spos.ne' _ (joint_packs s t b0 b1 hb common' ck)
  intro v hv
  exact Finset.mem_image.mp (images ▸ Finset.mem_image_of_mem f hv)

end AffineOverlap
