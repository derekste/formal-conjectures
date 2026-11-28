import EightPatterns

/-!
# Exact classification of exceptional increasing eight-point hosts

The equality of cross-products below expresses equality of the normalized point
configurations. It accommodates both translation and positive rational scaling.
-/

namespace EightPatterns

open FourMarks

/-- Each template lists eight points in increasing order from zero. -/
theorem templates_ordered : ∀ w ∈ templates,
    w 0 = 0 ∧ ∀ i j : Fin 8, i < j → w i < w j := by
  decide +kernel

/-- The list contains thirteen different shapes even after positive rescaling. -/
theorem templates_count_and_separation :
    templates.length = 13 ∧ templates.Pairwise
      (fun u v => ∃ i : Fin 8, u i * v 1 ≠ v i * u 1) := by
  decide +kernel

private instance {n : Nat} (x : Fin n → Nat) (q : Quad n) : Decidable (Good4 x q) := by
  unfold Good4
  infer_instance

/-- The 70 increasing choices of four of the eight indices. -/
private def quadruples : List (Quad 8) := Id.run do
  let mut result := []
  for i in List.finRange 8 do
    for j in List.finRange 8 do
      for k in List.finRange 8 do
        for l in List.finRange 8 do
          if i < j ∧ j < k ∧ k < l then
            result := (i,j,k,l) :: result
  return result

private def validQuads (w : Fin 8 → Nat) : List (Quad 8) :=
  quadruples.filter (fun q => decide (Good4 w q))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem index_complete (i j k l : Fin 8) :
    i < j → j < k → k < l → (i,j,k,l) ∈ quadruples := by
  revert i j k l
  decide +kernel

private theorem mem_valid {w : Fin 8 → Nat} {q : Quad 8} (h : Good4 w q) :
    q ∈ validQuads w := by
  obtain ⟨i,j,k,l⟩ := q
  exact List.mem_filter.mpr ⟨index_complete i j k l h.1 h.2.1 h.2.2.1, decide_eq_true h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem no_pair : ∀ w ∈ templates, ∀ q ∈ validQuads w, ∀ r ∈ validQuads w,
    ¬ (quadIndices q ++ quadIndices r).Nodup := by
  decide +kernel

/-- Each listed template really is exceptional. -/
theorem template_fails {w : Fin 8 → Nat} (hw : w ∈ templates) : ¬ Witness w 2 := by
  rintro ⟨P, hlen, hnd, hg⟩
  have short : ∃ q r, P = [q,r] := by
    exact ⟨_, _, List.eq_getElem_of_length_eq_two P hlen⟩
  obtain ⟨q,r,rfl⟩ := short
  have hq := mem_valid (hg q (by simp))
  have hr := mem_valid (hg r (by simp))
  exact no_pair w hw q hq r hr (by simpa using hnd)

/-- Positive affine equivalence with a listed template transfers its nonpacking property. -/
theorem affine_template_fails {x w : Fin 8 → Nat} (hx : ∀ i j, i < j → x i < x j)
    (hw : w ∈ templates) (scale : ∀ i, (x i - x 0) * w 1 = (x 1 - x 0) * w i) :
    ¬ Witness x 2 := by
  have pos : ∀ u ∈ templates, 0 < u 1 := by decide +kernel
  have hbase (i : Fin 8) : x 0 ≤ x i := by
    by_cases h : i = 0
    · simp [h]
    · exact Nat.le_of_lt (hx _ _ (by omega))
  have transport {i j k l : Fin 8} (eq : w i + w j = w k + w l) :
      x i + x j = x k + x l := by
    have h : ((x i - x 0) + (x j - x 0)) * w 1 =
        ((x k - x 0) + (x l - x 0)) * w 1 := by
      rw [Nat.add_mul, Nat.add_mul, scale i, scale j, scale k, scale l,
          ← Nat.mul_add, ← Nat.mul_add, eq]
    have hh := Nat.mul_right_cancel (pos w hw) h
    have hi := hbase i
    have hj := hbase j
    have hk := hbase k
    have hl := hbase l
    omega
  rintro ⟨P, hlen, hnd, hg⟩
  apply template_fails hw
  refine ⟨P, hlen, hnd, ?_⟩
  intro q hq
  obtain ⟨h₁,h₂,h₃,c₁,c₂,c₃,c₄,c₅⟩ := hg q hq
  exact ⟨h₁,h₂,h₃,fun e => c₁ (transport e),fun e => c₂ (transport e),
    fun e => c₃ (transport e),fun e => c₄ (transport e),fun e => c₅ (transport e)⟩

/-- The two-ruler exceptions are precisely the thirteen normalized configurations. -/
theorem exceptional_iff_template (x : Fin 8 → Nat) (hx : ∀ i j, i < j → x i < x j) :
    ¬ Witness x 2 ↔ ∃ w ∈ templates, ∀ i, (x i - x 0) * w 1 = (x 1 - x 0) * w i := by
  constructor
  · exact classify x hx
  · rintro ⟨w, hw, scale⟩
    exact affine_template_fails hx hw scale

end EightPatterns
