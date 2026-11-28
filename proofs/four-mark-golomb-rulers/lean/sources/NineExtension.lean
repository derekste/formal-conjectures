import Reindex
import EightPatternsData

/-! Every exceptional eight-point pattern has one packing that works for every larger ninth mark. -/

namespace FourMarks
namespace NinePoints

local macro "extendRow " x:ident hs:ident " on " m1:num m2:num m3:num m4:num m5:num m6:num m7:num
    " with " p:term : tactic => `(tactic| (
  have v2 : ($x 2 - $x 0) * $m1 = ($x 1 - $x 0) * $m2 := $hs 2
  have v3 : ($x 3 - $x 0) * $m1 = ($x 1 - $x 0) * $m3 := $hs 3
  have v4 : ($x 4 - $x 0) * $m1 = ($x 1 - $x 0) * $m4 := $hs 4
  have v5 : ($x 5 - $x 0) * $m1 = ($x 1 - $x 0) * $m5 := $hs 5
  have v6 : ($x 6 - $x 0) * $m1 = ($x 1 - $x 0) * $m6 := $hs 6
  have v7 : ($x 7 - $x 0) * $m1 = ($x 1 - $x 0) * $m7 := $hs 7
  refine ⟨$p, by decide, by decide, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro q hq
  rcases hq with h | h <;> subst q <;> simp [Good4] <;> omega))

set_option maxHeartbeats 0 in
theorem extendPattern (x : Fin 9 → Nat) (hx : ∀ i j : Fin 9, i < j → x i < x j)
    {w : Fin 8 → Nat} (hw : w ∈ EightPatterns.templates)
    (hs : ∀ i : Fin 8, (x i.castSucc - x 0) * w 1 = (x 1 - x 0) * w i) :
    Witness x 2 := by
  have o0 := hx 0 1 (by decide)
  have o1 := hx 1 2 (by decide)
  have o2 := hx 2 3 (by decide)
  have o3 := hx 3 4 (by decide)
  have o4 := hx 4 5 (by decide)
  have o5 := hx 5 6 (by decide)
  have o6 := hx 6 7 (by decide)
  have o7 := hx 7 8 (by decide)
  simp only [EightPatterns.templates, List.mem_cons, List.not_mem_nil, or_false] at hw
  -- Each row gives the seven normalized positive coordinates, then the two index quadruples.
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · extendRow x hs on 1 2 3 4 5 6 7 with [⟨0, 2, 5, 6⟩, ⟨1, 3, 4, 8⟩]
  · extendRow x hs on 1 2 3 4 5 7 8 with [⟨0, 1, 3, 6⟩, ⟨2, 4, 5, 8⟩]
  · extendRow x hs on 1 3 4 5 6 7 8 with [⟨0, 4, 5, 7⟩, ⟨1, 2, 3, 8⟩]
  · extendRow x hs on 1 3 4 5 6 7 9 with [⟨0, 1, 3, 7⟩, ⟨2, 4, 5, 8⟩]
  · extendRow x hs on 1 3 5 6 7 8 11 with [⟨0, 1, 2, 5⟩, ⟨3, 4, 6, 8⟩]
  · extendRow x hs on 2 3 4 5 6 8 9 with [⟨0, 1, 4, 7⟩, ⟨2, 3, 5, 8⟩]
  · extendRow x hs on 2 4 5 6 7 8 12 with [⟨0, 1, 3, 4⟩, ⟨2, 5, 6, 8⟩]
  · extendRow x hs on 2 4 5 6 8 10 12 with [⟨0, 2, 6, 7⟩, ⟨1, 3, 4, 8⟩]
  · extendRow x hs on 2 4 5 6 8 12 14 with [⟨0, 1, 4, 7⟩, ⟨2, 3, 5, 8⟩]
  · extendRow x hs on 2 4 6 7 8 10 12 with [⟨0, 1, 5, 7⟩, ⟨2, 3, 4, 8⟩]
  · extendRow x hs on 2 6 8 9 10 12 14 with [⟨0, 1, 3, 6⟩, ⟨2, 4, 5, 8⟩]
  · extendRow x hs on 3 4 5 6 8 10 11 with [⟨0, 1, 2, 6⟩, ⟨3, 4, 5, 8⟩]
  · extendRow x hs on 4 5 6 7 8 10 12 with [⟨0, 1, 4, 7⟩, ⟨2, 3, 5, 8⟩]

end NinePoints
end FourMarks
