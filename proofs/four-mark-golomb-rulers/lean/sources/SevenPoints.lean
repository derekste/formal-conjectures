import Interface
import Lean.Elab.Tactic.Grind

/-! Four marks can fail only by a three-term progression or an equal outer and inner sum.
The listed fifteen quadruples suffice to rule out simultaneous failure on seven marks. -/

namespace FourMarks

private def Collision (a b c d : Nat) : Prop :=
  a + c = b + b ∨ a + d = b + b ∨ a + d = c + c ∨ b + d = c + c ∨ a + d = b + c

private theorem collide {n : Nat} (x : Fin n → Nat) (h : ¬ Witness x 1)
    (i j k l : Fin n) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    Collision (x i) (x j) (x k) (x l) := by
  apply Classical.byContradiction
  intro hg
  apply h
  refine ⟨[⟨i,j,k,l⟩], rfl, ?_, ?_⟩
  · simp [quadIndices, List.Nodup] <;> omega
  · simp [Good4, hij, hjk, hkl]
    unfold Collision at hg
    omega

set_option maxHeartbeats 5000000 in
theorem witness7 (x : Fin 7 → Nat) (hx : ∀ i j : Fin 7, i < j → x i < x j) : Witness x 1 := by
  apply Classical.byContradiction
  intro h
  have o0 := hx 0 1 (by decide)
  have o1 := hx 1 2 (by decide)
  have o2 := hx 2 3 (by decide)
  have o3 := hx 3 4 (by decide)
  have o4 := hx 4 5 (by decide)
  have o5 := hx 5 6 (by decide)
  have c0123 := collide x h 0 1 2 3 (by decide) (by decide) (by decide)
  have c0124 := collide x h 0 1 2 4 (by decide) (by decide) (by decide)
  have c0125 := collide x h 0 1 2 5 (by decide) (by decide) (by decide)
  have c0126 := collide x h 0 1 2 6 (by decide) (by decide) (by decide)
  have c0134 := collide x h 0 1 3 4 (by decide) (by decide) (by decide)
  have c0135 := collide x h 0 1 3 5 (by decide) (by decide) (by decide)
  have c0136 := collide x h 0 1 3 6 (by decide) (by decide) (by decide)
  have c0145 := collide x h 0 1 4 5 (by decide) (by decide) (by decide)
  have c0146 := collide x h 0 1 4 6 (by decide) (by decide) (by decide)
  have c0234 := collide x h 0 2 3 4 (by decide) (by decide) (by decide)
  have c0245 := collide x h 0 2 4 5 (by decide) (by decide) (by decide)
  have c0456 := collide x h 0 4 5 6 (by decide) (by decide) (by decide)
  have c1235 := collide x h 1 2 3 5 (by decide) (by decide) (by decide)
  have c1245 := collide x h 1 2 4 5 (by decide) (by decide) (by decide)
  have c1246 := collide x h 1 2 4 6 (by decide) (by decide) (by decide)
  unfold Collision at *
  grind (splits := 30) only

end FourMarks
