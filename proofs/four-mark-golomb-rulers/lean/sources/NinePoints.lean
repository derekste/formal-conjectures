import NineExtension
import EightPatterns

namespace FourMarks

/-- Every nine distinct increasing marks contain two disjoint four-mark rulers. -/
theorem witness9
    (x : Fin 9 → Nat) (hx : ∀ i j : Fin 9, i < j → x i < x j) : Witness x 2 := by
  let y (i : Fin 8) := x i.castSucc
  have ho : ∀ i j : Fin 8, i < j → y i < y j := fun i j h => hx _ _ h
  by_cases hy : Witness y 2
  · exact Witness.reindex (f := Fin.castSucc) (fun _ _ h => h) hy
  · obtain ⟨w, hw, hs⟩ := EightPatterns.classify y ho hy
    exact NinePoints.extendPattern x hx hw hs

end FourMarks
