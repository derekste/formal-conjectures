import EightPatternsData
import FormalConjectures.Arxiv.«1405.4535».DisjointGolombRulers

/-! Canonical coordinates for an overlap of two exceptional eight-point sets. -/
set_option maxRecDepth 32000
set_option maxHeartbeats 0
namespace OverlapTable

open Arxiv.«1405.4535»

def pat (s : Fin 13) : Fin 8 → ℕ :=
  EightPatterns.templates[s.val]!

def common (s : Fin 13) (i : Fin 4) : Fin 8 :=
  let rows : List (List (Fin 8)) := [
    [2, 4, 5, 6],
    [2, 4, 5, 7],
    [3, 4, 5, 7],
    [3, 4, 5, 7],
    [3, 4, 6, 7],
    [3, 4, 5, 7],
    [2, 5, 6, 7],
    [2, 5, 6, 7],
    [2, 5, 6, 7],
    [2, 5, 6, 7],
    [3, 5, 6, 7],
    [3, 4, 5, 7],
    [3, 5, 6, 7]]
  (rows[s.val]!)[i.val]!

def ruler (s : Fin 13) : Finset (Fin 8) := Finset.univ \ Finset.univ.image (common s)

theorem ruler_card : ∀ s, (ruler s).card = 4 := by decide +kernel

theorem ruler_isSidon : ∀ s, IsSidon (↑((ruler s).image (pat s)) : Set ℕ) := by decide +kernel

theorem pat_zero : ∀ s, pat s 0 = 0 := by decide +kernel

theorem pat_strictMono : ∀ s, StrictMono (pat s) := by
  change ∀ (s : Fin 13) (i j : Fin 8), i < j → pat s i < pat s j
  decide +kernel

theorem common_strictMono : ∀ s, StrictMono (common s) := by
  change ∀ (s : Fin 13) (i j : Fin 4), i < j → common s i < common s j
  decide +kernel

theorem pat_of_mem {w : Fin 8 → ℕ} (hw : w ∈ EightPatterns.templates) : ∃ s, w = pat s := by
  simp only [EightPatterns.templates, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨10, rfl⟩
  · exact ⟨11, rfl⟩
  · exact ⟨12, rfl⟩

def left (s t : Fin 13) (b0 b1 i : Fin 8) : ℕ :=
  let dp := pat s (common s 3) - pat s (common s 0)
  let dq := pat t b1 - pat t b0
  pat s i * dq + dp * pat t 7

def right (s t : Fin 13) (b0 b1 j : Fin 8) : ℕ :=
  let dp := pat s (common s 3) - pat s (common s 0)
  let dq := pat t b1 - pat t b0
  pat s (common s 0) * dq + dp * (pat t j + pat t 7 - pat t b0)

def joint (s t : Fin 13) (b0 b1 : Fin 8) : Finset ℕ :=
  Finset.univ.image (left s t b0 b1) ∪ Finset.univ.image (right s t b0 b1)
end OverlapTable
