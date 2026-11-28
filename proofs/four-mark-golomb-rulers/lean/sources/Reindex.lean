import Interface

namespace FourMarks

def mapQuad {m n : Nat} (f : Fin m → Fin n) (q : Quad m) : Quad n :=
  (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2)

theorem Witness.reindex {m n I : Nat} {x : Fin n → Nat} {f : Fin m → Fin n}
    (hf : ∀ i j, i < j → f i < f j) (hw : Witness (fun i => x (f i)) I) :
    Witness x I := by
  have hinj : ∀ a b, f a = f b → a = b := by
    intro a b heq
    by_cases hab : a < b
    · have := hf a b hab
      omega
    by_cases hba : b < a
    · have := hf b a hba
      omega
    omega
  obtain ⟨P, hlen, hnd, hgood⟩ := hw
  refine ⟨P.map (mapQuad f), by simpa using hlen, ?_, ?_⟩
  · have he : ((P.map (mapQuad f)).flatMap quadIndices) =
        ((P.flatMap quadIndices).map f) := by
      simp [List.flatMap_map, List.map_flatMap, mapQuad, quadIndices]
    rw [he]
    apply List.pairwise_map.mpr
    exact hnd.imp (fun h eq => h (hinj _ _ eq))
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h1, h2, h3, hrest⟩ := hgood r hr
    exact ⟨hf _ _ h1, hf _ _ h2, hf _ _ h3, hrest⟩

end FourMarks
