module

public import FourMark.Definitions
public import Mathlib.Data.Finset.Sort
public import FourMark.Proof.Interface

/-!
# From index witnesses to disjoint Golomb rulers

Enumerating an arbitrary finite set in increasing order transports the finite
four-index certificates to the Sidon sets and disjoint families used in #8136.
-/

@[expose] public section

namespace FourMarkProof

open FourMarks Arxiv.«1405.4535»

/-- The marks of a quadruple in the increasing enumeration. -/
def marks {n : ℕ} (x : Fin n → ℕ) (q : Quad n) : Finset ℕ :=
  ((quadIndices q).map x).toFinset

private theorem four_sidon {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h₁ : a+c ≠ b+b) (h₂ : a+d ≠ b+b) (h₃ : a+d ≠ c+c)
    (h₄ : b+d ≠ c+c) (h₅ : a+d ≠ b+c) :
    IsSidon (({a,b,c,d} : Finset ℕ) : Set ℕ) := by
  intro w hw x hx y hy z hz heq
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw hx hy hz
  rcases hw with rfl | rfl | rfl | rfl <;>
    rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;> omega

private theorem marks_valid {n : ℕ} {x : Fin n → ℕ} (hx : StrictMono x)
    {q : Quad n} (hq : Good4 x q) :
    (marks x q).card = 4 ∧ IsSidon ((marks x q : Finset ℕ) : Set ℕ) := by
  obtain ⟨i,j,k,l⟩ := q
  obtain ⟨hij,hjk,hkl,h₁,h₂,h₃,h₄,h₅⟩ := hq
  have hab := hx hij
  have hbc := hx hjk
  have hcd := hx hkl
  change (([x i, x j, x k, x l] : List ℕ).toFinset).card = 4 ∧ _
  simp only [marks, quadIndices, List.map_cons, List.map_nil, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq]
  constructor
  · simp [hab.ne, hbc.ne, hcd.ne, (hab.trans hbc).ne, (hbc.trans hcd).ne,
      ((hab.trans hbc).trans hcd).ne]
  · exact four_sidon hab hbc hcd h₁ h₂ h₃ h₄ h₅

private theorem mark_mem {n : ℕ} {x : Fin n → ℕ} {q : Quad n} {z : ℕ} :
    z ∈ marks x q ↔ ∃ i ∈ quadIndices q, x i = z := by
  simp [marks]

theorem family_valid {n : ℕ} {x : Fin n → ℕ} (hx : StrictMono x)
    {A : Finset ℕ} (hm : ∀ i, x i ∈ A) (P : List (Quad n))
    (hn : (P.flatMap quadIndices).Nodup) (hg : ∀ q ∈ P, Good4 x q) :
    IsDGRFamily P.length 4 A (P.map (marks x)).toFinset := by
  induction P with
  | nil => simp [IsDGRFamily]
  | cons q qs ih =>
    rw [List.flatMap_cons, List.nodup_append'] at hn
    have htail := ih hn.2.1 (fun r hr => hg r (List.mem_cons_of_mem _ hr))
    obtain ⟨hcard, hgood, hdisj⟩ := htail
    let Q := marks x q
    let R := (qs.map (marks x)).toFinset
    have hQR : ∀ r ∈ R, Disjoint Q r := by
      intro r hr
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨i,hi,rfl⟩ := mark_mem.mp hz
      obtain ⟨j,hj,hji⟩ := mark_mem.mp hz'
      obtain rfl := hx.injective hji
      exact hn.2.2 hi (List.mem_flatMap.mpr ⟨q',hq',hj⟩)
    have hQ := marks_valid hx (hg q (List.mem_cons_self ..))
    have hnot : Q ∉ R := by
      intro h
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Q.card by rw [show Q.card = 4 from hQ.1]; decide)
      exact Finset.disjoint_left.mp (hQR _ h) hz hz
    simp only [List.length_cons, List.map_cons, List.toFinset_cons]
    change IsDGRFamily (qs.length+1) 4 A (insert Q R)
    refine ⟨(Finset.card_insert_of_notMem hnot).trans (congrArg (· + 1) hcard), ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ⟨fun z hz => by obtain ⟨i, _, rfl⟩ := mark_mem.mp hz; exact hm i, hQ⟩
      · exact hgood r hr
    · intro r hr s hs hrs
      rcases Finset.mem_insert.mp hr with rfl | hr <;>
        rcases Finset.mem_insert.mp hs with rfl | hs
      · exact False.elim (hrs rfl)
      · exact hQR _ hs
      · exact (hQR _ hr).symm
      · exact hdisj r hr s hs hrs

theorem pack_from {n I : ℕ} (hw : ∀ (x : Fin n → ℕ),
    (∀ i j, i < j → x i < x j) → Witness x I)
    (A : Finset ℕ) (hA : A.card = n) : HasDGRIn I 4 A := by
  let x := A.orderEmbOfFin hA
  obtain ⟨P,hP,hn,hg⟩ := hw x fun _ _ h => x.strictMono h
  subst I
  exact ⟨_, family_valid x.strictMono (A.orderEmbOfFin_mem hA) P hn hg⟩

end FourMarkProof
