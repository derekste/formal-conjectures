module

public import FourMark.Proof.EightFailure
public import FourMark.Proof.EightCoverage

@[expose] public section

set_option maxHeartbeats 0
namespace EightPatterns
open FourMarks
theorem classify (x : Fin 8 → Nat) (hx : ∀ i j, i < j → x i < x j) (bad : ¬ Witness x 2) :
    ∃ w ∈ templates, ∀ i : Fin 8, (x i - x 0) * w 1 = (x 1 - x 0) * w i := by
  have p0 : x 0 < x 1 := hx _ _ (by decide)
  have p1 : x 1 < x 2 := hx _ _ (by decide)
  have p2 : x 2 < x 3 := hx _ _ (by decide)
  have p3 : x 3 < x 4 := hx _ _ (by decide)
  have p4 : x 4 < x 5 := hx _ _ (by decide)
  have p5 : x 5 < x 6 := hx _ _ (by decide)
  have p6 : x 6 < x 7 := hx _ _ (by decide)
  have cert := EightCert.eightcoverage ((x 1 : Int) - (x 0 : Int)) ((x 2 : Int) - (x 1 : Int)) ((x 3 : Int) - (x 2 : Int)) ((x 4 : Int) - (x 3 : Int)) ((x 5 : Int) - (x 4 : Int)) ((x 6 : Int) - (x 5 : Int)) ((x 7 : Int) - (x 6 : Int)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (failure x bad)
  cases cert with
  | p0 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 1 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 1 = (x 1 - x 0) * 1; omega
      · change (x 2 - x 0) * 1 = (x 1 - x 0) * 2; omega
      · change (x 3 - x 0) * 1 = (x 1 - x 0) * 3; omega
      · change (x 4 - x 0) * 1 = (x 1 - x 0) * 4; omega
      · change (x 5 - x 0) * 1 = (x 1 - x 0) * 5; omega
      · change (x 6 - x 0) * 1 = (x 1 - x 0) * 6; omega
      · change (x 7 - x 0) * 1 = (x 1 - x 0) * 7; omega
  | p1 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 1, 2, 3, 4, 5, 7, 8] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 1 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 1 = (x 1 - x 0) * 1; omega
      · change (x 2 - x 0) * 1 = (x 1 - x 0) * 2; omega
      · change (x 3 - x 0) * 1 = (x 1 - x 0) * 3; omega
      · change (x 4 - x 0) * 1 = (x 1 - x 0) * 4; omega
      · change (x 5 - x 0) * 1 = (x 1 - x 0) * 5; omega
      · change (x 6 - x 0) * 1 = (x 1 - x 0) * 7; omega
      · change (x 7 - x 0) * 1 = (x 1 - x 0) * 8; omega
  | p2 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 1, 3, 4, 5, 6, 7, 8] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 1 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 1 = (x 1 - x 0) * 1; omega
      · change (x 2 - x 0) * 1 = (x 1 - x 0) * 3; omega
      · change (x 3 - x 0) * 1 = (x 1 - x 0) * 4; omega
      · change (x 4 - x 0) * 1 = (x 1 - x 0) * 5; omega
      · change (x 5 - x 0) * 1 = (x 1 - x 0) * 6; omega
      · change (x 6 - x 0) * 1 = (x 1 - x 0) * 7; omega
      · change (x 7 - x 0) * 1 = (x 1 - x 0) * 8; omega
  | p3 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 1, 3, 4, 5, 6, 7, 9] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 1 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 1 = (x 1 - x 0) * 1; omega
      · change (x 2 - x 0) * 1 = (x 1 - x 0) * 3; omega
      · change (x 3 - x 0) * 1 = (x 1 - x 0) * 4; omega
      · change (x 4 - x 0) * 1 = (x 1 - x 0) * 5; omega
      · change (x 5 - x 0) * 1 = (x 1 - x 0) * 6; omega
      · change (x 6 - x 0) * 1 = (x 1 - x 0) * 7; omega
      · change (x 7 - x 0) * 1 = (x 1 - x 0) * 9; omega
  | p4 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 1, 3, 5, 6, 7, 8, 11] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 1 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 1 = (x 1 - x 0) * 1; omega
      · change (x 2 - x 0) * 1 = (x 1 - x 0) * 3; omega
      · change (x 3 - x 0) * 1 = (x 1 - x 0) * 5; omega
      · change (x 4 - x 0) * 1 = (x 1 - x 0) * 6; omega
      · change (x 5 - x 0) * 1 = (x 1 - x 0) * 7; omega
      · change (x 6 - x 0) * 1 = (x 1 - x 0) * 8; omega
      · change (x 7 - x 0) * 1 = (x 1 - x 0) * 11; omega
  | p5 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 2, 3, 4, 5, 6, 8, 9] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 2 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 2 = (x 1 - x 0) * 2; omega
      · change (x 2 - x 0) * 2 = (x 1 - x 0) * 3; omega
      · change (x 3 - x 0) * 2 = (x 1 - x 0) * 4; omega
      · change (x 4 - x 0) * 2 = (x 1 - x 0) * 5; omega
      · change (x 5 - x 0) * 2 = (x 1 - x 0) * 6; omega
      · change (x 6 - x 0) * 2 = (x 1 - x 0) * 8; omega
      · change (x 7 - x 0) * 2 = (x 1 - x 0) * 9; omega
  | p6 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 2, 4, 5, 6, 7, 8, 12] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 2 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 2 = (x 1 - x 0) * 2; omega
      · change (x 2 - x 0) * 2 = (x 1 - x 0) * 4; omega
      · change (x 3 - x 0) * 2 = (x 1 - x 0) * 5; omega
      · change (x 4 - x 0) * 2 = (x 1 - x 0) * 6; omega
      · change (x 5 - x 0) * 2 = (x 1 - x 0) * 7; omega
      · change (x 6 - x 0) * 2 = (x 1 - x 0) * 8; omega
      · change (x 7 - x 0) * 2 = (x 1 - x 0) * 12; omega
  | p7 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 2, 4, 5, 6, 8, 10, 12] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 2 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 2 = (x 1 - x 0) * 2; omega
      · change (x 2 - x 0) * 2 = (x 1 - x 0) * 4; omega
      · change (x 3 - x 0) * 2 = (x 1 - x 0) * 5; omega
      · change (x 4 - x 0) * 2 = (x 1 - x 0) * 6; omega
      · change (x 5 - x 0) * 2 = (x 1 - x 0) * 8; omega
      · change (x 6 - x 0) * 2 = (x 1 - x 0) * 10; omega
      · change (x 7 - x 0) * 2 = (x 1 - x 0) * 12; omega
  | p8 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 2, 4, 5, 6, 8, 12, 14] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 2 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 2 = (x 1 - x 0) * 2; omega
      · change (x 2 - x 0) * 2 = (x 1 - x 0) * 4; omega
      · change (x 3 - x 0) * 2 = (x 1 - x 0) * 5; omega
      · change (x 4 - x 0) * 2 = (x 1 - x 0) * 6; omega
      · change (x 5 - x 0) * 2 = (x 1 - x 0) * 8; omega
      · change (x 6 - x 0) * 2 = (x 1 - x 0) * 12; omega
      · change (x 7 - x 0) * 2 = (x 1 - x 0) * 14; omega
  | p9 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 2, 4, 6, 7, 8, 10, 12] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 2 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 2 = (x 1 - x 0) * 2; omega
      · change (x 2 - x 0) * 2 = (x 1 - x 0) * 4; omega
      · change (x 3 - x 0) * 2 = (x 1 - x 0) * 6; omega
      · change (x 4 - x 0) * 2 = (x 1 - x 0) * 7; omega
      · change (x 5 - x 0) * 2 = (x 1 - x 0) * 8; omega
      · change (x 6 - x 0) * 2 = (x 1 - x 0) * 10; omega
      · change (x 7 - x 0) * 2 = (x 1 - x 0) * 12; omega
  | p10 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 2, 6, 8, 9, 10, 12, 14] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 2 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 2 = (x 1 - x 0) * 2; omega
      · change (x 2 - x 0) * 2 = (x 1 - x 0) * 6; omega
      · change (x 3 - x 0) * 2 = (x 1 - x 0) * 8; omega
      · change (x 4 - x 0) * 2 = (x 1 - x 0) * 9; omega
      · change (x 5 - x 0) * 2 = (x 1 - x 0) * 10; omega
      · change (x 6 - x 0) * 2 = (x 1 - x 0) * 12; omega
      · change (x 7 - x 0) * 2 = (x 1 - x 0) * 14; omega
  | p11 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 3, 4, 5, 6, 8, 10, 11] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 3 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 3 = (x 1 - x 0) * 3; omega
      · change (x 2 - x 0) * 3 = (x 1 - x 0) * 4; omega
      · change (x 3 - x 0) * 3 = (x 1 - x 0) * 5; omega
      · change (x 4 - x 0) * 3 = (x 1 - x 0) * 6; omega
      · change (x 5 - x 0) * 3 = (x 1 - x 0) * 8; omega
      · change (x 6 - x 0) * 3 = (x 1 - x 0) * 10; omega
      · change (x 7 - x 0) * 3 = (x 1 - x 0) * 11; omega
  | p12 e1 e2 e3 e4 e5 e6 =>
    refine ⟨(fun i : Fin 8 => ([0, 4, 5, 6, 7, 8, 10, 12] : List Nat)[i.val]!), ?_, ?_⟩
    · unfold templates
      apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; exact List.mem_cons_self ..
    · intro i
      obtain ⟨v, hv⟩ := i
      have cases8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases cases8 with h|h|h|h|h|h|h|h <;> subst v
      · change (x 0 - x 0) * 4 = (x 1 - x 0) * 0; omega
      · change (x 1 - x 0) * 4 = (x 1 - x 0) * 4; omega
      · change (x 2 - x 0) * 4 = (x 1 - x 0) * 5; omega
      · change (x 3 - x 0) * 4 = (x 1 - x 0) * 6; omega
      · change (x 4 - x 0) * 4 = (x 1 - x 0) * 7; omega
      · change (x 5 - x 0) * 4 = (x 1 - x 0) * 8; omega
      · change (x 6 - x 0) * 4 = (x 1 - x 0) * 10; omega
      · change (x 7 - x 0) * 4 = (x 1 - x 0) * 12; omega
end EightPatterns
