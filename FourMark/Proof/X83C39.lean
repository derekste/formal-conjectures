module

public import FourMark.Proof.CertDefs

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace EightCert
theorem x83c39 (g0 g1 g2 g3 g4 g5 g6 : Int) (p0 : g0 > 0) (p1 : g1 > 0) (p2 : g2 > 0) (p3 : g3 > 0) (p4 : g4 > 0) (p5 : g5 > 0) (p6 : g6 > 0) (h : Failure g0 g1 g2 g3 g4 g5 g6) (e0 : g4 = g5) (e1 : g0 + g1 + g2 + g3 = g4 + g5 + g6) : Exceptional g0 g1 g2 g3 g4 g5 g6 := by
  rcases h.c12 with e2 | e2 | e2 | e2 | e2 | e2 | e2 | e2 | e2 | e2
  · rcases h.c22 with e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3
    · omega
    · rcases h.c28 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · rcases h.c7 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · rcases h.c28 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · rcases h.c3 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases h.c22 with e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3
    · omega
    · omega
    · rcases h.c28 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 <;> omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · omega
  · omega
  · rcases h.c22 with e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3
    · rcases h.c15 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c3 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · apply Exceptional.p7 <;> omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · rcases h.c25 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
      · omega
      · rcases h.c13 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · apply Exceptional.p7 <;> omega
        · omega
        · omega
        · omega
        · omega
      · omega
    · rcases h.c28 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 <;> omega
    · rcases h.c3 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · rcases h.c14 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c19 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c13 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
      · omega
      · rcases h.c13 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
      · omega
      · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases h.c22 with e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3
    · rcases h.c28 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · rcases h.c3 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · apply Exceptional.p7 <;> omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · rcases h.c25 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
      · omega
      · omega
      · rcases h.c3 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · apply Exceptional.p7 <;> omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · rcases h.c28 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · rcases h.c25 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · apply Exceptional.p6 <;> omega
        · apply Exceptional.p6 <;> omega
        · omega
        · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases h.c17 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · rcases h.c23 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · omega
  · omega
  · omega
  · omega
  · omega
end EightCert
