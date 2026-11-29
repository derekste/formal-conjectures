module

public import FourMark.Proof.CertDefs

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace EightCert
theorem x4c7 (g0 g1 g2 g3 g4 g5 g6 : Int) (p0 : g0 > 0) (p1 : g1 > 0) (p2 : g2 > 0) (p3 : g3 > 0) (p4 : g4 > 0) (p5 : g5 > 0) (p6 : g6 > 0) (h : Failure g0 g1 g2 g3 g4 g5 g6) (e0 : g0 = g2) (e1 : g1 = g2 + g3) : Exceptional g0 g1 g2 g3 g4 g5 g6 := by
  rcases h.c2 with e2 | e2 | e2 | e2 | e2 | e2 | e2 | e2 | e2 | e2
  · omega
  · omega
  · rcases h.c24 with e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases h.c3 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c6 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
      · omega
      · omega
      · omega
      · omega
    · rcases h.c3 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c7 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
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
    · rcases h.c3 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c6 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
      · omega
      · omega
      · omega
      · omega
    · rcases h.c6 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c10 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · apply Exceptional.p3 <;> omega
        · apply Exceptional.p2 <;> omega
        · omega
      · rcases h.c11 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
      · rcases h.c7 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · rcases h.c7 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · apply Exceptional.p3 <;> omega
        · omega
        · omega
        · omega
        · apply Exceptional.p3 <;> omega
        · omega
        · rcases h.c11 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
      · rcases h.c7 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · apply Exceptional.p3 <;> omega
        · omega
        · omega
        · omega
        · apply Exceptional.p3 <;> omega
        · omega
        · omega
    · omega
  · omega
  · omega
  · rcases h.c27 with e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3
    · omega
    · omega
    · omega
    · rcases h.c31 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c3 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · rcases h.c11 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c5 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
      · omega
      · omega
    · rcases h.c8 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c3 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · rcases h.c6 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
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
    · rcases h.c8 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c12 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · rcases h.c3 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · rcases h.c7 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
      · omega
    · omega
  · rcases h.c25 with e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3
    · omega
    · omega
    · omega
    · rcases h.c19 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 <;> omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases h.c3 with e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3
    · omega
    · omega
    · rcases h.c7 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c11 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c12 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
      · omega
      · omega
    · omega
    · omega
    · rcases h.c5 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · rcases h.c6 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
      · rcases h.c12 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c6 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
      · rcases h.c12 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c6 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
      · omega
      · omega
      · rcases h.c10 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c7 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
    · omega
    · omega
    · omega
    · omega
  · rcases h.c5 with e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3
    · omega
    · omega
    · omega
    · omega
    · rcases h.c9 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · rcases h.c24 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
      · rcases h.c19 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
      · rcases h.c7 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · rcases h.c10 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · apply Exceptional.p3 <;> omega
        · omega
        · omega
        · omega
        · apply Exceptional.p3 <;> omega
        · omega
        · rcases h.c11 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c11 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
    · rcases h.c3 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c9 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · rcases h.c7 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · omega
      · omega
      · omega
      · omega
    · rcases h.c15 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c3 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · apply Exceptional.p3 <;> omega
        · omega
        · omega
        · omega
        · omega
      · omega
      · omega
      · omega
    · omega
    · omega
    · rcases h.c3 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c31 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
      · omega
      · omega
      · omega
      · omega
  · rcases h.c3 with e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3 | e3
    · omega
    · omega
    · rcases h.c9 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c11 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
    · omega
    · omega
    · rcases h.c19 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · rcases h.c6 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · apply Exceptional.p2 <;> omega
        · omega
        · omega
        · omega
        · omega
      · rcases h.c31 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · apply Exceptional.p2 <;> omega
        · omega
        · omega
      · rcases h.c9 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · omega
    · rcases h.c5 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · omega
      · omega
      · rcases h.c11 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · rcases h.c17 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · rcases h.c6 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · apply Exceptional.p2 <;> omega
      · omega
      · omega
      · omega
      · rcases h.c19 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · apply Exceptional.p2 <;> omega
        · apply Exceptional.p2 <;> omega
        · rcases h.c6 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · omega
    · rcases h.c4 with e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4 | e4
      · omega
      · omega
      · rcases h.c6 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h.c25 with e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5 | e5
        · omega
        · omega
        · omega
        · rcases h.c8 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
        · omega
        · omega
        · omega
        · rcases h.c6 with e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 | e6 <;> omega
        · omega
    · omega
end EightCert
